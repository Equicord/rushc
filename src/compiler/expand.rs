use super::ast::{self, AsmOperand, AsmPart};
use super::hir::*;
use super::lexer::{Error, Kind};
use super::lower::{Builtin, Lower};
use super::parser::{Parser, group_end};
use super::resolve::{Session, comma, unescape, unquote};
use super::token::{Name, Symbol, Token, word};
use std::borrow::Cow;
use std::collections::VecDeque;

const FILL: u32 = ' ' as u32;
const PLUS: u32 = 1 << 21;
const MINUS: u32 = 1 << 22;
const ALTERNATE: u32 = 1 << 23;
const ZERO: u32 = 1 << 24;
const LOWER_HEX: u32 = 1 << 25;
const UPPER_HEX: u32 = 1 << 26;
const WIDTH: u32 = 1 << 27;
const PRECISION: u32 = 1 << 28;
const UNALIGNED: u32 = 3 << 29;

#[derive(Clone, Copy)]
enum Count {
    Fixed(u16),
    Arg(usize),
}

#[derive(Clone)]
enum Piece {
    Text(String),
    Value {
        arg: usize,
        with: &'static str,
        flags: u32,
        width: Option<Count>,
        precision: Option<Count>,
    },
}

#[derive(Clone)]
pub struct Formatted {
    pieces: Vec<Piece>,
    values: Vec<ExprId>,
}

struct Format<'a> {
    text: &'a str,
    names: Vec<(Option<String>, Option<usize>)>,
    explicit: usize,
    captures: bool,
    next: usize,
}

impl Format<'_> {
    fn eat(&mut self, next: char) -> bool {
        match self.text.strip_prefix(next) {
            Some(rest) => {
                self.text = rest;
                true
            }
            None => false,
        }
    }

    fn word(&mut self) -> &str {
        let is_part = |next: char| next.is_alphanumeric() || next == '_';
        let end = self
            .text
            .find(|next| !is_part(next))
            .unwrap_or(self.text.len());
        let (word, rest) = self.text.split_at(end);
        self.text = rest;
        word
    }

    fn arg(&mut self) -> Result<Option<usize>, &'static str> {
        let word = self.word().to_string();
        if word.is_empty() {
            return Ok(None);
        }
        if word.starts_with(|first: char| first.is_ascii_digit()) {
            return match word.parse() {
                Ok(index) if index < self.explicit => Ok(Some(index)),
                _ => Err("this format string uses more values than it was given"),
            };
        }
        let known = |(name, _): &(Option<String>, _)| name.as_deref() == Some(&*word);
        if let Some(index) = self.names.iter().position(known) {
            return Ok(Some(index));
        }
        if !self.captures {
            return Err("this format string names a value it wasn't given");
        }
        self.names.push((Some(word), None));
        Ok(Some(self.names.len() - 1))
    }

    fn follow(&mut self) -> Result<usize, &'static str> {
        self.next += 1;
        if self.next > self.explicit {
            return Err("this format string uses more values than it was given");
        }
        Ok(self.next - 1)
    }

    fn count(&mut self) -> Result<Option<Count>, &'static str> {
        let end = self
            .text
            .find(|next: char| !next.is_alphanumeric() && next != '_')
            .unwrap_or(self.text.len());
        if self.text[end..].starts_with('$') {
            let arg = self.arg()?.ok_or("expected a value before $")?;
            self.text = &self.text[1..];
            return Ok(Some(Count::Arg(arg)));
        }
        let digits = self
            .text
            .find(|next: char| !next.is_ascii_digit())
            .unwrap_or(self.text.len());
        if digits == 0 {
            return Ok(None);
        }
        let (count, rest) = self.text.split_at(digits);
        self.text = rest;
        let count = count
            .parse()
            .or(Err("this width or precision is too large"))?;
        Ok(Some(Count::Fixed(count)))
    }

    fn pieces(&mut self) -> Result<Vec<Piece>, &'static str> {
        let mut pieces = Vec::new();
        let mut text = String::new();
        while let Some(next) = self.text.chars().next() {
            self.text = &self.text[next.len_utf8()..];
            match next {
                '{' | '}' if self.eat(next) => text.push(next),
                '}' => return Err("this format string has a } with no { before it"),
                '{' => {
                    if !text.is_empty() {
                        pieces.push(Piece::Text(std::mem::take(&mut text)));
                    }
                    pieces.push(self.value()?);
                }
                _ => text.push(next),
            }
        }
        if !text.is_empty() {
            pieces.push(Piece::Text(text));
        }
        Ok(pieces)
    }

    fn value(&mut self) -> Result<Piece, &'static str> {
        self.text = self.text.trim_start();
        let arg = self.arg()?;
        self.text = self.text.trim_start();
        let mut flags = 0;
        let (mut fill, mut align) = (FILL, UNALIGNED);
        let (mut width, mut precision) = (None, None);
        let mut with = "new_display";
        if self.eat(':') {
            let side = |next: Option<char>| match next {
                Some('<') => Some(0),
                Some('>') => Some(1 << 29),
                Some('^') => Some(2 << 29),
                _ => None,
            };
            let mut chars = self.text.chars();
            let (first, second) = (chars.next(), chars.next());
            if let Some(found) = side(second) {
                (fill, align) = (first.unwrap() as u32, found);
                self.text = chars.as_str();
            } else if let Some(found) = side(first) {
                align = found;
                self.text = &self.text[1..];
            }
            if self.eat('+') {
                flags |= PLUS;
            } else if self.eat('-') {
                flags |= MINUS;
            }
            if self.eat('#') {
                flags |= ALTERNATE;
            }
            if !self.text.starts_with("0$") && self.eat('0') {
                flags |= ZERO;
            }
            width = self.count()?;
            if self.eat('.') {
                precision = if self.eat('*') {
                    let arg = self.follow()?;
                    Some(Count::Arg(arg))
                } else {
                    self.count()?
                };
            }
            if self.text.starts_with("x?") {
                flags |= LOWER_HEX;
                self.text = &self.text[1..];
            } else if self.text.starts_with("X?") {
                flags |= UPPER_HEX;
                self.text = &self.text[1..];
            }
            with = if self.eat('?') {
                "new_debug"
            } else {
                match self.word() {
                    "" => "new_display",
                    "o" => "new_octal",
                    "x" => "new_lower_hex",
                    "X" => "new_upper_hex",
                    "p" => "new_pointer",
                    "b" => "new_binary",
                    "e" => "new_lower_exp",
                    "E" => "new_upper_exp",
                    _ => return Err("this format string asks for an unknown format"),
                }
            };
            self.text = self.text.trim_start();
        }
        if !self.eat('}') {
            return Err("this format string has a { that is never closed");
        }
        if width.is_some() {
            flags |= WIDTH;
        }
        if precision.is_some() {
            flags |= PRECISION;
        }
        let arg = match arg {
            Some(arg) => arg,
            None => self.follow()?,
        };
        Ok(Piece::Value {
            arg,
            with,
            flags: flags | fill | align,
            width,
            precision,
        })
    }
}

fn shift(pieces: &mut [Piece], to: impl Fn(usize) -> usize) {
    for piece in pieces {
        if let Piece::Value {
            arg,
            width,
            precision,
            ..
        } = piece
        {
            *arg = to(*arg);
            for count in [width, precision] {
                if let Some(Count::Arg(arg)) = count {
                    *arg = to(*arg);
                }
            }
        }
    }
}

fn uses(pieces: &[Piece], index: usize) -> usize {
    let is_it = |count: &Option<Count>| matches!(count, Some(Count::Arg(arg)) if *arg == index);
    let found = pieces.iter().map(|piece| match piece {
        Piece::Value {
            arg,
            width,
            precision,
            ..
        } => (*arg == index) as usize + is_it(width) as usize + is_it(precision) as usize,
        Piece::Text(_) => 0,
    });
    found.sum()
}

fn want(wanted: &mut Vec<(usize, &'static str)>, arg: usize, with: &'static str) -> usize {
    let found = wanted.iter().position(|&other| other == (arg, with));
    found.unwrap_or_else(|| {
        wanted.push((arg, with));
        wanted.len() - 1
    })
}

fn template(pieces: &[Piece]) -> (Vec<u8>, Vec<(usize, &'static str)>) {
    let mut wanted = Vec::new();
    let mut bytes = Vec::new();
    let mut next = 0;
    for piece in pieces {
        match piece {
            Piece::Text(text) => {
                let mut rest = &**text;
                while !rest.is_empty() {
                    let mut end = rest.len().min(u16::MAX as usize);
                    while !rest.is_char_boundary(end) {
                        end -= 1;
                    }
                    if end < 0x80 {
                        bytes.push(end as u8);
                    } else {
                        bytes.push(0x80);
                        bytes.extend((end as u16).to_le_bytes());
                    }
                    bytes.extend(&rest.as_bytes()[..end]);
                    rest = &rest[end..];
                }
            }
            Piece::Value {
                arg,
                with,
                flags,
                width,
                precision,
            } => {
                let start = bytes.len();
                bytes.push(0xC0);
                let index = want(&mut wanted, *arg, with);
                if *flags != FILL | UNALIGNED {
                    bytes[start] |= 1;
                    bytes.extend(flags.to_le_bytes());
                }
                for (count, set, indirect) in [(width, 2, 16), (precision, 4, 32)] {
                    let value = match count {
                        Some(Count::Fixed(0)) | None => continue,
                        Some(Count::Fixed(value)) => *value,
                        Some(Count::Arg(arg)) => {
                            bytes[start] |= indirect;
                            want(&mut wanted, *arg, "from_usize") as u16
                        }
                    };
                    bytes[start] |= set;
                    bytes.extend(value.to_le_bytes());
                }
                if index != next {
                    bytes[start] |= 8;
                    bytes.extend((index as u16).to_le_bytes());
                }
                next = index + 1;
            }
        }
    }
    bytes.push(0);
    (bytes, wanted)
}

impl Session {
    pub fn stringify(&self, tokens: &[Token]) -> String {
        let mut output = String::new();
        let mut last: Option<Token> = None;
        let is_word = |kind| matches!(kind, Kind::Ident | Kind::RawIdent);
        for token in tokens {
            let text = match token.kind {
                Kind::Open(0) | Kind::Close(0) => continue,
                Kind::Open(byte) | Kind::Close(byte) | Kind::Punct(byte) => {
                    Cow::Owned((byte as char).to_string())
                }
                Kind::RawIdent => Cow::Owned(format!("r#{}", self.interner.text(token.symbol))),
                _ => Cow::Borrowed(self.interner.text(token.symbol)),
            };
            let spaced = last.is_some_and(|last| match (last.kind, token.kind) {
                (Kind::Open(b'{'), Kind::Close(_)) => false,
                (Kind::Open(b'{'), _) | (_, Kind::Close(b'}')) => true,
                (Kind::Open(_), _) | (_, Kind::Close(_)) => false,
                _ if last.joint => false,
                _ if last.mark == 0 && self.width(&last) + last.start == token.start => false,
                (Kind::Punct(b'.'), next) => matches!(next, Kind::Punct(_)),
                (Kind::Punct(b'$'), next) => !is_word(next),
                (Kind::Punct(b'#'), Kind::Open(b'[')) => false,
                (Kind::Punct(_), _) => true,
                (_, Kind::Punct(b',' | b';' | b'.')) => false,
                (kind, Kind::Open(b'(')) if is_word(kind) => {
                    kind == Kind::Ident
                        && last.symbol.is_reserved()
                        && !matches!(last.symbol, word::FN | word::SELF_TYPE | word::PUB)
                }
                _ => true,
            });
            if spaced {
                output.push(' ');
            }
            output += &text;
            last = Some(*token);
        }
        output
    }

    fn width(&self, token: &Token) -> u32 {
        match token.kind {
            Kind::Open(_) | Kind::Close(_) | Kind::Punct(_) => 1,
            Kind::RawIdent => self.interner.text(token.symbol).len() as u32 + 2,
            _ => self.interner.text(token.symbol).len() as u32,
        }
    }
}

impl Lower<'_> {
    pub fn wrap(&self, output: &mut Vec<Token>, input: &[Token], span: Span) {
        let bracket = |kind| Token {
            kind,
            joint: false,
            symbol: word::EMPTY,
            start: span.at,
            mark: span.mark,
        };
        output.push(bracket(Kind::Open(b'(')));
        output.extend(input);
        output.push(bracket(Kind::Close(b')')));
    }

    pub fn included(&mut self, input: Vec<Token>, at: u32, mark: u32) -> Result<Vec<Token>, Error> {
        let path = self.session.beside(&input, self.site(at), mark)?;
        match self.session.open_file(self.krate, &path, at) {
            Some(buffer) => Ok(self.session.buffers[buffer as usize].to_vec()),
            None => Err(Error {
                at,
                message: "can't use the file this includes",
            }),
        }
    }

    fn members(&mut self, tokens: &[Token]) -> Vec<Symbol> {
        let mut found = Vec::new();
        for token in tokens {
            if let Kind::Ident | Kind::RawIdent | Kind::Int | Kind::Float = token.kind {
                let text = self.session.interner.text(token.symbol).to_string();
                for part in text.split('.').filter(|part| !part.is_empty()) {
                    found.push(self.session.interner.intern(part));
                }
            }
        }
        found
    }

    pub fn special(
        &mut self,
        name: Symbol,
        parser: &mut Parser,
        span: Span,
    ) -> Result<ExprKind, Error> {
        match name {
            word::OFFSET_OF => {
                let (ty, fields) = parser.offset_of()?;
                let tokens = self.text.tokens.clone();
                let fields = self.members(&tokens[fields.start as usize..fields.end as usize]);
                Ok(ExprKind::Offset(self.ty(&ty), fields))
            }
            word::TYPE_ASCRIBE | word::WRAP_BINDER | word::UNWRAP_BINDER => {
                let (value, ty) = parser.typed(",")?;
                let value = self.expr(&value);
                let ty = ty.map(|ty| self.ty(&ty));
                match (name, ty) {
                    (word::WRAP_BINDER, ty) => Ok(ExprKind::WrapBinder(value, ty)),
                    (word::UNWRAP_BINDER, ty) => Ok(ExprKind::UnwrapBinder(value, ty)),
                    (_, Some(ty)) => Ok(ExprKind::Ascribe(value, ty)),
                    (_, None) => Err(Error {
                        at: span.at,
                        message: "expected a type here",
                    }),
                }
            }
            _ => Err(Error {
                at: span.at,
                message: "this built in expression isn't supported yet",
            }),
        }
    }

    fn quoted(&mut self, tokens: Vec<Token>) -> Result<ExprId, Error> {
        self.within(tokens, |lower, parser| {
            let expr = parser.whole_expr()?;
            Ok(lower.expr(&expr))
        })
    }

    fn text_expr(&mut self, text: &str, span: Span) -> ExprId {
        let text = self.session.interner.intern(text);
        self.add(ExprKind::Lit(Lit::Str(text)), span)
    }

    pub fn builtin(&mut self, builtin: Builtin, parser: &mut Parser) -> Result<ExprId, Error> {
        let Builtin { name, id, span } = builtin;
        let tokens = self.text.tokens.clone();
        let site = self.site(span.at);
        let fail = |message| {
            let at = span.at;
            Err(Error { at, message })
        };
        let kind = match name {
            word::FORMAT_ARGS | word::CONST_FORMAT_ARGS | word::FORMAT_ARGS_NL => {
                return self.format(name == word::FORMAT_ARGS_NL, parser, span);
            }
            word::OPTION_ENV => {
                let key = self
                    .session
                    .constant_text(&tokens[..comma(&tokens, 0)], site)?;
                match self.session.environment(self.krate, &key).cloned() {
                    Some(value) => {
                        let value = self.text_expr(&value, span);
                        return Ok(self.call(word::SOME, None, vec![value], span));
                    }
                    None => {
                        let mut text = self.lang(word::NONE, None, span);
                        text.target = Target::Def(super::resolve::Res::Primitive(word::STR));
                        text.segments[0].name = word::STR;
                        let text = self.add_type(TypeKind::Path(text), span);
                        let text = TypeKind::Ref(Lifetime::Static, false, text);
                        let text = self.add_type(text, span);
                        let mut path = self.lang(word::NONE, None, span);
                        path.segments[0].args = Some(Box::new(Args {
                            args: vec![Arg::Type(text)],
                            ..Args::default()
                        }));
                        ExprKind::Path(path)
                    }
                }
            }
            word::INCLUDE_BYTES => {
                let bytes = self.session.included_file(&tokens, site, span.mark)?;
                ExprKind::Lit(Lit::Bytes(bytes.into()))
            }
            word::CONCAT_BYTES => {
                let mut bytes = Vec::new();
                self.join(&tokens, &mut bytes)?;
                ExprKind::Lit(Lit::Bytes(bytes.into()))
            }
            word::COMPILE_ERROR => {
                let text = self.session.constant_text(&tokens, site)?;
                self.session.problem(span.at, text);
                ExprKind::Error
            }
            word::ASSERT => {
                let condition = parser.expr()?;
                let end = parser.position();
                let condition = self.expr(&condition);
                let condition = self.add(ExprKind::Unary(Unary::Not, condition), span);
                let then = if end + 1 >= tokens.len() {
                    let text = self.session.stringify(&tokens[..end]);
                    let text = self.text_expr(&format!("assertion failed: {text}"), span);
                    self.call(word::PANIC, None, vec![text], span)
                } else {
                    let modern = self.session.panic_edition(span.mark, self.krate) >= 2021;
                    let mut output = if modern {
                        let text = "__derive_crate::panic::panic_2021!";
                        self.session.quote(id, span.at, span.mark, text)?
                    } else {
                        let mut output = self.session.quote(id, span.at, span.mark, "panic!")?;
                        output[0].mark = span.mark;
                        output
                    };
                    self.wrap(&mut output, &tokens[end + 1..], span);
                    self.quoted(output)?
                };
                ExprKind::If(condition, then, None)
            }
            word::ASM => self.assembly(AsmKind::Inline, parser)?,
            word::NAKED_ASM => self.assembly(AsmKind::Naked, parser)?,
            word::LOG_SYNTAX | word::TRACE_MACROS => ExprKind::Tuple(Vec::new()),
            _ => match self
                .session
                .builtin_text(name, &tokens, site, span.mark)
                .transpose()?
            {
                Some(text) => ExprKind::Lit(match name {
                    word::LINE | word::COLUMN => Lit::Int(text.parse().unwrap_or(0), word::U32),
                    word::CFG => Lit::Bool(text == "true"),
                    _ => Lit::Str(self.session.interner.intern(&text)),
                }),
                None => return fail("this built in macro can't be used as an expression yet"),
            },
        };
        Ok(self.add(kind, span))
    }

    fn join(&mut self, tokens: &[Token], bytes: &mut Vec<u8>) -> Result<(), Error> {
        let mut at = 0;
        while at < tokens.len() {
            let end = comma(tokens, at);
            let part = &tokens[at..end];
            at = end + 1;
            let Some(first) = part.first() else {
                continue;
            };
            let text = self.session.interner.text(first.symbol);
            let found = match first.kind {
                Kind::Open(0) => {
                    self.join(&part[1..group_end(part, 0) - 1], bytes)?;
                    continue;
                }
                Kind::Open(b'[') => {
                    let inner = &part[1..part.len() - 1];
                    let split = inner
                        .iter()
                        .position(|token| token.kind == Kind::Punct(b';'));
                    let Some(split) = split else {
                        self.join(inner, bytes)?;
                        continue;
                    };
                    let site = self.site(first.start);
                    let count = self.session.constant_text(&inner[split + 1..], site)?;
                    let mut once = Vec::new();
                    self.join(&inner[..split], &mut once)?;
                    count.parse().ok().map(|count| once.repeat(count))
                }
                Kind::Byte | Kind::ByteStr | Kind::CStr => unescape(text),
                Kind::Int => super::resolve::number(text).and_then(|(value, _)| match value {
                    super::resolve::Number::Int(value) => Some(vec![u8::try_from(value).ok()?]),
                    super::resolve::Number::Float(_) => None,
                }),
                _ => None,
            };
            let Some(found) = found else {
                return Err(Error {
                    at: first.start,
                    message: "expected bytes here",
                });
            };
            if first.kind == Kind::CStr {
                bytes.extend(found);
                bytes.push(0);
            } else {
                bytes.extend(found);
            }
        }
        Ok(())
    }

    fn super_let(&mut self, value: ExprId, stmts: &mut Vec<Stmt>, span: Span) -> ExprId {
        let local = self.local(word::ARGS, false, span);
        stmts.push(Stmt::Let(Let {
            is_super: true,
            pat: self.bind_pat(local, span),
            ty: None,
            init: Some(value),
            otherwise: None,
        }));
        self.local_expr(local, span)
    }

    fn format(&mut self, newline: bool, parser: &mut Parser, span: Span) -> Result<ExprId, Error> {
        let tokens = self.text.tokens.clone();
        let end = comma(&tokens, 0);
        let site = self.site(span.at);
        let mut text = self.session.constant_text(&tokens[..end], site)?;
        if newline {
            text.push('\n');
        }
        let literal = tokens
            .iter()
            .find(|token| token.kind != Kind::Open(0))
            .copied();
        let literal = literal.filter(|token| token.kind == Kind::Str);
        parser.expr()?;
        let args = parser.named_args()?;
        let names: Vec<_> = args
            .iter()
            .enumerate()
            .map(|(index, (name, _))| {
                let name = name.map(|name| self.session.interner.text(name.text).to_string());
                (name, Some(index))
            })
            .collect();
        let mut format = Format {
            text: &text,
            names,
            explicit: args.len(),
            captures: literal.is_some(),
            next: 0,
        };
        let start = literal.map_or(span.at, |token| token.start);
        let pieces = format
            .pieces()
            .map_err(|message| Error { at: start, message })?;
        let names = format.names;
        let mut values = Vec::new();
        for (index, (_, value)) in args.iter().enumerate() {
            if uses(&pieces, index) == 0 {
                let at = self.span(value.at).at;
                self.session
                    .problem(at, "the format string never uses this");
            }
            values.push(self.expr(value));
        }
        for (name, _) in &names[args.len()..] {
            let name = Name {
                text: self.session.interner.intern(name.as_deref().unwrap_or("")),
                mark: literal.map_or(0, |token| token.mark),
            };
            let place = Span {
                at: start,
                mark: name.mark,
            };
            values.push(self.name_expr(name, place));
        }
        let from_str = if values.is_empty() {
            word::FROM_STR
        } else {
            word::FROM_STR_NONCONST
        };
        let (pieces, values) = self.flatten(pieces, values);
        let kept = Formatted {
            pieces: pieces.clone(),
            values: values.clone(),
        };
        let (bytes, wanted) = template(&pieces);
        if wanted.is_empty() {
            let text = match pieces.first() {
                Some(Piece::Text(text)) => text,
                _ => "",
            };
            let text = self.text_expr(text, span);
            let made = self.call(word::FORMAT_ARGUMENTS, Some(from_str), vec![text], span);
            self.formats.insert(made, kept);
            return Ok(made);
        }
        let mut stmts = Vec::new();
        let direct = wanted.len() == values.len()
            && wanted
                .iter()
                .enumerate()
                .all(|(index, &(arg, _))| index == arg);
        let mut refs: Vec<_> = values
            .into_iter()
            .map(|value| self.add(ExprKind::Ref(false, value), span))
            .collect();
        if !direct {
            let tuple = self.add(ExprKind::Tuple(refs), span);
            let all = self.super_let(tuple, &mut stmts, span);
            let ExprKind::Path(Path {
                target: Target::Local(local),
                ..
            }) = self.tree.exprs[all as usize].kind
            else {
                unreachable!()
            };
            refs = Vec::new();
            for &(arg, _) in &wanted {
                let all = self.local_expr(local, span);
                let index = self.session.interner.intern(&arg.to_string());
                refs.push(self.add(ExprKind::Field(all, index), span));
            }
        }
        let mut list = Vec::new();
        for (value, (_, with)) in refs.into_iter().zip(wanted) {
            let with = self.session.interner.intern(with);
            list.push(self.call(word::FORMAT_ARGUMENT, Some(with), vec![value], span));
        }
        let list = self.add(ExprKind::Array(list), span);
        let list = self.super_let(list, &mut stmts, span);
        let list = self.add(ExprKind::Ref(false, list), span);
        let bytes = Lit::Bytes(bytes.into());
        let bytes = self.add(ExprKind::Lit(bytes), span);
        let made = self.call(
            word::FORMAT_ARGUMENTS,
            Some(word::NEW),
            vec![bytes, list],
            span,
        );
        let made = self.add(
            ExprKind::Block(Block {
                is_unsafe: true,
                is_target: false,
                module: self.module,
                stmts: Vec::new(),
                tail: Some(made),
            }),
            span,
        );
        let block = Block {
            is_unsafe: false,
            is_target: false,
            module: self.module,
            stmts,
            tail: Some(made),
        };
        let made = self.add(ExprKind::Block(block), span);
        self.formats.insert(made, kept);
        Ok(made)
    }

    fn flatten(
        &mut self,
        pieces: Vec<Piece>,
        mut values: Vec<ExprId>,
    ) -> (Vec<Piece>, Vec<ExprId>) {
        let mut done: Vec<Piece> = Vec::new();
        let mut rest: VecDeque<_> = pieces.into();
        while let Some(piece) = rest.pop_front() {
            let (arg, with, is_plain) = match piece {
                Piece::Value {
                    arg,
                    with,
                    flags,
                    width: None,
                    precision: None,
                } => (arg, with, flags == FILL | UNALIGNED),
                Piece::Value { arg, with, .. } => (arg, with, false),
                Piece::Text(text) => {
                    match done.last_mut() {
                        Some(Piece::Text(last)) => last.push_str(&text),
                        _ => done.push(Piece::Text(text)),
                    }
                    continue;
                }
            };
            let mut inner = values[arg];
            while let ExprKind::Ref(_, next) = self.tree.exprs[inner as usize].kind {
                inner = next;
            }
            let is_shown = matches!(with, "new_display" | "new_debug");
            let once = uses(&done, arg) + uses(rest.make_contiguous(), arg);
            if is_shown && once == 0 && self.formats.contains_key(&inner) {
                let Formatted {
                    pieces: mut inside,
                    values: added,
                } = self.formats.remove(&inner).unwrap();
                shift(&mut inside, |index| index + arg);
                let count = added.len();
                let after = |index| {
                    if index > arg {
                        index + count - 1
                    } else {
                        index
                    }
                };
                shift(&mut done, after);
                shift(rest.make_contiguous(), after);
                values.splice(arg..=arg, added);
                for piece in inside.into_iter().rev() {
                    rest.push_front(piece);
                }
                continue;
            }
            let text = match &self.tree.exprs[inner as usize].kind {
                ExprKind::Lit(Lit::Str(text)) => {
                    Some(self.session.interner.text(*text).to_string())
                }
                ExprKind::Lit(Lit::Int(value, suffix)) => {
                    let most = match self.session.interner.text(*suffix) {
                        "" | "i32" => i32::MAX as u128,
                        "i8" => i8::MAX as u128,
                        "i16" => i16::MAX as u128,
                        "i64" | "isize" => i64::MAX as u128,
                        "i128" => i128::MAX as u128,
                        "u8" => u8::MAX as u128,
                        "u16" => u16::MAX as u128,
                        "u32" => u32::MAX as u128,
                        "u64" | "usize" => u64::MAX as u128,
                        "u128" => u128::MAX,
                        _ => 0,
                    };
                    (*value <= most && most > 0).then(|| value.to_string())
                }
                _ => None,
            };
            match text {
                Some(text) if with == "new_display" && is_plain => {
                    rest.push_front(Piece::Text(text));
                    if once == 0 {
                        let after = |index| if index > arg { index - 1 } else { index };
                        shift(&mut done, after);
                        shift(rest.make_contiguous(), after);
                        values.remove(arg);
                    }
                }
                _ => done.push(piece),
            }
        }
        (done, values)
    }

    pub fn assembly(&mut self, kind: AsmKind, parser: &mut Parser) -> Result<ExprKind, Error> {
        let tokens = self.text.tokens.clone();
        let mut asm = Asm {
            kind,
            template: Vec::new(),
            operands: Vec::new(),
            options: Vec::new(),
            clobbers: Vec::new(),
        };
        for (attrs, part) in parser.asm()? {
            if !self.keeps(&attrs) {
                continue;
            }
            let at = attrs.first().map_or(0, |attr| attr.tokens.start);
            let site = self.site(self.span(at).at);
            let text = |lower: &mut Self, range: ast::Range| {
                let range = range.start as usize..range.end as usize;
                lower.session.constant_text(&tokens[range], site)
            };
            match part {
                AsmPart::Template(range) => {
                    let line = text(self, range)?;
                    asm.template.push(line);
                }
                AsmPart::Options(options) => asm.options.extend(options),
                AsmPart::Clobbers(names) => {
                    for name in names {
                        let name = text(self, name)?;
                        asm.clobbers.push(name);
                    }
                }
                AsmPart::Operand(name, operand) => {
                    let operand = self.operand(operand, site.at)?;
                    asm.operands.push((name.map(|name| name.text), operand));
                }
            }
        }
        Ok(ExprKind::Asm(Box::new(asm)))
    }

    fn operand(&mut self, operand: AsmOperand, at: u32) -> Result<Operand, Error> {
        Ok(match operand {
            AsmOperand::Const(value) => Operand::Const(self.constant_expr(&value)),
            AsmOperand::Sym(value) => Operand::Sym(self.expr(&value)),
            AsmOperand::Label(block) => Operand::Label(self.block_expr(&block)),
            AsmOperand::Register {
                direction,
                class,
                named,
                first,
                second,
            } => {
                let reg = if named {
                    let name = unquote(self.session.interner.text(class.text));
                    Reg::Named(name.unwrap_or_default())
                } else {
                    Reg::Class(class.text)
                };
                let late = matches!(direction, word::LATEOUT | word::INLATEOUT);
                let first = first.map(|value| self.expr(&value));
                match (direction, first, second) {
                    (word::IN, Some(value), None) => Operand::In(reg, value),
                    (word::OUT | word::LATEOUT, value, None) => Operand::Out(reg, late, value),
                    (word::INOUT | word::INLATEOUT, Some(value), None) => {
                        Operand::InOut(reg, late, value)
                    }
                    (word::INOUT | word::INLATEOUT, Some(value), Some(output)) => {
                        let output = output.map(|output| self.expr(&output));
                        Operand::Split(reg, late, value, output)
                    }
                    _ => {
                        return Err(Error {
                            at,
                            message: "this register has the wrong operands",
                        });
                    }
                }
            }
        })
    }
}
