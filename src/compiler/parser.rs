use super::ast::*;
use super::lexer::{Error, Kind};
use super::token::{Name, Symbol, Token, word};

type Parse<T> = Result<T, Error>;

pub struct Parser<'a> {
    tokens: &'a [Token],
    at: usize,
}

#[derive(Clone, Copy)]
struct Mode {
    no_struct: bool,
    statement: bool,
}

const ANY: Mode = Mode {
    no_struct: false,
    statement: false,
};
const HEAD: Mode = Mode {
    no_struct: true,
    statement: false,
};
const STATEMENT: Mode = Mode {
    no_struct: false,
    statement: true,
};

fn block_like(expr: &Expr) -> bool {
    match &*expr.kind {
        ExprKind::Block(..)
        | ExprKind::If(..)
        | ExprKind::While(..)
        | ExprKind::Loop(..)
        | ExprKind::For(..)
        | ExprKind::Match(..) => true,
        ExprKind::Macro(call) => call.delimiter == b'{',
        ExprKind::Attributed(_, expr) => block_like(expr),
        _ => false,
    }
}

const NOT_A_START: &[&str] = &["!=", "*=", "&=", "<=", "<-", "<<=", "-=", "->", "|="];

pub fn group_end(tokens: &[Token], mut at: usize) -> usize {
    let mut depth = 0;
    while at < tokens.len() {
        match tokens[at].kind {
            Kind::Open(_) => depth += 1,
            Kind::Close(_) => depth -= 1,
            _ => {}
        }
        at += 1;
        if depth == 0 {
            break;
        }
    }
    at
}

pub fn unit_end(tokens: &[Token], mut at: usize) -> usize {
    if let Kind::Open(_) = tokens[at].kind {
        return group_end(tokens, at);
    }
    while tokens[at].joint && at + 1 < tokens.len() {
        at += 1;
    }
    at + 1
}

impl<'a> Parser<'a> {
    pub fn new(tokens: &'a [Token]) -> Self {
        Parser { tokens, at: 0 }
    }

    fn kind(&self, ahead: usize) -> Option<Kind> {
        self.tokens.get(self.at + ahead).map(|token| token.kind)
    }

    fn word(&self, ahead: usize) -> Symbol {
        match self.tokens.get(self.at + ahead) {
            Some(token) if token.kind == Kind::Ident => token.symbol,
            _ => word::EMPTY,
        }
    }

    fn fail<T>(&self, message: &'static str) -> Parse<T> {
        Err(Error {
            at: self
                .tokens
                .get(self.at)
                .or(self.tokens.last())
                .map_or(0, |token| token.start),
            message,
        })
    }

    fn is(&self, text: &str) -> bool {
        self.is_at(0, text)
    }

    fn is_at(&self, ahead: usize, text: &str) -> bool {
        text.bytes().enumerate().all(|(index, byte)| {
            self.tokens
                .get(self.at + ahead + index)
                .is_some_and(|token| {
                    token.kind == Kind::Punct(byte) && (index + 1 == text.len() || token.joint)
                })
        })
    }

    fn eat(&mut self, text: &str) -> bool {
        let found = self.is(text);
        if found {
            self.at += text.len();
        }
        found
    }

    fn expect(&mut self, text: &str, message: &'static str) -> Parse<()> {
        if self.eat(text) {
            Ok(())
        } else {
            self.fail(message)
        }
    }

    fn opens(&self, bracket: u8) -> bool {
        self.kind(0) == Some(Kind::Open(bracket))
    }

    fn open(&mut self, bracket: u8, message: &'static str) -> Parse<()> {
        if self.opens(bracket) {
            self.at += 1;
            Ok(())
        } else {
            self.fail(message)
        }
    }

    fn closes(&self) -> bool {
        matches!(self.kind(0), None | Some(Kind::Close(_)))
    }

    fn close(&mut self) -> Parse<()> {
        if let Some(Kind::Close(_)) = self.kind(0) {
            self.at += 1;
            Ok(())
        } else {
            self.fail("expected a closing bracket here")
        }
    }

    fn eat_word(&mut self, word: Symbol) -> bool {
        let found = self.word(0) == word;
        if found {
            self.at += 1;
        }
        found
    }

    fn is_name(&self, ahead: usize) -> bool {
        match self.kind(ahead) {
            Some(Kind::RawIdent) => true,
            Some(Kind::Ident) => !self.word(ahead).is_reserved(),
            _ => false,
        }
    }

    fn last_name(&self) -> Name {
        self.tokens[self.at - 1].name()
    }

    fn captured(&self, fragment: Symbol) -> bool {
        self.opens(0) && self.tokens[self.at].symbol == fragment
    }

    fn name(&mut self) -> Parse<Name> {
        if self.is_name(0) {
            self.at += 1;
            Ok(self.last_name())
        } else {
            self.fail("expected a name")
        }
    }

    fn name_or_underscore(&mut self) -> Parse<Name> {
        if self.eat_word(word::UNDERSCORE) {
            Ok(self.last_name())
        } else {
            self.name()
        }
    }

    fn lifetime(&mut self) -> Option<Name> {
        if self.kind(0) != Some(Kind::Lifetime) {
            return None;
        }
        self.at += 1;
        Some(self.last_name())
    }

    fn string(&mut self) -> Option<Symbol> {
        if self.captured(word::LITERAL) && self.kind(1) == Some(Kind::Str) {
            self.at += 3;
            return Some(self.tokens[self.at - 2].symbol);
        }
        if self.kind(0) != Some(Kind::Str) {
            return None;
        }
        self.at += 1;
        Some(self.tokens[self.at - 1].symbol)
    }

    fn list<T>(&mut self, mut one: impl FnMut(&mut Self) -> Parse<T>) -> Parse<(Vec<T>, bool)> {
        let mut found = Vec::new();
        let mut trailing = true;
        while !self.closes() {
            if !trailing {
                return self.fail("expected a comma or a closing bracket");
            }
            found.push(one(self)?);
            trailing = self.eat(",");
        }
        self.close()?;
        Ok((found, trailing))
    }

    fn group(&mut self) -> Parse<(u8, Range)> {
        let Some(Kind::Open(delimiter)) = self.kind(0) else {
            return self.fail("expected (, [ or {");
        };
        let start = self.at as u32 + 1;
        let mut depth = 0;
        loop {
            match self.kind(0) {
                Some(Kind::Open(_)) => depth += 1,
                Some(Kind::Close(_)) => depth -= 1,
                None => return self.fail("this bracket is never closed"),
                _ => {}
            }
            self.at += 1;
            if depth == 0 {
                let end = self.at as u32 - 1;
                return Ok((delimiter, Range { start, end }));
            }
        }
    }

    fn attrs(&mut self, inner: bool) -> Parse<Vec<Attr>> {
        let mut attrs = Vec::new();
        loop {
            let start = self.at as u32;
            match self.kind(0) {
                Some(Kind::OuterDoc) if !inner => self.at += 1,
                Some(Kind::InnerDoc) if inner => self.at += 1,
                Some(Kind::Punct(b'#')) => {
                    let bang = self.is_at(1, "!");
                    if bang != inner || self.kind(1 + bang as usize) != Some(Kind::Open(b'[')) {
                        return Ok(attrs);
                    }
                    self.at += 1 + bang as usize;
                    self.group()?;
                }
                _ => return Ok(attrs),
            }
            attrs.push(Attr {
                inner,
                tokens: Range {
                    start,
                    end: self.at as u32,
                },
            });
        }
    }

    fn is_path_start(&self) -> bool {
        self.is_name(0)
            || self.captured(word::PATH)
            || self.captured(word::TY)
            || self.is("<")
            || self.is("::")
            || matches!(
                self.word(0),
                word::SELF | word::SELF_TYPE | word::SUPER | word::CRATE | word::DOLLAR_CRATE
            )
    }

    fn segment(&mut self, expression: bool) -> Parse<Segment> {
        let at = self.at as u32;
        let name = match self.word(0) {
            word::SELF | word::SELF_TYPE | word::SUPER | word::CRATE | word::DOLLAR_CRATE => {
                self.at += 1;
                self.last_name()
            }
            _ => self.name()?,
        };
        let turbofish = self.is("::") && self.is_at(2, "<");
        if turbofish {
            self.at += 2;
        }
        let args =
            if (turbofish || !expression) && self.is("<") && !self.is("<=") && !self.is("<<=") {
                self.at += 1;
                Some(Box::new(Args::Angle(self.angle_args()?)))
            } else if !expression && self.opens(b'(') {
                self.at += 1;
                if self.is("..") && self.kind(2) == Some(Kind::Close(b')')) {
                    self.at += 3;
                    Some(Box::new(Args::ReturnTypeNotation))
                } else {
                    let (inputs, _) = self.list(Self::ty)?;
                    let output = if self.eat("->") {
                        Some(self.ty_no_plus()?)
                    } else {
                        None
                    };
                    Some(Box::new(Args::Paren(inputs, output)))
                }
            } else {
                None
            };
        Ok(Segment { name, at, args })
    }

    fn path(&mut self, expression: bool) -> Parse<Path> {
        let mut path = Path {
            global: false,
            qself: None,
            segments: Vec::new(),
            at: self.at as u32,
        };
        if self.captured(word::PATH) {
            self.at += 1;
            path = self.path(false)?;
            self.close()?;
        } else if self.captured(word::TY) {
            self.at += 1;
            let ty = self.ty()?;
            self.close()?;
            match *ty.kind {
                TypeKind::Path(inner) => path = inner,
                kind if self.is("::") => {
                    let ty = Type {
                        kind: Box::new(kind),
                        at: ty.at,
                    };
                    path.qself = Some(Box::new(QSelf {
                        ty,
                        trait_segments: 0,
                    }));
                }
                _ => return self.fail("expected :: after this type"),
            }
        } else if self.eat("<") {
            let ty = self.ty()?;
            if self.eat_word(word::AS) {
                let of = self.path(false)?;
                path.global = of.global;
                path.segments = of.segments;
            }
            self.expect(">", "expected > to end this type")?;
            if !self.is("::") {
                return self.fail("expected :: after this type");
            }
            path.qself = Some(Box::new(QSelf {
                ty,
                trait_segments: path.segments.len(),
            }));
        } else {
            path.global = self.eat("::");
            path.segments.push(self.segment(expression)?);
        }
        while self.is("::") && !self.is_at(2, "*") && self.kind(2) != Some(Kind::Open(b'{')) {
            self.at += 2;
            path.segments.push(self.segment(expression)?);
        }
        Ok(path)
    }

    fn const_arg(&mut self) -> Parse<Expr> {
        let at = self.at as u32;
        if self.captured(word::EXPR) {
            return self.primary(ANY);
        }
        if self.opens(b'{') || self.captured(word::BLOCK) || self.word(0) == word::CONST {
            let kind = if self.eat_word(word::CONST) {
                BlockKind::Const
            } else {
                BlockKind::Plain
            };
            let block = self.block()?;
            return Ok(Expr {
                kind: Box::new(ExprKind::Block(None, kind, block)),
                at,
            });
        }
        self.literal()
    }

    fn is_const_arg(&self) -> bool {
        self.opens(b'{')
            || self.captured(word::BLOCK)
            || self.captured(word::EXPR)
            || self.is_literal(0)
            || (self.is("-") && self.is_literal(1))
            || (self.word(0) == word::CONST && self.kind(1) == Some(Kind::Open(b'{')))
    }

    fn angle_args(&mut self) -> Parse<Vec<Arg>> {
        let mut args = Vec::new();
        while !self.eat(">") {
            self.attrs(false)?;
            if let Some(name) = self.lifetime() {
                args.push(Arg::Lifetime(name));
            } else if self.is_const_arg() {
                args.push(Arg::Const(self.const_arg()?));
            } else {
                let ty = self.ty()?;
                let constrained =
                    (self.is("=") && !self.is("==")) || (self.is(":") && !self.is("::"));
                args.push(match *ty.kind {
                    TypeKind::Path(mut path)
                        if constrained
                            && !path.global
                            && path.qself.is_none()
                            && path.segments.len() == 1 =>
                    {
                        let segment = path.segments.remove(0);
                        if self.eat(":") {
                            Arg::Bound(segment, self.bounds()?)
                        } else {
                            self.at += 1;
                            Arg::Equals(
                                segment,
                                if self.is_const_arg() {
                                    Term::Const(self.const_arg()?)
                                } else {
                                    Term::Type(self.ty()?)
                                },
                            )
                        }
                    }
                    kind => Arg::Type(Type {
                        kind: Box::new(kind),
                        at: ty.at,
                    }),
                });
            }
            if !self.eat(",") && !self.is(">") {
                return self.fail("expected , or > in these generic arguments");
            }
        }
        Ok(args)
    }

    fn bounds(&mut self) -> Parse<Vec<Bound>> {
        let mut bounds = Vec::new();
        loop {
            if let Some(name) = self.lifetime() {
                bounds.push(Bound::Lifetime(name));
            } else if self.word(0) == word::USE && self.is_at(1, "<") {
                self.at += 2;
                let mut names = Vec::new();
                while !self.eat(">") {
                    names.push(match self.lifetime() {
                        Some(name) => name,
                        None if self.eat_word(word::SELF_TYPE) => self.last_name(),
                        None => self.name()?,
                    });
                    self.eat(",");
                }
                bounds.push(Bound::Use(names));
            } else if self.is_path_start()
                || self.opens(b'(')
                || self.opens(b'[')
                || self.is("?")
                || self.is("!")
                || self.is("~")
                || matches!(self.word(0), word::FOR | word::CONST)
            {
                bounds.push(Bound::Trait(Box::new(self.trait_bound()?)));
            } else {
                return Ok(bounds);
            }
            if self.is("+=") || !self.eat("+") {
                return Ok(bounds);
            }
        }
    }

    fn trait_bound(&mut self) -> Parse<TraitBound> {
        if self.opens(b'(') {
            self.at += 1;
            let bound = self.trait_bound()?;
            self.close()?;
            return Ok(bound);
        }
        let mut lifetimes = self.for_lifetimes()?;
        let constness = if self.opens(b'[') {
            self.at += 1;
            if !self.eat_word(word::CONST) {
                return self.fail("expected const");
            }
            self.close()?;
            Constness::Maybe
        } else if self.is("~") && self.word(1) == word::CONST {
            self.at += 2;
            Constness::Maybe
        } else if self.eat_word(word::CONST) {
            Constness::Always
        } else {
            Constness::No
        };
        let is_async = self.word(0) == word::ASYNC && self.is_name(1) && self.eat_word(word::ASYNC);
        let polarity = if self.eat("?") {
            Polarity::Maybe
        } else if self.eat("!") {
            Polarity::Negative
        } else {
            Polarity::Positive
        };
        lifetimes.extend(self.for_lifetimes()?);
        Ok(TraitBound {
            lifetimes,
            constness,
            is_async,
            polarity,
            path: self.path(false)?,
        })
    }

    fn for_lifetimes(&mut self) -> Parse<Vec<GenericParam>> {
        if self.word(0) == word::FOR && self.is_at(1, "<") {
            self.at += 1;
            self.generic_params()
        } else {
            Ok(Vec::new())
        }
    }

    fn generic_params(&mut self) -> Parse<Vec<GenericParam>> {
        let mut params = Vec::new();
        if !self.eat("<") {
            return Ok(params);
        }
        while !self.eat(">") {
            let attrs = self.attrs(false)?;
            let mut end = None;
            let (name, kind, start) = if let Some(name) = self.lifetime() {
                let start = self.at + 1;
                let bounds = if self.eat(":") {
                    self.bounds()?
                } else {
                    Vec::new()
                };
                (name, GenericKind::Lifetime(bounds), start)
            } else if self.eat_word(word::CONST) {
                let name = self.name_or_underscore()?;
                self.expect(":", "a const parameter needs a type")?;
                let start = self.at;
                let ty = self.ty()?;
                end = Some(self.at);
                let default = if self.eat("=") {
                    Some(if self.is_const_arg() {
                        self.const_arg()?
                    } else {
                        let at = self.at as u32;
                        Expr {
                            kind: Box::new(ExprKind::Path(self.path(false)?)),
                            at,
                        }
                    })
                } else {
                    None
                };
                (name, GenericKind::Const(ty, default), start)
            } else {
                let name = self.name()?;
                let start = self.at + 1;
                let bounds = if self.eat(":") {
                    self.bounds()?
                } else {
                    Vec::new()
                };
                end = Some(self.at);
                let default = if self.eat("=") {
                    Some(self.ty()?)
                } else {
                    None
                };
                (name, GenericKind::Type(bounds, default), start)
            };
            let span = Range {
                start: start as u32,
                end: end.unwrap_or(self.at).max(start) as u32,
            };
            params.push(GenericParam {
                attrs,
                name,
                kind,
                span,
            });
            if !self.eat(",") && !self.is(">") {
                return self.fail("expected , or > in these generic parameters");
            }
        }
        Ok(params)
    }

    fn where_clauses(&mut self, generics: &mut Generics) -> Parse<()> {
        if !self.eat_word(word::WHERE) {
            return Ok(());
        }
        generics.clause_span = Range {
            start: self.at as u32,
            end: self.at as u32,
        };
        let clauses = &mut generics.clauses;
        loop {
            generics.clause_span.end = self.at as u32;
            self.attrs(false)?;
            if let Some(name) = self.lifetime() {
                self.expect(":", "expected : after this lifetime")?;
                clauses.push(Clause::Lifetime(name, self.bounds()?));
            } else if self.closes() || self.opens(b'{') || self.is(";") || self.is("=") {
                return Ok(());
            } else {
                let lifetimes = self.for_lifetimes()?;
                let ty = self.ty_no_plus()?;
                self.expect(":", "expected : and the traits this type needs")?;
                clauses.push(Clause::Type(lifetimes, ty, self.bounds()?));
            }
            if !self.eat(",") {
                generics.clause_span.end = self.at as u32;
                return Ok(());
            }
        }
    }

    pub fn ty(&mut self) -> Parse<Type> {
        self.ty_with(true)
    }

    fn ty_no_plus(&mut self) -> Parse<Type> {
        self.ty_with(false)
    }

    fn ty_with(&mut self, plus: bool) -> Parse<Type> {
        let at = self.at as u32;
        if self.captured(word::TY) {
            self.at += 1;
            let ty = self.ty()?;
            self.close()?;
            if !self.is("::") && !matches!(*ty.kind, TypeKind::Path(_)) {
                return Ok(ty);
            }
            self.at = at as usize;
        }
        let kind = if self.eat("&") {
            let lifetime = self.lifetime();
            if self.is_name(0)
                && self.word(1) == word::MUT
                && self.tokens[self.at].symbol != word::DYN
            {
                self.at += 2;
                TypeKind::PinRef(lifetime, true, self.ty_no_plus()?)
            } else if self.is_name(0) && self.word(1) == word::CONST {
                self.at += 2;
                TypeKind::PinRef(lifetime, false, self.ty_no_plus()?)
            } else {
                let mutable = self.eat_word(word::MUT);
                TypeKind::Ref(lifetime, mutable, self.ty_no_plus()?)
            }
        } else if self.eat("*") {
            let mutable = self.eat_word(word::MUT);
            if !mutable && !self.eat_word(word::CONST) {
                return self.fail("a raw pointer needs const or mut");
            }
            TypeKind::Ptr(mutable, self.ty_no_plus()?)
        } else if self.eat("!") {
            TypeKind::Never
        } else if self.opens(b'[') {
            self.at += 1;
            let element = self.ty()?;
            let kind = if self.eat(";") {
                TypeKind::Array(element, self.expr()?)
            } else {
                TypeKind::Slice(element)
            };
            self.close()?;
            kind
        } else if self.opens(b'(') {
            self.at += 1;
            let (mut types, trailing) = self.list(Self::ty)?;
            if types.len() == 1 && !trailing {
                let inner = types.remove(0);
                if plus && self.is("+") && !self.is("+=") {
                    let TypeKind::Path(path) = *inner.kind else {
                        return self.fail("expected a trait before +");
                    };
                    return self.bare_bounds(path, at);
                }
                return Ok(inner);
            }
            TypeKind::Tuple(types)
        } else if self.eat_word(word::UNDERSCORE) {
            TypeKind::Infer
        } else if self.eat_word(word::IMPL) {
            TypeKind::Impl(self.some_bounds(plus)?)
        } else if self.word(0) == word::DYN
            && (self.kind(1) == Some(Kind::Lifetime)
                || self.kind(1) == Some(Kind::Open(b'('))
                || self.kind(1) == Some(Kind::Open(0))
                || self.kind(1) == Some(Kind::Open(b'['))
                || self.is_name(1)
                || self.is_at(1, "?")
                || self.is_at(1, "~")
                || (self.is_at(1, "::") && self.is_name(3) && !self.tokens[self.at].joint)
                || self.is_at(1, "<")
                || matches!(
                    self.word(1),
                    word::FOR
                        | word::CRATE
                        | word::DOLLAR_CRATE
                        | word::SUPER
                        | word::SELF
                        | word::CONST
                ))
        {
            self.at += 1;
            TypeKind::Dyn(self.some_bounds(plus)?)
        } else if self.word(0) == word::UNSAFE && self.is_at(1, "<") {
            self.at += 1;
            let lifetimes = self.generic_params()?;
            TypeKind::UnsafeBinder(lifetimes, self.ty_no_plus()?)
        } else if matches!(self.word(0), word::FN | word::EXTERN | word::UNSAFE)
            || (self.word(0) == word::FOR && self.is_at(1, "<"))
        {
            let lifetimes = self.for_lifetimes()?;
            if !matches!(self.word(0), word::FN | word::EXTERN | word::UNSAFE) {
                let path = self.path(false)?;
                let mut bounds = vec![Bound::Trait(Box::new(TraitBound {
                    lifetimes,
                    constness: Constness::No,
                    is_async: false,
                    polarity: Polarity::Positive,
                    path,
                }))];
                if plus && self.eat("+") {
                    bounds.extend(self.bounds()?);
                }
                return Ok(Type {
                    kind: Box::new(TypeKind::Dyn(bounds)),
                    at,
                });
            }
            let is_unsafe = self.eat_word(word::UNSAFE);
            let mut abi = None;
            if self.eat_word(word::EXTERN) {
                abi = Some(self.string().unwrap_or(word::EXTERN));
            }
            if !self.eat_word(word::FN) {
                return self.fail("expected fn");
            }
            self.open(b'(', "expected ( after fn")?;
            let mut variadic = false;
            let (params, _) = self.list(|parser| {
                parser.attrs(false)?;
                if parser.eat("...") {
                    variadic = true;
                    return Ok(None);
                }
                if (parser.is_name(0) || parser.word(0) == word::UNDERSCORE)
                    && parser.is_at(1, ":")
                    && !parser.is_at(1, "::")
                {
                    parser.at += 2;
                    if parser.eat("...") {
                        variadic = true;
                        return Ok(None);
                    }
                }
                parser.ty().map(Some)
            })?;
            let output = if self.eat("->") {
                Some(self.ty_no_plus()?)
            } else {
                None
            };
            TypeKind::Fn(FnPtr {
                lifetimes,
                is_unsafe,
                abi,
                params: params.into_iter().flatten().collect(),
                variadic,
                output,
            })
        } else if self.word(0) == word::SELF && !self.is_at(1, "::") {
            self.at += 1;
            TypeKind::SelfValue
        } else if self.is_path_start() {
            let path = self.path(false)?;
            if self.is("!") && !self.is("!=") {
                self.at += 1;
                let (delimiter, body) = self.group()?;
                TypeKind::Macro(MacroCall {
                    path,
                    delimiter,
                    body,
                })
            } else if plus && self.is("+") && !self.is("+=") {
                return self.bare_bounds(path, at);
            } else {
                TypeKind::Path(path)
            }
        } else if plus && (self.kind(0) == Some(Kind::Lifetime) || self.is("?")) {
            TypeKind::Dyn(self.bounds()?)
        } else {
            return self.fail("expected a type");
        };
        Ok(Type {
            kind: Box::new(kind),
            at,
        })
    }

    fn some_bounds(&mut self, plus: bool) -> Parse<Vec<Bound>> {
        if plus {
            return self.bounds();
        }
        Ok(vec![match self.lifetime() {
            Some(name) => Bound::Lifetime(name),
            None => Bound::Trait(Box::new(self.trait_bound()?)),
        }])
    }

    fn bare_bounds(&mut self, path: Path, at: u32) -> Parse<Type> {
        self.at += 1;
        let mut bounds = vec![Bound::Trait(Box::new(TraitBound {
            lifetimes: Vec::new(),
            constness: Constness::No,
            is_async: false,
            polarity: Polarity::Positive,
            path,
        }))];
        bounds.extend(self.bounds()?);
        Ok(Type {
            kind: Box::new(TypeKind::Dyn(bounds)),
            at,
        })
    }

    fn is_literal(&self, ahead: usize) -> bool {
        matches!(
            self.kind(ahead),
            Some(
                Kind::Int
                    | Kind::Float
                    | Kind::Char
                    | Kind::Byte
                    | Kind::Str
                    | Kind::ByteStr
                    | Kind::CStr
            )
        ) || matches!(self.word(ahead), word::TRUE | word::FALSE)
            || self
                .tokens
                .get(self.at + ahead)
                .is_some_and(|token| token.kind == Kind::Open(0) && token.symbol == word::LITERAL)
    }

    fn is_captured_literal(&self) -> bool {
        let mut rest = self.tokens[self.at..].iter();
        let inner = rest.find(|token| !matches!(token.kind, Kind::Open(0) | Kind::Punct(b'-')));
        let is_literal = inner.is_some_and(|token| {
            matches!(token.symbol, word::TRUE | word::FALSE)
                || !matches!(
                    token.kind,
                    Kind::Ident
                        | Kind::RawIdent
                        | Kind::Lifetime
                        | Kind::Open(_)
                        | Kind::Close(_)
                        | Kind::Punct(_)
                )
        });
        is_literal && matches!(rest.next(), Some(token) if token.kind == Kind::Close(0))
    }

    fn literal(&mut self) -> Parse<Expr> {
        let at = self.at as u32;
        if self.eat("-") {
            let value = self.literal()?;
            return Ok(Expr {
                kind: Box::new(ExprKind::Unary(Unary::Neg, value)),
                at,
            });
        }
        if self.captured(word::LITERAL) || self.captured(word::EXPR) {
            self.at += 1;
            let value = self.literal()?;
            self.close()?;
            return Ok(value);
        }
        if !self.is_literal(0) {
            return self.fail("expected a literal");
        }
        let token = self.tokens[self.at];
        self.at += 1;
        Ok(Expr {
            kind: Box::new(ExprKind::Lit(token.kind, token.symbol)),
            at,
        })
    }

    pub fn pat(&mut self) -> Parse<Pat> {
        let at = self.at as u32;
        if !self.is("||") {
            self.eat("|");
        }
        let first = self.pat_no_or()?;
        if !self.is("|") || self.is("||") || self.is("|=") {
            return Ok(first);
        }
        let mut options = vec![first];
        while self.is("|") && !self.is("||") && self.eat("|") {
            options.push(self.pat_no_or()?);
        }
        Ok(Pat {
            kind: Box::new(PatKind::Or(options)),
            at,
        })
    }

    fn guarded_pat(&mut self) -> Parse<Pat> {
        let at = self.at as u32;
        let pat = self.pat()?;
        if !self.eat_word(word::IF) {
            return Ok(pat);
        }
        let guard = self.expr()?;
        Ok(Pat {
            kind: Box::new(PatKind::Guard(pat, guard)),
            at,
        })
    }

    fn range_end(&mut self) -> Parse<Option<Expr>> {
        let at = self.at as u32;
        if self.captured(word::EXPR) {
            return self.primary(ANY).map(Some);
        }
        if self.is_literal(0) || self.is("-") {
            return self.literal().map(Some);
        }
        if self.word(0) == word::CONST {
            return self.const_arg().map(Some);
        }
        if !self.is_path_start() {
            return Ok(None);
        }
        let path = self.path(true)?;
        let kind = if self.is("!") && matches!(self.kind(1), Some(Kind::Open(_))) {
            self.at += 1;
            let (delimiter, body) = self.group()?;
            ExprKind::Macro(MacroCall {
                path,
                delimiter,
                body,
            })
        } else {
            ExprKind::Path(path)
        };
        Ok(Some(Expr {
            kind: Box::new(kind),
            at,
        }))
    }

    fn pat_no_or(&mut self) -> Parse<Pat> {
        let at = self.at as u32;
        if self.captured(word::PAT) {
            self.at += 1;
            let pat = self.pat()?;
            self.close()?;
            return Ok(pat);
        }
        let kind = if self.eat("..=") || self.eat("...") {
            PatKind::Range(None, self.range_end()?, true)
        } else if self.eat("..") {
            match self.range_end()? {
                Some(end) => PatKind::Range(None, Some(end), false),
                None => PatKind::Rest,
            }
        } else if self.eat("&") {
            if self.is_name(0) && matches!(self.word(1), word::MUT | word::CONST) {
                self.at += 1;
            }
            let mutable = self.eat_word(word::MUT);
            self.eat_word(word::CONST);
            PatKind::Ref(mutable, self.pat_no_or()?)
        } else if self.eat("!") {
            PatKind::Never
        } else if self.opens(b'(') {
            self.at += 1;
            let (mut pats, trailing) = self.list(Self::guarded_pat)?;
            if pats.len() == 1 && !trailing && !matches!(*pats[0].kind, PatKind::Rest) {
                return Ok(pats.remove(0));
            }
            PatKind::Tuple(pats)
        } else if self.opens(b'[') {
            self.at += 1;
            PatKind::Slice(self.list(Self::guarded_pat)?.0)
        } else if self.eat_word(word::UNDERSCORE) {
            PatKind::Wild
        } else if self.eat_word(word::BOX) {
            PatKind::Box(self.pat_no_or()?)
        } else if matches!(self.word(0), word::BUILTIN | word::K) && self.is_at(1, "#") {
            self.at += 3;
            self.open(b'(', "expected ( here")?;
            let inner = self.pat()?;
            self.close()?;
            PatKind::Deref(inner)
        } else if matches!(self.word(0), word::REF | word::MUT) {
            let outer_mut = self.eat_word(word::MUT);
            let by_ref = self.eat_word(word::REF);
            if by_ref && self.is_name(0) && matches!(self.word(1), word::MUT | word::CONST) {
                self.at += 1;
                self.eat_word(word::CONST);
            }
            let ref_mutable = by_ref && self.eat_word(word::MUT);
            let name = if self.eat_word(word::SELF) {
                self.last_name()
            } else {
                self.name()?
            };
            PatKind::Bind {
                by_ref,
                mutable: outer_mut,
                ref_mutable,
                name,
                sub: self.sub_pat()?,
            }
        } else if self.is_literal(0)
            || self.is("-")
            || self.captured(word::EXPR)
            || (self.word(0) == word::CONST && self.kind(1) == Some(Kind::Open(b'{')))
        {
            let start = if self.word(0) == word::CONST || self.captured(word::EXPR) {
                self.const_arg()?
            } else {
                self.literal()?
            };
            match self.pat_range(start)? {
                Ok(kind) => kind,
                Err(start) => PatKind::Expr(start),
            }
        } else if self.is_path_start() {
            let path = self.path(true)?;
            let plain = !path.global
                && path.qself.is_none()
                && path.segments.len() == 1
                && path.segments[0].args.is_none()
                && self.is_name_token(at);
            if self.is("!") && matches!(self.kind(1), Some(Kind::Open(_))) {
                self.at += 1;
                let (delimiter, body) = self.group()?;
                PatKind::Macro(MacroCall {
                    path,
                    delimiter,
                    body,
                })
            } else if self.opens(b'(') {
                self.at += 1;
                PatKind::TupleStruct(path, self.list(Self::guarded_pat)?.0)
            } else if self.opens(b'{') {
                self.at += 1;
                let mut rest = false;
                let (fields, _) = self.list(|parser| {
                    let attrs = parser.attrs(false)?;
                    if parser.eat("..") {
                        rest = true;
                        return Ok(None);
                    }
                    parser.field_pat(attrs).map(Some)
                })?;
                PatKind::Struct(path, fields.into_iter().flatten().collect(), rest)
            } else if self.is("..") {
                let start = Expr {
                    kind: Box::new(ExprKind::Path(path)),
                    at,
                };
                match self.pat_range(start)? {
                    Ok(kind) => kind,
                    Err(_) => return self.fail("expected a range"),
                }
            } else if plain {
                PatKind::Bind {
                    by_ref: false,
                    mutable: false,
                    ref_mutable: false,
                    name: path.segments[0].name,
                    sub: self.sub_pat()?,
                }
            } else {
                PatKind::Path(path)
            }
        } else {
            return self.fail("expected a pattern");
        };
        Ok(Pat {
            kind: Box::new(kind),
            at,
        })
    }

    fn is_name_token(&self, at: u32) -> bool {
        let token = self.tokens[at as usize];
        token.kind == Kind::RawIdent || !token.symbol.is_reserved()
    }

    fn sub_pat(&mut self) -> Parse<Option<Pat>> {
        if self.eat("@") {
            self.pat_no_or().map(Some)
        } else {
            Ok(None)
        }
    }

    fn pat_range(&mut self, start: Expr) -> Parse<Result<PatKind, Expr>> {
        let inclusive = self.eat("..=") || self.eat("...");
        if !inclusive && !self.eat("..") {
            return Ok(Err(start));
        }
        Ok(Ok(PatKind::Range(
            Some(start),
            self.range_end()?,
            inclusive,
        )))
    }

    fn field_pat(&mut self, attrs: Vec<Attr>) -> Parse<FieldPat> {
        let at = self.at as u32;
        let named = (self.is_name(0) || self.kind(0) == Some(Kind::Int))
            && self.is_at(1, ":")
            && !self.is_at(1, "::");
        if named {
            let name = self.tokens[self.at].name();
            self.at += 2;
            return Ok(FieldPat {
                attrs,
                name,
                pat: self.guarded_pat()?,
            });
        }
        let boxed = self.eat_word(word::BOX);
        let outer_mut = self.eat_word(word::MUT);
        let by_ref = self.eat_word(word::REF);
        let inner_mut = by_ref && self.eat_word(word::MUT);
        let name = self.name()?;
        let mut pat = Pat {
            kind: Box::new(PatKind::Bind {
                by_ref,
                mutable: outer_mut,
                ref_mutable: inner_mut,
                name,
                sub: None,
            }),
            at,
        };
        if boxed {
            pat = Pat {
                kind: Box::new(PatKind::Box(pat)),
                at,
            };
        }
        Ok(FieldPat { attrs, name, pat })
    }

    pub fn expr(&mut self) -> Parse<Expr> {
        self.expr_with(ANY)
    }

    fn expr_with(&mut self, mode: Mode) -> Parse<Expr> {
        let at = self.at as u32;
        let attrs = self.attrs(false)?;
        if !attrs.is_empty() {
            let expr = self.binary(12, mode)?;
            let expr = Expr {
                kind: Box::new(ExprKind::Attributed(attrs, expr)),
                at,
            };
            return self.after(expr, mode);
        }
        if self.is("..") {
            return self.prefix_range(mode);
        }
        let left = self.unary(mode)?;
        self.after(left, mode)
    }

    fn after(&mut self, left: Expr, mode: Mode) -> Parse<Expr> {
        if mode.statement && block_like(&left) {
            return Ok(left);
        }
        let at = left.at;
        let inner = Mode {
            statement: false,
            ..mode
        };
        let left = self.binary_after(left, 0, inner)?;
        let left = if self.is("..") {
            let inclusive = self.eat("..=") || self.eat("...");
            if !inclusive {
                self.at += 2;
            }
            let end = if self.begins_expr(inner) {
                Some(self.binary(0, inner)?)
            } else {
                None
            };
            Expr {
                kind: Box::new(ExprKind::Range(Some(left), end, inclusive)),
                at,
            }
        } else {
            left
        };
        if self.is("=") && !self.is("==") && !self.is("=>") {
            self.at += 1;
            let value = self.expr_with(inner)?;
            return Ok(Expr {
                kind: Box::new(ExprKind::Assign(left, value)),
                at,
            });
        }
        for (text, op) in [
            ("+=", Binary::Add),
            ("-=", Binary::Sub),
            ("*=", Binary::Mul),
            ("/=", Binary::Div),
            ("%=", Binary::Rem),
            ("^=", Binary::BitXor),
            ("&=", Binary::BitAnd),
            ("|=", Binary::BitOr),
            ("<<=", Binary::Shl),
            (">>=", Binary::Shr),
        ] {
            if self.eat(text) {
                let value = self.expr_with(inner)?;
                return Ok(Expr {
                    kind: Box::new(ExprKind::AssignOp(op, left, value)),
                    at,
                });
            }
        }
        Ok(left)
    }

    fn prefix_range(&mut self, mode: Mode) -> Parse<Expr> {
        let at = self.at as u32;
        let inner = Mode {
            statement: false,
            ..mode
        };
        let inclusive = self.eat("..=") || self.eat("...");
        if !inclusive {
            self.at += 2;
        }
        let end = if self.begins_expr(inner) {
            Some(self.binary(0, inner)?)
        } else {
            None
        };
        Ok(Expr {
            kind: Box::new(ExprKind::Range(None, end, inclusive)),
            at,
        })
    }

    fn operator(&self) -> Option<(Binary, u8, usize)> {
        let Some(Kind::Punct(first)) = self.kind(0) else {
            return None;
        };
        let second = match self.kind(1) {
            Some(Kind::Punct(byte)) if self.tokens[self.at].joint => byte,
            _ => 0,
        };
        Some(match (first, second) {
            (b'|', b'|') => (Binary::Or, 1, 2),
            (b'&', b'&') => (Binary::And, 2, 2),
            (b'=', b'=') => (Binary::Eq, 3, 2),
            (b'!', b'=') => (Binary::Ne, 3, 2),
            (b'<', b'=') => (Binary::Le, 3, 2),
            (b'>', b'=') => (Binary::Ge, 3, 2),
            (b'<', b'<') | (b'>', b'>') if self.is("<<=") || self.is(">>=") => return None,
            (b'<', b'<') => (Binary::Shl, 7, 2),
            (b'>', b'>') => (Binary::Shr, 7, 2),
            (_, b'=') if !self.is_at(1, "==") => return None,
            (b'<', _) => (Binary::Lt, 3, 1),
            (b'>', _) => (Binary::Gt, 3, 1),
            (b'|', _) => (Binary::BitOr, 4, 1),
            (b'^', _) => (Binary::BitXor, 5, 1),
            (b'&', _) => (Binary::BitAnd, 6, 1),
            (b'+', _) => (Binary::Add, 8, 1),
            (b'-', _) => (Binary::Sub, 8, 1),
            (b'*', _) => (Binary::Mul, 9, 1),
            (b'/', _) => (Binary::Div, 9, 1),
            (b'%', _) => (Binary::Rem, 9, 1),
            _ => return None,
        })
    }

    fn binary(&mut self, min: u8, mode: Mode) -> Parse<Expr> {
        let left = self.unary_operand(mode)?;
        if mode.statement && block_like(&left) {
            return Ok(left);
        }
        self.binary_after(left, min, mode)
    }

    fn binary_after(&mut self, mut left: Expr, min: u8, mode: Mode) -> Parse<Expr> {
        let inner = Mode {
            statement: false,
            ..mode
        };
        loop {
            let at = left.at;
            if min <= 10 && self.eat_word(word::AS) {
                let ty = self.ty_no_plus()?;
                left = Expr {
                    kind: Box::new(ExprKind::Cast(left, ty)),
                    at,
                };
                continue;
            }
            let Some((op, power, length)) = self.operator() else {
                return Ok(left);
            };
            if power < min {
                return Ok(left);
            }
            self.at += length;
            let right = if self.is("..") {
                self.prefix_range(inner)?
            } else {
                self.binary(power + 1, inner)?
            };
            left = Expr {
                kind: Box::new(ExprKind::Binary(op, left, right)),
                at,
            };
        }
    }

    fn begins_expr(&self, mode: Mode) -> bool {
        match self.kind(0) {
            None | Some(Kind::Close(_) | Kind::OuterDoc | Kind::InnerDoc) => false,
            Some(Kind::Open(b'{')) => !mode.no_struct,
            Some(Kind::Open(0)) => matches!(
                self.tokens[self.at].symbol,
                word::EXPR | word::LITERAL | word::PATH | word::TY | word::BLOCK
            ),
            Some(Kind::Punct(byte)) => {
                (matches!(byte, b'&' | b'*' | b'-' | b'!' | b'|' | b'<' | b'#')
                    && !NOT_A_START.iter().any(|text| self.is(text)))
                    || self.is("::")
                    || self.is("..")
            }
            Some(Kind::Ident) => {
                !self.word(0).is_reserved()
                    || self.is_path_start()
                    || matches!(
                        self.word(0),
                        word::BECOME
                            | word::BREAK
                            | word::CONST
                            | word::CONTINUE
                            | word::DO
                            | word::FALSE
                            | word::FOR
                            | word::IF
                            | word::LET
                            | word::LOOP
                            | word::MATCH
                            | word::MOVE
                            | word::RETURN
                            | word::STATIC
                            | word::TRUE
                            | word::UNSAFE
                            | word::WHILE
                            | word::YIELD
                    )
            }
            _ => true,
        }
    }

    fn unary(&mut self, mode: Mode) -> Parse<Expr> {
        let at = self.at as u32;
        let inner = Mode {
            statement: false,
            ..mode
        };
        let kind = if self.eat("!") {
            ExprKind::Unary(Unary::Not, self.unary_operand(inner)?)
        } else if self.eat("-") {
            ExprKind::Unary(Unary::Neg, self.unary_operand(inner)?)
        } else if self.eat("*") {
            ExprKind::Unary(Unary::Deref, self.unary_operand(inner)?)
        } else if self.eat("&") {
            if self.word(0) == word::RAW
                && matches!(self.word(1), word::CONST | word::MUT)
                && self.kind(2) != Some(Kind::Open(b'{'))
            {
                let mutable = self.word(1) == word::MUT;
                self.at += 2;
                ExprKind::RawRef(mutable, self.unary_operand(inner)?)
            } else if self.is_name(0) && matches!(self.word(1), word::CONST | word::MUT) {
                let mutable = self.word(1) == word::MUT;
                self.at += 2;
                ExprKind::PinRef(mutable, self.unary_operand(inner)?)
            } else {
                let mutable = self.eat_word(word::MUT);
                ExprKind::Ref(mutable, self.unary_operand(inner)?)
            }
        } else {
            let start = self.primary(mode)?;
            return self.postfix(start, mode);
        };
        Ok(Expr {
            kind: Box::new(kind),
            at,
        })
    }

    fn unary_operand(&mut self, mode: Mode) -> Parse<Expr> {
        let at = self.at as u32;
        let attrs = self.attrs(false)?;
        if self.is("..") {
            return self.prefix_range(mode);
        }
        let operand = self.unary(mode)?;
        if attrs.is_empty() {
            return Ok(operand);
        }
        Ok(Expr {
            kind: Box::new(ExprKind::Attributed(attrs, operand)),
            at,
        })
    }

    fn postfix(&mut self, mut expr: Expr, mode: Mode) -> Parse<Expr> {
        loop {
            let at = expr.at;
            let kind = if self.eat("?") {
                ExprKind::Try(expr)
            } else if self.is(".") && !self.is("..") {
                self.at += 1;
                match self.kind(0) {
                    Some(Kind::Int | Kind::Float) => {
                        self.at += 1;
                        ExprKind::Field(expr, self.last_name())
                    }
                    _ if self.eat_word(word::AWAIT) => ExprKind::Await(expr),
                    _ if self.eat_word(word::USE) => ExprKind::Use(expr),
                    _ if self.word(0) == word::YIELD => {
                        self.at += 1;
                        ExprKind::Yield(Some(expr))
                    }
                    _ if self.word(0) == word::MATCH => {
                        self.at += 1;
                        ExprKind::Match(expr, self.arms()?)
                    }
                    _ => {
                        let segment = self.segment(true)?;
                        if self.opens(b'(') {
                            self.at += 1;
                            ExprKind::MethodCall(expr, segment, self.list(Self::expr)?.0)
                        } else if segment.args.is_some() {
                            return self.fail("expected ( after these generic arguments");
                        } else {
                            ExprKind::Field(expr, segment.name)
                        }
                    }
                }
            } else if mode.statement && block_like(&expr) {
                return Ok(expr);
            } else if self.opens(b'(') {
                self.at += 1;
                ExprKind::Call(expr, self.list(Self::expr)?.0)
            } else if self.opens(b'[') {
                self.at += 1;
                let index = self.expr()?;
                self.close()?;
                ExprKind::Index(expr, index)
            } else {
                return Ok(expr);
            };
            expr = Expr {
                kind: Box::new(kind),
                at,
            };
        }
    }

    fn condition(&mut self) -> Parse<Expr> {
        self.expr_with(HEAD)
    }

    fn optional_expr(&mut self, mode: Mode) -> Parse<Option<Expr>> {
        if self.begins_expr(mode) {
            self.expr_with(Mode {
                statement: false,
                ..mode
            })
            .map(Some)
        } else {
            Ok(None)
        }
    }

    fn if_expr(&mut self) -> Parse<Expr> {
        let at = self.at as u32 - 1;
        let condition = self.condition()?;
        let then = self.block()?;
        let otherwise = if self.eat_word(word::ELSE) {
            let at = self.at as u32;
            Some(if self.eat_word(word::IF) {
                self.if_expr()?
            } else {
                Expr {
                    kind: Box::new(ExprKind::Block(None, BlockKind::Plain, self.block()?)),
                    at,
                }
            })
        } else {
            None
        };
        Ok(Expr {
            kind: Box::new(ExprKind::If(condition, then, otherwise)),
            at,
        })
    }

    fn arms(&mut self) -> Parse<Vec<Arm>> {
        self.open(b'{', "expected { to start the match arms")?;
        self.attrs(true)?;
        let mut arms = Vec::new();
        while !self.closes() {
            let attrs = self.attrs(false)?;
            let pat = self.pat()?;
            let guard = if self.eat_word(word::IF) {
                Some(self.expr()?)
            } else {
                None
            };
            let body = if self.eat("=>") {
                let braces = self.opens(b'{');
                let body = self.expr_with(STATEMENT)?;
                let done = braces && matches!(*body.kind, ExprKind::Block(..));
                if !self.eat(",") && !self.closes() && !done && !block_like(&body) {
                    return self.fail("expected a comma after this match arm");
                }
                Some(body)
            } else {
                if !self.eat(",") && !self.closes() {
                    return self.fail("expected => after this pattern");
                }
                None
            };
            arms.push(Arm {
                attrs,
                pat,
                guard,
                body,
            });
        }
        self.close()?;
        Ok(arms)
    }

    fn is_closure(&self) -> bool {
        let mut ahead = 0;
        if self.word(0) == word::FOR {
            return self.is_at(1, "<");
        }
        while matches!(
            self.word(ahead),
            word::CONST | word::STATIC | word::ASYNC | word::GEN | word::MOVE | word::USE
        ) {
            ahead += 1;
        }
        self.is_at(ahead, "|")
    }

    fn closure(&mut self, mode: Mode) -> Parse<ExprKind> {
        let lifetimes = self.for_lifetimes()?;
        let is_const = self.eat_word(word::CONST);
        let is_static = self.eat_word(word::STATIC);
        let is_async = self.eat_word(word::ASYNC);
        let is_gen = self.eat_word(word::GEN);
        let moves = self.eat_word(word::MOVE);
        let uses = self.eat_word(word::USE);
        self.expect("|", "expected | to start the closure's parameters")?;
        let mut params = Vec::new();
        while !self.eat("|") {
            let attrs = self.attrs(false)?;
            let pat = self.pat_no_or()?;
            let ty = if self.eat(":") {
                Some(self.ty()?)
            } else {
                None
            };
            params.push((attrs, pat, ty));
            if !self.eat(",") && !self.is("|") {
                return self.fail("expected , or | in these closure parameters");
            }
        }
        let (output, body) = if self.eat("->") {
            let output = self.ty_no_plus()?;
            let at = self.at as u32;
            let kind = ExprKind::Block(None, BlockKind::Plain, self.block()?);
            (
                Some(output),
                Expr {
                    kind: Box::new(kind),
                    at,
                },
            )
        } else {
            (
                None,
                self.expr_with(Mode {
                    statement: false,
                    ..mode
                })?,
            )
        };
        Ok(ExprKind::Closure(Closure {
            lifetimes,
            is_const,
            is_static,
            is_async,
            is_gen,
            moves,
            uses,
            params,
            output,
            body,
        }))
    }

    fn primary(&mut self, mode: Mode) -> Parse<Expr> {
        let at = self.at as u32;
        if self.captured(word::EXPR) {
            self.at += 1;
            let expr = self.expr()?;
            self.close()?;
            return Ok(expr);
        }
        if self.is_literal(0) {
            return self.literal();
        }
        let braces_next = self.kind(1) == Some(Kind::Open(b'{'));
        let kind = if self.is_closure() {
            self.closure(mode)?
        } else if self.opens(b'(') {
            self.at += 1;
            self.attrs(true)?;
            let (mut exprs, trailing) = self.list(Self::expr)?;
            if exprs.len() == 1 && !trailing {
                ExprKind::Paren(exprs.remove(0))
            } else {
                ExprKind::Tuple(exprs)
            }
        } else if self.opens(b'[') {
            self.at += 1;
            self.attrs(true)?;
            if self.closes() {
                self.close()?;
                ExprKind::Array(Vec::new())
            } else {
                let first = self.expr()?;
                if self.eat(";") {
                    let count = self.expr()?;
                    self.close()?;
                    ExprKind::Repeat(first, count)
                } else {
                    let mut elements = vec![first];
                    if self.eat(",") {
                        elements.extend(self.list(Self::expr)?.0);
                    } else {
                        self.close()?;
                    }
                    ExprKind::Array(elements)
                }
            }
        } else if self.opens(b'{') || self.captured(word::BLOCK) {
            ExprKind::Block(None, BlockKind::Plain, self.block()?)
        } else if let Some(label) = self.lifetime() {
            self.expect(":", "expected : after this label")?;
            if self.eat_word(word::WHILE) {
                ExprKind::While(Some(label), self.condition()?, self.block()?)
            } else if self.eat_word(word::LOOP) {
                ExprKind::Loop(Some(label), self.block()?)
            } else if self.eat_word(word::FOR) {
                let (pat, iter, body) = self.for_parts()?;
                ExprKind::For(Some(label), pat, iter, body)
            } else {
                ExprKind::Block(Some(label), BlockKind::Plain, self.block()?)
            }
        } else if self.is_name(0) || !self.word(0).is_reserved() || self.word(0) == word::EMPTY {
            match self.word(0) {
                word::ASYNC
                    if braces_next
                        || (self.word(1) == word::MOVE
                            && self.kind(2) == Some(Kind::Open(b'{'))) =>
                {
                    self.at += 1;
                    let moves = self.eat_word(word::MOVE);
                    ExprKind::Block(None, BlockKind::Async { moves }, self.block()?)
                }
                word::ASYNC if self.word(1) == word::GEN => {
                    self.at += 2;
                    let moves = self.eat_word(word::MOVE);
                    let kind = BlockKind::Gen {
                        moves,
                        is_async: true,
                    };
                    ExprKind::Block(None, kind, self.block()?)
                }
                word::GEN
                    if (braces_next && !mode.no_struct)
                        || (self.word(1) == word::MOVE
                            && self.kind(2) == Some(Kind::Open(b'{'))) =>
                {
                    self.at += 1;
                    let moves = self.eat_word(word::MOVE);
                    let kind = BlockKind::Gen {
                        moves,
                        is_async: false,
                    };
                    ExprKind::Block(None, kind, self.block()?)
                }
                word::TRY if braces_next => {
                    self.at += 1;
                    ExprKind::Block(None, BlockKind::Try, self.block()?)
                }
                word::BUILTIN | word::K if self.is_at(1, "#") => {
                    self.at += 2;
                    let name = self.name()?.text;
                    ExprKind::Builtin(name, self.group()?.1)
                }
                _ if self.is_path_start() => return self.path_expr(mode),
                _ => return self.fail("expected an expression"),
            }
        } else {
            let word = self.word(0);
            if matches!(
                word,
                word::SELF | word::SELF_TYPE | word::SUPER | word::CRATE | word::DOLLAR_CRATE
            ) {
                return self.path_expr(mode);
            }
            self.at += 1;
            match word {
                word::UNDERSCORE => ExprKind::Underscore,
                word::IF => return self.if_expr(),
                word::MATCH => ExprKind::Match(self.condition()?, self.arms()?),
                word::WHILE => ExprKind::While(None, self.condition()?, self.block()?),
                word::LOOP => ExprKind::Loop(None, self.block()?),
                word::FOR => {
                    let (pat, iter, body) = self.for_parts()?;
                    ExprKind::For(None, pat, iter, body)
                }
                word::UNSAFE => ExprKind::Block(None, BlockKind::Unsafe, self.block()?),
                word::CONST => ExprKind::Block(None, BlockKind::Const, self.block()?),
                word::LET => {
                    let pat = self.pat()?;
                    self.expect("=", "expected = after this pattern")?;
                    let inner = Mode {
                        statement: false,
                        ..mode
                    };
                    let value = self.binary(3, inner)?;
                    ExprKind::Let(pat, value)
                }
                word::RETURN => ExprKind::Return(self.optional_expr(mode)?),
                word::BREAK => {
                    let label = if self.is_at(1, ":") && !self.is_at(1, "::") {
                        None
                    } else {
                        self.lifetime()
                    };
                    ExprKind::Break(label, self.optional_expr(mode)?)
                }
                word::CONTINUE => ExprKind::Continue(self.lifetime()),
                word::YIELD => ExprKind::Yield(self.optional_expr(mode)?),
                word::DO if self.eat_word(word::YEET) => ExprKind::Yeet(self.optional_expr(mode)?),
                word::BECOME => ExprKind::Become(self.expr_with(Mode {
                    statement: false,
                    ..mode
                })?),
                _ => {
                    self.at -= 1;
                    return self.fail("expected an expression");
                }
            }
        };
        Ok(Expr {
            kind: Box::new(kind),
            at,
        })
    }

    fn for_parts(&mut self) -> Parse<(Pat, Expr, Block)> {
        let pat = self.pat()?;
        if !self.eat_word(word::IN) {
            return self.fail("expected in");
        }
        Ok((pat, self.condition()?, self.block()?))
    }

    fn path_expr(&mut self, mode: Mode) -> Parse<Expr> {
        let at = self.at as u32;
        let path = self.path(true)?;
        let kind = if self.is("!") && matches!(self.kind(1), Some(Kind::Open(_))) {
            self.at += 1;
            let (delimiter, body) = self.group()?;
            ExprKind::Macro(MacroCall {
                path,
                delimiter,
                body,
            })
        } else if self.opens(b'{') && !mode.no_struct {
            self.at += 1;
            let mut rest = Rest::None;
            let (fields, _) = self.list(|parser| {
                let attrs = parser.attrs(false)?;
                if parser.eat("..") {
                    rest = if parser.closes() {
                        Rest::Defaults
                    } else {
                        Rest::Base(parser.expr()?)
                    };
                    return Ok(None);
                }
                let name = if parser.kind(0) == Some(Kind::Int) {
                    parser.at += 1;
                    parser.last_name()
                } else {
                    parser.name()?
                };
                let value = if parser.eat(":") {
                    Some(parser.expr()?)
                } else {
                    None
                };
                Ok(Some(FieldExpr { attrs, name, value }))
            })?;
            ExprKind::Struct(path, fields.into_iter().flatten().collect(), rest)
        } else {
            ExprKind::Path(path)
        };
        Ok(Expr {
            kind: Box::new(kind),
            at,
        })
    }

    fn block(&mut self) -> Parse<Block> {
        if self.captured(word::BLOCK) {
            self.at += 1;
            let block = self.block()?;
            self.close()?;
            return Ok(block);
        }
        let at = self.at as u32;
        self.open(b'{', "expected {")?;
        let attrs = self.attrs(true)?;
        let stmts = self.stmts()?;
        self.close()?;
        Ok(Block { attrs, stmts, at })
    }

    pub fn stmts(&mut self) -> Parse<Vec<Stmt>> {
        let mut stmts = Vec::new();
        while !self.closes() {
            if self.eat(";") {
                continue;
            }
            if !self.captured(word::STMT) {
                stmts.push(self.stmt(false)?);
                continue;
            }
            self.at += 1;
            let stmt = self.stmt(true)?;
            self.close()?;
            stmts.push(match stmt {
                Stmt::Expr(expr) if self.eat(";") => Stmt::Semi(expr),
                stmt => stmt,
            });
        }
        Ok(stmts)
    }

    fn stmt(&mut self, fragment: bool) -> Parse<Stmt> {
        let start = self.at;
        let attrs = self.attrs(false)?;
        let is_super = self.word(1) == word::LET && self.eat_word(word::SUPER);
        if self.eat_word(word::LET) {
            let pat = self.pat()?;
            let ty = if self.eat(":") {
                Some(self.ty()?)
            } else {
                None
            };
            let init = if self.eat("=") {
                Some(self.expr()?)
            } else {
                None
            };
            let otherwise = if self.eat_word(word::ELSE) {
                Some(self.block()?)
            } else {
                None
            };
            if !fragment && !self.closes() {
                self.expect(";", "expected ; after this let")?;
            }
            return Ok(Stmt::Let(Box::new(Let {
                is_super,
                attrs,
                pat,
                ty,
                init,
                otherwise,
            })));
        }
        if self.captured(word::ITEM) || self.is_item() {
            return Ok(Stmt::Item(Box::new(self.item(attrs)?)));
        }
        self.at = start;
        let expr = self.expr_with(STATEMENT)?;
        if fragment {
            Ok(Stmt::Expr(expr))
        } else if self.eat(";") {
            Ok(Stmt::Semi(expr))
        } else if self.closes() || block_like(&expr) {
            Ok(Stmt::Expr(expr))
        } else {
            self.fail("expected ; or } after this expression")
        }
    }

    pub fn position(&self) -> usize {
        self.at
    }

    pub fn whole_expr(&mut self) -> Parse<Expr> {
        let expr = self.expr()?;
        while self.eat(";") {}
        self.finish()?;
        Ok(expr)
    }

    pub fn named_args(&mut self) -> Parse<Vec<(Option<Name>, Expr)>> {
        let mut args = Vec::new();
        while !self.closes() {
            self.expect(",", "expected a comma here")?;
            if self.closes() {
                break;
            }
            let named = matches!(self.kind(0), Some(Kind::Ident | Kind::RawIdent))
                && self.is_at(1, "=")
                && !self.is_at(1, "==");
            let name = named.then(|| {
                self.at += 2;
                self.tokens[self.at - 2].name()
            });
            args.push((name, self.expr()?));
        }
        self.finish()?;
        Ok(args)
    }

    pub fn typed(&mut self, separator: &str) -> Parse<(Expr, Option<Type>)> {
        let expr = self.expr()?;
        let ty = if self.eat(separator) && !self.closes() {
            Some(self.ty()?)
        } else {
            None
        };
        self.eat(",");
        self.finish()?;
        Ok((expr, ty))
    }

    pub fn pattern_type(&mut self) -> Parse<(Type, Option<Pat>)> {
        let ty = self.ty()?;
        if !self.eat_word(word::IS) {
            return self.fail("expected is after this type");
        }
        let pat = if self.is("!") && self.word(1) == word::NULL {
            self.at += 2;
            None
        } else {
            Some(self.pat()?)
        };
        self.finish()?;
        Ok((ty, pat))
    }

    pub fn offset_of(&mut self) -> Parse<(Type, Range)> {
        let ty = self.ty()?;
        self.expect(",", "expected a field after this type")?;
        let start = self.at as u32;
        let end = self.tokens.len() as u32;
        Ok((ty, Range { start, end }))
    }

    pub fn asm(&mut self) -> Parse<Vec<(Vec<Attr>, AsmPart)>> {
        let mut parts = Vec::new();
        let mut in_template = true;
        while !self.closes() {
            let attrs = self.attrs(false)?;
            let start = self.at as u32;
            let name = if matches!(self.kind(0), Some(Kind::Ident | Kind::RawIdent))
                && self.is_at(1, "=")
                && !self.is_at(1, "==")
            {
                self.at += 2;
                Some(self.tokens[self.at - 2].name())
            } else {
                None
            };
            let word = self.word(0);
            let opened = self.kind(1) == Some(Kind::Open(b'('));
            let part = match word {
                word::IN | word::OUT | word::LATEOUT | word::INOUT | word::INLATEOUT if opened => {
                    self.at += 2;
                    let token = self.tokens[self.at];
                    let class = token.name();
                    let named = token.kind == Kind::Str;
                    self.at += 1;
                    self.close()?;
                    let mut value = || {
                        if self.eat_word(word::UNDERSCORE) {
                            Ok(None)
                        } else {
                            self.expr().map(Some)
                        }
                    };
                    let first = value()?;
                    let second = if self.eat("=>") {
                        Some(if self.eat_word(word::UNDERSCORE) {
                            None
                        } else {
                            Some(self.expr()?)
                        })
                    } else {
                        None
                    };
                    AsmPart::Operand(
                        name,
                        AsmOperand::Register {
                            direction: word,
                            class,
                            named,
                            first,
                            second,
                        },
                    )
                }
                word::CONST => {
                    self.at += 1;
                    AsmPart::Operand(name, AsmOperand::Const(self.expr()?))
                }
                word::SYM => {
                    self.at += 1;
                    AsmPart::Operand(name, AsmOperand::Sym(self.expr()?))
                }
                word::LABEL if !self.is_at(1, "!") => {
                    self.at += 1;
                    AsmPart::Operand(name, AsmOperand::Label(self.block()?))
                }
                word::OPTIONS if opened => {
                    self.at += 2;
                    let (options, _) = self.list(|parser| {
                        parser.at += 1;
                        Ok(parser.last_name().text)
                    })?;
                    AsmPart::Options(options)
                }
                word::CLOBBER_ABI if opened => {
                    self.at += 2;
                    let (names, _) = self.list(|parser| {
                        let start = parser.at as u32;
                        parser.expr()?;
                        let end = parser.at as u32;
                        Ok(Range { start, end })
                    })?;
                    AsmPart::Clobbers(names)
                }
                _ if in_template && name.is_none() => {
                    self.expr()?;
                    let end = self.at as u32;
                    AsmPart::Template(Range { start, end })
                }
                _ => return self.fail("expected an operand of this assembly"),
            };
            in_template &= matches!(part, AsmPart::Template(_));
            parts.push((attrs, part));
            if !self.eat(",") && !self.closes() {
                return self.fail("expected a comma in this assembly");
            }
        }
        self.finish()?;
        Ok(parts)
    }

    pub fn begins_fragment(&self, fragment: Symbol, edition: u16) -> bool {
        let Some(token) = self.tokens.get(self.at) else {
            return false;
        };
        let word = self.word(0);
        let captured = |kinds: &[Symbol]| self.opens(0) && kinds.contains(&token.symbol);
        let ident = matches!(token.kind, Kind::Ident | Kind::RawIdent);
        let compound = NOT_A_START.iter().any(|text| self.is(text));
        match fragment {
            word::EXPR | word::EXPR_2021 if matches!(word, word::UNDERSCORE | word::CONST) => {
                fragment == word::EXPR && edition >= 2024
            }
            word::EXPR | word::EXPR_2021 => word != word::LET && self.begins_expr(ANY),
            word::TY => {
                self.is_path_start() && !compound
                    || self.opens(b'(')
                    || self.opens(b'[')
                    || token.kind == Kind::Lifetime
                    || matches!(token.kind, Kind::Punct(b'!' | b'*' | b'&' | b'?')) && !compound
                    || matches!(
                        word,
                        word::UNDERSCORE
                            | word::FOR
                            | word::IMPL
                            | word::FN
                            | word::UNSAFE
                            | word::EXTERN
                            | word::TYPEOF
                    )
            }
            word::PAT | word::PAT_PARAM => {
                ident
                    || captured(&[word::PAT, word::EXPR, word::PATH, word::TY])
                    || self.opens(b'(')
                    || self.opens(b'[')
                    || self.is_literal(0)
                    || self.is("::")
                    || self.is("..")
                    || matches!(token.kind, Kind::Punct(b'&' | b'-' | b'<')) && !compound
                    || self.is("|") && !token.joint && fragment == word::PAT && edition >= 2021
            }
            word::PATH => ident || self.is("::") || captured(&[word::PATH, word::TY]),
            word::META => ident || self.is("::") || captured(&[word::META, word::PATH]),
            word::BLOCK => self.opens(b'{') || captured(&[word::BLOCK]),
            word::VIS => {
                ident || self.is(",") || self.opens(0) || self.begins_fragment(word::TY, edition)
            }
            word::LITERAL => {
                self.is_literal(0)
                    || self.is("-") && !token.joint
                    || self.captured(word::EXPR) && self.is_captured_literal()
            }
            word::LIFETIME => token.kind == Kind::Lifetime,
            word::IDENT => ident && word != word::UNDERSCORE,
            _ => !self.closes(),
        }
    }

    pub fn fragment(&mut self, fragment: Symbol) -> Parse<usize> {
        match fragment {
            word::EXPR | word::EXPR_2021 => drop(self.expr()?),
            word::TY => drop(self.ty()?),
            word::PAT => drop(self.pat()?),
            word::PAT_PARAM => drop(self.pat_no_or()?),
            word::PATH => drop(self.path(false)?),
            word::BLOCK => drop(self.block()?),
            word::LITERAL => drop(self.literal()?),
            word::VIS => drop(self.vis()?),
            word::STMT if !self.captured(word::STMT) => drop(self.stmt(true)?),
            word::ITEM => {
                let attrs = self.attrs(false)?;
                self.item(attrs)?;
            }
            word::META if !self.captured(word::META) => {
                self.eat_word(word::UNSAFE);
                if self.opens(b'(') {
                    self.group()?;
                } else {
                    self.path(true)?;
                    if !self.is("=>") && self.eat("=") {
                        self.expr()?;
                    } else if matches!(self.kind(0), Some(Kind::Open(_))) {
                        self.group()?;
                    }
                }
            }
            _ => self.at = unit_end(self.tokens, self.at),
        }
        Ok(self.at)
    }

    #[cfg(test)]
    pub fn any(&mut self) -> Parse<()> {
        let mut furthest = Error { at: 0, message: "" };
        let mut depth = 0;
        for attempt in 0..5 {
            self.at = 0;
            let result = match attempt {
                0 => self.items().map(drop),
                1 => self.stmts().map(drop),
                2 => self.expr().map(drop),
                3 => self.ty().map(drop),
                _ => self.pat().map(drop),
            };
            match result {
                Ok(()) if self.at == self.tokens.len() => return Ok(()),
                Err(error) if self.at >= depth => {
                    depth = self.at;
                    furthest = error;
                }
                _ => {}
            }
        }
        Err(furthest)
    }

    fn is_item(&self) -> bool {
        let next = self.word(1);
        match self.word(0) {
            word::FN
            | word::STRUCT
            | word::ENUM
            | word::MOD
            | word::TRAIT
            | word::IMPL
            | word::TYPE
            | word::EXTERN
            | word::PUB => true,
            word::USE => !self.is_at(1, "|"),
            word::STATIC => !self.is_closure(),
            word::CONST => self.kind(1) != Some(Kind::Open(b'{')) && !self.is_closure(),
            word::UNSAFE => self.kind(1) != Some(Kind::Open(b'{')),
            word::ASYNC => {
                matches!(next, word::FN | word::UNSAFE | word::EXTERN)
                    || (next == word::GEN && self.word(2) == word::FN)
            }
            word::GEN | word::SAFE | word::FINAL => {
                matches!(next, word::FN | word::STATIC | word::EXTERN)
            }
            word::UNION => self.is_name(1),
            word::AUTO => next == word::TRAIT,
            word::DEFAULT => matches!(
                next,
                word::FN
                    | word::IMPL
                    | word::TYPE
                    | word::CONST
                    | word::UNSAFE
                    | word::ASYNC
                    | word::EXTERN
            ),
            word::MACRO => self.is_name(1),
            word::MACRO_RULES => self.is_at(1, "!") && self.is_name(2),
            _ => false,
        }
    }

    fn vis(&mut self) -> Parse<Vis> {
        if !self.eat_word(word::PUB) {
            return Ok(Vis::Private);
        }
        if self.opens(b'(') {
            let restricted = self.word(1) == word::IN
                || (matches!(self.word(1), word::CRATE | word::SELF | word::SUPER)
                    && self.kind(2) == Some(Kind::Close(b')')));
            if restricted {
                self.at += 1;
                self.eat_word(word::IN);
                let path = self.path(true)?;
                self.close()?;
                return Ok(Vis::In(path));
            }
        }
        Ok(Vis::Public)
    }

    pub fn finish(&self) -> Parse<()> {
        if self.at < self.tokens.len() {
            return self.fail("this doesn't belong here");
        }
        Ok(())
    }

    pub fn items(&mut self) -> Parse<Vec<Item>> {
        let mut items = Vec::new();
        while !self.closes() {
            if self.eat(";") {
                continue;
            }
            let attrs = self.attrs(false)?;
            if self.closes() {
                break;
            }
            items.push(self.item(attrs)?);
        }
        Ok(items)
    }

    pub fn file(&mut self) -> Parse<(Vec<Attr>, Vec<Item>)> {
        let attrs = self.attrs(true)?;
        let items = self.items()?;
        if self.at < self.tokens.len() {
            return self.fail("this closing bracket has no opening one");
        }
        Ok((attrs, items))
    }

    fn body(&mut self) -> Parse<Vec<Item>> {
        self.open(b'{', "expected {")?;
        self.attrs(true)?;
        let items = self.items()?;
        self.close()?;
        Ok(items)
    }

    fn item(&mut self, mut attrs: Vec<Attr>) -> Parse<Item> {
        if self.captured(word::ITEM) {
            self.at += 1;
            attrs.extend(self.attrs(false)?);
            let item = self.item(attrs)?;
            self.close()?;
            return Ok(item);
        }
        let at = self.at as u32;
        let vis = self.vis()?;
        if self.word(0) == word::IMPL && self.kind(1) == Some(Kind::Open(b'(')) {
            let restricted = matches!(
                self.word(2),
                word::IN | word::CRATE | word::SELF | word::SUPER
            );
            if restricted {
                self.at += 1;
                self.group()?;
            }
        }
        let is_default = self.word(0) == word::DEFAULT
            && !self.is_at(1, "!")
            && !self.is_at(1, "::")
            && self.eat_word(word::DEFAULT);
        self.eat_word(word::FINAL);
        let (name, kind) = self.item_kind()?;
        Ok(Item {
            attrs,
            vis,
            is_default,
            name,
            kind,
            at,
        })
    }

    fn is_fn(&self) -> bool {
        let mut ahead = 0;
        loop {
            match self.word(ahead) {
                word::FN => return true,
                word::CONST | word::ASYNC | word::GEN | word::UNSAFE | word::SAFE => ahead += 1,
                word::EXTERN => {
                    ahead += 1;
                    if self.kind(ahead) == Some(Kind::Str) {
                        ahead += 1;
                    } else if self.kind(ahead) == Some(Kind::Open(0)) {
                        ahead += 3;
                    }
                }
                _ => return false,
            }
        }
    }

    fn item_kind(&mut self) -> Parse<(Name, ItemKind)> {
        if self.is_fn() {
            return self.function();
        }
        if self.word(0) == word::MACRO_RULES && self.is_at(1, "!") && !self.is_at(1, "!=") {
            self.at += 2;
            let name = self.name()?;
            let (delimiter, body) = self.group()?;
            if delimiter != b'{' {
                self.expect(";", "expected ; after this macro")?;
            }
            return Ok((name, ItemKind::MacroRules(body)));
        }
        if self.word(0) == word::MACRO {
            self.at += 1;
            let name = self.name()?;
            let params = if self.opens(b'(') {
                Some(self.group()?.1)
            } else {
                None
            };
            return Ok((name, ItemKind::MacroDef(params, self.group()?.1)));
        }
        if self.word(0) == word::UNION && self.is_name(1) {
            self.at += 1;
            let name = self.name()?;
            let mut generics = self.generics()?;
            self.where_clauses(&mut generics)?;
            let fields = self.named_fields()?;
            return Ok((name, ItemKind::Union(generics, fields)));
        }
        let start = self.at;
        let is_const = self.word(0) == word::CONST
            && matches!(
                self.word(1),
                word::TRAIT | word::UNSAFE | word::AUTO | word::IMPL
            )
            && self.eat_word(word::CONST);
        let is_unsafe = self.eat_word(word::UNSAFE);
        self.eat_word(word::SAFE);
        let is_auto =
            self.word(0) == word::AUTO && self.word(1) == word::TRAIT && self.eat_word(word::AUTO);
        let word = self.word(0);
        self.at += 1;
        match word {
            word::EXTERN if self.eat_word(word::CRATE) => {
                let name = if self.eat_word(word::SELF) {
                    self.last_name()
                } else {
                    self.name()?
                };
                let alias = if self.eat_word(word::AS) {
                    self.name_or_underscore()?
                } else {
                    name
                };
                self.semicolon()?;
                Ok((alias, ItemKind::ExternCrate(name)))
            }
            word::EXTERN => {
                let abi = self.string();
                Ok((Name::NONE, ItemKind::Extern(abi, self.body()?)))
            }
            word::USE => {
                let tree = self.use_tree()?;
                self.semicolon()?;
                Ok((Name::NONE, ItemKind::Use(tree)))
            }
            word::MOD => {
                let name = self.name()?;
                if self.eat(";") {
                    return Ok((name, ItemKind::Mod(None)));
                }
                Ok((name, ItemKind::Mod(Some(self.body()?))))
            }
            word::STATIC => {
                let mutable = self.eat_word(word::MUT);
                let name = self.name_or_underscore()?;
                self.expect(":", "a static needs a type")?;
                let ty = self.ty()?;
                let value = self.value()?;
                Ok((name, ItemKind::Static { mutable, ty, value }))
            }
            word::CONST => {
                self.eat_word(word::MUT);
                let name = self.name_or_underscore()?;
                let mut generics = self.generics()?;
                let ty = if self.eat(":") {
                    Some(self.ty()?)
                } else {
                    None
                };
                self.where_clauses(&mut generics)?;
                let value = if self.eat("=") {
                    Some(self.expr()?)
                } else {
                    None
                };
                self.where_clauses(&mut generics)?;
                self.semicolon()?;
                Ok((
                    name,
                    ItemKind::Const {
                        generics,
                        ty,
                        value,
                    },
                ))
            }
            word::TYPE => {
                let name = self.name()?;
                let mut generics = self.generics()?;
                let bounds = if self.eat(":") {
                    self.bounds()?
                } else {
                    Vec::new()
                };
                self.where_clauses(&mut generics)?;
                let ty = if self.eat("=") {
                    Some(self.ty()?)
                } else {
                    None
                };
                self.where_clauses(&mut generics)?;
                self.semicolon()?;
                Ok((
                    name,
                    ItemKind::TypeAlias {
                        generics,
                        bounds,
                        ty,
                    },
                ))
            }
            word::ENUM => {
                let name = self.name()?;
                let mut generics = self.generics()?;
                self.where_clauses(&mut generics)?;
                self.open(b'{', "expected { to start the variants")?;
                let (variants, _) = self.list(|parser| {
                    let attrs = parser.attrs(false)?;
                    parser.vis()?;
                    let name = parser.name()?;
                    let fields = if parser.opens(b'{') {
                        parser.named_fields()?
                    } else if parser.opens(b'(') {
                        parser.tuple_fields()?
                    } else {
                        Fields::Unit
                    };
                    let value = if parser.eat("=") {
                        Some(parser.expr()?)
                    } else {
                        None
                    };
                    Ok(Variant {
                        attrs,
                        name,
                        fields,
                        value,
                    })
                })?;
                Ok((name, ItemKind::Enum(generics, variants)))
            }
            word::STRUCT => {
                let name = self.name()?;
                let mut generics = self.generics()?;
                self.where_clauses(&mut generics)?;
                let fields = if self.opens(b'{') {
                    self.named_fields()?
                } else {
                    let fields = if self.opens(b'(') {
                        self.tuple_fields()?
                    } else {
                        Fields::Unit
                    };
                    self.where_clauses(&mut generics)?;
                    self.semicolon()?;
                    fields
                };
                Ok((name, ItemKind::Struct(generics, fields)))
            }
            word::TRAIT => {
                let name = self.name()?;
                let mut generics = self.generics()?;
                let bounds = if self.eat(":") {
                    self.bounds()?
                } else {
                    Vec::new()
                };
                if self.eat("=") {
                    let bounds = self.bounds()?;
                    self.where_clauses(&mut generics)?;
                    self.semicolon()?;
                    return Ok((name, ItemKind::TraitAlias(generics, bounds)));
                }
                self.where_clauses(&mut generics)?;
                let items = self.body()?;
                Ok((
                    name,
                    ItemKind::Trait(Box::new(Trait {
                        is_unsafe,
                        is_auto,
                        is_const,
                        generics,
                        bounds,
                        items,
                    })),
                ))
            }
            word::IMPL => {
                let has_generics = self.is("<")
                    && (self.is_at(1, ">")
                        || self.is_at(1, "#")
                        || self.word(1) == word::CONST
                        || ((self.is_name(1) || self.kind(1) == Some(Kind::Lifetime))
                            && (self.is_at(2, ">")
                                || self.is_at(2, ",")
                                || self.is_at(2, "=")
                                || (self.is_at(2, ":") && !self.is_at(2, "::")))));
                let mut generics = if has_generics {
                    self.generics()?
                } else {
                    Generics::default()
                };
                let is_const = self.eat_word(word::CONST) || is_const;
                let is_negative = self.kind(1) != Some(Kind::Open(b'{')) && self.eat("!");
                let first = self.ty()?;
                let (of_trait, ty) = if self.eat_word(word::FOR) {
                    let path = match *first.kind {
                        TypeKind::Path(path) => path,
                        _ => return self.fail("only a trait can be implemented for a type"),
                    };
                    (Some(path), self.ty()?)
                } else {
                    (None, first)
                };
                self.where_clauses(&mut generics)?;
                let items = self.body()?;
                Ok((
                    Name::NONE,
                    ItemKind::Impl(Box::new(Impl {
                        is_unsafe,
                        is_const,
                        is_negative,
                        generics,
                        of_trait,
                        ty,
                        items,
                    })),
                ))
            }
            _ => {
                self.at = start;
                if !self.is_path_start() {
                    return self.fail("expected an item");
                }
                let path = self.path(true)?;
                self.expect("!", "expected an item")?;
                let name = if self.is_name(0) {
                    self.name()?
                } else {
                    Name::NONE
                };
                let (delimiter, body) = self.group()?;
                if delimiter != b'{' {
                    self.semicolon()?;
                }
                Ok((
                    name,
                    ItemKind::Macro(MacroCall {
                        path,
                        delimiter,
                        body,
                    }),
                ))
            }
        }
    }

    fn semicolon(&mut self) -> Parse<()> {
        self.expect(";", "expected ; here")
    }

    fn value(&mut self) -> Parse<Option<Expr>> {
        let value = if self.eat("=") {
            Some(self.expr()?)
        } else {
            None
        };
        self.semicolon()?;
        Ok(value)
    }

    fn generics(&mut self) -> Parse<Generics> {
        Ok(Generics {
            params: self.generic_params()?,
            ..Generics::default()
        })
    }

    fn use_tree(&mut self) -> Parse<UseTree> {
        let mut global = self.eat("::");
        let mut prefix = Vec::new();
        if self.captured(word::PATH) {
            let path = self.path(false)?;
            global = path.global;
            prefix.extend(path.segments.iter().map(|segment| segment.name));
            if !self.eat("::") {
                let alias = if self.eat_word(word::AS) {
                    Some(self.name_or_underscore()?)
                } else {
                    None
                };
                return Ok(UseTree {
                    global,
                    prefix,
                    kind: UseKind::Single(alias),
                });
            }
        }
        loop {
            if self.eat("*") {
                return Ok(UseTree {
                    global,
                    prefix,
                    kind: UseKind::Glob,
                });
            }
            if self.opens(b'{') {
                self.at += 1;
                let (trees, _) = self.list(Self::use_tree)?;
                return Ok(UseTree {
                    global,
                    prefix,
                    kind: UseKind::Group(trees),
                });
            }
            prefix.push(match self.word(0) {
                word::SELF | word::SUPER | word::CRATE | word::SELF_TYPE | word::DOLLAR_CRATE => {
                    self.at += 1;
                    self.last_name()
                }
                _ => self.name()?,
            });
            if !self.eat("::") {
                let alias = if self.eat_word(word::AS) {
                    Some(self.name_or_underscore()?)
                } else {
                    None
                };
                return Ok(UseTree {
                    global,
                    prefix,
                    kind: UseKind::Single(alias),
                });
            }
        }
    }

    fn named_fields(&mut self) -> Parse<Fields> {
        self.open(b'{', "expected { to start the fields")?;
        let (fields, _) = self.list(|parser| {
            let attrs = parser.attrs(false)?;
            let vis = parser.vis()?;
            parser.eat_word(word::UNSAFE);
            let name = parser.name_or_underscore()?;
            parser.expect(":", "a field needs a type")?;
            let start = parser.at as u32;
            let ty = parser.ty()?;
            let end = parser.at as u32;
            let default = if parser.eat("=") {
                Some(parser.expr()?)
            } else {
                None
            };
            Ok(Field {
                attrs,
                vis,
                name,
                ty,
                default,
                span: Range { start, end },
            })
        })?;
        Ok(Fields::Named(fields))
    }

    fn tuple_fields(&mut self) -> Parse<Fields> {
        self.at += 1;
        let (fields, _) = self.list(|parser| {
            let attrs = parser.attrs(false)?;
            let vis = parser.vis()?;
            let start = parser.at as u32;
            let ty = parser.ty()?;
            let end = parser.at as u32;
            let default = if parser.eat("=") {
                Some(parser.expr()?)
            } else {
                None
            };
            Ok(Field {
                attrs,
                vis,
                name: Name::NONE,
                ty,
                default,
                span: Range { start, end },
            })
        })?;
        Ok(Fields::Tuple(fields))
    }

    fn receiver(&mut self, attrs: &mut Vec<Attr>) -> Parse<Option<Receiver>> {
        let mut ahead = 0;
        let is_ref = self.is("&");
        if is_ref {
            ahead += 1;
            if self.kind(ahead) == Some(Kind::Lifetime) {
                ahead += 1;
            }
        }
        let pinned = is_ref
            && self.is_name(ahead)
            && matches!(self.word(ahead + 1), word::MUT | word::CONST)
            && self.word(ahead + 2) == word::SELF;
        if pinned {
            ahead += 1;
        }
        let mutable = self.word(ahead) == word::MUT;
        if mutable || (pinned && self.word(ahead) == word::CONST) {
            ahead += 1;
        }
        if self.word(ahead) != word::SELF || self.is_at(ahead + 1, "::") {
            return Ok(None);
        }
        let reference = if is_ref {
            self.at += 1;
            Some(self.lifetime())
        } else {
            None
        };
        while !self.eat_word(word::SELF) {
            self.at += 1;
        }
        let name = self.last_name();
        let at = self.at as u32 - 1;
        let ty = if self.eat(":") {
            Some(self.ty()?)
        } else {
            None
        };
        Ok(Some(Receiver {
            attrs: std::mem::take(attrs),
            name,
            at,
            reference,
            pinned,
            mutable,
            ty,
        }))
    }

    fn function(&mut self) -> Parse<(Name, ItemKind)> {
        let (mut is_const, mut is_async, mut is_gen) = (false, false, false);
        let (mut is_unsafe, mut is_safe, mut is_extern, mut abi) = (false, false, false, None);
        while !self.eat_word(word::FN) {
            match self.word(0) {
                word::CONST => is_const = true,
                word::ASYNC => is_async = true,
                word::GEN => is_gen = true,
                word::UNSAFE => is_unsafe = true,
                word::SAFE => is_safe = true,
                _ => {
                    is_extern = true;
                    self.at += 1;
                    abi = self.string();
                    continue;
                }
            }
            self.at += 1;
        }
        let name = self.name()?;
        let mut generics = self.generics()?;
        self.open(b'(', "expected ( to start the parameters")?;
        let mut receiver = None;
        let mut variadic = false;
        let mut first = true;
        let (params, _) = self.list(|parser| {
            let mut attrs = parser.attrs(false)?;
            if std::mem::take(&mut first) {
                receiver = parser.receiver(&mut attrs)?;
                if receiver.is_some() {
                    return Ok(None);
                }
            }
            if parser.eat("...") {
                variadic = true;
                return Ok(None);
            }
            let start = parser.at;
            let pat = match parser.pat_no_or() {
                Ok(pat) if parser.is(":") && !parser.is("::") => {
                    parser.at += 1;
                    Some(pat)
                }
                _ => {
                    parser.at = start;
                    None
                }
            };
            if parser.eat("...") {
                variadic = true;
                return Ok(None);
            }
            let ty = parser.ty()?;
            Ok(Some(Param { attrs, pat, ty }))
        })?;
        let output = if self.eat("->") {
            Some(self.ty()?)
        } else {
            None
        };
        self.where_clauses(&mut generics)?;
        let body = if self.eat(";") {
            None
        } else {
            Some(self.block()?)
        };
        Ok((
            name,
            ItemKind::Fn(Box::new(Fn {
                is_const,
                is_async,
                is_gen,
                is_unsafe,
                is_safe,
                abi,
                is_extern,
                generics,
                receiver,
                params: params.into_iter().flatten().collect(),
                variadic,
                output,
                body,
            })),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::token::{Interner, tokens};
    use std::path::{Path as FilePath, PathBuf};
    use std::time::{Duration, Instant};

    fn show(expr: &Expr, names: &Interner) -> String {
        let s = |expr: &Expr| show(expr, names);
        let o = |expr: &Option<Expr>| expr.as_ref().map_or(String::new(), s);
        match &*expr.kind {
            ExprKind::Lit(_, symbol) => names.text(*symbol).into(),
            ExprKind::Path(path) => path
                .segments
                .iter()
                .map(|segment| names.text(segment.name.text))
                .collect::<Vec<_>>()
                .join("::"),
            ExprKind::Unary(op, a) => format!("({op:?} {})", s(a)),
            ExprKind::Binary(op, a, b) => format!("({op:?} {} {})", s(a), s(b)),
            ExprKind::Assign(a, b) => format!("(= {} {})", s(a), s(b)),
            ExprKind::AssignOp(op, a, b) => format!("({op:?}= {} {})", s(a), s(b)),
            ExprKind::Cast(a, _) => format!("(as {})", s(a)),
            ExprKind::Range(a, b, _) => format!("({}..{})", o(a), o(b)),
            ExprKind::Ref(_, a) => format!("(& {})", s(a)),
            ExprKind::Paren(a) => s(a),
            ExprKind::Attributed(_, a) => format!("(# {})", s(a)),
            ExprKind::Field(a, name) => format!("{}.{}", s(a), names.text(name.text)),
            ExprKind::Try(a) => format!("{}?", s(a)),
            ExprKind::Call(a, _) => format!("{}()", s(a)),
            ExprKind::MethodCall(a, segment, _) => {
                format!("{}.{}()", s(a), names.text(segment.name.text))
            }
            ExprKind::Closure(closure) => format!("(|| {})", s(&closure.body)),
            ExprKind::Return(a) => format!("(return {})", o(a)),
            ExprKind::Let(_, a) => format!("(let {})", s(a)),
            ExprKind::If(a, ..) => format!("(if {})", s(a)),
            ExprKind::Match(a, _) => format!("(match {})", s(a)),
            ExprKind::Struct(..) => "struct".into(),
            other => format!("{other:?}"),
        }
    }

    #[test]
    fn deep_types_parse_in_linear_time() {
        let text = format!("type A = {}B{};", "C<".repeat(100), ">".repeat(100));
        let mut names = Interner::new();
        let tokens = tokens(&text, &mut names).unwrap();
        assert_eq!(Parser::new(&tokens).items().unwrap().len(), 1);
    }

    #[test]
    fn precedence() {
        let mut names = Interner::new();
        for (text, expected) in [
            ("a + b * c - d", "(Sub (Add a (Mul b c)) d)"),
            ("a | #[b] c * d", "(BitOr a (Mul (# c) d))"),
            ("-a.b()? as u8 <= c", "(Le (as (Neg a.b()?)) c)"),
            ("a || b && c == d | e", "(Or a (And b (Eq c (BitOr d e))))"),
            ("a = b = c", "(= a (= b c))"),
            ("a <<= b >> c", "(Shl= a (Shr b c))"),
            ("..a + 1", "(..(Add a 1))"),
            ("a..b == c", "(a..(Eq b c))"),
            ("&a..", "((& a)..)"),
            ("|x| x + 1 .. 2", "(|| ((Add x 1)..2))"),
            ("return a || b", "(return (Or a b))"),
            ("a&&b", "(And a b)"),
            ("a & &b", "(BitAnd a (& b))"),
            ("a<-b", "(Lt a (Neg b))"),
            ("a.0.1.c", "a.0.1.c"),
            (
                "if let Some(x) = a && b || c {}",
                "(if (Or (And (let a) b) c))",
            ),
            ("match a == S {} {}", "(match (Eq a S))"),
            ("if (S { a: 1 }).b {}", "(if struct.b)"),
        ] {
            let tokens = tokens(text, &mut names).unwrap();
            let mut parser = Parser::new(&tokens);
            let expr = parser
                .expr()
                .unwrap_or_else(|error| panic!("{text}: {error:?}"));
            assert_eq!(show(&expr, &names), expected, "{text}");
        }
    }

    #[test]
    fn statements_end_at_blocks() {
        let mut names = Interner::new();
        let tokens = tokens(
            "if a {} -1; match a {}.b(); {} [0]; m!{} *c = 1; m!(1) + 1",
            &mut names,
        )
        .unwrap();
        assert_eq!(Parser::new(&tokens).stmts().unwrap().len(), 8);
    }

    #[test]
    fn rejects_broken_code() {
        let mut names = Interner::new();
        for text in [
            "fn f( {}",
            "fn f() { a b }",
            "struct S { a }",
            "fn f() { let = 1; }",
            "fn f() { 1 + }",
            "impl for X {}",
            "}",
            "use a::;",
            "fn f() { match a { b c } }",
        ] {
            let tokens = tokens(text, &mut names).unwrap();
            assert!(Parser::new(&tokens).file().is_err(), "{text}");
        }
    }

    fn sources(dir: &FilePath, found: &mut Vec<PathBuf>) {
        for entry in std::fs::read_dir(dir).unwrap().flatten() {
            let kind = entry.file_type().unwrap();
            if kind.is_dir() {
                sources(&entry.path(), found);
            } else if kind.is_file() && entry.path().extension().is_some_and(|e| e == "rs") {
                found.push(entry.path());
            }
        }
    }

    #[test]
    #[ignore = "reads every .rs file under the folders in RUSHC_CORPUS"]
    fn corpus() {
        let work = || {
            for dir in std::env::split_paths(&std::env::var_os("RUSHC_CORPUS").unwrap()) {
                let mut files = Vec::new();
                sources(&dir, &mut files);
                let mut names = Interner::new();
                let (mut lexing, mut parsing) = (Duration::ZERO, Duration::ZERO);
                let mut failed = Vec::new();
                for file in &files {
                    let text = std::fs::read_to_string(file).unwrap();
                    let start = Instant::now();
                    let tokens = tokens(&text, &mut names).unwrap();
                    lexing += start.elapsed();
                    let start = Instant::now();
                    let result = Parser::new(&tokens).file();
                    parsing += start.elapsed();
                    if let Err(error) = result {
                        let line = text[..error.at as usize].matches('\n').count();
                        failed.push(format!(
                            "{}:{}: {} | {}",
                            file.strip_prefix(&dir).unwrap().display(),
                            line + 1,
                            error.message,
                            text.lines().nth(line).unwrap_or("").trim()
                        ));
                    }
                }
                println!(
                    "{}: {} files, tokens {lexing:?}, parse {parsing:?}, {} failed",
                    dir.display(),
                    files.len(),
                    failed.len()
                );
                for failure in failed.iter().take(60) {
                    println!("  {failure}");
                }
            }
        };
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(work)
            .unwrap()
            .join()
            .unwrap();
    }
}
