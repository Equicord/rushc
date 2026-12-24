use super::lexer::{Error, Kind};
use super::parser::{Parser, group_end, unit_end};
use super::token::{Interner, Name, Symbol, Token, word};
use std::collections::HashMap;

type Expand<T> = Result<T, Error>;

#[derive(Default, serde::Serialize, serde::Deserialize)]
pub struct Marks {
    ids: HashMap<(u32, u32), u32>,
    pub parents: Vec<(u32, u32)>,
}

impl Marks {
    pub fn apply(&mut self, mark: u32, expansion: u32) -> u32 {
        *self.ids.entry((mark, expansion)).or_insert_with(|| {
            self.parents.push((mark, expansion));
            self.parents.len() as u32
        })
    }
}

#[derive(Debug)]
pub struct Macro {
    rules: Vec<Rule>,
}

#[derive(Debug)]
struct Rule {
    ops: Vec<Op>,
    slots: Vec<Slot>,
    body: Vec<Body>,
}

#[derive(Debug)]
struct Slot {
    name: Name,
    fragment: Symbol,
}

#[derive(Debug)]
enum Op {
    Unit(Vec<Token>),
    Open(u8),
    Close(u8),
    Bind(usize),
    Enter {
        optional: bool,
        after: usize,
        slots: (usize, usize),
    },
    Leave {
        many: bool,
        separated: bool,
        body: usize,
    },
}

#[derive(Debug)]
enum Body {
    Token(Token),
    Var(usize),
    Repeat {
        items: Vec<Body>,
        separator: Vec<Token>,
        slots: Vec<usize>,
    },
    Count(usize, usize),
    Index(usize),
    Len(usize),
    Ignore,
    Concat(Vec<Part>),
}

#[derive(Debug)]
enum Part {
    Text(Symbol),
    Var(usize),
}

#[derive(Clone, Copy)]
enum Event {
    Bind(usize, usize, usize),
    Enter(usize, usize),
    Next,
    Leave,
}

#[derive(Debug)]
enum Binding {
    Leaf(usize, usize),
    List(Vec<Binding>),
}

struct Frame {
    first: usize,
    lists: Vec<Vec<Binding>>,
    current: Vec<Option<Binding>>,
    started: bool,
}

fn fail<T>(token: Option<&Token>, message: &'static str) -> Expand<T> {
    Err(Error {
        at: token.map_or(0, |token| token.start),
        message,
    })
}

pub fn without_docs(tokens: &[Token], interner: &mut Interner) -> Vec<Token> {
    let mut found = Vec::with_capacity(tokens.len());
    for &token in tokens {
        if !matches!(token.kind, Kind::OuterDoc | Kind::InnerDoc) {
            found.push(token);
            continue;
        }
        let comment = interner.text(token.symbol);
        let text = if comment.starts_with("/*") {
            &comment[3..comment.len() - 2]
        } else {
            &comment[3..]
        };
        let mut hashes = String::new();
        while text.contains(&format!("\"{hashes}")) {
            hashes.push('#');
        }
        let literal = format!("r{hashes}\"{text}\"{hashes}");
        let literal = interner.intern(&literal);
        let mut push = |kind, symbol| {
            found.push(Token {
                kind,
                symbol,
                joint: false,
                ..token
            })
        };
        push(Kind::Punct(b'#'), word::EMPTY);
        if token.kind == Kind::InnerDoc {
            push(Kind::Punct(b'!'), word::EMPTY);
        }
        push(Kind::Open(b'['), word::EMPTY);
        push(Kind::Ident, word::DOC);
        push(Kind::Punct(b'='), word::EMPTY);
        push(Kind::Str, literal);
        push(Kind::Close(b']'), word::EMPTY);
    }
    found
}

fn same(left: &[Token], right: &[Token]) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(left, right)| left.kind == right.kind && left.symbol == right.symbol)
}

fn is_punct(tokens: &[Token], at: usize, byte: u8) -> bool {
    tokens
        .get(at)
        .is_some_and(|token| token.kind == Kind::Punct(byte) && !token.joint)
}

fn repeat_tail(tokens: &[Token], mut at: usize) -> Expand<(Vec<Token>, u8, usize)> {
    let mut separator = Vec::new();
    loop {
        for byte in *b"*+?" {
            if is_punct(tokens, at, byte) {
                return Ok((separator, byte, at + 1));
            }
        }
        if !separator.is_empty() || at >= tokens.len() {
            return fail(
                tokens.get(at).or(tokens.last()),
                "expected *, + or ? after this repetition",
            );
        }
        let end = unit_end(tokens, at);
        separator.extend_from_slice(&tokens[at..end]);
        at = end;
    }
}

impl Rule {
    fn matcher(&mut self, tokens: &[Token]) -> Expand<()> {
        let mut at = 0;
        while at < tokens.len() {
            let token = tokens[at];
            let next = tokens.get(at + 1);
            match (token.kind, next.map(|next| next.kind)) {
                (Kind::Punct(b'$'), Some(Kind::Open(b'('))) => {
                    let end = group_end(tokens, at + 1);
                    let (separator, op, after) = repeat_tail(tokens, end)?;
                    let enter = self.ops.len();
                    let first = self.slots.len();
                    self.ops.push(Op::Close(0));
                    self.matcher(&tokens[at + 2..end - 1])?;
                    let leave = self.ops.len();
                    let mut pc = enter + 1;
                    while pc < leave {
                        pc = match &self.ops[pc] {
                            Op::Enter {
                                optional: true,
                                after,
                                ..
                            } => *after,
                            Op::Bind(slot) if self.slots[*slot].fragment == word::VIS => pc + 1,
                            _ => break,
                        };
                    }
                    let separated = !separator.is_empty();
                    if pc == leave && !separated {
                        return fail(next, "this repetition can match nothing");
                    }
                    self.ops.push(Op::Leave {
                        many: op != b'?',
                        separated,
                        body: enter + 1,
                    });
                    if separated {
                        self.ops.push(Op::Unit(separator));
                    }
                    self.ops[enter] = Op::Enter {
                        optional: op != b'+',
                        after: self.ops.len(),
                        slots: (first, self.slots.len()),
                    };
                    at = after;
                }
                (Kind::Punct(b'$'), Some(Kind::Ident | Kind::RawIdent))
                    if is_punct(tokens, at + 2, b':')
                        && tokens
                            .get(at + 3)
                            .is_some_and(|token| token.kind == Kind::Ident) =>
                {
                    let name = tokens[at + 1].name();
                    if self.slot(name).is_some() {
                        return fail(next, "this name is already used in the same rule");
                    }
                    let fragment = tokens[at + 3].symbol;
                    if !(word::EXPR..=word::TT).contains(&fragment) {
                        return fail(tokens.get(at + 3), "this is not a kind of fragment");
                    }
                    self.ops.push(Op::Bind(self.slots.len()));
                    self.slots.push(Slot { name, fragment });
                    at += 4;
                }
                (Kind::Punct(b'$'), Some(Kind::Ident)) if tokens[at + 1].symbol == word::CRATE => {
                    self.ops.push(Op::Unit(vec![Token {
                        symbol: word::DOLLAR_CRATE,
                        ..tokens[at + 1]
                    }]));
                    at += 2;
                }
                (Kind::Open(bracket), _) => {
                    self.ops.push(Op::Open(bracket));
                    at += 1;
                }
                (Kind::Close(bracket), _) => {
                    self.ops.push(Op::Close(bracket));
                    at += 1;
                }
                _ => {
                    let end = unit_end(tokens, at);
                    self.ops.push(Op::Unit(tokens[at..end].to_vec()));
                    at = end;
                }
            }
        }
        Ok(())
    }

    fn slot(&self, name: Name) -> Option<usize> {
        self.slots.iter().position(|slot| slot.name == name)
    }

    fn body(
        &self,
        tokens: &[Token],
        interner: &Interner,
        used: &mut Vec<usize>,
    ) -> Expand<Vec<Body>> {
        let mut found = Vec::new();
        let mut at = 0;
        while at < tokens.len() {
            let token = tokens[at];
            if token.kind != Kind::Punct(b'$') || at + 1 == tokens.len() {
                found.push(Body::Token(token));
                at += 1;
                continue;
            }
            let next = tokens[at + 1];
            match next.kind {
                Kind::Open(b'(') => {
                    let end = group_end(tokens, at + 1);
                    let (separator, _, after) = repeat_tail(tokens, end)?;
                    let mut slots = Vec::new();
                    let items = self.body(&tokens[at + 2..end - 1], interner, &mut slots)?;
                    if slots.is_empty() {
                        return fail(Some(&next), "this repetition has no variable to repeat");
                    }
                    used.extend(&slots);
                    found.push(Body::Repeat {
                        items,
                        separator,
                        slots,
                    });
                    at = after;
                }
                Kind::Open(b'{') => {
                    let end = group_end(tokens, at + 1);
                    found.push(self.function(&tokens[at + 2..end - 1], interner, used)?);
                    at = end;
                }
                Kind::Punct(b'$') => {
                    found.push(Body::Token(token));
                    at += 2;
                }
                Kind::Ident | Kind::RawIdent => {
                    if let Some(slot) = self.slot(next.name()) {
                        used.push(slot);
                        found.push(Body::Var(slot));
                    } else if next.kind == Kind::Ident && next.symbol == word::CRATE {
                        found.push(Body::Token(Token {
                            symbol: word::DOLLAR_CRATE,
                            ..next
                        }));
                    } else {
                        found.push(Body::Token(token));
                        found.push(Body::Token(next));
                    }
                    at += 2;
                }
                _ => {
                    found.push(Body::Token(token));
                    at += 1;
                }
            }
        }
        Ok(found)
    }

    fn function(
        &self,
        tokens: &[Token],
        interner: &Interner,
        used: &mut Vec<usize>,
    ) -> Expand<Body> {
        let args = match tokens {
            [name, open, args @ .., close]
                if name.kind == Kind::Ident
                    && open.kind == Kind::Open(b'(')
                    && close.kind == Kind::Close(b')') =>
            {
                args
            }
            _ => {
                return fail(
                    tokens.first(),
                    "expected a macro function such as count($x)",
                );
            }
        };
        let mut vars = Vec::new();
        let mut parts = Vec::new();
        let mut depth = 0;
        let mut at = 0;
        while at < args.len() {
            let token = args[at];
            match token.kind {
                Kind::Punct(b'$') if at + 1 < args.len() => {
                    at += 1;
                    let Some(slot) = self.slot(args[at].name()) else {
                        return fail(args.get(at), "this macro has no variable with this name");
                    };
                    vars.push(slot);
                    parts.push(Part::Var(slot));
                }
                Kind::Int => match interner.text(token.symbol).parse() {
                    Ok(value) => depth = value,
                    Err(_) => return fail(Some(&token), "expected a plain number"),
                },
                Kind::Punct(b',') => {}
                _ => parts.push(Part::Text(token.symbol)),
            }
            at += 1;
        }
        let var = vars.first().copied();
        used.extend(vars);
        Ok(match (tokens[0].symbol, var) {
            (word::COUNT, Some(slot)) => Body::Count(slot, depth),
            (word::IGNORE, Some(_)) => Body::Ignore,
            (word::INDEX, None) => Body::Index(depth),
            (word::LEN, None) => Body::Len(depth),
            (word::CONCAT, _) => Body::Concat(parts),
            _ => return fail(tokens.first(), "unknown macro function"),
        })
    }

    fn matches(&self, input: &[Token], edition: u16) -> Expand<Option<Vec<Binding>>> {
        const NONE: usize = usize::MAX;
        let mut log: Vec<(Event, usize)> = Vec::new();
        let mut threads = vec![(0, NONE)];
        let mut at = 0;
        loop {
            let mut binds = Vec::new();
            let mut next = Vec::new();
            let mut finished = Vec::new();
            let end = if at < input.len() {
                unit_end(input, at)
            } else {
                at
            };
            let kind = input.get(at).map(|token| token.kind);
            while let Some((pc, last)) = threads.pop() {
                let mut add = |event, last| {
                    log.push((event, last));
                    log.len() - 1
                };
                match self.ops.get(pc) {
                    None if at == input.len() => finished.push(last),
                    None => {}
                    Some(Op::Unit(unit)) => {
                        if same(unit, &input[at..end]) {
                            next.push((pc + 1, last));
                        }
                    }
                    Some(Op::Open(bracket)) => {
                        if kind == Some(Kind::Open(*bracket)) {
                            next.push((pc + 1, last));
                        }
                    }
                    Some(Op::Close(bracket)) => {
                        if kind == Some(Kind::Close(*bracket)) {
                            next.push((pc + 1, last));
                        }
                    }
                    Some(Op::Bind(slot)) => {
                        if Parser::new(&input[at..])
                            .begins_fragment(self.slots[*slot].fragment, edition)
                        {
                            binds.push((*slot, pc + 1, last));
                        }
                    }
                    Some(Op::Enter {
                        optional,
                        after,
                        slots,
                    }) => {
                        let entered = add(Event::Enter(slots.0, slots.1), last);
                        if *optional {
                            threads.push((*after, add(Event::Leave, entered)));
                        }
                        threads.push((pc + 1, add(Event::Next, entered)));
                    }
                    Some(Op::Leave {
                        many,
                        separated,
                        body,
                    }) => {
                        threads.push((pc + 1 + *separated as usize, add(Event::Leave, last)));
                        if *many && *separated {
                            if let Some(Op::Unit(unit)) = self.ops.get(pc + 1)
                                && same(unit, &input[at..end])
                            {
                                next.push((*body, add(Event::Next, last)));
                            }
                        } else if *many {
                            threads.push((*body, add(Event::Next, last)));
                        }
                    }
                }
            }
            if at == input.len() {
                return match finished[..] {
                    [] => Ok(None),
                    [last] => {
                        let mut events = Vec::new();
                        let mut from = last;
                        while from != NONE {
                            events.push(log[from].0);
                            from = log[from].1;
                        }
                        Ok(Some(self.bindings(events)))
                    }
                    _ => fail(input.last(), "this call matches its macro in several ways"),
                };
            }
            match (&binds[..], next.is_empty()) {
                ([], true) => return Ok(None),
                ([], false) => {
                    at = if matches!(kind, Some(Kind::Open(_))) {
                        at + 1
                    } else {
                        end
                    };
                    threads = next;
                }
                (&[(slot, pc, last)], true) => {
                    let fragment = match self.slots[slot].fragment {
                        word::PAT if edition < 2021 => word::PAT_PARAM,
                        other => other,
                    };
                    let length = Parser::new(&input[at..]).fragment(fragment)?;
                    log.push((Event::Bind(slot, at, at + length), last));
                    threads.push((pc, log.len() - 1));
                    at += length;
                }
                _ => {
                    return fail(
                        input.get(at),
                        "this call matches its macro in several ways here",
                    );
                }
            }
        }
    }

    fn bindings(&self, mut events: Vec<Event>) -> Vec<Binding> {
        let frame = |first: usize, end: usize| Frame {
            first,
            lists: (first..end).map(|_| Vec::new()).collect(),
            current: (first..end).map(|_| None).collect(),
            started: false,
        };
        let mut frames = vec![frame(0, self.slots.len())];
        while let Some(event) = events.pop() {
            let top = frames.last_mut().unwrap();
            match event {
                Event::Bind(slot, start, end) => {
                    top.current[slot - top.first] = Some(Binding::Leaf(start, end));
                }
                Event::Enter(first, end) => frames.push(frame(first, end)),
                Event::Next | Event::Leave => {
                    if top.started {
                        for (list, value) in top.lists.iter_mut().zip(&mut top.current) {
                            list.extend(value.take());
                        }
                    }
                    top.started = true;
                    if matches!(event, Event::Leave) {
                        let done = frames.pop().unwrap();
                        let parent = frames.last_mut().unwrap();
                        for (index, list) in done.lists.into_iter().enumerate() {
                            parent.current[done.first + index - parent.first] =
                                Some(Binding::List(list));
                        }
                    }
                }
            }
        }
        frames
            .pop()
            .unwrap()
            .current
            .into_iter()
            .flatten()
            .collect()
    }
}

struct Output<'a> {
    rule: &'a Rule,
    bindings: Vec<Binding>,
    input: &'a [Token],
    interner: &'a mut Interner,
    marks: &'a mut Marks,
    expansion: u32,
    loops: Vec<(usize, usize)>,
    tokens: Vec<Token>,
    at: Token,
}

fn count(binding: &Binding, depth: usize) -> usize {
    match binding {
        Binding::Leaf(..) => 1,
        Binding::List(list) if depth == 1 => list.len(),
        Binding::List(list) => list
            .iter()
            .map(|item| count(item, depth.saturating_sub(1)))
            .sum(),
    }
}

impl Output<'_> {
    fn binding(&self, slot: usize) -> &Binding {
        let mut binding = &self.bindings[slot];
        for &(index, _) in &self.loops {
            match binding {
                Binding::List(list) => binding = &list[index],
                Binding::Leaf(..) => break,
            }
        }
        binding
    }

    fn leaf(&self, slot: usize) -> Expand<(usize, usize)> {
        match self.binding(slot) {
            &Binding::Leaf(start, end) => Ok((start, end)),
            Binding::List(_) => fail(Some(&self.at), "a macro variable is still repeating here"),
        }
    }

    fn number(&mut self, value: usize) {
        let symbol = self.interner.intern(&value.to_string());
        self.tokens.push(Token {
            kind: Kind::Int,
            symbol,
            joint: false,
            ..self.at
        });
    }

    fn repetition(&self, depth: usize) -> Expand<(usize, usize)> {
        match self.loops.len().checked_sub(depth + 1) {
            Some(index) => Ok(self.loops[index]),
            None => fail(
                Some(&self.at),
                "this macro function is not inside a repetition",
            ),
        }
    }

    fn token(&mut self, token: &Token) {
        let mark = self.marks.apply(token.mark, self.expansion);
        self.tokens.push(Token { mark, ..*token });
    }

    fn write(&mut self, body: &[Body]) -> Expand<()> {
        for item in body {
            match item {
                Body::Token(token) => self.token(token),
                Body::Var(slot) => {
                    let (start, end) = self.leaf(*slot)?;
                    let captured = &self.input[start..end];
                    let symbol = match self.rule.slots[*slot].fragment {
                        word::EXPR_2021 => word::EXPR,
                        word::PAT_PARAM => word::PAT,
                        other => other,
                    };
                    let bare =
                        matches!(symbol, word::IDENT | word::LIFETIME | word::TT | word::VIS)
                            || (captured[0].kind == Kind::Open(0)
                                && captured[0].symbol == symbol
                                && group_end(captured, 0) == captured.len());
                    if bare {
                        self.tokens.extend_from_slice(captured);
                        continue;
                    }
                    let edge = Token {
                        kind: Kind::Open(0),
                        joint: false,
                        symbol,
                        ..captured[0]
                    };
                    self.tokens.push(edge);
                    self.tokens.extend_from_slice(captured);
                    self.tokens.push(Token {
                        kind: Kind::Close(0),
                        ..edge
                    });
                }
                Body::Repeat {
                    items,
                    separator,
                    slots,
                } => {
                    let mut times = None;
                    for &slot in slots {
                        if let Binding::List(list) = self.binding(slot) {
                            if times.is_some_and(|times| times != list.len()) {
                                return fail(
                                    Some(&self.at),
                                    "these macro variables repeat a different number of times",
                                );
                            }
                            times = Some(list.len());
                        }
                    }
                    let Some(times) = times else {
                        return fail(Some(&self.at), "nothing repeats in this repetition");
                    };
                    for index in 0..times {
                        if index > 0 {
                            for token in separator {
                                self.token(token);
                            }
                        }
                        self.loops.push((index, times));
                        self.write(items)?;
                        self.loops.pop();
                    }
                }
                Body::Count(slot, depth) => {
                    let total = count(self.binding(*slot), *depth);
                    self.number(total);
                }
                Body::Index(depth) => {
                    let (index, _) = self.repetition(*depth)?;
                    self.number(index);
                }
                Body::Len(depth) => {
                    let (_, length) = self.repetition(*depth)?;
                    self.number(length);
                }
                Body::Ignore => {}
                Body::Concat(parts) => {
                    let mut text = String::new();
                    for part in parts {
                        let symbol = match part {
                            Part::Text(symbol) => *symbol,
                            Part::Var(slot) => self.input[self.leaf(*slot)?.0].symbol,
                        };
                        text.push_str(self.interner.text(symbol).trim_matches('"'));
                    }
                    let symbol = self.interner.intern(&text);
                    self.token(&Token {
                        kind: Kind::Ident,
                        symbol,
                        joint: false,
                        ..self.at
                    });
                }
            }
        }
        Ok(())
    }
}

impl Macro {
    pub fn new(
        tokens: &[Token],
        params: Option<&[Token]>,
        interner: &mut Interner,
    ) -> Expand<Self> {
        let mut parts = Vec::new();
        let tokens = without_docs(tokens, interner);
        if let Some(params) = params {
            parts.push((without_docs(params, interner), tokens));
        } else {
            let mut at = 0;
            while at < tokens.len() {
                if !matches!(tokens[at].kind, Kind::Open(_)) {
                    return fail(tokens.get(at), "expected ( to start a macro rule");
                }
                let end = group_end(&tokens, at);
                let arrow = tokens
                    .get(end)
                    .is_some_and(|token| token.kind == Kind::Punct(b'=') && token.joint)
                    && is_punct(&tokens, end + 1, b'>');
                let output = tokens.get(end + 2).map(|token| token.kind);
                if !arrow || !matches!(output, Some(Kind::Open(_))) {
                    return fail(tokens.get(end), "expected => and the macro's output");
                }
                let last = group_end(&tokens, end + 2);
                parts.push((
                    tokens[at + 1..end - 1].to_vec(),
                    tokens[end + 3..last - 1].to_vec(),
                ));
                at = last;
                if is_punct(&tokens, at, b';') || is_punct(&tokens, at, b',') {
                    at += 1;
                } else if at < tokens.len() {
                    return fail(tokens.get(at), "expected ; between macro rules");
                }
            }
        }
        let mut rules = Vec::new();
        for (matcher, body) in parts {
            let mut rule = Rule {
                ops: Vec::new(),
                slots: Vec::new(),
                body: Vec::new(),
            };
            rule.matcher(&matcher)?;
            rule.body = rule.body(&body, interner, &mut Vec::new())?;
            rules.push(rule);
        }
        Ok(Macro { rules })
    }

    pub fn expand(
        &self,
        input: &[Token],
        at: Token,
        edition: u16,
        expansion: u32,
        interner: &mut Interner,
        marks: &mut Marks,
    ) -> Expand<Vec<Token>> {
        let input = without_docs(input, interner);
        for rule in &self.rules {
            let Some(bindings) = rule.matches(&input, edition)? else {
                continue;
            };
            let mut output = Output {
                rule,
                bindings,
                input: &input,
                interner,
                marks,
                expansion,
                loops: Vec::new(),
                tokens: Vec::new(),
                at,
            };
            output.write(&rule.body)?;
            return Ok(output.tokens);
        }
        fail(Some(&at), "no rule of this macro matches this call")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::token::tokens;
    use std::path::{Path, PathBuf};

    fn run(rules: &str, input: &str) -> Result<String, Error> {
        let mut interner = Interner::new();
        let rules = tokens(rules, &mut interner)?;
        let input = tokens(input, &mut interner)?;
        let at = Token {
            kind: Kind::Ident,
            joint: false,
            symbol: word::EMPTY,
            start: 0,
            mark: 0,
        };
        let expanded = Macro::new(&rules, None, &mut interner)?.expand(
            &input,
            at,
            2024,
            1,
            &mut interner,
            &mut Marks::default(),
        )?;
        let mut text = String::new();
        for token in expanded {
            match token.kind {
                Kind::Open(0) => text.push('<'),
                Kind::Close(0) => text.push('>'),
                Kind::Open(byte) | Kind::Close(byte) | Kind::Punct(byte) => text.push(byte as char),
                _ => text.push_str(interner.text(token.symbol)),
            }
            if !token.joint {
                text.push(' ');
            }
        }
        Ok(text.trim_end().into())
    }

    #[test]
    fn expands() {
        for (rules, input, expected) in [
            ("($a:expr) => { $a * 2 }", "1 + 1", "< 1 + 1 > * 2"),
            (
                "($($a:ident),* $(,)?) => { $($a;)* }",
                "a, b, c",
                "a ; b ; c ;",
            ),
            (
                "($($k:ident => $v:expr),+) => { [$(($k, $v)),+] }",
                "a => 1, b => 2",
                "[ ( a , < 1 > ) , ( b , < 2 > ) ]",
            ),
            (
                "($($a:ident: $($b:literal)*);*) => { $($($a $b)*)* }",
                "x: 1 2; y:",
                "x < 1 > x < 2 >",
            ),
            ("(a) => { 1 }; (b) => { 2 }", "b", "2"),
            ("(=) => { 1 }; (==) => { 2 }", "==", "2"),
            ("($a:tt $b:tt) => { $b $a }", ">>= (x y)", "( x y ) >>="),
            (
                "($v:vis struct $n:ident) => { $v $n }",
                "pub(crate) struct A",
                "pub ( crate ) A",
            ),
            ("($v:vis struct $n:ident) => { $v $n }", "struct A", "A"),
            (
                "($(#[$m:meta])* $n:ident) => { $(#[$m])* $n }",
                "/// hi\n#[inline] f",
                "# [ < doc = r\" hi\" > ] # [ < inline > ] f",
            ),
            (
                "($($x:ident)*) => { ${count($x)} $(${index()} ${ignore($x)})* }",
                "a b c",
                "3 0 1 2",
            ),
            ("($a:ident) => { ${concat(get_, $a)} }", "x", "get_x"),
            (
                "($t:ty, $($r:tt)*) => { $($r)* $t }",
                "Vec<Vec<u8>>, <",
                "< < Vec < Vec < u8 >> >",
            ),
            (
                "() => { macro_rules! n { ($a:ident) => { $a } } }",
                "",
                "macro_rules ! n { ( $ a : ident ) => { $ a } }",
            ),
            ("() => { $crate::f() }", "", "$crate :: f ( )"),
        ] {
            assert_eq!(run(rules, input).as_deref(), Ok(expected), "{rules}");
        }
    }

    #[test]
    fn rejects() {
        for (rules, input) in [
            ("(a) => {}", "b"),
            ("($($a:ident)+) => {}", ""),
            ("($a:expr) => {}", "1 +"),
            ("($($a:ident)* $b:ident) => {}", "x"),
            ("($($a:ident)*; $($b:ident)*) => { $($a $b)* }", "a b; c"),
            ("($a:nope) => {}", "a"),
            ("($a:ident $a:ident) => {}", "a a"),
            ("($($($a:ident)*)*) => {}", "a"),
        ] {
            assert!(run(rules, input).is_err(), "{rules}");
        }
    }

    fn sources(dir: &Path, found: &mut Vec<PathBuf>) {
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
    #[ignore = "expands calls to macros defined in the same file under RUSHC_CORPUS"]
    fn corpus() {
        let work = || {
            for dir in std::env::split_paths(&std::env::var_os("RUSHC_CORPUS").unwrap()) {
                let mut files = Vec::new();
                sources(&dir, &mut files);
                let (mut defined, mut good, mut failed) = (0, 0, Vec::new());
                for file in &files {
                    let text = std::fs::read_to_string(file).unwrap();
                    let mut interner = Interner::new();
                    let mut marks = Marks::default();
                    let tokens = tokens(&text, &mut interner).unwrap();
                    let mut macros = HashMap::new();
                    let mut at = 0;
                    let mut report = |at: usize, message: &str| {
                        let line = text[..tokens[at].start as usize].matches('\n').count() + 1;
                        let name = file.strip_prefix(&dir).unwrap().display();
                        failed.push(format!("{name}:{line}: {message}"));
                    };
                    while at + 3 < tokens.len() {
                        if tokens[at].kind != Kind::Ident || !is_punct(&tokens, at + 1, b'!') {
                            at += 1;
                            continue;
                        }
                        if tokens[at].symbol == word::MACRO_RULES
                            && matches!(tokens[at + 3].kind, Kind::Open(_))
                        {
                            let end = group_end(&tokens, at + 3);
                            match Macro::new(&tokens[at + 4..end - 1], None, &mut interner) {
                                Ok(rules) => {
                                    defined += 1;
                                    macros.insert(tokens[at + 2].symbol, rules);
                                }
                                Err(error) => report(at, error.message),
                            }
                            at = end;
                            continue;
                        }
                        if let Some(rules) = macros.get(&tokens[at].symbol)
                            && matches!(tokens[at + 2].kind, Kind::Open(_))
                        {
                            let end = group_end(&tokens, at + 2);
                            let result = rules
                                .expand(
                                    &tokens[at + 3..end - 1],
                                    tokens[at],
                                    2024,
                                    1,
                                    &mut interner,
                                    &mut marks,
                                )
                                .and_then(|output| Parser::new(&output).any());
                            match result {
                                Ok(()) => good += 1,
                                Err(error) => report(at, error.message),
                            }
                        }
                        at += 1;
                    }
                }
                println!(
                    "{}: {defined} macros, {good} calls expanded, {} failed",
                    dir.display(),
                    failed.len()
                );
                for failure in failed.iter().take(45) {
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
