use super::arm64;
use super::object::{
    Group, Linkage, Os, RelocKind, Section, SectionId, SectionKind, Symbol, SymbolId, SymbolKind,
};
use super::x64::{
    Address, Assembler, Base, Code, Cond, Extra, Index, Inst, Label, Length, Mask, Mem, NAMES,
    Operand, Place, Prefer, Reg, Rounding, Segment, Target, Width, Xmm,
};
use std::collections::HashMap;
use std::sync::LazyLock;

pub use super::x64::Error;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Syntax {
    Intel,
    Att,
    Arm64,
}

#[derive(Debug)]
pub struct Assembly {
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
    pub unwind: Vec<Unwind>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Unwind {
    pub section: SectionId,
    pub at: u32,
    pub what: Directive,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Directive {
    Start {
        simple: bool,
    },
    End,
    Sections(Vec<String>),
    Personality {
        encoding: u8,
        symbol: Option<SymbolId>,
    },
    Lsda {
        encoding: u8,
        symbol: Option<SymbolId>,
    },
    DefCfa(u8, i64),
    DefCfaRegister(u8),
    DefCfaOffset(i64),
    AdjustCfaOffset(i64),
    Offset(u8, i64),
    RelOffset(u8, i64),
    ValOffset(u8, i64),
    Register(u8, u8),
    Restore(u8),
    Undefined(u8),
    SameValue(u8),
    ReturnColumn(u8),
    RememberState,
    RestoreState,
    SignalFrame,
    Escape(Vec<u8>),
    NegateRaState,
    NegateRaStateWithPc,
    BKeyFrame,
    MteTaggedFrame,
    SehStart(SymbolId),
    SehEnd,
    SehEndFunclet,
    SehStartChained,
    SehEndChained,
    SehPush(Reg),
    SehSetFrame(Reg, i64),
    SehAlloc(i64),
    SehSave(Reg, i64),
    SehSaveXmm(u8, i64),
    SehPushFrame {
        code: bool,
    },
    SehStep(arm64::Step),
    SehEndPrologue,
    SehStartEpilogue,
    SehEndEpilogue,
    SehHandler {
        symbol: SymbolId,
        unwind: bool,
        except: bool,
    },
    SehHandlerData,
}

pub trait Machine: Sized {
    type Own: Default;

    fn start() -> Self;
    fn modifier(word: &str) -> Option<RelocKind>;
    fn instruction(
        parser: &mut Parser<Self>,
        mnemonic: String,
        extra: Extra,
    ) -> Result<(), &'static str>;
    fn directive(parser: &mut Parser<Self>, name: &str) -> Result<bool, &'static str>;
    fn cfi(parser: &mut Parser<Self>, name: &str) -> Result<Directive, &'static str>;
    fn seh(parser: &mut Parser<Self>, name: &str) -> Result<Directive, &'static str>;
    fn dwarf_register(parser: &mut Parser<Self>) -> Result<u8, &'static str>;
    fn end(parser: &mut Parser<Self>);

    fn bytes(&mut self) -> &mut Vec<u8>;
    fn label(&mut self) -> Label;
    fn bind(&mut self, label: Label);
    fn bind_symbol(&mut self, label: Label, symbol: SymbolId);
    fn bind_same(&mut self, label: Label, other: Label);
    fn distance(&self, from: Label, to: Label) -> Option<i64>;
    fn align(&mut self, to: u32, fill: Option<u8>, most: u32);
    fn address(&mut self, address: Address, bytes: u8);
    fn difference(&mut self, to: Label, from: Label, addend: i64, bytes: u8);
    fn finish(self) -> Result<Code, Error>;
}

macro_rules! same_code {
    () => {
        fn bytes(&mut self) -> &mut Vec<u8> {
            &mut self.bytes
        }

        fn label(&mut self) -> Label {
            self.label()
        }

        fn bind(&mut self, label: Label) {
            self.bind(label);
        }

        fn bind_symbol(&mut self, label: Label, symbol: SymbolId) {
            self.bind_symbol(label, symbol);
        }

        fn bind_same(&mut self, label: Label, other: Label) {
            self.bind_same(label, other);
        }

        fn distance(&self, from: Label, to: Label) -> Option<i64> {
            self.distance(from, to)
        }

        fn align(&mut self, to: u32, fill: Option<u8>, most: u32) {
            self.align(to, fill, most);
        }

        fn address(&mut self, address: Address, bytes: u8) {
            self.address(address, bytes);
        }

        fn difference(&mut self, to: Label, from: Label, addend: i64, bytes: u8) {
            self.difference(to, from, addend, bytes);
        }

        fn finish(self) -> Result<Code, Error> {
            self.finish()
        }
    };
}
pub(super) use same_code;

impl Machine for Assembler {
    type Own = ();

    same_code!();

    fn start() -> Self {
        Assembler::default()
    }

    fn modifier(word: &str) -> Option<RelocKind> {
        modifier(word)
    }

    fn instruction(
        parser: &mut Parser<Self>,
        mnemonic: String,
        extra: Extra,
    ) -> Result<(), &'static str> {
        parser.instruction(mnemonic, extra)
    }

    fn directive(_: &mut Parser<Self>, _: &str) -> Result<bool, &'static str> {
        Ok(false)
    }

    fn cfi(_: &mut Parser<Self>, _: &str) -> Result<Directive, &'static str> {
        Err("this directive is not supported")
    }

    fn seh(parser: &mut Parser<Self>, name: &str) -> Result<Directive, &'static str> {
        Ok(match name {
            "pushframe" => {
                let code = parser.eat(b'@');
                if code && parser.word() != Some("code") {
                    return Err("expected `@code`");
                }
                Directive::SehPushFrame { code }
            }
            "pushreg" | "setframe" | "savereg" | "savexmm" => {
                if parser.syntax == Syntax::Intel {
                    parser.eat(b'%');
                }
                let register = parser.register()?;
                let offset = if name == "pushreg" {
                    0
                } else {
                    parser.expect(b',', "expected `,`")?;
                    parser.constant()?
                };
                match (name, register) {
                    ("pushreg", Register::Operand(Operand::Reg(reg, Width::Quad))) => {
                        Directive::SehPush(reg)
                    }
                    ("setframe", Register::Operand(Operand::Reg(reg, Width::Quad))) => {
                        Directive::SehSetFrame(reg, offset)
                    }
                    ("savereg", Register::Operand(Operand::Reg(reg, Width::Quad))) => {
                        Directive::SehSave(reg, offset)
                    }
                    (
                        "savexmm",
                        Register::Operand(Operand::Vector(Xmm(number @ 0..16), Length::X)),
                    ) => Directive::SehSaveXmm(number, offset),
                    _ => return Err("this register cannot be used here"),
                }
            }
            _ => return Err("this directive is not supported"),
        })
    }

    fn dwarf_register(parser: &mut Parser<Self>) -> Result<u8, &'static str> {
        if parser.peek().is_some_and(|byte| byte.is_ascii_digit()) {
            return u8::try_from(parser.constant()?).map_err(|_| "unknown register");
        }
        if parser.syntax == Syntax::Intel {
            parser.eat(b'%');
        }
        match parser.register()? {
            Register::Operand(Operand::Reg(reg, Width::Quad)) => {
                Ok([0, 2, 1, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15][reg as usize])
            }
            Register::Operand(Operand::Vector(Xmm(number @ 0..16), Length::X)) => Ok(17 + number),
            Register::Rip => Ok(16),
            _ => Err("this register cannot be used here"),
        }
    }

    fn end(_: &mut Parser<Self>) {}
}

type NameId = u32;

#[derive(Clone, Copy, Debug)]
enum State {
    Undefined,
    Defined(SectionId, Label),
    Constant(i64),
    Alias(NameId, i64),
}

#[derive(Debug)]
struct Name {
    text: String,
    at: u32,
    local: bool,
    state: State,
    linkage: Option<Linkage>,
    kind: Option<SymbolKind>,
    size: Option<Value>,
    symbol: Option<SymbolId>,
    uses: Vec<(SectionId, NameId, Label)>,
}

#[derive(Debug)]
pub struct Part<M> {
    name: String,
    kind: SectionKind,
    pub align: u32,
    group: Option<Group>,
    handlers: bool,
    pub code: M,
    atom: NameId,
    lines: Vec<(u32, u32)>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Register {
    Operand(Operand),
    Rip,
    Eip,
    Riz,
    Extended,
}

#[derive(Clone, Copy, Debug, Default)]
struct Term {
    register: Option<Register>,
    scale: i64,
    scaled: bool,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Value {
    pub constant: i64,
    pub plus: Option<NameId>,
    pub minus: Option<NameId>,
    pub kind: Option<RelocKind>,
    terms: [Term; 3],
    count: usize,
}

impl Value {
    pub fn is_constant(&self) -> bool {
        self.plus.is_none() && self.minus.is_none() && self.count == 0
    }
}

pub struct Parser<'a, M: Machine> {
    pub text: &'a str,
    pub at: usize,
    pub own: M::Own,
    start: usize,
    pub os: Os,
    syntax: Syntax,
    pub parts: Vec<Part<M>>,
    pub current: SectionId,
    previous: SectionId,
    stack: Vec<(SectionId, SectionId)>,
    names: Vec<Name>,
    ids: HashMap<String, NameId>,
    counts: HashMap<u64, u32>,
    symbols: Vec<NameId>,
    unwind: Vec<(SectionId, Label, Directive)>,
    conditions: usize,
}

const TOO_MANY: &str = "this expression has too many symbols";
pub const CONSTANT: &str = "this needs a constant value";

static REGISTERS: LazyLock<HashMap<String, Register>> = LazyLock::new(|| {
    use Width::*;
    let mut all = HashMap::new();
    let mut add = |name: String, operand| all.insert(name, Register::Operand(operand));
    let olds = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"];
    for (number, reg) in REGS.into_iter().enumerate() {
        if let Some(old) = olds.get(number) {
            add(format!("r{old}"), Operand::Reg(reg, Quad));
            add(format!("e{old}"), Operand::Reg(reg, Long));
            add(old.to_string(), Operand::Reg(reg, Word));
            if number < 4 {
                add(format!("{}l", &old[..1]), Operand::Reg(reg, Byte));
                add(format!("{}h", &old[..1]), Operand::High(reg));
            } else {
                add(format!("{old}l"), Operand::Reg(reg, Byte));
            }
        } else {
            for (suffix, width) in [("", Quad), ("d", Long), ("w", Word), ("b", Byte)] {
                add(format!("r{number}{suffix}"), Operand::Reg(reg, width));
            }
        }
        add(format!("cr{number}"), Operand::Control(number as u8));
        add(format!("dr{number}"), Operand::Debug(number as u8));
        add(format!("db{number}"), Operand::Debug(number as u8));
    }
    for number in 0..32 {
        for (letter, length) in [("x", Length::X), ("y", Length::Y), ("z", Length::Z)] {
            add(
                format!("{letter}mm{number}"),
                Operand::Vector(Xmm(number), length),
            );
        }
    }
    for number in 0..8 {
        add(format!("k{number}"), Operand::Mask(Mask(number)));
        add(format!("mm{number}"), Operand::Mmx(number));
    }
    for (name, segment) in [
        ("es", Segment::Es),
        ("cs", Segment::Cs),
        ("ss", Segment::Ss),
        ("ds", Segment::Ds),
        ("fs", Segment::Fs),
        ("gs", Segment::Gs),
    ] {
        add(name.to_string(), Operand::Segment(segment));
    }
    add("st".to_string(), Operand::Float(0));
    for number in 16..32 {
        for suffix in ["", "d", "w", "b"] {
            all.insert(format!("r{number}{suffix}"), Register::Extended);
        }
    }
    all.insert("rip".to_string(), Register::Rip);
    all.insert("eip".to_string(), Register::Eip);
    all.insert("riz".to_string(), Register::Riz);
    all
});

const REGS: [Reg; 16] = [
    Reg::Rax,
    Reg::Rcx,
    Reg::Rdx,
    Reg::Rbx,
    Reg::Rsp,
    Reg::Rbp,
    Reg::Rsi,
    Reg::Rdi,
    Reg::R8,
    Reg::R9,
    Reg::R10,
    Reg::R11,
    Reg::R12,
    Reg::R13,
    Reg::R14,
    Reg::R15,
];

static MNEMONICS: LazyLock<HashMap<String, (Inst, Option<u8>)>> = LazyLock::new(|| {
    let mut all: HashMap<_, _> = NAMES
        .iter()
        .map(|&(name, inst)| (name.to_lowercase(), (inst, None)))
        .collect();
    for (names, cond) in [
        ("c nae", Cond::Below),
        ("nb nc", Cond::AboveEqual),
        ("z", Cond::Equal),
        ("nz", Cond::NotEqual),
        ("na", Cond::BelowEqual),
        ("nbe", Cond::Above),
        ("pe", Cond::Parity),
        ("po", Cond::NotParity),
        ("nge", Cond::Less),
        ("nl", Cond::GreaterEqual),
        ("ng", Cond::LessEqual),
        ("nle", Cond::Greater),
    ] {
        for name in names.split(' ') {
            all.insert(format!("j{name}"), (cond.jump(), None));
            all.insert(format!("set{name}"), (cond.set(), None));
            all.insert(format!("cmov{name}"), (cond.select(), None));
        }
    }
    let mut add = |name: String, target: &str, immediate| {
        let inst = all[target].0;
        all.entry(name).or_insert((inst, immediate));
    };
    let compares = [
        "eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord", "eq_uq", "nge", "ngt", "false",
        "neq_oq", "ge", "gt", "true", "eq_os", "lt_oq", "le_oq", "unord_s", "neq_us", "nlt_uq",
        "nle_uq", "ord_s", "eq_us", "nge_uq", "ngt_uq", "false_os", "neq_os", "ge_oq", "gt_oq",
        "true_us",
    ];
    let long = [
        "eq_oq", "lt_os", "le_os", "unord_q", "neq_uq", "nlt_us", "nle_us", "ord_q", "", "nge_us",
        "ngt_us", "false_oq", "", "ge_os", "gt_os", "true_uq",
    ];
    for kind in ["ps", "pd", "ss", "sd", "ph", "sh"] {
        for (number, name) in compares.iter().enumerate() {
            add(
                format!("vcmp{name}{kind}"),
                &format!("vcmp{kind}"),
                Some(number as u8),
            );
            if number < 8 && !kind.ends_with('h') {
                add(
                    format!("cmp{name}{kind}"),
                    &format!("cmp{kind}"),
                    Some(number as u8),
                );
            }
        }
        for (number, name) in long.iter().enumerate().filter(|(_, name)| !name.is_empty()) {
            add(
                format!("vcmp{name}{kind}"),
                &format!("vcmp{kind}"),
                Some(number as u8),
            );
        }
    }
    for kind in ["b", "w", "d", "q", "ub", "uw", "ud", "uq"] {
        for (number, name) in ["eq", "lt", "le", "", "neq", "nlt", "nle"]
            .iter()
            .enumerate()
        {
            if !name.is_empty() {
                add(
                    format!("vpcmp{name}{kind}"),
                    &format!("vpcmp{kind}"),
                    Some(number as u8),
                );
            }
        }
    }
    for (name, number) in [("lqlq", 0), ("hqlq", 1), ("lqhq", 0x10), ("hqhq", 0x11)] {
        add(format!("pclmul{name}dq"), "pclmulqdq", Some(number));
        add(format!("vpclmul{name}dq"), "vpclmulqdq", Some(number));
    }
    for (name, target) in [
        ("loopz", "loope"),
        ("loopnz", "loopne"),
        ("repret", "ret"),
        ("retn", "ret"),
        ("lret", "retf"),
        ("lretq", "retfq"),
        ("lretl", "retf"),
        ("fxsaveq", "fxsave64"),
        ("fxrstorq", "fxrstor64"),
        ("lretw", "retfw"),
        ("iretw", "iret"),
        ("fwait", "wait"),
        ("icebp", "int1"),
        ("xlat", "xlatb"),
        ("iretl", "iretd"),
        ("ud2a", "ud2"),
        ("ud2b", "ud1"),
        ("fcmova", "fcmovnbe"),
        ("fcmovae", "fcmovnb"),
        ("fcmovna", "fcmovbe"),
        ("fcmovnae", "fcmovb"),
        ("fcmovz", "fcmove"),
        ("fcmovnz", "fcmovne"),
        ("fnstsww", "fnstsw"),
        ("cbtw", "cbw"),
        ("cwtl", "cwde"),
        ("cltq", "cdqe"),
        ("cwtd", "cwd"),
        ("cltd", "cdq"),
        ("cqto", "cqo"),
    ] {
        add(name.to_string(), target, None);
    }
    all
});

pub fn assemble(text: &str, syntax: Syntax, os: Os) -> Result<Assembly, Error> {
    match syntax {
        Syntax::Arm64 => run::<arm64::Assembler>(text, syntax, os),
        _ => run::<Assembler>(text, syntax, os),
    }
}

fn run<M: Machine>(text: &str, syntax: Syntax, os: Os) -> Result<Assembly, Error> {
    let mut parser = Parser::<M> {
        text,
        at: 0,
        own: M::Own::default(),
        start: 0,
        os,
        syntax,
        parts: Vec::new(),
        current: 0,
        previous: 0,
        stack: Vec::new(),
        names: Vec::new(),
        ids: HashMap::new(),
        counts: HashMap::new(),
        symbols: Vec::new(),
        unwind: Vec::new(),
        conditions: 0,
    };
    let first = if os == Os::MacOs {
        "__TEXT,__text"
    } else {
        ".text"
    };
    parser.section(first, SectionKind::Code, None, false);
    while parser.statement().map_err(|message| Error {
        at: parser.start as u32,
        message,
    })? {}
    M::end(&mut parser);
    parser.finish()
}

fn word_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'.' | b'$' | b'?') || byte >= 0x80
}

impl<'a, M: Machine> Parser<'a, M> {
    fn mac_arm64(&self) -> bool {
        self.syntax == Syntax::Arm64 && self.os == Os::MacOs
    }

    pub fn peek(&mut self) -> Option<u8> {
        let bytes = self.text.as_bytes();
        loop {
            match bytes.get(self.at) {
                Some(b' ' | b'\t' | b'\r') => self.at += 1,
                Some(b'#') if self.syntax != Syntax::Arm64 => self.skip_line(),
                Some(b';') if self.mac_arm64() => self.skip_line(),
                Some(b'/') if bytes.get(self.at + 1) == Some(&b'/') => self.skip_line(),
                Some(b'/') if bytes.get(self.at + 1) == Some(&b'*') => {
                    let rest = &self.text[self.at + 2..];
                    self.at = rest.find("*/").map_or(bytes.len(), |end| self.at + end + 4);
                }
                byte => return byte.copied(),
            }
        }
    }

    fn skip_line(&mut self) {
        let rest = &self.text[self.at..];
        self.at += rest.find('\n').unwrap_or(rest.len());
    }

    pub fn eat(&mut self, byte: u8) -> bool {
        let found = self.peek() == Some(byte);
        self.at += found as usize;
        found
    }

    pub fn expect(&mut self, byte: u8, message: &'static str) -> Result<(), &'static str> {
        if self.eat(byte) { Ok(()) } else { Err(message) }
    }

    pub fn at_end(&mut self) -> bool {
        self.peek().is_none() || self.separator() != 0
    }

    fn separator(&mut self) -> usize {
        match self.peek() {
            Some(b'\n' | b';') => 1,
            Some(b'%') if self.mac_arm64() && self.text[self.at..].starts_with("%%") => 2,
            _ => 0,
        }
    }

    fn skip_separators(&mut self) {
        loop {
            match self.separator() {
                0 if self.peek() == Some(b'#') => self.skip_line(),
                0 => return,
                length => self.at += length,
            }
        }
    }

    pub fn word(&mut self) -> Option<&'a str> {
        let first = self.peek()?;
        if !word_byte(first)
            || first.is_ascii_digit()
            || first == b'$' && self.syntax == Syntax::Att
        {
            return None;
        }
        let rest = &self.text[self.at..];
        let word = &rest[..rest
            .bytes()
            .position(|byte| !word_byte(byte))
            .unwrap_or(rest.len())];
        self.at += word.len();
        Some(word)
    }

    pub fn name(&mut self) -> Result<String, &'static str> {
        if self.peek() == Some(b'"') {
            let bytes = self.string()?;
            return String::from_utf8(bytes).map_err(|_| "this name is not valid UTF-8");
        }
        let mut name = self.word().ok_or("expected a name")?.to_string();
        if self.os == Os::Windows {
            while self.text.as_bytes().get(self.at) == Some(&b'@') {
                let rest = &self.text[self.at + 1..];
                let part = &rest[..rest
                    .bytes()
                    .position(|byte| !word_byte(byte))
                    .unwrap_or(rest.len())];
                if M::modifier(part).is_some() {
                    break;
                }
                name.push('@');
                name.push_str(part);
                self.at += 1 + part.len();
            }
        }
        Ok(name)
    }

    fn string(&mut self) -> Result<Vec<u8>, &'static str> {
        self.expect(b'"', "expected a string")?;
        let bytes = self.text.as_bytes();
        let mut out = Vec::new();
        loop {
            let byte = *bytes.get(self.at).ok_or("this string is never closed")?;
            self.at += 1;
            match byte {
                b'"' => return Ok(out),
                b'\\' => {
                    let escape = *bytes.get(self.at).ok_or("this string is never closed")?;
                    self.at += 1;
                    out.push(match escape {
                        b'b' => 8,
                        b'f' => 12,
                        b'n' => b'\n',
                        b'r' => b'\r',
                        b't' => b'\t',
                        b'"' | b'\\' => escape,
                        b'x' | b'X' => {
                            let mut value = 0u32;
                            while let Some(digit) = bytes
                                .get(self.at)
                                .and_then(|&byte| (byte as char).to_digit(16))
                            {
                                value = value << 4 | digit;
                                self.at += 1;
                            }
                            value as u8
                        }
                        b'0'..=b'7' => {
                            let mut value = (escape - b'0') as u32;
                            for _ in 0..2 {
                                let Some(digit) = bytes
                                    .get(self.at)
                                    .and_then(|&byte| (byte as char).to_digit(8))
                                else {
                                    break;
                                };
                                value = value << 3 | digit;
                                self.at += 1;
                            }
                            u8::try_from(value).map_err(|_| "this escape is too large")?
                        }
                        _ => return Err("unknown escape in this string"),
                    });
                }
                _ => out.push(byte),
            }
        }
    }

    fn intern(&mut self, text: &str) -> NameId {
        if let Some(&id) = self.ids.get(text) {
            return id;
        }
        let private = if self.os == Os::MacOs { "L" } else { ".L" };
        let id = self.fresh(text.to_string(), text.starts_with(private));
        self.ids.insert(text.to_string(), id);
        id
    }

    fn fresh(&mut self, text: String, local: bool) -> NameId {
        self.names.push(Name {
            text,
            at: self.start as u32,
            local,
            state: State::Undefined,
            linkage: None,
            kind: None,
            size: None,
            symbol: None,
            uses: Vec::new(),
        });
        self.names.len() as NameId - 1
    }

    fn numbered(&mut self, number: u64, count: u32) -> NameId {
        let private = if self.mac_arm64() { "L" } else { ".L" };
        let text = format!("{private}{number}\u{1}{count}");
        self.intern(&text)
    }

    pub fn code(&mut self) -> &mut M {
        &mut self.parts[self.current as usize].code
    }

    fn define(&mut self, name: NameId) -> Result<(), &'static str> {
        if !matches!(self.names[name as usize].state, State::Undefined) {
            return Err("this symbol is already defined");
        }
        let label = self.here();
        self.names[name as usize].state = State::Defined(self.current, label);
        if self.mac_arm64() && !self.names[name as usize].local {
            self.parts[self.current as usize].atom = name;
        }
        Ok(())
    }

    fn here(&mut self) -> Label {
        let code = self.code();
        let label = code.label();
        code.bind(label);
        label
    }

    pub fn symbol(&mut self, name: NameId) -> SymbolId {
        let next = self.symbols.len() as SymbolId;
        let symbol = *self.names[name as usize].symbol.get_or_insert(next);
        if symbol == next {
            self.symbols.push(name);
        }
        symbol
    }

    pub fn label_for(&mut self, name: NameId) -> Label {
        let atom = self.parts[self.current as usize].atom;
        let uses = &mut self.names[name as usize].uses;
        if let Some(&(.., label)) = uses
            .iter()
            .find(|used| (used.0, used.1) == (self.current, atom))
        {
            return label;
        }
        let label = self.parts[self.current as usize].code.label();
        uses.push((self.current, atom, label));
        label
    }

    fn section(&mut self, name: &str, kind: SectionKind, group: Option<Group>, handlers: bool) {
        let found = self
            .parts
            .iter()
            .position(|part| part.name == name && part.group == group && part.handlers == handlers);
        self.previous = self.current;
        self.current = found.unwrap_or(self.parts.len()) as SectionId;
        if found.is_none() {
            self.parts.push(Part {
                name: name.to_string(),
                kind,
                align: 1,
                group,
                handlers,
                code: M::start(),
                atom: NameId::MAX,
                lines: Vec::new(),
            });
        }
    }

    fn statement(&mut self) -> Result<bool, &'static str> {
        self.skip_separators();
        let Some(first) = self.peek() else {
            return Ok(false);
        };
        self.start = self.at;
        if first.is_ascii_digit() {
            let digits = self.text[self.at..]
                .bytes()
                .take_while(u8::is_ascii_digit)
                .count();
            let number = self.text[self.at..self.at + digits]
                .parse()
                .map_err(|_| "this label is too large")?;
            self.at += digits;
            self.expect(b':', "expected an instruction, a directive or a label")?;
            let count = self.counts.entry(number).or_default();
            *count += 1;
            let count = *count;
            let name = self.numbered(number, count);
            self.define(name)?;
            return Ok(true);
        }
        let mut extra = Extra::default();
        while self.syntax != Syntax::Arm64 && self.eat(b'{') {
            let word = self.word().ok_or("expected an encoding name")?;
            extra.prefer = match word.to_ascii_lowercase().as_str() {
                "vex" | "vex2" => Prefer::Vex,
                "vex3" => Prefer::Vex3,
                "evex" => Prefer::Evex,
                _ => return Err("unknown encoding name"),
            };
            self.expect(b'}', "expected `}`")?;
        }
        let quoted = self.peek() == Some(b'"');
        let word = self.name()?;
        if self.eat(b':') {
            let name = self.intern(&word);
            self.define(name)?;
            return Ok(true);
        }
        if self.peek() == Some(b'=') && self.text.as_bytes().get(self.at + 1) != Some(&b'=') {
            self.at += 1;
            self.set(&word)?;
        } else if quoted {
            return Err("expected an instruction, a directive or a label");
        } else if word.starts_with('.') {
            self.note_line();
            self.directive(&word.to_ascii_lowercase())?;
        } else {
            self.note_line();
            M::instruction(self, word.to_ascii_lowercase(), extra)?;
        }
        if !self.at_end() {
            return Err("unexpected text after this statement");
        }
        Ok(true)
    }

    fn note_line(&mut self) {
        let part = &mut self.parts[self.current as usize];
        part.lines
            .push((part.code.bytes().len() as u32, self.start as u32));
    }

    fn set(&mut self, name: &str) -> Result<(), &'static str> {
        let value = self.expression()?;
        let name = self.intern(name);
        let state = match value {
            Value {
                count: 0,
                plus: None,
                minus: None,
                constant,
                ..
            } => State::Constant(constant),
            Value {
                count: 0,
                plus: Some(plus),
                minus: None,
                kind: None,
                constant,
                ..
            } => State::Alias(plus, constant),
            _ => return Err("this value cannot be assigned to a symbol"),
        };
        if matches!(self.names[name as usize].state, State::Defined(..)) {
            return Err("this symbol is already defined");
        }
        let mut next = state;
        while let State::Alias(target, _) = next {
            if target == name {
                return Err("this symbol is defined in terms of itself");
            }
            next = self.names[target as usize].state;
        }
        self.names[name as usize].state = state;
        Ok(())
    }

    pub fn expression(&mut self) -> Result<Value, &'static str> {
        self.binary(0)
    }

    pub fn constant(&mut self) -> Result<i64, &'static str> {
        let value = self.expression()?;
        if value.is_constant() {
            Ok(value.constant)
        } else {
            Err(CONSTANT)
        }
    }

    fn binary(&mut self, least: u8) -> Result<Value, &'static str> {
        let mut left = self.unary()?;
        loop {
            let Some(first) = self.peek().filter(|_| self.separator() == 0) else {
                return Ok(left);
            };
            let second = self.text.as_bytes().get(self.at + 1).copied();
            let intel = self.syntax == Syntax::Intel;
            let mac = self.mac_arm64();
            let mut length = 1;
            let mut operator = first;
            if matches!(first, b'<' | b'>') {
                if second != Some(first) {
                    return Ok(left);
                }
                length = 2;
            } else if first.is_ascii_alphabetic() && intel {
                let before = self.at;
                let word = self.word().unwrap_or_default().to_ascii_lowercase();
                length = self.at - before;
                self.at = before;
                operator = match word.as_str() {
                    "shl" => b'<',
                    "shr" => b'>',
                    "and" => b'&',
                    "or" => b'|',
                    "xor" => b'^',
                    "mod" => b'%',
                    _ => return Ok(left),
                };
            }
            let level = match operator {
                b'+' | b'-' if intel || mac => 5,
                b'+' | b'-' => 1,
                b'|' => 2,
                b'^' if intel => 3,
                b'&' if intel => 4,
                b'^' | b'&' => 2,
                b'<' | b'>' if intel || mac => 4,
                b'*' | b'/' | b'%' | b'<' | b'>' => 6,
                _ => return Ok(left),
            };
            if level <= least {
                return Ok(left);
            }
            self.at += length;
            let right = self.binary(level)?;
            left = match operator {
                b'+' => self.add(left, right)?,
                b'-' => self.subtract(left, right)?,
                b'*' if left.is_constant() || right.is_constant() => {
                    let (factor, mut value) = if right.is_constant() {
                        (right.constant, left)
                    } else {
                        (left.constant, right)
                    };
                    if value.plus.is_some() || value.minus.is_some() {
                        return Err("a symbol cannot be multiplied");
                    }
                    value.constant = value.constant.wrapping_mul(factor);
                    let count = value.count;
                    for term in &mut value.terms[..count] {
                        term.scale = term.scale.wrapping_mul(factor);
                        term.scaled = true;
                    }
                    value
                }
                _ if !left.is_constant() || !right.is_constant() => return Err(CONSTANT),
                _ => {
                    let (a, b) = (left.constant, right.constant);
                    let constant = match operator {
                        b'/' | b'%' if b == 0 => return Err("division by zero"),
                        b'/' => a.wrapping_div(b),
                        b'%' => a.wrapping_rem(b),
                        b'&' => a & b,
                        b'|' => a | b,
                        b'^' => a ^ b,
                        b'<' => a.wrapping_shl(b as u32),
                        _ => (a as u64).wrapping_shr(b as u32) as i64,
                    };
                    Value {
                        constant,
                        ..Value::default()
                    }
                }
            };
        }
    }

    fn add(&mut self, mut left: Value, right: Value) -> Result<Value, &'static str> {
        left.constant = left.constant.wrapping_add(right.constant);
        left.kind = left.kind.or(right.kind);
        if left.plus.is_some() && right.plus.is_some()
            || left.minus.is_some() && right.minus.is_some()
        {
            return Err(TOO_MANY);
        }
        left.plus = left.plus.or(right.plus);
        left.minus = left.minus.or(right.minus);
        for term in &right.terms[..right.count] {
            *left
                .terms
                .get_mut(left.count)
                .ok_or("this address has too many registers")? = *term;
            left.count += 1;
        }
        if let (Some(plus), Some(minus)) = (left.plus, left.minus) {
            let distance = match (
                self.names[plus as usize].state,
                self.names[minus as usize].state,
            ) {
                _ if plus == minus => Some(0),
                (State::Defined(first, to), State::Defined(second, from)) if first == second => {
                    self.parts[first as usize].code.distance(from, to)
                }
                _ => None,
            };
            if let Some(distance) = distance {
                left.constant = left.constant.wrapping_add(distance);
                left.plus = None;
                left.minus = None;
            }
        }
        Ok(left)
    }

    fn subtract(&mut self, left: Value, right: Value) -> Result<Value, &'static str> {
        if right.count != 0 {
            return Err("a register cannot be subtracted");
        }
        let right = Value {
            constant: right.constant.wrapping_neg(),
            plus: right.minus,
            minus: right.plus,
            ..Value::default()
        };
        self.add(left, right)
    }

    fn unary(&mut self) -> Result<Value, &'static str> {
        match self.peek() {
            Some(b'-') => {
                self.at += 1;
                let value = self.unary()?;
                self.subtract(Value::default(), value)
            }
            Some(b'+') => {
                self.at += 1;
                self.unary()
            }
            Some(b'~') => {
                self.at += 1;
                let value = self.unary()?;
                if !value.is_constant() {
                    return Err(CONSTANT);
                }
                Ok(Value {
                    constant: !value.constant,
                    ..value
                })
            }
            Some(b'(') => {
                self.at += 1;
                let value = self.binary(0)?;
                self.expect(b')', "expected `)`")?;
                Ok(value)
            }
            Some(b'[') if self.syntax == Syntax::Intel => {
                self.at += 1;
                let value = self.binary(0)?;
                self.expect(b']', "expected `]`")?;
                Ok(value)
            }
            Some(b'\'') => {
                let mut rest = self.text[self.at + 1..].chars();
                let character = rest
                    .next()
                    .filter(char::is_ascii)
                    .ok_or("expected a character")?;
                self.at += 2;
                self.expect(b'\'', "expected `'`")?;
                Ok(Value {
                    constant: character as i64,
                    ..Value::default()
                })
            }
            Some(b'0'..=b'9') => self.number(),
            Some(b'%') if self.syntax == Syntax::Att => Err("a register cannot be used here"),
            _ => {
                let quoted = self.peek() == Some(b'"');
                let name = self.name()?;
                if name == "." {
                    let label = self.here();
                    let id = self.fresh(".".to_string(), true);
                    self.names[id as usize].state = State::Defined(self.current, label);
                    return Ok(Value {
                        plus: Some(id),
                        ..Value::default()
                    });
                }
                if self.syntax == Syntax::Intel && !quoted {
                    let lower = name.to_ascii_lowercase();
                    if let Some(&register) = REGISTERS.get(&lower) {
                        let term = Term {
                            register: Some(register),
                            scale: 1,
                            scaled: false,
                        };
                        return Ok(Value {
                            terms: [term, Term::default(), Term::default()],
                            count: 1,
                            ..Value::default()
                        });
                    }
                    if lower == "not" {
                        let value = self.unary()?;
                        if !value.is_constant() {
                            return Err(CONSTANT);
                        }
                        return Ok(Value {
                            constant: !value.constant,
                            ..value
                        });
                    }
                }
                let id = self.intern(&name);
                self.reference(id)
            }
        }
    }

    fn reference(&mut self, id: NameId) -> Result<Value, &'static str> {
        if let State::Constant(constant) = self.names[id as usize].state {
            return Ok(Value {
                constant,
                ..Value::default()
            });
        }
        let mut kind = None;
        if self.text.as_bytes().get(self.at) == Some(&b'@') {
            self.at += 1;
            let word = self.word().ok_or("expected a relocation name")?;
            let found = M::modifier(word).ok_or("this relocation is not supported")?;
            kind = Some(match found {
                RelocKind::GotLoad32 | RelocKind::ThreadGot32 if self.os == Os::Windows => {
                    RelocKind::Relative32
                }
                RelocKind::ThreadOffset32 if self.os == Os::Windows => RelocKind::Absolute32,
                found => found,
            });
        }
        Ok(Value {
            plus: Some(id),
            kind,
            ..Value::default()
        })
    }

    fn number(&mut self) -> Result<Value, &'static str> {
        let rest = &self.text[self.at..];
        let length = rest
            .bytes()
            .position(|byte| !byte.is_ascii_alphanumeric())
            .unwrap_or(rest.len());
        let word = &rest[..length];
        let digits = word.bytes().take_while(u8::is_ascii_digit).count();
        self.at += length;
        if length == digits + 1 && matches!(word.as_bytes()[digits], b'b' | b'f') {
            let number = word[..digits]
                .parse()
                .map_err(|_| "this label is too large")?;
            let count = self.counts.get(&number).copied().unwrap_or(0);
            let backward = word.ends_with('b');
            if backward && count == 0 {
                return Err("this label is not defined before this point");
            }
            let id = self.numbered(number, count + !backward as u32);
            return self.reference(id);
        }
        let lower = word.to_ascii_lowercase();
        let (digits, radix) = if let Some(digits) = lower.strip_prefix("0x") {
            (digits, 16)
        } else if let Some(digits) = lower
            .strip_suffix('h')
            .filter(|_| self.syntax == Syntax::Intel)
        {
            (digits, 16)
        } else if let Some(digits) = lower.strip_prefix("0b") {
            (digits, 2)
        } else if lower.len() > 1 && lower.starts_with('0') {
            (&lower[1..], 8)
        } else {
            (lower.as_str(), 10)
        };
        let constant = u64::from_str_radix(digits, radix)
            .map_err(|_| "this is not a valid 64-bit number")? as i64;
        Ok(Value {
            constant,
            ..Value::default()
        })
    }
}

impl Parser<'_, Assembler> {
    fn register(&mut self) -> Result<Register, &'static str> {
        if self.syntax == Syntax::Att {
            self.expect(b'%', "expected a register")?;
        }
        let word = self.word().ok_or("expected a register")?;
        let register = *REGISTERS
            .get(&word.to_ascii_lowercase())
            .ok_or("unknown register")?;
        if register == Register::Operand(Operand::Float(0)) && self.eat(b'(') {
            let number = self.constant()?;
            self.expect(b')', "expected `)`")?;
            if !(0..8).contains(&number) {
                return Err("unknown register");
            }
            return Ok(Register::Operand(Operand::Float(number as u8)));
        }
        Ok(register)
    }

    fn instruction(&mut self, mut mnemonic: String, mut extra: Extra) -> Result<(), &'static str> {
        loop {
            let prefix: &[u8] = match mnemonic.as_str() {
                "lock" => &[0xf0],
                "rep" | "repe" | "repz" | "xrelease" => &[0xf3],
                "repne" | "repnz" | "xacquire" | "bnd" => &[0xf2],
                "notrack" | "ds" => &[0x3e],
                "data16" => &[0x66],
                "addr32" => &[0x67],
                "rex64" => &[0x48],
                "es" => &[0x26],
                "cs" => &[0x2e],
                "ss" => &[0x36],
                "fs" => &[0x64],
                "gs" => &[0x65],
                _ => break,
            };
            if mnemonic == "lock" {
                extra.lock = true;
            } else {
                self.code().bytes.extend_from_slice(prefix);
            }
            if self.at_end() {
                if extra.lock {
                    self.code().bytes.push(0xf0);
                }
                return Ok(());
            }
            mnemonic = self
                .word()
                .ok_or("expected an instruction")?
                .to_ascii_lowercase();
        }

        let mut choices = self.choices(&mnemonic);
        let &(first, ..) = choices.first().ok_or("unknown instruction")?;
        let mut operands = Vec::with_capacity(5);
        while !self.at_end() {
            if self.peek() == Some(b'{') {
                self.decorations(&mut operands, &mut extra)?;
            } else {
                let operand = match self.syntax {
                    Syntax::Intel => self.intel_operand(first)?,
                    _ => self.att_operand(first)?,
                };
                operands.push(operand);
                self.decorations(&mut operands, &mut extra)?;
            }
            if !self.eat(b',') {
                break;
            }
        }
        if self.syntax == Syntax::Att && first != Inst::Enter {
            operands.reverse();
        }
        if self.syntax == Syntax::Att {
            let stacked = matches!(operands[..], [Operand::Float(1..), Operand::Float(0)]);
            for (inst, ..) in &mut choices {
                *inst = match *inst {
                    Inst::Fsub if stacked => Inst::Fsubr,
                    Inst::Fsubr if stacked => Inst::Fsub,
                    Inst::Fdiv if stacked => Inst::Fdivr,
                    Inst::Fdivr if stacked => Inst::Fdiv,
                    Inst::Fsubp => Inst::Fsubrp,
                    Inst::Fsubrp => Inst::Fsubp,
                    Inst::Fdivp => Inst::Fdivrp,
                    Inst::Fdivrp => Inst::Fdivp,
                    inst => inst,
                };
            }
        }
        if let (Syntax::Att, [Operand::Segment(_), Operand::Reg(_, width @ Width::Word)]) =
            (self.syntax, &mut operands[..])
        {
            *width = Width::Long;
            choices = vec![(Inst::Mov, None, None)];
        }
        if first == Inst::Int && operands == [Operand::Imm(3)] {
            operands.clear();
            choices = vec![(Inst::Int3, None, None)];
        }
        if first == Inst::Movabs {
            for operand in &mut operands {
                if let Operand::Address(address) = operand {
                    address.kind = RelocKind::Absolute64;
                }
            }
        }

        let count = operands.len();
        for (inst, bytes, immediate) in choices {
            operands.truncate(count);
            operands.extend(immediate.map(|value| Operand::Imm(value as i64)));
            let open = |operand: &Operand| matches!(operand, Operand::Mem(Mem { bytes: 0, .. }));
            let mut sizes: &[u8] = &[0, 1, 2, 4, 6, 8, 10, 16, 32, 64];
            if let Some(bytes) = &bytes {
                let general =
                    |operand: &&Operand| matches!(operand, Operand::Reg(..) | Operand::High(_));
                let sized = operands
                    .iter()
                    .filter(general)
                    .any(|operand| match *operand {
                        Operand::Reg(_, width) => width as u8 == *bytes,
                        _ => *bytes == 1,
                    });
                if operands.iter().any(|operand| general(&operand))
                    && !sized
                    && !operands.iter().any(open)
                {
                    continue;
                }
                let given = std::slice::from_ref(bytes);
                if !sized || Assembler::accepts(inst, &resize(&operands, *bytes), extra) {
                    sizes = given;
                }
            }
            if operands.iter().any(open) {
                let preferred = match inst {
                    Inst::Push | Inst::Pop | Inst::Call | Inst::Jmp => 8,
                    Inst::Lcall => 6,
                    Inst::Ljmp if self.syntax == Syntax::Att => 6,
                    Inst::Ljmp => 10,
                    _ => 0,
                };
                let fits =
                    |&&bytes: &&u8| Assembler::accepts(inst, &resize(&operands, bytes), extra);
                let mut fitting = sizes.iter().filter(fits);
                let Some(&found) = fitting.next() else {
                    continue;
                };
                let found = match fitting.next() {
                    Some(_) if found != 0 && preferred == 0 => {
                        return Err("the size of this memory operand is ambiguous");
                    }
                    Some(_) if found != 0 => preferred,
                    _ => found,
                };
                operands = resize(&operands, found);
            } else if !Assembler::accepts(inst, &operands, extra) {
                continue;
            }
            return self
                .code()
                .emit_with(inst, &operands, extra)
                .map_err(|error| error.message);
        }
        Err("no form of this instruction takes these operands")
    }

    fn choices(&self, mnemonic: &str) -> Vec<(Inst, Option<u8>, Option<u8>)> {
        let mut choices = Vec::new();
        if let Some(&(inst, immediate)) = MNEMONICS.get(mnemonic) {
            choices.push((inst, None, immediate));
        }
        if self.syntax == Syntax::Intel || mnemonic.len() < 3 {
            return choices;
        }
        let size = |letter: u8| match letter {
            b'b' => Some(1),
            b'w' => Some(2),
            b'l' => Some(4),
            b'q' => Some(8),
            _ => None,
        };
        let bytes = mnemonic.as_bytes();
        let (stem, last) = (&mnemonic[..mnemonic.len() - 1], bytes[bytes.len() - 1]);
        if let [b'm', b'o', b'v', sign @ (b's' | b'z'), from, to @ ..] = bytes
            && let Some(from) = size(*from)
            && to.len() <= 1
            && to
                .first()
                .is_none_or(|&to| size(to).is_some_and(|to| to > from))
        {
            let inst = match (sign, from) {
                (b's', 4) => Inst::Movsxd,
                (b's', _) => Inst::Movsx,
                _ => Inst::Movzx,
            };
            if !to.is_empty() || from < 4 {
                choices.push((inst, Some(from), None));
            }
        }
        if let Some(string) = match mnemonic {
            "movsl" => Some(Inst::Movsd),
            "cmpsl" => Some(Inst::Cmpsd),
            "stosl" => Some(Inst::Stosd),
            "lodsl" => Some(Inst::Lodsd),
            "scasl" => Some(Inst::Scasd),
            "insl" => Some(Inst::Insd),
            "outsl" => Some(Inst::Outsd),
            _ => None,
        } {
            choices.push((string, None, None));
        }
        let (stem, bytes) = match last {
            b'l' if mnemonic.starts_with('f')
                && stem.ends_with('l')
                && MNEMONICS.contains_key(&stem[..stem.len() - 1]) =>
            {
                (&stem[..stem.len() - 1], Some(8))
            }
            b's' if mnemonic.starts_with("fi") => (stem, Some(2)),
            b'l' if mnemonic.starts_with('f') && !mnemonic.starts_with("fi") => (stem, Some(8)),
            b's' if mnemonic.starts_with('f') => (stem, Some(4)),
            b't' if mnemonic.starts_with('f') => (stem, Some(10)),
            b'x' => (stem, Some(16)),
            b'y' => (stem, Some(32)),
            b'z' => (stem, Some(64)),
            _ => (stem, size(last)),
        };
        if let (Some(&(inst, immediate)), Some(_)) = (MNEMONICS.get(stem), bytes) {
            let bytes = match (inst, bytes) {
                (Inst::Ljmp | Inst::Lcall, Some(2)) => Some(4),
                (Inst::Ljmp | Inst::Lcall, Some(4)) => Some(6),
                (Inst::Ljmp | Inst::Lcall, Some(8)) => Some(10),
                _ => bytes,
            };
            choices.push((inst, bytes, immediate));
        }
        choices
    }

    fn decorations(
        &mut self,
        operands: &mut [Operand],
        extra: &mut Extra,
    ) -> Result<(), &'static str> {
        while self.eat(b'{') {
            if self.peek() == Some(b'1') {
                self.at += 1;
                let to = self
                    .word()
                    .and_then(|word| word.strip_prefix("to"))
                    .ok_or("expected a broadcast")?;
                let count = to.parse().map_err(|_| "expected a broadcast")?;
                let Some(Operand::Mem(mem)) = operands.last_mut() else {
                    return Err("only a memory operand can be broadcast");
                };
                mem.broadcast = count;
                self.expect(b'}', "expected `}`")?;
                continue;
            }
            if self.syntax == Syntax::Att {
                self.eat(b'%');
            }
            let word = self
                .word()
                .ok_or("expected a mask or a rounding mode")?
                .to_ascii_lowercase();
            if let Some(Register::Operand(Operand::Mask(Mask(mask)))) = REGISTERS.get(&word) {
                extra.mask = *mask;
            } else if word == "z" {
                extra.zero = true;
            } else {
                extra.rounding = match word.as_str() {
                    "sae" => Rounding::Suppress,
                    "rn" => Rounding::Nearest,
                    "rd" => Rounding::Down,
                    "ru" => Rounding::Up,
                    "rz" => Rounding::Zero,
                    _ => return Err("unknown mask or rounding mode"),
                };
                if word != "sae" && !(self.eat(b'-') && self.word() == Some("sae")) {
                    return Err("unknown mask or rounding mode");
                }
            }
            self.expect(b'}', "expected `}`")?;
        }
        Ok(())
    }

    fn intel_operand(&mut self, inst: Inst) -> Result<Operand, &'static str> {
        let start = self.at;
        let mut bytes = None;
        let mut segment = None;
        while let Some(word) = self.word() {
            let word = word.to_ascii_lowercase();
            let size = match word.as_str() {
                "byte" => 1,
                "word" => 2,
                "dword" => 4,
                "fword" => 6,
                "qword" | "mmword" => 8,
                "tbyte" | "xword" => 10,
                "xmmword" => 16,
                "ymmword" => 32,
                "zmmword" => 64,
                "short" | "near" if inst.is_branch() => continue,
                "offset" => {
                    let value = self.expression()?;
                    return self.immediate(value);
                }
                _ => {
                    self.at -= word.len();
                    if let Some(Register::Operand(operand)) = REGISTERS.get(&word) {
                        let after = self.at;
                        let Register::Operand(exact) = self.register()? else {
                            return Ok(*operand);
                        };
                        if let Operand::Segment(found) = exact
                            && self.eat(b':')
                        {
                            segment = Some(found);
                            break;
                        }
                        if self.at_end() || matches!(self.peek(), Some(b',' | b'{')) {
                            return Ok(exact);
                        }
                        self.at = after;
                    }
                    break;
                }
            };
            let after = self.at;
            if !self
                .word()
                .is_some_and(|word| word.eq_ignore_ascii_case("ptr"))
            {
                self.at = after;
                if self.at_end() || self.peek() == Some(b',') {
                    self.at = start;
                    break;
                }
            }
            bytes = Some(size);
        }

        let mut bracket = false;
        let mut value = Value::default();
        loop {
            bracket |= self.peek() == Some(b'[');
            let next = self.binary(0)?;
            value = self.add(value, next)?;
            if self.peek() != Some(b'[') {
                break;
            }
        }
        let memory = bracket || bytes.is_some() || segment.is_some();
        if !memory && value.count == 0 {
            if value.plus.is_none() && value.minus.is_none() {
                return Ok(Operand::Imm(value.constant));
            }
            if inst.is_branch() {
                return self.branch(value);
            }
        }
        if !memory && value.count != 0 && value.plus.is_none() {
            return Err("a register cannot be used in this expression");
        }
        self.memory(value, segment, bytes.unwrap_or(0))
    }

    fn att_operand(&mut self, inst: Inst) -> Result<Operand, &'static str> {
        let indirect = self.eat(b'*');
        if self.eat(b'$') {
            let value = self.expression()?;
            return self.immediate(value);
        }
        let mut segment = None;
        if self.peek() == Some(b'%') {
            let Register::Operand(operand) = self.register()? else {
                return Err("this register cannot be an operand");
            };
            match operand {
                Operand::Segment(found) if self.eat(b':') => segment = Some(found),
                operand => return Ok(operand),
            }
        }
        let mut value = Value::default();
        let mut registers = false;
        if self.peek() == Some(b'(') {
            let before = self.at;
            self.at += 1;
            registers = matches!(self.peek(), Some(b'%' | b','));
            self.at = before;
        }
        if !registers {
            value = self.expression()?;
        }
        if self.eat(b'(') {
            if self.peek() != Some(b',') {
                value.terms[0] = Term {
                    register: Some(self.register()?),
                    scale: 1,
                    scaled: false,
                };
                value.count = 1;
            }
            if self.eat(b',') {
                let register = Some(self.register()?);
                let scale = if self.eat(b',') { self.constant()? } else { 1 };
                value.terms[value.count] = Term {
                    register,
                    scale,
                    scaled: true,
                };
                value.count += 1;
            }
            self.expect(b')', "expected `)`")?;
        } else if inst.is_branch() && !indirect {
            return self.branch(value);
        }
        self.memory(value, segment, 0)
    }

    fn branch(&mut self, value: Value) -> Result<Operand, &'static str> {
        let Value {
            plus: Some(name),
            minus: None,
            count: 0,
            constant,
            kind,
            ..
        } = value
        else {
            return Err("a jump needs a label or a symbol");
        };
        if !matches!(kind, None | Some(RelocKind::Call32)) {
            return Err("this relocation does not work on a jump");
        }
        let target = Target::Label(self.label_for(name));
        Ok(Operand::Address(Address {
            target,
            addend: constant,
            kind: RelocKind::Call32,
        }))
    }

    fn immediate(&mut self, value: Value) -> Result<Operand, &'static str> {
        match value {
            Value {
                count: 0,
                plus: None,
                minus: None,
                constant,
                ..
            } => Ok(Operand::Imm(constant)),
            Value {
                count: 0,
                plus: Some(name),
                minus: None,
                constant,
                kind,
                ..
            } => {
                let target = Target::Symbol(self.symbol(name));
                let kind = kind.unwrap_or(RelocKind::Absolute32);
                Ok(Operand::Address(Address {
                    target,
                    addend: constant,
                    kind,
                }))
            }
            _ => Err(CONSTANT),
        }
    }

    fn memory(
        &mut self,
        value: Value,
        segment: Option<Segment>,
        bytes: u8,
    ) -> Result<Operand, &'static str> {
        let mut mem = Mem {
            disp: value.constant,
            segment,
            bytes,
            ..Mem::EMPTY
        };
        let mut plain = [None; 2];
        let mut count = 0;
        for term in &value.terms[..value.count] {
            let register = term.register.ok_or("expected a register")?;
            let reg = match register {
                Register::Rip | Register::Eip if term.scale == 1 && mem.base.is_none() => {
                    mem.base = Some(Base::Rip);
                    mem.narrow = register == Register::Eip;
                    continue;
                }
                Register::Riz => continue,
                Register::Operand(Operand::Vector(number, length)) if mem.index.is_none() => {
                    mem.index = Some(Index::Vector(number, length));
                    mem.scale = u8::try_from(term.scale).unwrap_or(0);
                    continue;
                }
                Register::Operand(Operand::Reg(reg, width @ (Width::Long | Width::Quad))) => {
                    if count > 0 && mem.narrow != (width == Width::Long) {
                        return Err("the registers of an address must have the same size");
                    }
                    mem.narrow = width == Width::Long;
                    count += 1;
                    reg
                }
                _ => return Err("this register cannot be used in an address"),
            };
            if term.scaled {
                if mem.index.is_some() {
                    return Err("an address can only have one scaled register");
                }
                mem.index = Some(Index::Reg(reg));
                mem.scale = u8::try_from(term.scale).unwrap_or(0);
            } else {
                let slot = plain.iter_mut().find(|slot| slot.is_none());
                *slot.ok_or("this address has too many registers")? = Some(reg);
            }
        }
        match plain {
            [Some(first), Some(second)] => {
                if mem.index.is_some() || mem.base.is_some() {
                    return Err("this address has too many registers");
                }
                let (base, index) = if second == Reg::Rsp {
                    (second, first)
                } else {
                    (first, second)
                };
                mem.base = Some(Base::Reg(base));
                mem.index = Some(Index::Reg(index));
            }
            [Some(only), None] => {
                if mem.base.is_some() {
                    return Err("rip cannot be combined with another register");
                }
                mem.base = Some(Base::Reg(only));
                if mem.index == Some(Index::Reg(Reg::Rsp)) && mem.scale == 1 {
                    mem.base = Some(Base::Reg(Reg::Rsp));
                    mem.index = Some(Index::Reg(only));
                }
            }
            _ => {}
        }
        if value.minus.is_some() {
            return Err(CONSTANT);
        }
        if let Some(name) = value.plus {
            let default = if mem.base == Some(Base::Rip) {
                RelocKind::Relative32
            } else {
                RelocKind::Absolute32
            };
            let kind = value.kind.unwrap_or(default);
            let target = if kind == RelocKind::Relative32 {
                Target::Label(self.label_for(name))
            } else {
                Target::Symbol(self.symbol(name))
            };
            mem.address = Some(Address {
                target,
                addend: value.constant,
                kind,
            });
            mem.disp = 0;
        }
        Ok(Operand::Mem(mem))
    }
}

impl<M: Machine> Parser<'_, M> {
    pub fn directive(&mut self, name: &str) -> Result<(), &'static str> {
        if M::directive(self, name)? {
            return Ok(());
        }
        if let Some(rest) = name.strip_prefix(".cfi_") {
            return self.cfi(rest);
        }
        if let Some(rest) = name.strip_prefix(".seh_") {
            return self.seh(rest);
        }
        match name {
            ".intel_syntax" | ".att_syntax" if self.syntax != Syntax::Arm64 => {
                self.syntax = if name == ".att_syntax" {
                    Syntax::Att
                } else {
                    Syntax::Intel
                };
                let expected = if name == ".att_syntax" {
                    "prefix"
                } else {
                    "noprefix"
                };
                if !self.at_end() && self.word() != Some(expected) {
                    return Err("this syntax variant is not supported");
                }
            }
            ".text" | ".data" | ".bss" => {
                let (mac, kind) = match name {
                    ".text" => ("__TEXT,__text", SectionKind::Code),
                    ".data" => ("__DATA,__data", SectionKind::Data),
                    _ => ("__DATA,__bss", SectionKind::Zeroed),
                };
                self.section(
                    if self.os == Os::MacOs { mac } else { name },
                    kind,
                    None,
                    false,
                );
            }
            ".section" => self.section_directive()?,
            ".pushsection" => {
                self.stack.push((self.current, self.previous));
                self.section_directive()?;
            }
            ".popsection" => {
                (self.current, self.previous) = self
                    .stack
                    .pop()
                    .ok_or("there is no section to go back to")?;
            }
            ".previous" => std::mem::swap(&mut self.current, &mut self.previous),
            ".globl" | ".global" | ".weak" | ".hidden" | ".private_extern" | ".local"
            | ".weak_definition" | ".weak_reference" | ".protected" | ".internal"
            | ".no_dead_strip" => loop {
                let symbol = self.name()?;
                let id = self.intern(&symbol);
                let linkage = &mut self.names[id as usize].linkage;
                *linkage = match (name, *linkage) {
                    (".globl" | ".global" | ".protected", None) => Some(Linkage::Global),
                    (".weak" | ".weak_definition" | ".weak_reference", _) => Some(Linkage::Weak),
                    (".hidden" | ".private_extern" | ".internal", None | Some(Linkage::Global)) => {
                        Some(Linkage::Hidden)
                    }
                    (".local", _) => Some(Linkage::Local),
                    (_, linkage) => linkage,
                };
                if !self.eat(b',') {
                    break;
                }
            },
            ".set" | ".equ" | ".equiv" => {
                let symbol = self.name()?;
                self.expect(b',', "expected `,`")?;
                self.set(&symbol)?;
            }
            ".type" => {
                let symbol = self.name()?;
                self.eat(b',');
                let _ = self.eat(b'@') || self.eat(b'%');
                let kind = if self.peek() == Some(b'"') {
                    String::from_utf8_lossy(&self.string()?).into_owned()
                } else {
                    self.word().ok_or("expected a symbol type")?.to_string()
                };
                let id = self.intern(&symbol);
                self.names[id as usize].kind = match kind.to_ascii_lowercase().as_str() {
                    "function" | "stt_func" => Some(SymbolKind::Function),
                    "object" | "stt_object" => Some(SymbolKind::Data),
                    "tls_object" | "stt_tls" => Some(SymbolKind::Thread),
                    "notype" | "stt_notype" => None,
                    _ => return Err("this symbol type is not supported"),
                };
            }
            ".size" => {
                let symbol = self.name()?;
                self.expect(b',', "expected `,`")?;
                let value = self.expression()?;
                let id = self.intern(&symbol);
                self.names[id as usize].size = Some(value);
            }
            ".def" => {
                let symbol = self.name()?;
                let id = self.intern(&symbol);
                loop {
                    self.skip_separators();
                    match self.word() {
                        Some(".scl") => {
                            if self.constant()? == 2 {
                                self.names[id as usize]
                                    .linkage
                                    .get_or_insert(Linkage::Global);
                            }
                        }
                        Some(".type") => {
                            if self.constant()? >> 4 == 2 {
                                self.names[id as usize].kind = Some(SymbolKind::Function);
                            }
                        }
                        Some(".endef") => break,
                        _ => return Err("expected .scl, .type or .endef"),
                    }
                }
            }
            ".p2align" | ".balign" | ".align" => {
                let value = self.constant()?;
                let to = if name == ".p2align" || name == ".align" && self.os == Os::MacOs {
                    1i64.checked_shl(value as u32).unwrap_or(0)
                } else {
                    value.max(1)
                };
                if !(1..=1 << 28).contains(&to) || to & (to - 1) != 0 {
                    return Err("the alignment must be a power of two");
                }
                let mut fill = None;
                let mut most = u32::MAX;
                if self.eat(b',') {
                    if self.peek() != Some(b',') {
                        fill = Some(self.constant()? as u8);
                    }
                    if self.eat(b',') {
                        most = u32::try_from(self.constant()?)
                            .map_err(|_| "this limit is too large")?;
                    }
                }
                let part = &mut self.parts[self.current as usize];
                if part.kind != SectionKind::Code {
                    fill = fill.or(Some(0));
                }
                part.align = part.align.max(to as u32);
                part.code
                    .align(to as u32, fill, if most == 0 { u32::MAX } else { most });
            }
            ".byte" | ".2byte" | ".short" | ".word" | ".hword" | ".value" | ".long" | ".4byte"
            | ".int" | ".quad" | ".8byte" | ".rva" | ".secrel32" | ".secidx" => {
                let (bytes, kind) = match name {
                    ".byte" => (1, None),
                    ".long" | ".4byte" | ".int" => (4, None),
                    ".quad" | ".8byte" => (8, None),
                    ".rva" => (4, Some(RelocKind::Image32)),
                    ".secrel32" => (4, Some(RelocKind::SectionOffset32)),
                    ".secidx" => (2, Some(RelocKind::Section16)),
                    _ => (2, None),
                };
                while !self.at_end() {
                    let mut value = self.expression()?;
                    value.kind = value.kind.or(kind);
                    let Value {
                        constant,
                        plus,
                        minus,
                        kind,
                        count: 0,
                        ..
                    } = value
                    else {
                        return Err("a register cannot be used here");
                    };
                    match (plus, minus) {
                        (None, None) => {
                            let bits = bytes as u32 * 8;
                            if bits < 64 && (constant >= 1 << bits || constant < -(1 << (bits - 1)))
                            {
                                return Err("this value does not fit");
                            }
                            self.code()
                                .bytes()
                                .extend_from_slice(&constant.to_le_bytes()[..bytes as usize]);
                        }
                        (Some(name), None) => {
                            let kind = match (kind, bytes) {
                                (Some(RelocKind::Section16), 2) => RelocKind::Section16,
                                (Some(RelocKind::Section16) | None, 4) => RelocKind::Absolute32,
                                (Some(kind), 4) => kind,
                                (None, 8) => RelocKind::Absolute64,
                                _ => return Err("no relocation has this size"),
                            };
                            let target = Target::Symbol(self.symbol(name));
                            self.code().address(
                                Address {
                                    target,
                                    addend: constant,
                                    kind,
                                },
                                bytes,
                            );
                        }
                        (Some(plus), Some(minus)) if kind.is_none() => {
                            let place = |state: State, section: SectionId| match state {
                                State::Defined(found, label) if found == section => Some(label),
                                _ => None,
                            };
                            let to = place(self.names[plus as usize].state, self.current);
                            let from = place(self.names[minus as usize].state, self.current);
                            let to = to.unwrap_or_else(|| self.label_for(plus));
                            let from = from.unwrap_or_else(|| self.label_for(minus));
                            self.code().difference(to, from, constant, bytes);
                        }
                        _ => return Err("this difference is not supported"),
                    }
                    if !self.eat(b',') {
                        break;
                    }
                }
            }
            ".ascii" | ".asciz" | ".string" => {
                while !self.at_end() {
                    let string = self.string()?;
                    self.code().bytes().extend_from_slice(&string);
                    if name != ".ascii" {
                        self.code().bytes().push(0);
                    }
                    if !self.eat(b',') {
                        break;
                    }
                }
            }
            ".zero" | ".skip" | ".space" | ".fill" => {
                let count =
                    usize::try_from(self.constant()?).map_err(|_| "this size is negative")?;
                let second = if self.eat(b',') {
                    Some(self.constant()?)
                } else {
                    None
                };
                let third = if name == ".fill" && self.eat(b',') {
                    self.constant()?
                } else {
                    0
                };
                let (size, fill) = if name == ".fill" {
                    (second.unwrap_or(1), third)
                } else {
                    (1, second.unwrap_or(0))
                };
                if !(0..=8).contains(&size) || count.saturating_mul(size as usize) > 1 << 30 {
                    return Err("this size is too large");
                }
                let mut unit = fill.to_le_bytes();
                unit[4..].fill(0);
                for _ in 0..count {
                    self.code()
                        .bytes()
                        .extend_from_slice(&unit[..size as usize]);
                }
            }
            ".if" | ".ifne" | ".ifeq" | ".ifdef" | ".ifndef" => {
                let holds = if name.ends_with("def") {
                    let symbol = self.name()?;
                    let defined = self.ids.get(&symbol).is_some_and(|&id| {
                        !matches!(self.names[id as usize].state, State::Undefined)
                    });
                    defined == (name == ".ifdef")
                } else {
                    (self.constant()? == 0) == (name == ".ifeq")
                };
                self.conditions += 1;
                if !holds {
                    self.skip_branch(true)?;
                }
            }
            ".else" | ".elseif" if self.conditions > 0 => self.skip_branch(false)?,
            ".endif" if self.conditions > 0 => self.conditions -= 1,
            ".code64" | ".addrsig" | ".subsections_via_symbols" => {}
            ".ident" | ".file" | ".loc" | ".addrsig_sym" | ".build_version" => {
                while !self.at_end() {
                    if self.peek() == Some(b'"') {
                        self.string()?;
                    } else {
                        self.at += 1;
                    }
                }
            }
            _ => return Err("this directive is not supported"),
        }
        Ok(())
    }

    fn skip_branch(&mut self, stop_at_else: bool) -> Result<(), &'static str> {
        let mut depth = 0;
        loop {
            while !self.at_end() {
                if self.peek() == Some(b'"') {
                    self.string()?;
                } else {
                    self.at += 1;
                }
            }
            if self.peek().is_none() {
                return Err("this condition is never closed");
            }
            self.at += 1;
            match self.word().unwrap_or_default() {
                ".endif" if depth == 0 => {
                    self.conditions -= 1;
                    return Ok(());
                }
                ".endif" => depth -= 1,
                ".else" if depth == 0 && stop_at_else => return Ok(()),
                ".elseif" if depth == 0 && stop_at_else => {
                    if self.constant()? != 0 {
                        return Ok(());
                    }
                }
                word if word.starts_with(".if") => depth += 1,
                _ => {}
            }
        }
    }

    fn section_directive(&mut self) -> Result<(), &'static str> {
        let mut name = String::from_utf8(if self.peek() == Some(b'"') {
            self.string()?
        } else {
            self.peek();
            let rest = &self.text[self.at..];
            let end = rest
                .find([',', ' ', '\t', '\r', '\n', ';', '#'])
                .unwrap_or(rest.len());
            self.at += end;
            rest.as_bytes()[..end].to_vec()
        })
        .map_err(|_| "this name is not valid UTF-8")?;
        if name.is_empty() {
            return Err("expected a section name");
        }
        if self.os == Os::MacOs {
            self.expect(b',', "expected a segment and a section name")?;
            let section = self.word().ok_or("expected a section name")?;
            name = format!("{name},{section}");
            let mut kind = match (name.as_str(), section) {
                ("__TEXT,__text", _) => SectionKind::Code,
                (_, "__thread_bss") => SectionKind::ThreadZeroed,
                (_, "__thread_data" | "__thread_vars") => SectionKind::ThreadData,
                (_, "__bss" | "__common") => SectionKind::Zeroed,
                (_, "__const") if name.starts_with("__DATA") => SectionKind::ReadOnlyWithRelocs,
                _ if name.starts_with("__TEXT") => SectionKind::ReadOnly,
                _ if name.starts_with("__DWARF") => SectionKind::Debug,
                _ => SectionKind::Data,
            };
            while self.eat(b',') {
                loop {
                    match self.word().unwrap_or_default() {
                        "pure_instructions" => kind = SectionKind::Code,
                        "zerofill" => kind = SectionKind::Zeroed,
                        "" => return Err("expected a section attribute"),
                        _ => {}
                    }
                    if !self.eat(b'+') {
                        break;
                    }
                }
            }
            self.section(&name, kind, None, false);
            return Ok(());
        }

        let is = |base: &str| {
            name.strip_prefix(base)
                .is_some_and(|rest| rest.is_empty() || rest.starts_with(['.', '$']))
        };
        let mut kind = if is(".text") || is(".init") || is(".fini") {
            SectionKind::Code
        } else if is(".data.rel.ro")
            || is(".init_array")
            || is(".fini_array")
            || is(".ctors")
            || is(".dtors")
        {
            SectionKind::ReadOnlyWithRelocs
        } else if is(".data") {
            SectionKind::Data
        } else if is(".bss") {
            SectionKind::Zeroed
        } else if is(".tdata") || is(".tls") {
            SectionKind::ThreadData
        } else if is(".tbss") {
            SectionKind::ThreadZeroed
        } else if name.starts_with(".debug") {
            SectionKind::Debug
        } else if is(".eh_frame") || is(".pdata") || is(".xdata") {
            SectionKind::Unwind
        } else if is(".drectve") || is(".comment") || name.starts_with(".note") {
            SectionKind::LinkerInfo
        } else if is(".rodata") || is(".rdata") || self.os == Os::Linux {
            SectionKind::ReadOnly
        } else {
            SectionKind::Data
        };
        let named = kind;
        let mut group = None;
        if self.eat(b',') {
            let flags = String::from_utf8_lossy(&self.string()?).into_owned();
            let has = |flag| flags.contains(flag);
            let special = matches!(
                kind,
                SectionKind::Unwind | SectionKind::Debug | SectionKind::LinkerInfo
            );
            if self.os == Os::Windows {
                if !special && kind != SectionKind::ThreadData {
                    kind = if has('x') {
                        SectionKind::Code
                    } else if has('b') {
                        SectionKind::Zeroed
                    } else if has('w') || has('d') && !has('r') {
                        SectionKind::Data
                    } else if kind == SectionKind::ReadOnlyWithRelocs {
                        kind
                    } else {
                        SectionKind::ReadOnly
                    };
                }
                if self.eat(b',') {
                    let selection = self.word().ok_or("expected a COMDAT selection")?;
                    self.expect(b',', "expected `,`")?;
                    let symbol = self.name()?;
                    let id = self.intern(&symbol);
                    group = Some(match (selection, self.names[id as usize].state) {
                        ("associative", State::Defined(section, _)) => Group::With(section),
                        ("associative", _) => {
                            return Err("the associated symbol is not defined yet");
                        }
                        ("discard", _) => Group::Any(self.symbol(id)),
                        _ => return Err("this COMDAT selection is not supported"),
                    });
                }
            } else {
                if !special {
                    kind = match (has('x'), has('T'), has('w')) {
                        (true, ..) => SectionKind::Code,
                        (_, true, _) => SectionKind::ThreadData,
                        (.., true) if named == SectionKind::ReadOnlyWithRelocs => named,
                        (.., true) => SectionKind::Data,
                        _ if has('a') => SectionKind::ReadOnly,
                        _ => SectionKind::LinkerInfo,
                    };
                }
                if self.eat(b',') {
                    let _ = self.eat(b'@') || self.eat(b'%');
                    let word = if self.peek() == Some(b'"') {
                        String::from_utf8_lossy(&self.string()?).into_owned()
                    } else {
                        self.word().ok_or("expected a section type")?.to_string()
                    };
                    kind = match (word.as_str(), kind) {
                        ("nobits", SectionKind::ThreadData) => SectionKind::ThreadZeroed,
                        ("nobits", _) => SectionKind::Zeroed,
                        (
                            "progbits" | "note" | "init_array" | "fini_array" | "preinit_array"
                            | "unwind",
                            kind,
                        ) => kind,
                        _ => return Err("this section type is not supported"),
                    };
                    if has('M') {
                        self.expect(b',', "expected an entry size")?;
                        self.constant()?;
                    }
                    if has('o') {
                        self.expect(b',', "expected a linked symbol")?;
                        let symbol = self.name()?;
                        let id = self.intern(&symbol);
                        let State::Defined(section, _) = self.names[id as usize].state else {
                            return Err("the linked symbol is not defined yet");
                        };
                        group = Some(Group::With(section));
                    }
                    if has('G') {
                        self.expect(b',', "expected a group name")?;
                        let symbol = self.name()?;
                        let id = self.intern(&symbol);
                        group = Some(Group::Any(self.symbol(id)));
                        if self.eat(b',') && self.word() != Some("comdat") {
                            return Err("expected `comdat`");
                        }
                    }
                }
            }
        }
        self.section(&name, kind, group, false);
        Ok(())
    }

    fn cfi(&mut self, name: &str) -> Result<(), &'static str> {
        let what = match name {
            "startproc" => Directive::Start {
                simple: !self.at_end() && self.word() == Some("simple"),
            },
            "endproc" => Directive::End,
            "sections" => {
                let mut sections = Vec::new();
                loop {
                    sections.push(self.name()?);
                    if !self.eat(b',') {
                        break;
                    }
                }
                Directive::Sections(sections)
            }
            "personality" | "lsda" => {
                let encoding = self.constant()? as u8;
                let mut symbol = None;
                if encoding != 0xff {
                    self.expect(b',', "expected `,`")?;
                    let name = self.name()?;
                    let id = self.intern(&name);
                    symbol = Some(self.symbol(id));
                }
                if name == "lsda" {
                    Directive::Lsda { encoding, symbol }
                } else {
                    Directive::Personality { encoding, symbol }
                }
            }
            "def_cfa" | "offset" | "rel_offset" | "val_offset" => {
                let register = M::dwarf_register(self)?;
                self.expect(b',', "expected `,`")?;
                let offset = self.constant()?;
                match name {
                    "def_cfa" => Directive::DefCfa(register, offset),
                    "offset" => Directive::Offset(register, offset),
                    "rel_offset" => Directive::RelOffset(register, offset),
                    _ => Directive::ValOffset(register, offset),
                }
            }
            "register" => {
                let register = M::dwarf_register(self)?;
                self.expect(b',', "expected `,`")?;
                Directive::Register(register, M::dwarf_register(self)?)
            }
            "def_cfa_register" => Directive::DefCfaRegister(M::dwarf_register(self)?),
            "restore" => Directive::Restore(M::dwarf_register(self)?),
            "undefined" => Directive::Undefined(M::dwarf_register(self)?),
            "same_value" => Directive::SameValue(M::dwarf_register(self)?),
            "return_column" => Directive::ReturnColumn(M::dwarf_register(self)?),
            "def_cfa_offset" => Directive::DefCfaOffset(self.constant()?),
            "adjust_cfa_offset" => Directive::AdjustCfaOffset(self.constant()?),
            "remember_state" => Directive::RememberState,
            "restore_state" => Directive::RestoreState,
            "signal_frame" => Directive::SignalFrame,
            "escape" => {
                let mut bytes = Vec::new();
                loop {
                    bytes.push(self.constant()? as u8);
                    if !self.eat(b',') {
                        break;
                    }
                }
                Directive::Escape(bytes)
            }
            _ => M::cfi(self, name)?,
        };
        let label = self.here();
        self.unwind.push((self.current, label, what));
        Ok(())
    }

    fn seh(&mut self, name: &str) -> Result<(), &'static str> {
        let what = match name {
            "proc" => {
                let name = self.name()?;
                let id = self.intern(&name);
                Directive::SehStart(self.symbol(id))
            }
            "endproc" => Directive::SehEnd,
            "endfunclet" => Directive::SehEndFunclet,
            "startchained" => Directive::SehStartChained,
            "endchained" => Directive::SehEndChained,
            "endprologue" => Directive::SehEndPrologue,
            "startepilogue" => Directive::SehStartEpilogue,
            "endepilogue" => Directive::SehEndEpilogue,
            "handlerdata" => {
                let group = self.parts[self.current as usize]
                    .group
                    .map(|_| Group::With(self.current));
                self.section(".xdata", SectionKind::Unwind, group, group.is_some());
                Directive::SehHandlerData
            }
            "stackalloc" => Directive::SehAlloc(self.constant()?),
            "handler" => {
                let name = self.name()?;
                let id = self.intern(&name);
                let symbol = self.symbol(id);
                let (mut unwind, mut except) = (false, false);
                while self.eat(b',') {
                    self.eat(b'@');
                    match self.word() {
                        Some("unwind") => unwind = true,
                        Some("except") => except = true,
                        _ => return Err("expected `@unwind` or `@except`"),
                    }
                }
                Directive::SehHandler {
                    symbol,
                    unwind,
                    except,
                }
            }
            _ => M::seh(self, name)?,
        };
        let label = self.here();
        self.unwind.push((self.current, label, what));
        Ok(())
    }

    fn finish(mut self) -> Result<Assembly, Error> {
        if self.conditions > 0 {
            return Err(Error {
                at: self.start as u32,
                message: "this condition is never closed",
            });
        }
        for id in 0..self.names.len() as NameId {
            let name = &self.names[id as usize];
            let numbered = name.text.contains('\u{1}');
            let used = name.symbol.is_some() || !name.uses.is_empty();
            if numbered && used && matches!(name.state, State::Undefined) {
                return Err(Error {
                    at: name.at,
                    message: "this label is never defined",
                });
            }
            let mut end = name.state;
            while let State::Alias(next, _) = end {
                end = self.names[next as usize].state;
            }
            if matches!(end, State::Constant(_)) && (name.linkage.is_some() || used) {
                return Err(Error {
                    at: name.at,
                    message: "a constant cannot be used as a symbol",
                });
            }
            if matches!((name.state, end), (State::Alias(..), State::Undefined)) {
                return Err(Error {
                    at: name.at,
                    message: "the target of this alias is not defined",
                });
            }
            let kept = match name.state {
                State::Constant(_) => false,
                State::Undefined => !matches!(name.linkage, None | Some(Linkage::Local)),
                _ => !name.local,
            };
            for (section, atom, label) in std::mem::take(&mut self.names[id as usize].uses) {
                let name = &self.names[id as usize];
                let mut state = name.state;
                let mut target = id;
                while let State::Alias(next, 0) = state {
                    target = next;
                    state = self.names[next as usize].state;
                }
                let shared = match (self.os, name.linkage) {
                    (Os::MacOs, _) if self.syntax == Syntax::Arm64 => {
                        !self.names[target as usize].local && atom != target
                    }
                    (Os::Windows, _) if self.syntax == Syntax::Arm64 => {
                        name.kind == Some(SymbolKind::Function)
                    }
                    (_, Some(Linkage::Weak)) => true,
                    (Os::Linux, linkage) => !matches!(linkage, None | Some(Linkage::Local)),
                    (Os::MacOs, _) => !name.local,
                    (Os::Windows, _) => name.kind == Some(SymbolKind::Function),
                };
                match state {
                    State::Defined(found, place) if found == section && !shared => {
                        self.parts[section as usize].code.bind_same(label, place);
                    }
                    _ => {
                        let symbol = self.symbol(id);
                        self.parts[section as usize].code.bind_symbol(label, symbol);
                    }
                }
            }
            if kept {
                self.symbol(id);
            }
        }

        let mut sections = Vec::with_capacity(self.parts.len());
        let mut places = Vec::with_capacity(self.parts.len());
        for part in self.parts {
            let lines = part.lines;
            let code = part.code.finish().map_err(|error| {
                let line = lines.partition_point(|&(at, _)| at <= error.at);
                Error {
                    at: lines.get(line.wrapping_sub(1)).map_or(0, |line| line.1),
                    ..error
                }
            })?;
            let zeroed = matches!(part.kind, SectionKind::Zeroed | SectionKind::ThreadZeroed)
                && code.bytes.iter().all(|&byte| byte == 0);
            sections.push(Section {
                name: part.name,
                kind: part.kind,
                align: part.align,
                zeroed: if zeroed { code.bytes.len() as u64 } else { 0 },
                data: if zeroed { Vec::new() } else { code.bytes },
                relocs: code.relocs,
                group: part.group,
            });
            places.push(code.labels);
        }

        let position =
            |label: Label, section: SectionId| match places[section as usize][label.0 as usize] {
                Place::At(at) => at as u64,
                _ => 0,
            };
        let names = &self.names;
        let resolve = |mut id: NameId| {
            let mut offset = 0;
            loop {
                match names[id as usize].state {
                    State::Defined(section, label) => {
                        return Some((
                            section,
                            position(label, section).wrapping_add(offset as u64),
                        ));
                    }
                    State::Alias(next, more) => {
                        id = next;
                        offset += more;
                    }
                    _ => return None,
                }
            }
        };
        let mut symbols = Vec::with_capacity(self.symbols.len());
        for &id in &self.symbols {
            let name = &names[id as usize];
            let place = resolve(id);
            let mut sized = name;
            while let (None, State::Alias(next, _)) = (sized.size, sized.state) {
                sized = &names[next as usize];
            }
            let size = match sized.size {
                None => 0,
                Some(Value {
                    constant,
                    plus: None,
                    minus: None,
                    ..
                }) => constant,
                Some(Value {
                    constant,
                    plus: Some(plus),
                    minus: Some(minus),
                    ..
                }) => match (resolve(plus), resolve(minus)) {
                    (Some((first, to)), Some((second, from))) if first == second => {
                        constant.wrapping_add(to.wrapping_sub(from) as i64)
                    }
                    _ => {
                        return Err(Error {
                            at: name.at,
                            message: "the size of this symbol is not constant",
                        });
                    }
                },
                Some(_) => {
                    return Err(Error {
                        at: name.at,
                        message: "the size of this symbol is not constant",
                    });
                }
            };
            let kind = name.kind.unwrap_or(
                match place.map(|(section, _)| sections[section as usize].kind) {
                    Some(SectionKind::ThreadData | SectionKind::ThreadZeroed) => SymbolKind::Thread,
                    Some(SectionKind::Code) | None => SymbolKind::Function,
                    _ => SymbolKind::Data,
                },
            );
            let linkage = match (name.linkage, place) {
                (Some(linkage), _) => linkage,
                (None, Some(_)) => Linkage::Local,
                (None, None) => Linkage::Global,
            };
            symbols.push(Symbol {
                name: name.text.replace('\u{1}', "."),
                place,
                size: size as u64,
                linkage,
                kind,
            });
        }
        let unwind = self
            .unwind
            .into_iter()
            .map(|(section, label, what)| Unwind {
                section,
                at: position(label, section) as u32,
                what,
            })
            .collect();
        Ok(Assembly {
            sections,
            symbols,
            unwind,
        })
    }
}

fn resize(operands: &[Operand], size: u8) -> Vec<Operand> {
    operands
        .iter()
        .map(|&operand| match operand {
            Operand::Mem(mem @ Mem { bytes: 0, .. }) => Operand::Mem(Mem { bytes: size, ..mem }),
            operand => operand,
        })
        .collect()
}

fn modifier(word: &str) -> Option<RelocKind> {
    Some(match word.to_ascii_lowercase().as_str() {
        "plt" => RelocKind::Call32,
        "pcrel" => RelocKind::Relative32,
        "gotpcrel" | "gotpcrel_norelax" => RelocKind::GotLoad32,
        "tpoff" => RelocKind::ThreadOffset32,
        "gottpoff" | "tlvp" => RelocKind::ThreadGot32,
        "tlsgd" => RelocKind::ThreadGeneral32,
        "imgrel" => RelocKind::Image32,
        "secrel32" => RelocKind::SectionOffset32,
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::x64::NAMES;

    const INTEL: &[(&str, &str)] = &[
        ("add eax, 1", "83c001"),
        ("add rax, 0x1000", "480500100000"),
        ("add ecx, 0x80", "81c180000000"),
        ("add cl, 5", "80c105"),
        ("add word ptr [rbx], 0x1234", "6681033412"),
        ("adc r9, qword ptr [rsp + 8]", "4c134c2408"),
        (
            "sbb dword ptr [r12 + r13*4 + 0x1000], esi",
            "4319b4ac00100000",
        ),
        ("mov rax, 0x123456789abcdef0", "48b8f0debc9a78563412"),
        ("mov rax, -1", "48c7c0ffffffff"),
        ("mov eax, 0xffffffff", "b8ffffffff"),
        ("mov r15, qword ptr [rbp]", "4c8b7d00"),
        ("mov r15, qword ptr [r13]", "4d8b7d00"),
        ("mov rax, qword ptr [rsp]", "488b0424"),
        ("mov rax, qword ptr [r12]", "498b0424"),
        ("mov rax, qword ptr [rcx*8]", "488b04cd00000000"),
        ("mov rax, qword ptr [0x1234]", "488b042534120000"),
        ("mov al, byte ptr gs:[0x30]", "658a042530000000"),
        ("mov rax, qword ptr gs:[0x60]", "65488b042560000000"),
        ("mov byte ptr [rdi], ah", "8827"),
        ("mov spl, sil", "4088f4"),
        ("mov cr3, rax", "0f22d8"),
        ("mov ds, ax", "668ed8"),
        ("movabs rax, 0x1", "48b80100000000000000"),
        ("movzx eax, byte ptr [rsi]", "0fb606"),
        ("movsx rax, cx", "480fbfc1"),
        ("movsxd rax, ecx", "4863c1"),
        ("lea r8, [rip + 16]", "4c8d0510000000"),
        ("lea eax, [rax + rax*2 - 1]", "8d4440ff"),
        ("test dl, 0x20", "f6c220"),
        ("xchg rax, r8", "4990"),
        ("xchg ecx, eax", "91"),
        ("imul rax, rbx, 100", "486bc364"),
        ("imul ecx, edx, 1000", "69cae8030000"),
        ("shl rax, 1", "48d1e0"),
        ("shl rax, 5", "48c1e005"),
        ("sar dword ptr [rax], cl", "d338"),
        ("shld rax, rbx, cl", "480fa5d8"),
        ("push rbp", "55"),
        ("push 0x7f", "6a7f"),
        ("push 0x80", "6880000000"),
        ("pop r12", "415c"),
        ("call rax", "ffd0"),
        ("jmp qword ptr [rax + 8]", "ff6008"),
        ("ret 8", "c20800"),
        ("lock cmpxchg16b xmmword ptr [rdi]", "f0480fc70f"),
        ("lock xadd dword ptr [rax], ecx", "f00fc108"),
        ("rep movsb", "f3a4"),
        ("repne scasb", "f2ae"),
        ("rep stosq", "f348ab"),
        ("xgetbv", "0f01d0"),
        ("rdtscp", "0f01f9"),
        ("rdrand eax", "0fc7f0"),
        ("rdseed r10", "490fc7fa"),
        ("syscall", "0f05"),
        ("pause", "f390"),
        ("mfence", "0faef0"),
        ("prefetcht0 byte ptr [rax]", "0f1808"),
        ("clflushopt byte ptr [rdi]", "660fae3f"),
        ("crc32 eax, byte ptr [rsi]", "f20f38f006"),
        ("popcnt rax, rbx", "f3480fb8c3"),
        ("lzcnt ax, bx", "66f30fbdc3"),
        ("bswap r11", "490fcb"),
        ("bt qword ptr [rax], 63", "480fba203f"),
        ("cmovne eax, dword ptr [r9]", "410f4501"),
        ("setg al", "0f9fc0"),
        ("ud2", "0f0b"),
        ("int3", "cc"),
        ("int 0x29", "cd29"),
        ("endbr64", "f30f1efa"),
        ("andn eax, ebx, ecx", "c4e260f2c1"),
        ("bzhi rax, rbx, rcx", "c4e2f0f5c3"),
        ("mulx rax, rbx, rcx", "c4e2e3f6c1"),
        ("rorx eax, ebx, 7", "c4e37bf0c307"),
        ("adcx eax, ebx", "660f38f6c3"),
        ("adox rax, qword ptr [rbx]", "f3480f38f603"),
        ("fld qword ptr [rsp]", "dd0424"),
        ("fld tbyte ptr [rax]", "db28"),
        ("fxch st(1)", "d9c9"),
        ("faddp st(1), st", "dec1"),
        ("fnstcw word ptr [rsp]", "d93c24"),
        ("fxsave64 [rax]", "480fae00"),
        ("xsave [rcx]", "0fae21"),
        ("movq mm0, rax", "480f6ec0"),
        ("paddb mm1, qword ptr [rax]", "0ffc08"),
        ("movaps xmm0, xmmword ptr [rsp + 0x10]", "0f28442410"),
        ("movups xmmword ptr [r8], xmm15", "450f1138"),
        ("movd xmm8, eax", "66440f6ec0"),
        ("movq rax, xmm3", "66480f7ed8"),
        ("movq xmm1, xmm2", "f30f7eca"),
        ("cvtsi2sd xmm0, rax", "f2480f2ac0"),
        ("cvttss2si r9, xmm1", "f34c0f2cc9"),
        ("pshufd xmm1, xmm2, 0x4e", "660f70ca4e"),
        ("cmpltps xmm1, xmm2", "0fc2ca01"),
        ("pinsrw xmm1, ecx, 3", "660fc4c903"),
        ("pextrb byte ptr [rax], xmm9, 2", "66440f3a140802"),
        ("blendvps xmm1, xmm2, xmm0", "660f3814ca"),
        ("pcmpestri xmm1, xmm2, 0x1a", "660f3a61ca1a"),
        ("aesenc xmm1, xmm12", "66410f38dccc"),
        ("pclmulqdq xmm1, xmm2, 0x11", "660f3a44ca11"),
        ("sha256rnds2 xmm1, xmm2, xmm0", "0f38cbca"),
        ("gf2p8affineqb xmm1, xmm2, 3", "660f3aceca03"),
        ("vaddps xmm1, xmm2, xmm3", "c5e858cb"),
        ("vaddps ymm1, ymm2, ymm13", "c59458ca"),
        ("vaddps ymm1, ymm13, ymm2", "c59458ca"),
        ("vaddsd xmm1, xmm2, qword ptr [r9]", "c4c16b5809"),
        ("vzeroupper", "c5f877"),
        ("vmovd eax, xmm9", "c5797ec8"),
        ("vpermq ymm1, ymm2, 0xd8", "c4e3fd00cad8"),
        ("vextracti128 xmm1, ymm2, 1", "c4e37d39d101"),
        ("vblendvps ymm1, ymm2, ymm3, ymm4", "c4e36d4acb40"),
        (
            "vpgatherdd ymm1, dword ptr [rax + ymm2*4], ymm3",
            "c4e265900c90",
        ),
        ("vfmadd231sd xmm1, xmm2, qword ptr [rax]", "c4e2e9b908"),
        ("vfmaddsd xmm1, xmm2, xmm3, qword ptr [rax]", "c4e3e96b0830"),
        ("vcvtph2ps ymm1, xmm2", "c4e27d13ca"),
        ("vaesenc ymm1, ymm2, ymm3", "c4e26ddccb"),
        ("{evex} vaddps xmm1, xmm2, xmm3", "62f16c0858cb"),
        ("{vex3} vaddps xmm1, xmm2, xmm3", "c4e16858cb"),
        ("vaddps zmm1, zmm2, zmm31", "62916c4858cf"),
        ("vaddps xmm17, xmm2, xmm3", "62e16c0858cb"),
        (
            "vaddps zmm1 {k3}, zmm2, zmmword ptr [rax + 0x40]",
            "62f16c4b584801",
        ),
        (
            "vaddps zmm1 {k3} {z}, zmm2, zmmword ptr [rax + 0x41]",
            "62f16ccb588841000000",
        ),
        (
            "vaddps zmm1, zmm2, dword ptr [rax + 0x1fc]{1to16}",
            "62f16c5858487f",
        ),
        (
            "vaddpd xmm1, xmm2, qword ptr [rax - 0x400]{1to2}",
            "62f1ed18584880",
        ),
        ("vaddps zmm1, zmm2, zmm3, {ru-sae}", "62f16c5858cb"),
        ("vcmpltps k1 {k2}, zmm2, zmm3, {sae}", "62f16c1ac2cb01"),
        ("vpcmpub k3, xmm1, xmm18, 5", "62b375083eda05"),
        (
            "vmovdqu64 zmmword ptr [rsi + 0x2000] {k1}, zmm9",
            "6271fe497f8e00200000",
        ),
        ("vmovdqa32 ymm20, ymm21", "62a17d286fe5"),
        ("vpternlogd zmm1, zmm2, zmm3, 0xff", "62f36d4825cbff"),
        ("vpermb zmm1, zmm2, zmm3", "62f26d488dcb"),
        (
            "vpexpandb xmm1 {k1} {z}, xmmword ptr [rax + 1]",
            "62f27d89624801",
        ),
        ("vpcompressb xmmword ptr [rax] {k1}, xmm1", "62f27d096308"),
        (
            "vpdpbusd zmm1, zmm2, dword ptr [rcx]{1to16}",
            "62f26d585009",
        ),
        ("vpopcntw ymm1, ymm2", "62f2fd2854ca"),
        ("vpmadd52luq xmm1, xmm2, xmm20", "62b2ed08b4cc"),
        ("vdpbf16ps zmm1, zmm2, zmm3", "62f26e4852cb"),
        ("vaddph zmm1, zmm2, zmm3, {rz-sae}", "62f56c7858cb"),
        (
            "vaddsh xmm1 {k1}, xmm2, word ptr [rax + 2]",
            "62f56e09584801",
        ),
        (
            "vscatterqpd qword ptr [rax + zmm21*8] {k1}, zmm2",
            "62f2fd41a314e8",
        ),
        ("vgetexpsd xmm1, xmm2, xmm3, {sae}", "62f2ed1843cb"),
        ("vcvtsi2sd xmm1, xmm2, rax", "c4e1eb2ac8"),
        ("vcvtusi2ss xmm1, xmm2, {rn-sae}, rax", "62f1ee187bc8"),
        ("kmovq k1, rax", "c4e1fb92c8"),
        ("kortestw k1, k2", "c5f898ca"),
        ("kshiftld k1, k2, 9", "c4e37933ca09"),
        ("vp2intersectd k2, zmm1, zmm3", "62f2774868d3"),
    ];

    const ATT: &[(&str, &str)] = &[
        ("addl $1, %eax", "83c001"),
        ("addq $-129, (%rsp)", "488104247fffffff"),
        ("movq %fs:0, %rax", "64488b042500000000"),
        ("movabsq $81985529216486895, %rcx", "48b9efcdab8967452301"),
        ("movb $5, 3(%rax,%rbx,2)", "c644580305"),
        ("movzbl (%rsi), %eax", "0fb606"),
        ("movslq %ecx, %rax", "4863c1"),
        ("movsbw %cl, %dx", "660fbed1"),
        ("lea 8(,%rcx,8), %rdx", "488d14cd08000000"),
        ("imulq $100, %rbx, %rax", "486bc364"),
        ("shll %cl, %eax", "d3e0"),
        ("sarq (%rax)", "48d138"),
        ("testb $1, %al", "a801"),
        ("jmp *%rax", "ffe0"),
        ("call *16(%rax)", "ff5010"),
        ("lock; incl (%rdi)", "f0ff07"),
        ("rep movsb", "f3a4"),
        ("btl %eax, (%rdi)", "0fa307"),
        ("cmpxchg16b (%rdi)", "480fc70f"),
        ("fsubp %st, %st(1)", "dee1"),
        ("fsubrp %st, %st(1)", "dee9"),
        ("flds (%rax)", "d900"),
        ("cvtsi2sdq %rax, %xmm0", "f2480f2ac0"),
        ("pshufd $0x4e, %xmm2, %xmm1", "660f70ca4e"),
        ("vaddps %ymm3, %ymm2, %ymm1", "c5ec58cb"),
        ("vfmadd231pd (%rax), %ymm2, %ymm1", "c4e2edb808"),
        ("vaddps {ru-sae}, %zmm3, %zmm2, %zmm1", "62f16c5858cb"),
        (
            "vaddps (%rax){1to16}, %zmm2, %zmm1 {%k1} {z}",
            "62f16cd95808",
        ),
        ("vpgatherdd %ymm3, (%rax,%ymm2,4), %ymm1", "c4e265900c90"),
        ("enter $16, $1", "c8100001"),
        ("pushq $1", "6a01"),
        ("retq", "c3"),
    ];

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|byte| format!("{byte:02x}")).collect()
    }

    fn code(text: &str, syntax: Syntax) -> String {
        match assemble(text, syntax, Os::Linux) {
            Ok(assembly) => hex(&assembly.sections[0].data),
            Err(error) => format!("{} at {}", error.message, error.at),
        }
    }

    #[test]
    fn instructions() {
        for (syntax, table) in [(Syntax::Intel, INTEL), (Syntax::Att, ATT)] {
            for (text, expected) in table {
                assert_eq!(code(text, syntax), *expected, "{text}");
            }
        }
    }

    #[test]
    fn jumps_and_alignment() {
        let local = "f: test eax, eax; jz 2f; 2: jmp 2b; jmp 2f; .zero 124; 2: ret";
        let expected = format!("85c07400ebfeeb7c{}c3", "00".repeat(124));
        assert_eq!(code(local, Syntax::Intel), expected);

        let aligned = "a: jmp b; .p2align 3; jmp c; .zero 117; b: .p2align 4; jne a
            c: jne a; .p2align 5; ret";
        let expected = format!(
            "eb7d660f1f440000eb7c{}900f857affffff0f8574ffffff{}c3",
            "00".repeat(117),
            "662e0f1f840000000000".repeat(2)
        );
        assert_eq!(code(aligned, Syntax::Intel), expected);

        let shrinking = "f: jne 3f; 1: jmp 3f; .p2align 4; nop; .p2align 4; .zero 89; je 1b
            .zero 40; 3: ret";
        let expected = format!(
            "0f859d000000e9980000000f1f44000090662e0f1f8400000000000f1f440000{}748b{}c3",
            "00".repeat(89),
            "00".repeat(40)
        );
        assert_eq!(code(shrinking, Syntax::Intel), expected);
    }

    #[test]
    fn relocations() {
        let elf = "lea rax, [rip + g]; lea rax, [rip + g + 8]; mov dword ptr [rip + g], 5
            mov rax, qword ptr [rip + g@GOTPCREL]; mov rax, qword ptr [rip + t@GOTTPOFF]
            lea rax, [rax + t@TPOFF]; call g@PLT; jmp g; mov rax, offset g
            movabs rax, offset g; .quad g + 4; .long g - .";
        let coff = "lea rax, [rip + g]; mov dword ptr [rip + g], 5; call g; mov eax, offset g
            .long g@IMGREL; .quad g - 4";
        let elf_relocs = [
            (3, RelocKind::Relative32, "g", -4),
            (10, RelocKind::Relative32, "g", 4),
            (16, RelocKind::Relative32, "g", -8),
            (27, RelocKind::GotLoad32, "g", -4),
            (34, RelocKind::ThreadGot32, "t", -4),
            (41, RelocKind::ThreadOffset32, "t", 0),
            (46, RelocKind::Call32, "g", -4),
            (51, RelocKind::Call32, "g", -4),
            (58, RelocKind::Absolute32, "g", 0),
            (64, RelocKind::Absolute64, "g", 0),
            (72, RelocKind::Absolute64, "g", 4),
            (80, RelocKind::Relative32, "g", 0),
        ];
        let coff_relocs = [
            (3, RelocKind::Relative32, "g", -4),
            (9, RelocKind::Relative32, "g", -8),
            (18, RelocKind::Call32, "g", -4),
            (23, RelocKind::Absolute32, "g", 0),
            (27, RelocKind::Image32, "g", 0),
            (31, RelocKind::Absolute64, "g", -4),
        ];
        for (text, os, expected) in [
            (elf, Os::Linux, &elf_relocs[..]),
            (coff, Os::Windows, &coff_relocs[..]),
        ] {
            let assembly = assemble(text, Syntax::Intel, os).unwrap();
            let found: Vec<_> = assembly.sections[0]
                .relocs
                .iter()
                .map(|reloc| {
                    let name = assembly.symbols[reloc.symbol as usize].name.as_str();
                    (reloc.at, reloc.kind, name, reloc.addend)
                })
                .collect();
            assert_eq!(found, expected);
        }
    }

    #[test]
    fn windows_functions_keep_relocations() {
        let text = ".def f; .scl 2; .type 32; .endef; .globl f; f: call f; g: call g";
        let assembly = assemble(text, Syntax::Intel, Os::Windows).unwrap();
        assert_eq!(hex(&assembly.sections[0].data), "e800000000e8fbffffff");
        assert_eq!(assembly.sections[0].relocs.len(), 1);
    }

    #[test]
    fn sections_and_symbols() {
        let text = ".set size, 4 * (1 + 1)
            .pushsection .rodata.x,\"a\",@progbits; .balign 8; x: .byte 1, 2; .asciz \"a\\n\"
            .size x, . - x; .popsection
            .globl f; .hidden h; .weak h; .type f,@function
            f: mov eax, size # comment
            h: ret
            .bss; .zero 16";
        let assembly = assemble(text, Syntax::Intel, Os::Linux).unwrap();
        let sections: Vec<_> = assembly
            .sections
            .iter()
            .map(|part| {
                (
                    part.name.as_str(),
                    part.kind,
                    part.align,
                    hex(&part.data),
                    part.zeroed,
                )
            })
            .collect();
        assert_eq!(
            sections,
            [
                (".text", SectionKind::Code, 1, "b808000000c3".to_string(), 0),
                (
                    ".rodata.x",
                    SectionKind::ReadOnly,
                    8,
                    "0102610a00".to_string(),
                    0
                ),
                (".bss", SectionKind::Zeroed, 1, String::new(), 16),
            ]
        );
        let symbol = |name| {
            assembly
                .symbols
                .iter()
                .find(|symbol| symbol.name == name)
                .unwrap()
        };
        assert_eq!((symbol("x").place, symbol("x").size), (Some((1, 0)), 5));
        assert_eq!(symbol("x").linkage, Linkage::Local);
        assert_eq!(
            (symbol("f").place, symbol("f").linkage),
            (Some((0, 0)), Linkage::Global)
        );
        assert_eq!(
            (symbol("h").place, symbol("h").linkage),
            (Some((0, 5)), Linkage::Weak)
        );
    }

    #[test]
    fn mac_sections() {
        let text = ".section __DATA,__const; .globl _x; _x: .quad 1
            .section __TEXT,__text,regular,pure_instructions; .private_extern _f; _f: ret";
        let assembly = assemble(text, Syntax::Intel, Os::MacOs).unwrap();
        let sections: Vec<_> = assembly
            .sections
            .iter()
            .map(|part| (part.name.as_str(), part.kind, part.data.len()))
            .collect();
        assert_eq!(
            sections,
            [
                ("__TEXT,__text", SectionKind::Code, 1),
                ("__DATA,__const", SectionKind::ReadOnlyWithRelocs, 8),
            ]
        );
        assert_eq!(assembly.symbols[1].linkage, Linkage::Hidden);
    }

    #[test]
    fn unwind_directives() {
        let text = "f: .cfi_startproc; push rbp; .cfi_def_cfa_offset 16; .cfi_offset rbp, -16
            mov rbp, rsp; .cfi_def_cfa_register rbp; pop rbp; .cfi_def_cfa rsp, 8; ret
            .cfi_endproc";
        let assembly = assemble(text, Syntax::Intel, Os::Linux).unwrap();
        let found: Vec<_> = assembly
            .unwind
            .into_iter()
            .map(|unwind| (unwind.at, unwind.what))
            .collect();
        assert_eq!(
            found,
            [
                (0, Directive::Start { simple: false }),
                (1, Directive::DefCfaOffset(16)),
                (1, Directive::Offset(6, -16)),
                (4, Directive::DefCfaRegister(6)),
                (5, Directive::DefCfa(7, 8)),
                (6, Directive::End),
            ]
        );

        let text = ".seh_proc f; f: push rbx; .seh_pushreg rbx; sub rsp, 32; .seh_stackalloc 32
            .seh_endprologue; nop; .seh_handler h, @unwind, @except; add rsp, 32; pop rbx; ret
            .seh_handlerdata; .long 7; .text; .seh_endproc";
        let assembly = assemble(text, Syntax::Intel, Os::Windows).unwrap();
        let handler = assembly
            .symbols
            .iter()
            .position(|symbol| symbol.name == "h");
        let found: Vec<_> = assembly
            .unwind
            .into_iter()
            .map(|unwind| (unwind.section, unwind.at, unwind.what))
            .collect();
        assert_eq!(
            found,
            [
                (0, 0, Directive::SehStart(0)),
                (0, 1, Directive::SehPush(Reg::Rbx)),
                (0, 5, Directive::SehAlloc(32)),
                (0, 5, Directive::SehEndPrologue),
                (
                    0,
                    6,
                    Directive::SehHandler {
                        symbol: handler.unwrap() as SymbolId,
                        unwind: true,
                        except: true,
                    }
                ),
                (1, 0, Directive::SehHandlerData),
                (0, 12, Directive::SehEnd),
            ]
        );
        assert_eq!(assembly.sections[1].data, [7, 0, 0, 0]);
    }

    #[test]
    fn errors_point_at_the_statement() {
        for (text, at) in [
            ("nop; bogus eax", 5),
            ("nop\nmov eax, rbx", 4),
            ("ret; jmp 2f", 5),
            ("nop; .bogus 1", 5),
            ("add eax, dword ptr [rax", 0),
            (".set a, b; .set b, 5; .globl a; nop", 0),
            ("mov eax, r16d", 0),
        ] {
            let error = assemble(text, Syntax::Intel, Os::Linux).unwrap_err();
            assert_eq!(error.at, at, "{text}: {}", error.message);
        }
    }

    #[test]
    #[ignore = "compares with the rustc in RUSHC_RUSTC"]
    fn same_as_rustc() {
        let rustc = std::env::var_os("RUSHC_RUSTC").unwrap();
        let operands = [
            "cl",
            "dx",
            "eax",
            "r9",
            "xmm1",
            "xmm18",
            "ymm9",
            "zmm3",
            "k2",
            "[r13 + 64]",
            "5",
            "0x1234",
        ];
        let mut lists = vec![String::new()];
        for first in operands {
            lists.push(first.to_string());
            for second in operands {
                lists.push(format!("{first}, {second}"));
                for third in operands {
                    lists.push(format!("{first}, {second}, {third}"));
                    lists.push(format!("{first}, {second}, {third}, 5"));
                }
            }
        }
        let mut accepted = Vec::new();
        for (name, _) in NAMES {
            for list in &lists {
                let line = format!("{name} {list}");
                if assemble(&line, Syntax::Intel, Os::Linux).is_ok() {
                    accepted.push(line);
                }
            }
        }
        for (syntax, table) in [(Syntax::Intel, INTEL), (Syntax::Att, ATT)] {
            let mut lines: Vec<&str> = table.iter().map(|(text, _)| *text).collect();
            if syntax == Syntax::Intel {
                lines.extend(accepted.iter().map(String::as_str));
            }
            let folder = std::env::temp_dir().join(format!("rushc-same-as-rustc-{syntax:?}"));
            std::fs::create_dir_all(&folder).unwrap();
            let options = if syntax == Syntax::Intel {
                "raw"
            } else {
                "raw, att_syntax"
            };
            let source = format!(
                "#![feature(no_core, rustc_attrs)]
                #![allow(internal_features)]
                #![no_core]
                #![crate_type = \"lib\"]
                #[rustc_builtin_macro]
                macro_rules! global_asm {{ () => {{}}; }}
                #[rustc_builtin_macro]
                macro_rules! include_str {{ () => {{}}; }}
                global_asm!(include_str!(\"text.s\"), options({options}));"
            );
            std::fs::write(folder.join("lib.rs"), source).unwrap();
            let mut refused = Vec::new();
            loop {
                std::fs::write(
                    folder.join("text.s"),
                    lines.join(
                        "
",
                    ),
                )
                .unwrap();
                let output = std::process::Command::new(&rustc)
                    .args(["--target", "x86_64-unknown-linux-gnu", "--emit=obj"])
                    .args(["-Awarnings", "-o", "lib.o", "lib.rs"])
                    .env("RUSTC_BOOTSTRAP", "1")
                    .current_dir(&folder)
                    .output()
                    .unwrap();
                if output.status.success() {
                    break;
                }
                let errors = String::from_utf8_lossy(&output.stderr);
                let mut wrong: Vec<usize> = errors
                    .split("error: ")
                    .filter_map(|error| error.split_once("<inline asm>:")?.1.split(':').next())
                    .map(|line| line.parse::<usize>().unwrap() - 2)
                    .collect();
                assert!(!wrong.is_empty(), "{errors}");
                wrong.sort();
                wrong.dedup();
                for line in wrong.into_iter().rev() {
                    refused.push(lines.remove(line));
                }
            }
            let text = lines.join(
                "
",
            );
            let object = std::fs::read(folder.join("lib.o")).unwrap();
            let ours = assemble(&text, syntax, Os::Linux).unwrap();
            let ours = &ours.sections[0].data;
            assert!(object.windows(ours.len()).any(|bytes| bytes == ours));
            std::fs::remove_dir_all(&folder).unwrap();
            println!(
                "{} lines are the same, rustc refused {refused:?}",
                lines.len()
            );
        }
    }
}
