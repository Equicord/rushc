pub mod atomic;
pub mod call;
#[cfg(test)]
mod conventions;
pub mod emit;
mod encode;
pub mod features;
mod float;
mod integer;
mod memory;
mod shuffle;
mod table;
pub mod unwind;
mod vector;

use super::object::{Reloc, RelocKind, SymbolId};
use table::*;

pub use table::{Inst, NAMES};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Reg {
    Rax,
    Rcx,
    Rdx,
    Rbx,
    Rsp,
    Rbp,
    Rsi,
    Rdi,
    R8,
    R9,
    R10,
    R11,
    R12,
    R13,
    R14,
    R15,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Xmm(pub u8);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Mask(pub u8);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Width {
    Byte = 1,
    Word = 2,
    Long = 4,
    Quad = 8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Length {
    X = 0x10,
    Y = 0x20,
    Z = 0x40,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Segment {
    Es,
    Cs,
    Ss,
    Ds,
    Fs,
    Gs,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Cond {
    Overflow,
    NotOverflow,
    Below,
    AboveEqual,
    Equal,
    NotEqual,
    BelowEqual,
    Above,
    Sign,
    NotSign,
    Parity,
    NotParity,
    Less,
    GreaterEqual,
    LessEqual,
    Greater,
}

impl Cond {
    pub const ALL: [Cond; 16] = [
        Cond::Overflow,
        Cond::NotOverflow,
        Cond::Below,
        Cond::AboveEqual,
        Cond::Equal,
        Cond::NotEqual,
        Cond::BelowEqual,
        Cond::Above,
        Cond::Sign,
        Cond::NotSign,
        Cond::Parity,
        Cond::NotParity,
        Cond::Less,
        Cond::GreaterEqual,
        Cond::LessEqual,
        Cond::Greater,
    ];

    pub fn inverse(self) -> Cond {
        Cond::ALL[self as usize ^ 1]
    }

    pub fn jump(self) -> Inst {
        use Inst::*;
        [
            Jo, Jno, Jb, Jae, Je, Jne, Jbe, Ja, Js, Jns, Jp, Jnp, Jl, Jge, Jle, Jg,
        ][self as usize]
    }

    pub fn set(self) -> Inst {
        use Inst::*;
        [
            Seto, Setno, Setb, Setae, Sete, Setne, Setbe, Seta, Sets, Setns, Setp, Setnp, Setl,
            Setge, Setle, Setg,
        ][self as usize]
    }

    pub fn select(self) -> Inst {
        use Inst::*;
        [
            Cmovo, Cmovno, Cmovb, Cmovae, Cmove, Cmovne, Cmovbe, Cmova, Cmovs, Cmovns, Cmovp,
            Cmovnp, Cmovl, Cmovge, Cmovle, Cmovg,
        ][self as usize]
    }
}

impl Inst {
    pub fn is_branch(self) -> bool {
        FORMS[self as usize][0].kinds[0] == Kind::Rel
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Label(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    Symbol(SymbolId),
    Label(Label),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Address {
    pub target: Target,
    pub addend: i64,
    pub kind: RelocKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Base {
    Reg(Reg),
    Rip,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Index {
    Reg(Reg),
    Vector(Xmm, Length),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mem {
    pub base: Option<Base>,
    pub index: Option<Index>,
    pub scale: u8,
    pub disp: i64,
    pub address: Option<Address>,
    pub segment: Option<Segment>,
    pub bytes: u8,
    pub broadcast: u8,
    pub narrow: bool,
}

impl Mem {
    pub const EMPTY: Mem = Mem {
        base: None,
        index: None,
        scale: 1,
        disp: 0,
        address: None,
        segment: None,
        bytes: 0,
        broadcast: 0,
        narrow: false,
    };

    pub fn base(base: Reg, disp: i32, bytes: u8) -> Mem {
        Mem {
            base: Some(Base::Reg(base)),
            disp: disp as i64,
            bytes,
            ..Mem::EMPTY
        }
    }

    pub fn symbol(symbol: SymbolId, addend: i64, bytes: u8) -> Mem {
        let address = Address {
            target: Target::Symbol(symbol),
            addend,
            kind: RelocKind::Relative32,
        };
        Mem {
            base: Some(Base::Rip),
            address: Some(address),
            bytes,
            ..Mem::EMPTY
        }
    }

    fn addressable(&self) -> bool {
        !matches!(self.index, Some(Index::Vector(..)))
            && self.broadcast == 0
            && (i32::try_from(self.disp).is_ok() || self.narrow && u32::try_from(self.disp).is_ok())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operand {
    Reg(Reg, Width),
    High(Reg),
    Vector(Xmm, Length),
    Mask(Mask),
    Mmx(u8),
    Float(u8),
    Segment(Segment),
    Control(u8),
    Debug(u8),
    Imm(i64),
    Address(Address),
    Mem(Mem),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Rounding {
    #[default]
    None,
    Nearest,
    Down,
    Up,
    Zero,
    Suppress,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Prefer {
    #[default]
    Shortest,
    Vex,
    Vex3,
    Evex,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Extra {
    pub mask: u8,
    pub zero: bool,
    pub rounding: Rounding,
    pub prefer: Prefer,
    pub lock: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Error {
    pub at: u32,
    pub message: &'static str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    Unbound,
    At(u32),
    External(SymbolId),
}

#[derive(Clone, Copy, Debug)]
struct Patch {
    at: u32,
    added: u32,
    what: What,
}

#[derive(Clone, Copy, Debug)]
enum What {
    Jump {
        opcode: u8,
        label: Label,
        addend: i64,
    },
    Align {
        to: u32,
        fill: Option<u8>,
        most: u32,
    },
}

#[derive(Clone, Copy, Debug)]
struct Fixup {
    at: u32,
    bytes: u8,
    to: Label,
    from: Option<Label>,
    addend: i64,
    kind: RelocKind,
}

#[derive(Debug, Default)]
pub struct Assembler {
    pub bytes: Vec<u8>,
    pub relocs: Vec<Reloc>,
    labels: Vec<(Place, u32)>,
    patches: Vec<Patch>,
    fixups: Vec<Fixup>,
}

#[derive(Debug)]
pub struct Code {
    pub bytes: Vec<u8>,
    pub relocs: Vec<Reloc>,
    pub labels: Vec<Place>,
}

const NOPS: [&[u8]; 10] = [
    &[0x90],
    &[0x66, 0x90],
    &[0x0f, 0x1f, 0x00],
    &[0x0f, 0x1f, 0x40, 0x00],
    &[0x0f, 0x1f, 0x44, 0x00, 0x00],
    &[0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00],
    &[0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00],
    &[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
    &[0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
    &[0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
];

const ANY: u8 = 0xff;
const WIDTHS: u8 = 0x0f;
const LENGTHS: u8 = 0xf0;

#[derive(Clone, Copy)]
enum Rm<'a> {
    None,
    Reg(u8),
    Mem(&'a Mem, u8),
}

fn relative(kind: RelocKind) -> bool {
    matches!(
        kind,
        RelocKind::Relative32
            | RelocKind::Relative64
            | RelocKind::Call32
            | RelocKind::GotLoad32
            | RelocKind::ThreadGot32
            | RelocKind::ThreadGeneral32
    )
}

impl Form {
    fn admits(&self, kind: Kind, operand: &Operand) -> u8 {
        use Kind::*;
        let yes = |fits: bool| if fits { ANY } else { 0 };
        match *operand {
            Operand::Reg(reg, width) => {
                let width = width as u8;
                match kind {
                    R8 | Rm8 => yes(width == 1),
                    R16 | Rm16 | N16 => yes(width == 2),
                    R32 | Rm32 | N32 => yes(width == 4),
                    R64 | Rm64 | N64 => yes(width == 8),
                    Rv | Rmv | Nv => width & 0b1110 | LENGTHS,
                    Rz => width & 0b0110 | LENGTHS,
                    Ry | Rmy | Ny => width & 0b1100 | LENGTHS,
                    Rd | Rdm8 | Rdm16 => yes(width >= 4),
                    Al => yes(reg == Reg::Rax && width == 1),
                    Ax => yes(reg == Reg::Rax && width == 2),
                    Eax => yes(reg == Reg::Rax && width == 4),
                    Rax => yes(reg == Reg::Rax && width == 8),
                    Av if reg == Reg::Rax => width & 0b1110 | LENGTHS,
                    Cl => yes(reg == Reg::Rcx && width == 1),
                    Dx => yes(reg == Reg::Rdx && width == 2),
                    _ => 0,
                }
            }
            Operand::High(_) => yes(matches!(kind, R8 | Rm8)),
            Operand::Vector(Xmm(number), length) => {
                if number >= 16 && self.space != Space::Evex {
                    return 0;
                }
                match kind {
                    X | Xn | Xm8 | Xm16 | Xm32 | Xm64 | Xm128 => yes(length == Length::X),
                    X0 => yes(length == Length::X && number == 0),
                    Y | Yn | Ym256 => yes(length == Length::Y),
                    Z | Zm512 => yes(length == Length::Z),
                    V | Vn | Vm => length as u8 | WIDTHS,
                    H | Hm if length == Length::X => 0x30 | WIDTHS,
                    H | Hm if length == Length::Y => 0x40 | WIDTHS,
                    Q | Qm | Em => yes(length == Length::X),
                    _ => 0,
                }
            }
            Operand::Mask(_) => yes(matches!(kind, K | K2 | Kn | Km8 | Km16 | Km32 | Km64)),
            Operand::Mmx(_) => yes(matches!(kind, Mm | MmM32 | MmM64 | Nmm)),
            Operand::Float(number) => yes(kind == St || kind == St0 && number == 0),
            Operand::Segment(segment) => {
                yes(kind == Seg || kind == FsGs && matches!(segment, Segment::Fs | Segment::Gs))
            }
            Operand::Control(_) => yes(kind == Cr),
            Operand::Debug(_) => yes(kind == Dr),
            Operand::Imm(value) => {
                let word = (-0x8000..=0xffff).contains(&value);
                let long = (-0x8000_0000..=0xffff_ffff).contains(&value);
                match kind {
                    One => yes(value == 1),
                    I8 => yes((-0x80..=0xff).contains(&value)),
                    I8s => {
                        ((word && i8::try_from(value as i16).is_ok()) as u8 * 2)
                            | ((long && i8::try_from(value as i32).is_ok()) as u8 * 4)
                            | (i8::try_from(value).is_ok() as u8 * 8)
                            | LENGTHS
                    }
                    I16 => yes(word),
                    Iz => {
                        (word as u8 * 2)
                            | (long as u8 * 4)
                            | (i32::try_from(value).is_ok() as u8 * 8)
                            | LENGTHS
                    }
                    I64 => ANY,
                    _ => 0,
                }
            }
            Operand::Address(address) => match (kind, address.kind) {
                (Rel, RelocKind::Relative32 | RelocKind::Call32) => ANY,
                (I64, RelocKind::Absolute64) => ANY,
                (Iz, RelocKind::Absolute64 | RelocKind::Relative32 | RelocKind::Call32) => 0,
                (Iz, _) => 0b1100 | LENGTHS,
                _ => 0,
            },
            Operand::Mem(ref mem) => {
                let general = if matches!(mem.bytes, 2 | 4 | 8) {
                    mem.bytes
                } else {
                    0
                };
                match kind {
                    Moffs => {
                        if mem.base.is_some() || mem.index.is_some() || mem.broadcast != 0 {
                            return 0;
                        }
                        return if self.flags & WORD != 0 {
                            general & 0b1110 | LENGTHS
                        } else {
                            yes(mem.bytes == 1)
                        };
                    }
                    Sv | Sh => {
                        let Some(Index::Vector(Xmm(number), length)) = mem.index else {
                            return 0;
                        };
                        if number >= 16 && self.space != Space::Evex
                            || i32::try_from(mem.disp).is_err()
                        {
                            return 0;
                        }
                        return match (kind, length) {
                            (Sv, _) => length as u8 | WIDTHS,
                            (_, Length::X) => 0x30 | WIDTHS,
                            (_, Length::Y) => 0x40 | WIDTHS,
                            _ => 0,
                        };
                    }
                    _ => {}
                }
                if mem.broadcast != 0 {
                    let whole = mem.bytes as u32 * mem.broadcast as u32;
                    let whole = match kind {
                        Vm => whole,
                        Hm => whole * 2,
                        Qm => whole * 4,
                        _ => return 0,
                    };
                    let addressable = Mem {
                        broadcast: 0,
                        ..*mem
                    }
                    .addressable();
                    if self.broadcast != mem.bytes || !addressable || !matches!(whole, 16 | 32 | 64)
                    {
                        return 0;
                    }
                    return whole as u8 | WIDTHS;
                }
                if !mem.addressable() {
                    return 0;
                }
                let length = |bytes: u32| {
                    if matches!(bytes, 16 | 32 | 64) {
                        bytes as u8 | WIDTHS
                    } else {
                        0
                    }
                };
                let bytes = mem.bytes as u32;
                match kind {
                    M => ANY,
                    M8 | Rm8 | Rdm8 | Xm8 | Km8 => yes(bytes == 1),
                    M16 | Rm16 | Rdm16 | Xm16 | Km16 => yes(bytes == 2),
                    M32 | Rm32 | Xm32 | Km32 | MmM32 => yes(bytes == 4),
                    M48 => yes(bytes == 6),
                    M64 | Rm64 | Xm64 | Km64 | MmM64 => yes(bytes == 8),
                    M80 => yes(bytes == 10),
                    M128 | Xm128 => yes(bytes == 16),
                    M256 | Ym256 => yes(bytes == 32),
                    M512 | Zm512 => yes(bytes == 64),
                    Rmv | Mv => general & 0b1110 | LENGTHS,
                    Rmy | My => general & 0b1100 | LENGTHS,
                    Vm | Mvl => length(bytes),
                    Hm => length(bytes * 2),
                    Qm => length(bytes * 4),
                    Em => length(bytes * 8),
                    Di | Si => {
                        let base = if kind == Di { Reg::Rdi } else { Reg::Rsi };
                        let plain = mem.index.is_none() && mem.disp == 0 && mem.address.is_none();
                        let segment = kind == Si || matches!(mem.segment, None | Some(Segment::Es));
                        if mem.base != Some(Base::Reg(base)) || !plain || !segment {
                            0
                        } else if self.element != 0 {
                            yes(mem.bytes == self.element)
                        } else {
                            (if bytes <= 8 { general & 0b1110 } else { 0 }) | LENGTHS
                        }
                    }
                    _ => 0,
                }
            }
        }
    }

    fn matches(&self, operands: &[Operand], extra: Extra) -> Option<u8> {
        if operands.len() != self.count as usize {
            return None;
        }
        let decorated = extra.mask != 0 || extra.zero || extra.rounding != Rounding::None;
        let wanted = match (self.space, extra.prefer) {
            (Space::Legacy, prefer) => prefer == Prefer::Shortest && !decorated,
            (Space::Vex, Prefer::Evex) => false,
            (Space::Vex, Prefer::Shortest) => self.flags & EXPLICIT == 0 && !decorated,
            (Space::Vex, _) => !decorated,
            (Space::Evex, prefer) => {
                matches!(prefer, Prefer::Shortest | Prefer::Evex)
                    && (extra.mask == 0 || self.flags & MASKED != 0)
                    && match extra.rounding {
                        Rounding::None => true,
                        Rounding::Suppress => self.flags & SUPPRESSES != 0,
                        _ => self.flags & ROUNDS != 0,
                    }
            }
        };
        if !wanted {
            return None;
        }
        let mut bits = if self.flags & WORD != 0 {
            0b1110
        } else {
            0b1000
        };
        bits |= match self.space {
            _ if self.flags & LENGTH == 0 => 0x10,
            Space::Legacy => 0x10,
            Space::Vex => 0x30,
            Space::Evex if self.flags & LONG != 0 => 0x60,
            Space::Evex => 0x70,
        };
        for (&kind, operand) in self.kinds.iter().zip(operands) {
            bits &= self.admits(kind, operand);
            if bits & WIDTHS == 0 || bits & LENGTHS == 0 {
                return None;
            }
        }
        if self.space == Space::Evex {
            if extra.rounding != Rounding::None
                && (self.flags & LENGTH != 0 && bits & LENGTHS != 0x40
                    || operands
                        .iter()
                        .any(|operand| matches!(operand, Operand::Mem(_))))
            {
                return None;
            }
            if extra.zero
                && (extra.mask == 0 || matches!(operands[0], Operand::Mem(_) | Operand::Mask(_)))
            {
                return None;
            }
            if extra.mask == 0
                && self
                    .kinds
                    .iter()
                    .any(|kind| matches!(kind, Kind::Sv | Kind::Sh))
            {
                return None;
            }
        }
        if self.flags & NOT_BOTH_EAX != 0
            && matches!(operands, [Operand::Reg(first, Width::Long), Operand::Reg(second, _)] if first == second)
        {
            return None;
        }
        Some(bits)
    }
}

impl Assembler {
    pub fn label(&mut self) -> Label {
        self.labels.push((Place::Unbound, 0));
        Label(self.labels.len() as u32 - 1)
    }

    pub fn bind(&mut self, label: Label) {
        self.labels[label.0 as usize] = (
            Place::At(self.bytes.len() as u32),
            self.patches.len() as u32,
        );
    }

    pub fn bind_symbol(&mut self, label: Label, symbol: SymbolId) {
        self.labels[label.0 as usize] = (Place::External(symbol), 0);
    }

    pub fn bind_same(&mut self, label: Label, other: Label) {
        self.labels[label.0 as usize] = self.labels[other.0 as usize];
    }

    pub fn distance(&self, from: Label, to: Label) -> Option<i64> {
        match (self.labels[from.0 as usize], self.labels[to.0 as usize]) {
            ((Place::At(from), before), (Place::At(to), after)) if before == after => {
                Some(to as i64 - from as i64)
            }
            _ => None,
        }
    }

    pub fn align(&mut self, to: u32, fill: Option<u8>, most: u32) {
        if to > 1 {
            self.patches.push(Patch {
                at: self.bytes.len() as u32,
                added: 0,
                what: What::Align { to, fill, most },
            });
        }
    }

    pub fn difference(&mut self, to: Label, from: Label, addend: i64, bytes: u8) {
        let kind = if bytes == 8 {
            RelocKind::Relative64
        } else {
            RelocKind::Relative32
        };
        self.fixups.push(Fixup {
            at: self.bytes.len() as u32,
            bytes,
            to,
            from: Some(from),
            addend,
            kind,
        });
        self.bytes.extend_from_slice(&[0; 8][..bytes as usize]);
    }

    pub fn address(&mut self, address: Address, bytes: u8) {
        self.reference(address, address.addend, bytes);
    }

    pub fn jump(&mut self, inst: Inst, label: Label) -> Result<(), Error> {
        let address = Address {
            target: Target::Label(label),
            addend: 0,
            kind: RelocKind::Call32,
        };
        self.emit(inst, &[Operand::Address(address)])
    }

    pub fn emit(&mut self, inst: Inst, operands: &[Operand]) -> Result<(), Error> {
        self.emit_with(inst, operands, Extra::default())
    }

    pub fn emit_with(
        &mut self,
        inst: Inst,
        operands: &[Operand],
        extra: Extra,
    ) -> Result<(), Error> {
        let start = self.bytes.len();
        let error = |message| Error {
            at: start as u32,
            message,
        };
        for form in FORMS[inst as usize] {
            if let Some(bits) = form.matches(operands, extra) {
                self.bytes.reserve(24);
                return self.encode(form, bits, operands, extra).map_err(error);
            }
        }
        Err(error("no form of this instruction takes these operands"))
    }

    pub fn accepts(inst: Inst, operands: &[Operand], extra: Extra) -> bool {
        FORMS[inst as usize]
            .iter()
            .any(|form| form.matches(operands, extra).is_some())
    }

    fn reference(&mut self, address: Address, addend: i64, bytes: u8) {
        let at = self.bytes.len();
        match address.target {
            Target::Symbol(symbol) => self.relocs.push(Reloc {
                at: at as u64,
                kind: address.kind,
                symbol,
                addend,
            }),
            Target::Label(to) => self.fixups.push(Fixup {
                at: at as u32,
                bytes,
                to,
                from: None,
                addend,
                kind: address.kind,
            }),
        }
        self.bytes.extend_from_slice(&[0; 8][..bytes as usize]);
    }

    fn encode_jump(&mut self, form: &Form, address: Address) -> Result<(), &'static str> {
        if form.flags & SHORT_ADDRESS != 0 {
            self.bytes.push(0x67);
        }
        let conditional = form.map == Map::M0f;
        let only_short = matches!(form.opcode, 0xe0..=0xe3);
        let kind = if form.flags & FIXED != 0 {
            RelocKind::Relative32
        } else {
            address.kind
        };
        if let Target::Label(label) = address.target
            && (conditional || only_short || form.opcode == 0xe9)
        {
            let opcode = match form.opcode {
                0xe9 => 0xeb,
                opcode if conditional => opcode - 0x10,
                opcode => opcode,
            };
            let what = What::Jump {
                opcode,
                label,
                addend: address.addend,
            };
            self.patches.push(Patch {
                at: self.bytes.len() as u32,
                added: 0,
                what,
            });
            self.bytes.extend_from_slice(&[opcode, 0]);
            return Ok(());
        }
        if only_short {
            return Err("this jump only reaches a nearby label");
        }
        if conditional {
            self.bytes.push(0x0f);
        }
        self.bytes.push(form.opcode);
        if form.flags & FIXED != 0 {
            self.bytes.push(form.modrm);
        }
        self.reference(Address { kind, ..address }, address.addend - 4, 4);
        Ok(())
    }

    fn encode(
        &mut self,
        form: &Form,
        bits: u8,
        operands: &[Operand],
        extra: Extra,
    ) -> Result<(), &'static str> {
        use Kind::*;
        if let [Operand::Address(address)] = *operands
            && form.kinds[0] == Rel
        {
            return self.encode_jump(form, address);
        }
        let width = if form.flags & WORD != 0 {
            bits & WIDTHS
        } else {
            8
        };
        let kinds = &form.kinds[..operands.len()];
        let length = if form.flags & LENGTH != 0 {
            bits >> 5
        } else if kinds.iter().any(|kind| matches!(kind, Z | Zm512)) {
            2
        } else {
            (form.flags & L1 != 0 || kinds.iter().any(|kind| matches!(kind, Y | Yn | Ym256))) as u8
        };

        let mut opcode = form.opcode;
        let mut prefix = form.prefix;
        let mut modrm = form.modrm;
        let mut slots = [0u8; 3];
        let mut slot = (form.flags & DIGIT != 0) as usize;
        let mut rm = Rm::None;
        let mut memory = None;
        let mut segment = None;
        let mut immediates = 0u8;
        let mut byte_rex = false;
        let mut high = false;
        for (&kind, operand) in kinds.iter().zip(operands) {
            let number = match *operand {
                Operand::Reg(reg, width) => {
                    byte_rex |= width == Width::Byte && (4..8).contains(&(reg as u8));
                    reg as u8
                }
                Operand::High(reg) => {
                    high = true;
                    reg as u8 + 4
                }
                Operand::Mask(Mask(number)) if kind == K2 => number & !1,
                Operand::Vector(Xmm(number), _)
                | Operand::Mask(Mask(number))
                | Operand::Mmx(number)
                | Operand::Float(number)
                | Operand::Control(number)
                | Operand::Debug(number) => number,
                Operand::Segment(segment) if kind == FsGs => {
                    opcode += (segment as u8 - Segment::Fs as u8) * 8;
                    0
                }
                Operand::Segment(segment) => segment as u8,
                Operand::Imm(_) | Operand::Address(_) => {
                    immediates += match kind {
                        One => 0,
                        I8 | I8s => 1,
                        I16 => 2,
                        Iz if width == 2 => 2,
                        Iz => 4,
                        _ => 8,
                    };
                    continue;
                }
                Operand::Mem(ref mem) => {
                    memory = Some(mem);
                    if kind != Di {
                        segment = mem.segment;
                    }
                    if !matches!(kind, Moffs | Di | Si) {
                        let whole = 16 << length;
                        let unit = match kind {
                            _ if mem.broadcast != 0 => form.broadcast,
                            _ if form.element != 0 => form.element,
                            Vm | Mvl => whole,
                            Hm => whole / 2,
                            Qm => whole / 4,
                            Em => whole / 8,
                            _ => mem.bytes,
                        };
                        rm = Rm::Mem(mem, if form.space == Space::Evex { unit } else { 1 });
                    }
                    continue;
                }
            };
            match kind {
                Al | Ax | Eax | Rax | Av | Cl | Dx | X0 | St0 => {}
                St => modrm += number,
                Rm8 | Rm16 | Rm32 | Rm64 | Rmv | Rmy | Rdm8 | Rdm16 | Nv | Ny | N16 | N32 | N64
                | MmM32 | MmM64 | Nmm | Xn | Yn | Vn | Xm8 | Xm16 | Xm32 | Xm64 | Xm128 | Ym256
                | Zm512 | Vm | Hm | Qm | Em | Kn | Km8 | Km16 | Km32 | Km64 => rm = Rm::Reg(number),
                _ => {
                    slots[slot] = number;
                    slot += 1;
                }
            }
        }
        let [mut reg, mut other, last] = slots;
        if form.flags & REVERSED != 0 {
            (reg, other) = (other, reg);
        }
        if form.flags & TWICE != 0 {
            rm = Rm::Reg(reg);
        }
        if form.flags & PLUS != 0 {
            rm = Rm::Reg(reg);
            reg = 0;
        }
        if form.space == Space::Vex
            && form.map == Map::M0f
            && form.w == W::Ignored
            && extra.prefer != Prefer::Vex3
            && let Rm::Reg(number) = rm
            && number >= 8
        {
            if form.store != 0 && reg < 8 {
                opcode = form.store;
                if opcode == 0xd6 {
                    prefix = Prefix::P66;
                }
                rm = Rm::Reg(reg);
                reg = number;
            } else if form.flags & COMMUTES != 0 && other < 8 {
                rm = Rm::Reg(other);
                other = number;
            }
        }

        if form.flags & WAIT != 0 {
            self.bytes.push(0x9b);
        }
        let mut index = 0;
        let mut base = 0;
        if let Some(mem) = memory {
            if let Some(segment) = segment {
                self.bytes
                    .push([0x26, 0x2e, 0x36, 0x3e, 0x64, 0x65][segment as usize]);
            }
            if mem.narrow {
                self.bytes.push(0x67);
            }
            if let Rm::Mem(..) = rm {
                index = match mem.index {
                    Some(Index::Reg(Reg::Rsp)) => return Err("rsp cannot be an index register"),
                    Some(Index::Reg(reg)) => reg as u8,
                    Some(Index::Vector(Xmm(number), _)) => number,
                    None => 0,
                };
                if let Some(Base::Reg(reg)) = mem.base {
                    base = reg as u8;
                }
            }
        }
        if let Rm::Reg(number) = rm {
            base = number;
            index = number >> 4 << 3;
        }
        if form.flags & SHORT_ADDRESS != 0 {
            self.bytes.push(0x67);
        }

        let wide = form.w == W::W1 || form.w == W::ByWidth && form.flags & WORD != 0 && width == 8;
        let map = form.map as u8;
        let pp = prefix as u8;
        let low = |number: u8, bit: u8| number >> bit & 1;
        match form.space {
            Space::Legacy => {
                if form.flags & WORD != 0 && width == 2 || form.element == 2 && form.map == Map::M38
                {
                    self.bytes.push(0x66);
                }
                if extra.lock {
                    self.bytes.push(0xf0);
                }
                if prefix != Prefix::NP {
                    self.bytes.push([0, 0x66, 0xf3, 0xf2][pp as usize]);
                }
                let rex = (wide as u8) << 3 | low(reg, 3) << 2 | low(index, 3) << 1 | low(base, 3);
                if rex != 0 || byte_rex {
                    if high {
                        return Err("ah, bh, ch and dh cannot be used together with this operand");
                    }
                    self.bytes.push(0x40 | rex);
                }
                match form.map {
                    Map::Base => {}
                    Map::M38 => self.bytes.extend_from_slice(&[0x0f, 0x38]),
                    Map::M3a => self.bytes.extend_from_slice(&[0x0f, 0x3a]),
                    _ => self.bytes.push(0x0f),
                }
            }
            Space::Vex => {
                let tail = (!other & 15) << 3 | length << 2 | pp;
                let short = map == 1
                    && !wide
                    && index & 8 == 0
                    && base & 8 == 0
                    && extra.prefer != Prefer::Vex3;
                if short {
                    self.bytes
                        .extend_from_slice(&[0xc5, (low(reg, 3) ^ 1) << 7 | tail]);
                } else {
                    let top =
                        (low(reg, 3) ^ 1) << 7 | (low(index, 3) ^ 1) << 6 | (low(base, 3) ^ 1) << 5;
                    self.bytes
                        .extend_from_slice(&[0xc4, top | map, (wide as u8) << 7 | tail]);
                }
            }
            Space::Evex => {
                let top = (low(reg, 3) ^ 1) << 7
                    | (low(index, 3) ^ 1) << 6
                    | (low(base, 3) ^ 1) << 5
                    | (low(reg, 4) ^ 1) << 4;
                let vector_index = matches!(
                    memory,
                    Some(Mem {
                        index: Some(Index::Vector(..)),
                        ..
                    })
                );
                let upper = if vector_index { index } else { other };
                let (length, static_bit) = match extra.rounding {
                    Rounding::None => (length, memory.is_some_and(|mem| mem.broadcast != 0)),
                    Rounding::Nearest | Rounding::Suppress => (0, true),
                    Rounding::Down => (1, true),
                    Rounding::Up => (2, true),
                    Rounding::Zero => (3, true),
                };
                self.bytes.extend_from_slice(&[
                    0x62,
                    top | map,
                    (wide as u8) << 7 | (!other & 15) << 3 | 4 | pp,
                    (extra.zero as u8) << 7
                        | length << 5
                        | (static_bit as u8) << 4
                        | (low(upper, 4) ^ 1) << 3
                        | extra.mask,
                ]);
            }
        }

        if form.flags & PLUS != 0 {
            self.bytes.push(opcode + (base & 7));
        } else {
            self.bytes.push(opcode);
            let field = if form.flags & DIGIT != 0 {
                form.modrm
            } else {
                reg & 7
            } << 3;
            match rm {
                _ if form.flags & FIXED != 0 => self.bytes.push(modrm),
                Rm::None => {}
                Rm::Reg(number) => self.bytes.push(0xc0 | field | number & 7),
                Rm::Mem(mem, unit) => {
                    self.encode_memory(mem, field, unit, immediates + (slot == 3) as u8)?
                }
            }
        }

        if slot == 3 {
            self.bytes.push(last << 4);
        }
        for (&kind, operand) in kinds.iter().zip(operands) {
            let bytes = match kind {
                I8 | I8s => 1,
                I16 => 2,
                Iz if width == 2 => 2,
                Iz => 4,
                I64 => 8,
                Moffs if memory.is_some_and(|mem| mem.narrow) => 4,
                Moffs => 8,
                _ => continue,
            };
            match *operand {
                Operand::Imm(value) => self.bytes.extend_from_slice(&value.to_le_bytes()[..bytes]),
                Operand::Address(address) => self.reference(address, address.addend, bytes as u8),
                Operand::Mem(Mem {
                    address: Some(address),
                    disp,
                    ..
                }) => {
                    let kind = if bytes == 8 {
                        RelocKind::Absolute64
                    } else {
                        address.kind
                    };
                    self.reference(
                        Address { kind, ..address },
                        address.addend + disp,
                        bytes as u8,
                    );
                }
                Operand::Mem(Mem { disp, .. }) => {
                    self.bytes.extend_from_slice(&disp.to_le_bytes()[..bytes])
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn encode_memory(
        &mut self,
        mem: &Mem,
        field: u8,
        unit: u8,
        tail: u8,
    ) -> Result<(), &'static str> {
        let scale = match mem.scale {
            1 => 0,
            2 => 1,
            4 => 2,
            8 => 3,
            _ => return Err("the scale must be 1, 2, 4 or 8"),
        } << 6;
        let index = match mem.index {
            Some(Index::Reg(reg)) => Some(reg as u8 & 7),
            Some(Index::Vector(Xmm(number), _)) => Some(number & 7),
            None => None,
        };
        let disp = mem.disp as i32;
        let small = disp % unit as i32 == 0 && i8::try_from(disp / unit as i32).is_ok();
        let long = match (mem.base, index) {
            (Some(Base::Rip), None) => {
                self.bytes.push(field | 5);
                true
            }
            (Some(Base::Rip), Some(_)) => {
                return Err("rip cannot be combined with an index register");
            }
            (None, index) => {
                self.bytes
                    .extend_from_slice(&[field | 4, scale | index.unwrap_or(4) << 3 | 5]);
                true
            }
            (Some(Base::Reg(base)), index) => {
                let base = base as u8 & 7;
                let mode = match mem.address {
                    Some(_) => 0x80,
                    None if disp == 0 && base != 5 => 0,
                    None if small => 0x40,
                    None => 0x80,
                };
                match index {
                    None if base != 4 => self.bytes.push(mode | field | base),
                    index => self.bytes.extend_from_slice(&[
                        mode | field | 4,
                        scale | index.unwrap_or(4) << 3 | base,
                    ]),
                }
                if mode == 0x40 {
                    self.bytes.push((disp / unit as i32) as u8);
                }
                mode == 0x80
            }
        };
        if let Some(address) = mem.address {
            let after = if relative(address.kind) {
                4 + tail as i64
            } else {
                0
            };
            self.reference(address, address.addend + mem.disp - after, 4);
        } else if long {
            self.bytes.extend_from_slice(&disp.to_le_bytes());
        }
        Ok(())
    }

    pub fn finish(mut self) -> Result<Code, Error> {
        self.take_code()
    }

    fn take_code(&mut self) -> Result<Code, Error> {
        let mut shifts = vec![0u32; self.patches.len() + 1];
        let mut first = true;
        loop {
            let mut total = 0;
            let mut settled = !first;
            for (index, patch) in self.patches.iter_mut().enumerate() {
                if shifts[index] != total {
                    settled = false;
                }
                let stretch = total as i64 - shifts[index] as i64;
                shifts[index] = total;
                match patch.what {
                    What::Align { to, most, .. } => {
                        let at = patch.at + total;
                        let padding = at.next_multiple_of(to) - at;
                        patch.added = if padding > most { 0 } else { padding };
                    }
                    What::Jump {
                        opcode,
                        label,
                        addend,
                    } if patch.added == 0 && !first => {
                        let error = |message| Error {
                            at: patch.at,
                            message,
                        };
                        let fits = match self.labels[label.0 as usize] {
                            (Place::Unbound, _) => {
                                return Err(error("this label is never defined"));
                            }
                            (Place::External(_), _) => false,
                            (Place::At(to), before) => {
                                let mut to = (to + shifts[before as usize]) as i64 + addend;
                                if before as usize > index {
                                    to += stretch;
                                }
                                i8::try_from(to - (patch.at + total + 2) as i64).is_ok()
                            }
                        };
                        if !fits {
                            patch.added = match opcode {
                                0xeb => 3,
                                0xe0..=0xe3 => {
                                    return Err(error("this jump only reaches a nearby label"));
                                }
                                _ => 4,
                            };
                            settled = false;
                        }
                    }
                    _ => {}
                }
                total += patch.added;
            }
            if shifts[self.patches.len()] != total {
                shifts[self.patches.len()] = total;
                settled = false;
            }
            if settled {
                break;
            }
            first = false;
        }

        let labels: Vec<Place> = self
            .labels
            .iter()
            .map(|&(place, before)| match place {
                Place::At(at) => Place::At(at + shifts[before as usize]),
                place => place,
            })
            .collect();
        let moved = |at: u32| at + shifts[self.patches.partition_point(|patch| patch.at <= at)];
        if shifts[self.patches.len()] != 0 {
            let old = std::mem::take(&mut self.bytes);
            self.bytes
                .reserve(old.len() + shifts[self.patches.len()] as usize);
            let mut copied = 0;
            for patch in &self.patches {
                self.bytes
                    .extend_from_slice(&old[copied..patch.at as usize]);
                copied = patch.at as usize;
                match patch.what {
                    What::Jump { opcode, .. } => {
                        copied += 2;
                        match opcode {
                            _ if patch.added == 0 => self.bytes.extend_from_slice(&[opcode, 0]),
                            0xeb => self.bytes.extend_from_slice(&[0xe9, 0, 0, 0, 0]),
                            _ => self
                                .bytes
                                .extend_from_slice(&[0x0f, opcode + 0x10, 0, 0, 0, 0]),
                        }
                    }
                    What::Align {
                        fill: Some(fill), ..
                    } => self
                        .bytes
                        .resize(self.bytes.len() + patch.added as usize, fill),
                    What::Align { fill: None, .. } => {
                        let mut left = patch.added as usize;
                        while left > 0 {
                            let nop = NOPS[left.min(NOPS.len()) - 1];
                            self.bytes.extend_from_slice(nop);
                            left -= nop.len();
                        }
                    }
                }
            }
            self.bytes.extend_from_slice(&old[copied..]);
        }

        let mut relocs = std::mem::take(&mut self.relocs);
        for reloc in &mut relocs {
            reloc.at = moved(reloc.at as u32) as u64;
        }
        let before = relocs.len();
        for (patch, shift) in self.patches.iter().zip(&shifts) {
            let What::Jump { label, addend, .. } = patch.what else {
                continue;
            };
            let end = (patch.at + shift + 2 + patch.added) as usize;
            match labels[label.0 as usize] {
                Place::At(to) => {
                    let distance = to as i64 + addend - end as i64;
                    if patch.added == 0 {
                        self.bytes[end - 1] = distance as u8;
                    } else {
                        self.bytes[end - 4..end].copy_from_slice(&(distance as i32).to_le_bytes());
                    }
                }
                Place::External(symbol) => {
                    let at = end as u64 - 4;
                    relocs.push(Reloc {
                        at,
                        kind: RelocKind::Call32,
                        symbol,
                        addend: addend - 4,
                    });
                }
                Place::Unbound => {}
            }
        }
        for fixup in &self.fixups {
            let error = |message| Error {
                at: fixup.at,
                message,
            };
            let at = moved(fixup.at) as i64;
            let from = match fixup.from.map(|label| labels[label.0 as usize]) {
                None => at,
                Some(Place::At(from)) => from as i64,
                Some(Place::External(_)) => {
                    return Err(error("the subtracted label is in another section"));
                }
                Some(Place::Unbound) => return Err(error("this label is never defined")),
            };
            match labels[fixup.to.0 as usize] {
                Place::Unbound => return Err(error("this label is never defined")),
                Place::At(to) => {
                    if fixup.from.is_none() && !relative(fixup.kind) {
                        return Err(error("the address of a label needs a symbol"));
                    }
                    let value = to as i64 + fixup.addend - from;
                    let bytes = fixup.bytes as usize;
                    let bits = bytes as u32 * 8;
                    if bits < 64 && (value >= 1 << bits || value < -(1 << (bits - 1))) {
                        return Err(error("this distance does not fit"));
                    }
                    self.bytes[at as usize..at as usize + bytes]
                        .copy_from_slice(&value.to_le_bytes()[..bytes]);
                }
                Place::External(symbol) => {
                    if fixup.bytes < 4 {
                        return Err(error("this distance does not fit"));
                    }
                    let addend = fixup.addend + at - from;
                    relocs.push(Reloc {
                        at: at as u64,
                        kind: fixup.kind,
                        symbol,
                        addend,
                    });
                }
            }
        }
        if relocs.len() != before {
            relocs.sort_by_key(|reloc| reloc.at);
        }
        self.labels.clear();
        self.patches.clear();
        self.fixups.clear();
        Ok(Code {
            bytes: std::mem::take(&mut self.bytes),
            relocs,
            labels,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const RAX: Operand = Operand::Reg(Reg::Rax, Width::Quad);
    const R9: Operand = Operand::Reg(Reg::R9, Width::Quad);

    fn encode(inst: Inst, operands: &[Operand], extra: Extra) -> Result<String, &'static str> {
        let mut assembler = Assembler::default();
        assembler
            .emit_with(inst, operands, extra)
            .map_err(|error| error.message)?;
        let code = assembler.finish().map_err(|error| error.message)?;
        Ok(code
            .bytes
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect())
    }

    #[test]
    fn operands() {
        let indexed = Mem {
            index: Some(Index::Reg(Reg::R9)),
            scale: 4,
            ..Mem::base(Reg::Rbp, 0, 8)
        };
        let local = Mem {
            segment: Some(Segment::Gs),
            disp: 0x30,
            bytes: 8,
            ..Mem::EMPTY
        };
        for (inst, operands, expected) in [
            (Inst::Mov, [RAX, R9], "4c89c8"),
            (Inst::Mov, [RAX, Operand::Imm(-1)], "48c7c0ffffffff"),
            (Inst::Mov, [RAX, Operand::Mem(indexed)], "4a8b448d00"),
            (Inst::Mov, [RAX, Operand::Mem(local)], "65488b042530000000"),
            (
                Inst::Mov,
                [RAX, Operand::Mem(Mem::base(Reg::R12, 0, 8))],
                "498b0424",
            ),
            (
                Inst::Mov,
                [RAX, Operand::Mem(Mem::base(Reg::Rsp, 128, 8))],
                "488b842480000000",
            ),
            (Inst::Add, [R9, Operand::Imm(127)], "4983c17f"),
            (Inst::Add, [R9, Operand::Imm(128)], "4981c180000000"),
        ] {
            let found = encode(inst, &operands, Extra::default());
            assert_eq!(found.as_deref(), Ok(expected), "{inst:?} {operands:?}");
        }
        let wide = [RAX, Operand::Reg(Reg::Rcx, Width::Byte)];
        assert!(encode(Inst::Add, &wide, Extra::default()).is_err());
    }

    #[test]
    fn vectors() {
        let vector = |number| Operand::Vector(Xmm(number), Length::Z);
        let memory = |disp| {
            Operand::Mem(Mem {
                broadcast: 16,
                ..Mem::base(Reg::Rax, disp, 4)
            })
        };
        let masked = Extra {
            mask: 3,
            zero: true,
            ..Extra::default()
        };
        let rounded = Extra {
            rounding: Rounding::Up,
            ..Extra::default()
        };
        for (last, extra, expected) in [
            (vector(31), Extra::default(), "62916c4858cf"),
            (memory(508), Extra::default(), "62f16c5858487f"),
            (memory(512), Extra::default(), "62f16c58588800020000"),
            (vector(3), masked, "62f16ccb58cb"),
            (vector(3), rounded, "62f16c5858cb"),
        ] {
            let found = encode(Inst::Vaddps, &[vector(1), vector(2), last], extra);
            assert_eq!(found.as_deref(), Ok(expected), "{last:?} {extra:?}");
        }
    }

    #[test]
    fn conditions() {
        for (number, cond) in Cond::ALL.into_iter().enumerate() {
            let number = number as u8;
            assert_eq!(cond as u8, number);
            assert_eq!(cond.inverse() as u8, number ^ 1);
            let low = Operand::Reg(Reg::Rax, Width::Byte);
            for (inst, operands, expected) in [
                (cond.set(), &[low][..], format!("0f{:02x}c0", 0x90 | number)),
                (
                    cond.select(),
                    &[RAX, RAX],
                    format!("480f{:02x}c0", 0x40 | number),
                ),
            ] {
                assert_eq!(encode(inst, operands, Extra::default()), Ok(expected));
            }
        }
    }

    #[test]
    fn jumps_grow_only_when_needed() {
        for (gap, expected) in [(127, 2), (128, 5)] {
            let mut assembler = Assembler::default();
            let end = assembler.label();
            assembler.jump(Inst::Jmp, end).unwrap();
            assembler.bytes.resize(assembler.bytes.len() + gap, 0x90);
            assembler.bind(end);
            let code = assembler.finish().unwrap();
            assert_eq!(code.bytes.len(), gap + expected);
            assert_eq!(
                code.labels[end.0 as usize],
                Place::At((gap + expected) as u32)
            );
        }
        for (gap, expected) in [(126, 2), (127, 6)] {
            let mut assembler = Assembler::default();
            let start = assembler.label();
            assembler.bind(start);
            assembler.bytes.resize(gap, 0x90);
            assembler.jump(Inst::Jne, start).unwrap();
            assert_eq!(assembler.finish().unwrap().bytes.len(), gap + expected);
        }
        let mut assembler = Assembler::default();
        let missing = assembler.label();
        assembler.jump(Inst::Jmp, missing).unwrap();
        assert!(assembler.finish().is_err());
    }

    #[test]
    fn relocations_move_with_their_instruction() {
        let mut assembler = Assembler::default();
        let end = assembler.label();
        assembler.jump(Inst::Je, end).unwrap();
        let global = Operand::Mem(Mem::symbol(7, 8, 4));
        assembler
            .emit(Inst::Mov, &[global, Operand::Imm(5)])
            .unwrap();
        assembler.bytes.resize(200, 0x90);
        assembler.bind(end);
        let code = assembler.finish().unwrap();
        assert_eq!(code.bytes[..8], [0x0f, 0x84, 198, 0, 0, 0, 0xc7, 0x05]);
        let relocs: Vec<_> = code
            .relocs
            .iter()
            .map(|reloc| (reloc.at, reloc.kind, reloc.symbol, reloc.addend))
            .collect();
        assert_eq!(relocs, [(8, RelocKind::Relative32, 7, 0)]);
    }
}
