pub mod emit;
mod system;
mod table;
pub mod text;

use super::object::{Reloc, RelocKind, SymbolId};
use table::*;

pub use super::x64::{Address, Code, Error, Label, Place, Target};
pub use table::{Inst, NAMES};
pub use text::Step;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Reg(pub u8);

impl Reg {
    pub const FP: Reg = Reg(29);
    pub const LR: Reg = Reg(30);
    pub const ZR: Reg = Reg(31);
    pub const SP: Reg = Reg(63);

    fn field(self) -> u32 {
        self.0 as u32 & 31
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Vreg(pub u8);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Width {
    W,
    X,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Shape {
    B8,
    B16,
    H4,
    H8,
    S2,
    S4,
    D1,
    D2,
    B,
    H,
    S,
    D,
    Q,
    B2,
    B4,
    H2,
    Q1,
}

impl Shape {
    pub fn element(self) -> u32 {
        use Shape::*;
        match self {
            B8 | B16 | B | B2 | B4 => 1,
            H4 | H8 | H | H2 => 2,
            S2 | S4 | S => 4,
            D1 | D2 | D => 8,
            Q | Q1 => 16,
        }
    }

    pub fn bytes(self) -> u32 {
        use Shape::*;
        match self {
            B => 1,
            H | B2 => 2,
            S | B4 | H2 => 4,
            B8 | H4 | S2 | D1 | D => 8,
            B16 | H8 | S4 | D2 | Q | Q1 => 16,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Shift {
    Lsl,
    Lsr,
    Asr,
    Ror,
    Msl,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Extend {
    Uxtb,
    Uxth,
    Uxtw,
    Uxtx,
    Sxtb,
    Sxth,
    Sxtw,
    Sxtx,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Cond {
    Eq,
    Ne,
    Hs,
    Lo,
    Mi,
    Pl,
    Vs,
    Vc,
    Hi,
    Ls,
    Ge,
    Lt,
    Gt,
    Le,
    Al,
    Nv,
}

impl Cond {
    pub const ALL: [Cond; 16] = [
        Cond::Eq,
        Cond::Ne,
        Cond::Hs,
        Cond::Lo,
        Cond::Mi,
        Cond::Pl,
        Cond::Vs,
        Cond::Vc,
        Cond::Hi,
        Cond::Ls,
        Cond::Ge,
        Cond::Lt,
        Cond::Gt,
        Cond::Le,
        Cond::Al,
        Cond::Nv,
    ];

    pub fn inverse(self) -> Cond {
        Cond::ALL[self as usize ^ 1]
    }

    pub fn jump(self) -> Inst {
        use Inst::*;
        [
            Beq, Bne, Bhs, Blo, Bmi, Bpl, Bvs, Bvc, Bhi, Bls, Bge, Blt, Bgt, Ble, Bal, Bnv,
        ][self as usize]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Offset,
    Pre,
    Post,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Offset {
    Imm(i64),
    Reg(Reg, Width, Extend, Option<u8>),
    Address(Address),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mem {
    pub base: Reg,
    pub offset: Offset,
    pub mode: Mode,
}

impl Mem {
    pub fn base(base: Reg, offset: i64) -> Mem {
        Mem {
            base,
            offset: Offset::Imm(offset),
            mode: Mode::Offset,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Operand {
    Reg(Reg, Width),
    Shifted(Reg, Width, Shift, u8),
    Extended(Reg, Width, Extend, u8),
    Vector(Vreg, Shape),
    Lane(Vreg, Shape, u8),
    List(Vreg, u8, Shape),
    ListLane(Vreg, u8, Shape, u8),
    Imm(i64),
    ShiftedImm(i64, Shift, u8),
    Real(f64),
    Cond(Cond),
    Mem(Mem),
    Address(Address),
    System(u16),
    State(u16),
}

#[derive(Clone, Copy, Debug)]
struct Patch {
    at: u32,
    added: u32,
    what: What,
}

#[derive(Clone, Copy, Debug)]
enum What {
    Branch {
        label: Label,
        addend: i64,
        reach: i64,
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
    pub rigid: bool,
    labels: Vec<(Place, u32)>,
    patches: Vec<Patch>,
    fixups: Vec<Fixup>,
}

const NOP: u32 = 0xd503201f;
const UNKNOWN: &str = "this label is never defined";
const FAR: &str = "this label is too far away or not aligned";
const LOCAL: &str = "this instruction only reaches a label in its own section";

pub fn bitmask(value: u64, width: Width) -> Option<u32> {
    let value = match width {
        Width::X => value,
        Width::W if matches!(value >> 32, 0 | 0xffff_ffff) => value << 32 | value & 0xffff_ffff,
        Width::W => return None,
    };
    if value == 0 || value == u64::MAX {
        return None;
    }
    let mut size = 64;
    while size > 2 && value == value.rotate_right(size / 2) {
        size /= 2;
    }
    let mask = u64::MAX >> (64 - size);
    let element = value & mask;
    let ones = element.count_ones();
    let start = if element & 1 == 0 {
        element.trailing_zeros()
    } else {
        size - (element << (64 - size)).leading_ones()
    };
    if value.rotate_right(start) & mask != (1 << ones) - 1 {
        return None;
    }
    let rotate = (size - start) % size;
    let length = (size * 2).wrapping_neg() & 0x3f | (ones - 1);
    Some(((size == 64) as u32) << 12 | rotate << 6 | length)
}

pub fn float_immediate(value: f64) -> Option<u32> {
    let bits = value.to_bits();
    let exponent = (bits >> 52 & 0x7ff) as i32 - 1023;
    if bits << 16 != 0 || !(-3..=4).contains(&exponent) {
        return None;
    }
    let small = (exponent <= 0) as u32;
    let low = (exponent + 3) as u32 & 3;
    Some(((bits >> 63) as u32) << 7 | small << 6 | low << 4 | (bits >> 48 & 15) as u32)
}

fn unsigned(value: i64, bits: u8, at: u8) -> Option<u32> {
    (0..1 << bits)
        .contains(&value)
        .then_some((value as u32) << at)
}

fn signed(value: i64, bits: u8, scale: u32, at: u8) -> Option<u32> {
    let half = 1 << (bits - 1);
    let scaled = value >> scale;
    (scaled << scale == value && (-half..half).contains(&scaled))
        .then_some((scaled as u32 & ((1 << bits) - 1)) << at)
}

fn halfword(value: u64, width: Width) -> Option<u32> {
    let place = value.trailing_zeros() % 64 / 16;
    let half = value >> (place * 16);
    (half <= 0xffff && (width == Width::X || place < 2)).then_some(place << 21 | (half as u32) << 5)
}

fn split(value: u32) -> u32 {
    value >> 5 << 16 | (value & 31) << 5
}

fn page_offset(kind: RelocKind) -> bool {
    matches!(
        kind,
        RelocKind::PageOffset12
            | RelocKind::GotPageOffset12
            | RelocKind::ThreadPageOffset12
            | RelocKind::ThreadOffsetLow12
    )
}

fn displace(word: u32, distance: i64) -> Option<u32> {
    let field = if word & 0x7c00_0000 == 0x1400_0000 {
        signed(distance, 26, 2, 0)?
    } else if word & 0x7e00_0000 == 0x3600_0000 {
        signed(distance, 14, 2, 5)?
    } else if word & 0x9f00_0000 == 0x1000_0000 {
        let value = signed(distance, 21, 0, 0)?;
        (value & 3) << 29 | value >> 2 << 5
    } else {
        signed(distance, 19, 2, 5)?
    };
    Some(word | field)
}

impl Kind {
    fn admits(self, operand: &Operand) -> u8 {
        use Kind::*;
        let yes = |fits: bool| if fits { ALL } else { 0 };
        let by_width = |width: Width| match width {
            Width::W => WORDS,
            Width::X => DOUBLES,
        };
        match *operand {
            Operand::Reg(reg, width) => {
                let zero = reg != Reg::SP;
                match self {
                    R(_) | Both | Shifted | Rotated | Extended if zero => by_width(width),
                    Rsp(_) if reg != Reg::ZR => by_width(width),
                    W(_) | EvenW(_) | NextW => yes(zero && width == Width::W),
                    X(_) | EvenX(_) | NextX => yes(zero && width == Width::X),
                    Xsp(_) => yes(reg != Reg::ZR && width == Width::X),
                    Any(_) => yes(zero),
                    General(_) if zero && width == Width::W => !DOUBLES,
                    General(_) if zero => DOUBLES,
                    _ => 0,
                }
            }
            Operand::Shifted(reg, width, shift, _) => {
                let fits = match self {
                    Rotated => shift != Shift::Msl,
                    Shifted => matches!(shift, Shift::Lsl | Shift::Lsr | Shift::Asr),
                    Extended => shift == Shift::Lsl,
                    _ => false,
                };
                yes(fits && reg != Reg::SP) & by_width(width)
            }
            Operand::Extended(reg, width, extend, _) if self == Extended && reg != Reg::SP => {
                let whole = matches!(extend, Extend::Uxtx | Extend::Sxtx);
                match (width, whole) {
                    (Width::W, true) => WORDS,
                    (Width::W, false) => WORDS | DOUBLES,
                    (Width::X, true) => DOUBLES,
                    (Width::X, false) => 0,
                }
            }
            Operand::Vector(_, shape) => {
                let index = shape as u32;
                let lengths = |low, high| match shape {
                    _ if shape == low => LOW,
                    _ if shape == high => HIGH,
                    _ => 0,
                };
                match self {
                    V(_) | Same if index < 8 => 1 << index,
                    Wide(_) => match shape {
                        Shape::H8 => BYTES,
                        Shape::S4 => HALVES,
                        Shape::D2 => WORDS,
                        Shape::Q1 => DOUBLES,
                        _ => 0,
                    },
                    Paired(_) if (2..8).contains(&index) => 1 << (index - 2),
                    F(_) if (8..12).contains(&index) => 3 << ((index - 8) * 2),
                    WideF(_) if (9..12).contains(&index) => 3 << ((index - 9) * 2),
                    ByteV(_) => lengths(Shape::B8, Shape::B16),
                    HalfV(_) => lengths(Shape::H4, Shape::H8),
                    WordV(_) => lengths(Shape::S2, Shape::S4),
                    Narrow(_) => lengths(Shape::H2, Shape::H4),
                    Is(wanted, _) => yes(shape == wanted),
                    _ => 0,
                }
            }
            Operand::Lane(_, shape, _) => match self {
                Index5(_) | Index4 | Element | Complex => match shape {
                    Shape::B if !matches!(self, Element | Complex) => BYTES,
                    Shape::H => HALVES,
                    Shape::S => WORDS,
                    Shape::D => DOUBLES,
                    _ => 0,
                },
                ElementIs(wanted) | Picked(wanted, ..) => yes(shape == wanted),
                Top(_) => yes(shape == Shape::D),
                _ => 0,
            },
            Operand::List(_, count, shape) => match self {
                List(wanted) if count == wanted && (shape as u32) < 8 => 1 << shape as u32,
                Table => yes(shape == Shape::B16),
                From(wanted, element) => yes(count == wanted && shape == element),
                _ => 0,
            },
            Operand::ListLane(_, count, shape, _) => match self {
                ListLane(wanted) => yes(count == wanted),
                ListTop => yes(count == 1 && shape == Shape::D),
                _ => 0,
            },
            Operand::Imm(_) => yes(matches!(
                self,
                Add | Subtract
                    | Bits
                    | NotBits
                    | Half
                    | Move
                    | MoveNot
                    | U(..)
                    | Times(..)
                    | Signed8
                    | Below(_)
                    | Left
                    | Lsb
                    | Count
                    | Last
                    | Fraction
                    | Bit
                    | Rel26
                    | Rel19
                    | Rel14
                    | Literal
                    | Here
                    | Page
                    | Domain
                    | Zero
                    | Real(_)
                    | RealSplit
                    | RealZero
                    | Quarter(_)
                    | HalfTurn
                    | Right
                    | Up
                    | Whole
                    | Spread
                    | Mask
                    | Slide
            )),
            Operand::ShiftedImm(_, shift, _) => match self {
                Add | Half | Spread => yes(shift == Shift::Lsl),
                Ones => yes(shift == Shift::Msl),
                _ => 0,
            },
            Operand::Real(_) => yes(matches!(self, Real(_) | RealSplit | RealZero)),
            Operand::Cond(_) => yes(matches!(self, Test(_) | Inverse)),
            Operand::Mem(ref mem) => {
                let immediate = matches!(mem.offset, Offset::Imm(_));
                let indexed = matches!(mem.offset, Offset::Reg(..));
                yes(match self {
                    Scaled => mem.mode == Mode::Offset && !indexed,
                    Indexed => mem.mode == Mode::Offset && indexed,
                    Near(mode) | Far(mode) | Pair(mode) | Signed(mode) => {
                        mem.mode == mode && immediate
                    }
                    Base => mem.mode == Mode::Offset && mem.offset == Offset::Imm(0),
                    After | AfterElements => mem.mode == Mode::Post && (immediate || indexed),
                    Step(mode, by) => mem.mode == mode && mem.offset == Offset::Imm(by as i64),
                    _ => false,
                })
            }
            Operand::Address(address) => yes(match self {
                Rel26 | Rel19 | Rel14 | Literal | Here => true,
                Page => matches!(
                    address.kind,
                    RelocKind::Page21 | RelocKind::GotPage21 | RelocKind::ThreadPage21
                ),
                Add => page_offset(address.kind) || address.kind == RelocKind::ThreadOffsetHigh12,
                _ => false,
            }),
            Operand::System(_) => yes(self == System),
            Operand::State(_) => yes(self == State),
            _ => 0,
        }
    }
}

impl Form {
    fn matches(&self, operands: &[Operand]) -> Option<u32> {
        if operands.len() != self.count as usize {
            return None;
        }
        let mut bits = self.only;
        for (kind, operand) in self.kinds.iter().zip(operands) {
            bits &= kind.admits(operand);
        }
        (bits != 0).then(|| bits.trailing_zeros())
    }

    fn immediate(
        &self,
        index: usize,
        value: i64,
        operands: &[Operand],
        variant: u32,
    ) -> Option<u32> {
        use Kind::*;
        let kind = self.kinds[index];
        let size = variant >> 1;
        let bits = 8 << size;
        let width = if size == 3 { Width::X } else { Width::W };
        let inside = (0..bits).contains(&value);
        let after_lsb = || match operands[index - 1] {
            Operand::Imm(lsb) => value >= 1 && value + lsb <= bits,
            _ => false,
        };
        Some(match kind {
            Add if value & 0xfff == 0 && value != 0 => 1 << 22 | unsigned(value >> 12, 12, 10)?,
            Add => unsigned(value, 12, 10)?,
            Subtract if value < 0 && value & 0xfff == 0 => {
                1 << 22 | unsigned(-(value >> 12), 12, 10)?
            }
            Subtract if value < 0 => unsigned(value.checked_neg()?, 12, 10)?,
            Bits => bitmask(value as u64, width)? << 10,
            NotBits => bitmask(!value as u64, width)? << 10,
            Half => unsigned(value, 16, 5)?,
            Move | MoveNot => {
                let flipped = if kind == Move { value } else { !value };
                let value = match width {
                    Width::X => flipped as u64,
                    Width::W if (-0x8000_0000..=0xffff_ffff).contains(&value) => {
                        flipped as u32 as u64
                    }
                    Width::W => return None,
                };
                halfword(value, width)?
            }
            U(at, bits) => unsigned(value, bits, at)?,
            Times(at, bits, scale) if value & ((1 << scale) - 1) == 0 => {
                unsigned(value >> scale, bits, at)?
            }
            Signed8 => signed(value, 8, 0, 10)?,
            Below(at) if inside => (value as u32) << at,
            Left if inside => {
                (((bits - value) % bits) as u32) << 16 | ((bits - 1 - value) as u32) << 10
            }
            Lsb if inside => (((bits - value) % bits) as u32) << 16,
            Count if after_lsb() => (value as u32 - 1) << 10,
            Last if after_lsb() => match operands[index - 1] {
                Operand::Imm(lsb) => ((value + lsb) as u32 - 1) << 10,
                _ => return None,
            },
            Fraction if (1..=bits).contains(&value) => (64 - value as u32) << 10,
            Bit if inside => (value as u32 >> 5) << 31 | (value as u32 & 31) << 19,
            Rel26 | Rel19 | Rel14 | Literal | Here => displace(self.opcode, value)? & !self.opcode,
            Page => {
                let value = signed(value, 21, 12, 0)?;
                (value & 3) << 29 | value >> 2 << 5
            }
            Domain if (16..32).contains(&value) && value & 3 == 0 => (value as u32 - 16) << 8,
            Zero | RealZero if value == 0 => 0,
            Real(at) => float_immediate(value as f64)? << at,
            RealSplit => split(float_immediate(value as f64)?),
            Quarter(at) if (0..360).contains(&value) && value % 90 == 0 => {
                (value as u32 / 90) << at
            }
            HalfTurn if value == 90 => 0,
            HalfTurn if value == 270 => 1 << 12,
            Right if (1..=bits).contains(&value) => ((bits * 2 - value) as u32) << 16,
            Up if inside => ((bits + value) as u32) << 16,
            Whole if value == bits => 0,
            Spread => split(unsigned(value, 8, 0)?),
            Mask => {
                let mut packed = 0;
                for byte in 0..8 {
                    match value >> (byte * 8) & 0xff {
                        0 => {}
                        0xff => packed |= 1 << byte,
                        _ => return None,
                    }
                }
                split(packed)
            }
            Slide if (0..8 << (variant & 1)).contains(&value) => (value as u32) << 11,
            _ => return None,
        })
    }

    fn lane(&self, kind: Kind, number: u32, shape: Shape, lane: u32, size: u32) -> Option<u32> {
        use Kind::*;
        if let Picked(_, at, bits) = kind {
            return Some(number << 16 | unsigned(lane as i64, bits, at)?);
        }
        if lane * shape.bytes() >= 16 {
            return None;
        }
        Some(match kind {
            Index5(at) => number << at | (lane * 2 + 1) << (16 + size),
            Index4 => number << 5 | lane << (11 + size),
            Top(at) if lane == 1 => number << at,
            Complex if lane * shape.bytes() < 8 => {
                let place = if shape == Shape::H {
                    (lane & 1) << 21 | lane >> 1 << 11
                } else {
                    lane << 11
                };
                number << 16 | place
            }
            Element | ElementIs(_) => {
                let (place, limit) = match shape {
                    Shape::H => (lane >> 2 << 11 | (lane & 3) << 20, 16),
                    Shape::D => (lane << 11, 32),
                    _ => (lane >> 1 << 11 | (lane & 1) << 21, 32),
                };
                if number >= limit {
                    return None;
                }
                number << 16 | place
            }
            _ => return None,
        })
    }

    fn memory(&self, kind: Kind, mem: &Mem, operands: &[Operand], size: u32) -> Option<u32> {
        use Kind::*;
        if mem.base == Reg::ZR {
            return None;
        }
        let scale = if self.fit & QUAD != 0 { 4 } else { size };
        let field = match (mem.offset, kind) {
            (Offset::Imm(value), Scaled) if value & ((1 << scale) - 1) == 0 => {
                unsigned(value >> scale, 12, 10)?
            }
            (Offset::Imm(value), Near(_)) => signed(value, 9, 0, 12)?,
            (Offset::Imm(value), Far(_)) => signed(value, 9, 4, 12)?,
            (Offset::Imm(value), Pair(_)) => signed(value, 7, scale, 15)?,
            (Offset::Imm(value), Signed(_)) => {
                let value = signed(value, 10, 3, 0)?;
                value >> 9 << 22 | (value & 0x1ff) << 12
            }
            (Offset::Imm(_), Base | Step(..)) => 0,
            (Offset::Imm(value), After | AfterElements) => {
                let bytes = match operands[0] {
                    Operand::List(_, count, shape) if kind == After => shape.bytes() * count as u32,
                    Operand::List(_, count, shape) | Operand::ListLane(_, count, shape, _) => {
                        shape.element() * count as u32
                    }
                    _ => return None,
                };
                if value != bytes as i64 {
                    return None;
                }
                31 << 16
            }
            (Offset::Reg(reg, width, extend, amount), Indexed) => {
                let wanted = match extend {
                    Extend::Uxtw | Extend::Sxtw => Width::W,
                    Extend::Uxtx | Extend::Sxtx => Width::X,
                    _ => return None,
                };
                let shifted = match amount {
                    Some(amount) if amount as u32 == scale => 1 << 12,
                    None | Some(0) => 0,
                    _ => return None,
                };
                if width != wanted || reg == Reg::SP {
                    return None;
                }
                reg.field() << 16 | (extend as u32) << 13 | shifted
            }
            (Offset::Reg(Reg(number @ 0..31), Width::X, Extend::Uxtx, None), _) => {
                (number as u32) << 16
            }
            (Offset::Address(address), _) if page_offset(address.kind) => 0,
            _ => return None,
        };
        Some(mem.base.field() << 5 | field)
    }

    fn field(&self, index: usize, operands: &[Operand], variant: u32) -> Option<u32> {
        use Kind::*;
        let kind = self.kinds[index];
        let size = variant >> 1;
        let bits = 8 << size;
        let wide = size == 3;
        let usual = if wide { 0x6000 } else { 0x4000 };
        Some(match operands[index] {
            Operand::Reg(reg, _) => {
                let number = reg.field();
                match kind {
                    R(at) | Rsp(at) | W(at) | X(at) | Xsp(at) | Any(at) => number << at,
                    General(at) => number << at | 1 << (16 + size),
                    Both => number << 5 | number << 16,
                    EvenW(at) | EvenX(at) if number & 1 == 0 => number << at,
                    NextW | NextX => match operands[index - 1] {
                        Operand::Reg(before, _) if before.field() + 1 == number => 0,
                        _ => return None,
                    },
                    Shifted | Rotated => number << 16,
                    Extended => number << 16 | usual,
                    _ => return None,
                }
            }
            Operand::Shifted(reg, _, _, amount) if kind == Extended => {
                reg.field() << 16
                    | usual
                    | if amount <= 4 {
                        (amount as u32) << 10
                    } else {
                        return None;
                    }
            }
            Operand::Shifted(reg, _, shift, amount) if (amount as i64) < bits => {
                reg.field() << 16 | (shift as u32) << 22 | (amount as u32) << 10
            }
            Operand::Extended(reg, _, extend, amount @ 0..=4) => {
                reg.field() << 16 | (extend as u32) << 13 | (amount as u32) << 10
            }
            Operand::Vector(Vreg(number), _) => {
                let number = number as u32;
                match kind {
                    V(at)
                    | Wide(at)
                    | Paired(at)
                    | F(at)
                    | WideF(at)
                    | ByteV(at)
                    | HalfV(at)
                    | WordV(at)
                    | Narrow(at)
                    | Is(_, at) => number << at,
                    Same => number << 5 | number << 16,
                    _ => return None,
                }
            }
            Operand::Lane(Vreg(number), shape, lane) => {
                self.lane(kind, number as u32, shape, lane as u32, size)?
            }
            Operand::List(Vreg(number), count, _) => match kind {
                Table => (number as u32) << 5 | (count as u32 - 1) << 13,
                From(..) => (number as u32) << 5,
                _ => number as u32,
            },
            Operand::ListLane(Vreg(number), _, shape, lane) => {
                let lane = lane as u32 * shape.bytes();
                let class = match shape {
                    _ if kind == ListTop => 0,
                    Shape::B => 0,
                    Shape::H => 0x4000,
                    Shape::S => 0x8000,
                    Shape::D => 0x8400,
                    _ => return None,
                };
                if lane >= 16 {
                    return None;
                }
                number as u32 | class | lane >> 3 << 30 | (lane & 7) << 10
            }
            Operand::Imm(value) => self.immediate(index, value, operands, variant)?,
            Operand::ShiftedImm(value, _, amount) => {
                let amount = amount as u32;
                match kind {
                    Add if matches!(amount, 0 | 12) => {
                        (amount / 12) << 22 | unsigned(value, 12, 10)?
                    }
                    Half if amount.is_multiple_of(16) && (amount as i64) < bits => {
                        (amount / 16) << 21 | unsigned(value, 16, 5)?
                    }
                    Spread if amount.is_multiple_of(8) && (amount as i64) < bits => {
                        (amount / 8) << 13 | split(unsigned(value, 8, 0)?)
                    }
                    Ones if matches!(amount, 8 | 16) => {
                        (amount / 16) << 12 | split(unsigned(value, 8, 0)?)
                    }
                    _ => return None,
                }
            }
            Operand::Real(value) => match kind {
                Real(at) => float_immediate(value)? << at,
                RealSplit => split(float_immediate(value)?),
                RealZero if value.to_bits() == 0 => 0,
                _ => return None,
            },
            Operand::Cond(cond) => match kind {
                Test(at) => (cond as u32) << at,
                Inverse if (cond as u32) < 14 => (cond.inverse() as u32) << 12,
                _ => return None,
            },
            Operand::Mem(ref mem) => self.memory(kind, mem, operands, size)?,
            Operand::Address(address) => {
                ((address.kind == RelocKind::ThreadOffsetHigh12) as u32) << 22
            }
            Operand::System(bits) | Operand::State(bits) => (bits as u32) << 5,
            _ => return None,
        })
    }

    fn encode(&self, variant: u32, operands: &[Operand]) -> Option<u32> {
        let size = variant >> 1;
        let wide = size >> 1 & size;
        let mut word = self.opcode;
        for (flag, field) in [
            (Q, (variant & 1) << 30),
            (SIZE, size << 22),
            (SZ, (size & 1) << 22),
            (SF, wide << 31),
            (N, wide << 22),
            (TOP, wide << 15),
            (SIZE30, size << 30),
            (SZ30, (size & 1) << 30),
            (SIZE10, size << 10),
            (FTYPE, [0, 3, 0, 1][size as usize] << 22),
            (IMMH, 1 << (19 + size)),
        ] {
            if self.fit & flag != 0 {
                word |= field;
            }
        }
        for index in 0..operands.len() {
            word |= self.field(index, operands, variant)?;
        }
        Some(word)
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
        self.refer(address, bytes);
        self.bytes.extend_from_slice(&[0; 8][..bytes as usize]);
    }

    pub fn jump(&mut self, inst: Inst, label: Label) -> Result<(), Error> {
        let address = Address {
            target: Target::Label(label),
            addend: 0,
            kind: RelocKind::Branch26,
        };
        self.emit(inst, &[Operand::Address(address)])
    }

    pub fn emit(&mut self, inst: Inst, operands: &[Operand]) -> Result<(), Error> {
        let at = self.bytes.len() as u32;
        let mut message = "no form of this instruction takes these operands";
        for form in FORMS[inst as usize] {
            let Some(variant) = form.matches(operands) else {
                continue;
            };
            let Some(word) = form.encode(variant, operands) else {
                message = "an operand of this instruction is out of range";
                continue;
            };
            for (&kind, operand) in form.kinds.iter().zip(operands) {
                if let Operand::Address(address)
                | Operand::Mem(Mem {
                    offset: Offset::Address(address),
                    ..
                }) = *operand
                {
                    let (kind, reach) = match kind {
                        Kind::Rel26 => (RelocKind::Branch26, 0),
                        Kind::Rel19 => (RelocKind::Branch19, 1 << 20),
                        Kind::Rel14 => (RelocKind::Branch14, 1 << 15),
                        Kind::Literal | Kind::Here
                            if matches!(address.target, Target::Symbol(_)) =>
                        {
                            return Err(Error { at, message: LOCAL });
                        }
                        Kind::Literal | Kind::Here => (RelocKind::Relative32, 0),
                        _ => (address.kind, 0),
                    };
                    match address.target {
                        Target::Label(label) if reach != 0 && !self.rigid => {
                            self.patches.push(Patch {
                                at,
                                added: 0,
                                what: What::Branch {
                                    label,
                                    addend: address.addend,
                                    reach,
                                },
                            })
                        }
                        _ => self.refer(Address { kind, ..address }, 0),
                    }
                }
            }
            self.bytes.extend_from_slice(&word.to_le_bytes());
            return Ok(());
        }
        Err(Error { at, message })
    }

    pub fn accepts(inst: Inst, operands: &[Operand]) -> bool {
        FORMS[inst as usize].iter().any(|form| {
            form.matches(operands)
                .is_some_and(|variant| form.encode(variant, operands).is_some())
        })
    }

    pub fn constant(&mut self, reg: Reg, width: Width, value: u64) {
        let (value, width, places) = match width {
            Width::X if value >> 32 != 0 => (value, width, 4),
            _ => (value & 0xffff_ffff, Width::W, 2),
        };
        let operands = [Operand::Reg(reg, width), Operand::Imm(value as i64)];
        if self.emit(Inst::Mov, &operands).is_ok() {
            return;
        }
        let half = |place: u32| value >> (place * 16) & 0xffff;
        let count = |usual| (0..places).filter(|&place| half(place) != usual).count();
        let negative = count(0xffff) < count(0);
        let usual = if negative { 0xffff } else { 0 };
        let set = (width as u32) << 31 | reg.field();
        let insert = |place: u32| 0x7280_0000 | set | place << 21 | (half(place) as u32) << 5;
        let mut words = [0; 4];
        let mut length = 0;
        if count(usual) > 2
            && let Some((mask, place)) = (0..16).find_map(|pair| {
                let (to, from) = (pair / 4, pair % 4);
                let base = value & !(0xffff << (to * 16)) | half(from) << (to * 16);
                Some((bitmask(base, width)?, to))
            })
        {
            words[0] = 0x3200_03e0 | set | mask << 10;
            words[1] = insert(place);
            length = 2;
        } else {
            for place in (0..places).filter(|&place| half(place) != usual) {
                words[length] = match length {
                    0 if negative => {
                        let half = !half(place) as u32 & 0xffff;
                        0x1280_0000 | set | place << 21 | half << 5
                    }
                    0 => insert(place) & !0x2000_0000,
                    _ => insert(place),
                };
                length += 1;
            }
        }
        for word in &words[..length] {
            self.bytes.extend_from_slice(&word.to_le_bytes());
        }
    }

    fn refer(&mut self, address: Address, bytes: u8) {
        let at = self.bytes.len() as u32;
        match address.target {
            Target::Symbol(symbol) => self.relocs.push(Reloc {
                at: at as u64,
                kind: address.kind,
                symbol,
                addend: address.addend,
            }),
            Target::Label(to) => self.fixups.push(Fixup {
                at,
                bytes,
                to,
                from: None,
                addend: address.addend,
                kind: address.kind,
            }),
        }
    }

    fn word(&self, at: usize) -> u32 {
        let bytes = &self.bytes[at..at + 4];
        u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
    }

    pub fn finish(mut self) -> Result<Code, Error> {
        let mut shifts = vec![0u32; self.patches.len() + 1];
        let mut first = true;
        loop {
            let mut total = 0;
            let mut settled = !first;
            for (index, patch) in self.patches.iter_mut().enumerate() {
                settled &= shifts[index] == total;
                let stretch = total as i64 - shifts[index] as i64;
                shifts[index] = total;
                match patch.what {
                    What::Align { to, most, .. } => {
                        let at = patch.at + total;
                        let padding = at.next_multiple_of(to) - at;
                        patch.added = if padding > most { 0 } else { padding };
                    }
                    What::Branch {
                        label,
                        addend,
                        reach,
                    } if patch.added == 0 && !first => {
                        let error = |message| Error {
                            at: patch.at,
                            message,
                        };
                        match self.labels[label.0 as usize] {
                            (Place::Unbound, _) => return Err(error(UNKNOWN)),
                            (Place::External(_), _) => {}
                            (Place::At(to), before) => {
                                let mut to = (to + shifts[before as usize]) as i64 + addend;
                                if before as usize > index {
                                    to += stretch;
                                }
                                let distance = to - (patch.at + total) as i64;
                                if !(-reach..reach).contains(&distance) {
                                    let at = patch.at as usize;
                                    if self.bytes[at + 3] == 0x54 && self.bytes[at] & 14 == 14 {
                                        return Err(error(FAR));
                                    }
                                    patch.added = 4;
                                    settled = false;
                                }
                            }
                        }
                    }
                    _ => {}
                }
                total += patch.added;
            }
            settled &= shifts[self.patches.len()] == total;
            shifts[self.patches.len()] = total;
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
        let grown = shifts[self.patches.len()] as usize;
        if grown != 0 {
            let old = std::mem::take(&mut self.bytes);
            self.bytes.reserve(old.len() + grown);
            let mut copied = 0;
            for patch in &self.patches {
                self.bytes
                    .extend_from_slice(&old[copied..patch.at as usize]);
                copied = patch.at as usize;
                let added = patch.added as usize;
                match patch.what {
                    What::Branch { .. } if added == 0 => {}
                    What::Branch { .. } => {
                        self.bytes.extend_from_slice(&old[copied..copied + 4]);
                        self.bytes.extend_from_slice(&0x1400_0000u32.to_le_bytes());
                        copied += 4;
                    }
                    What::Align {
                        fill: Some(fill), ..
                    } => self.bytes.resize(self.bytes.len() + added, fill),
                    What::Align { fill: None, .. } => {
                        self.bytes.resize(self.bytes.len() + added % 4, 0);
                        for _ in 0..added / 4 {
                            self.bytes.extend_from_slice(&NOP.to_le_bytes());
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
            let What::Branch {
                label,
                addend,
                reach,
            } = patch.what
            else {
                continue;
            };
            let mut at = (patch.at + shift) as usize;
            let mut word = self.word(at);
            match labels[label.0 as usize] {
                Place::At(to) => {
                    if patch.added != 0 {
                        let opposite = if word >> 24 == 0x54 { 1 } else { 1 << 24 };
                        let skip = (word ^ opposite) | 2 << 5;
                        self.bytes[at..at + 4].copy_from_slice(&skip.to_le_bytes());
                        at += 4;
                        word = self.word(at);
                    }
                    let Some(word) = displace(word, to as i64 + addend - at as i64) else {
                        return Err(Error {
                            at: patch.at,
                            message: FAR,
                        });
                    };
                    self.bytes[at..at + 4].copy_from_slice(&word.to_le_bytes());
                }
                Place::External(symbol) => relocs.push(Reloc {
                    at: at as u64,
                    kind: if reach == 1 << 15 {
                        RelocKind::Branch14
                    } else {
                        RelocKind::Branch19
                    },
                    symbol,
                    addend,
                }),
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
                Some(Place::Unbound) => return Err(error(UNKNOWN)),
            };
            let place = at as usize;
            let bytes = fixup.bytes as usize;
            let relative = matches!(
                fixup.kind,
                RelocKind::Relative32
                    | RelocKind::Relative64
                    | RelocKind::Branch26
                    | RelocKind::Branch19
                    | RelocKind::Branch14
            );
            match labels[fixup.to.0 as usize] {
                Place::Unbound => return Err(error(UNKNOWN)),
                Place::At(_) if fixup.from.is_none() && !relative => {
                    return Err(error("the address of a label needs a symbol"));
                }
                Place::At(to) if bytes == 0 => {
                    let distance = to as i64 + fixup.addend - from;
                    let word = displace(self.word(place), distance).ok_or(error(FAR))?;
                    self.bytes[place..place + 4].copy_from_slice(&word.to_le_bytes());
                }
                Place::At(to) => {
                    let value = to as i64 + fixup.addend - from;
                    let bits = bytes as u32 * 8;
                    if bits < 64 && (value >= 1 << bits || value < -(1 << (bits - 1))) {
                        return Err(error("this distance does not fit"));
                    }
                    self.bytes[place..place + bytes].copy_from_slice(&value.to_le_bytes()[..bytes]);
                }
                Place::External(_) if bytes == 0 && fixup.kind == RelocKind::Relative32 => {
                    return Err(error(LOCAL));
                }
                Place::External(symbol) => {
                    if (1..4).contains(&bytes) {
                        return Err(error("this distance does not fit"));
                    }
                    relocs.push(Reloc {
                        at: at as u64,
                        kind: fixup.kind,
                        symbol,
                        addend: fixup.addend + at - from,
                    });
                }
            }
        }
        if relocs.len() != before {
            relocs.sort_by_key(|reloc| reloc.at);
        }
        Ok(Code {
            bytes: self.bytes,
            relocs,
            labels,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const X0: Operand = Operand::Reg(Reg(0), Width::X);
    const X1: Operand = Operand::Reg(Reg(1), Width::X);
    const W0: Operand = Operand::Reg(Reg(0), Width::W);
    const W1: Operand = Operand::Reg(Reg(1), Width::W);

    fn words(code: &Code) -> Vec<u32> {
        code.bytes
            .chunks(4)
            .map(|word| u32::from_le_bytes(word.try_into().unwrap()))
            .collect()
    }

    #[test]
    fn operands() {
        let vector = |number| Operand::Vector(Vreg(number), Shape::S4);
        let indexed = Mem {
            offset: Offset::Reg(Reg(10), Width::W, Extend::Uxtw, Some(4)),
            ..Mem::base(Reg(9), 0)
        };
        let before = Mem {
            mode: Mode::Pre,
            ..Mem::base(Reg(1), -8)
        };
        let after = Mem {
            mode: Mode::Post,
            ..Mem::base(Reg::SP, 32)
        };
        let q3 = Operand::Vector(Vreg(3), Shape::Q);
        let frame = Operand::Reg(Reg::FP, Width::X);
        let link = Operand::Reg(Reg::LR, Width::X);
        let stack = Operand::Reg(Reg::SP, Width::X);
        let x7 = Operand::Reg(Reg(7), Width::X);
        let w3 = Operand::Reg(Reg(3), Width::W);
        let w4 = Operand::Reg(Reg(4), Width::W);
        let shifted = Operand::Shifted(Reg(5), Width::W, Shift::Lsl, 7);
        let extended = Operand::Extended(Reg(3), Width::W, Extend::Sxtw, 2);
        let lane = Operand::Lane(Vreg(2), Shape::S, 3);
        let list = Operand::List(Vreg(31), 2, Shape::B16);
        let high = Operand::ShiftedImm(0xbeef, Shift::Lsl, 48);
        let greater = Operand::Cond(Cond::Gt);
        for (inst, operands, expected) in [
            (Inst::Add, &[X0, stack, Operand::Imm(16)][..], 0x910043e0),
            (Inst::Sub, &[w3, w4, shifted], 0x4b051c83),
            (
                Inst::Add,
                &[X1, Operand::Reg(Reg(2), Width::X), extended],
                0x8b23c841,
            ),
            (Inst::And, &[X0, X1, Operand::Imm(0xff)], 0x92401c20),
            (Inst::Movk, &[x7, high], 0xf2f7dde7),
            (
                Inst::Csel,
                &[W0, W1, Operand::Reg(Reg(2), Width::W), greater],
                0x1a82c020,
            ),
            (
                Inst::Ldr,
                &[X0, Operand::Mem(Mem::base(Reg(1), 32760))],
                0xf97ffc20,
            ),
            (
                Inst::Ldr,
                &[X0, Operand::Mem(Mem::base(Reg(1), 1))],
                0xf8401020,
            ),
            (Inst::Ldr, &[X0, Operand::Mem(before)], 0xf85f8c20),
            (Inst::Str, &[q3, Operand::Mem(indexed)], 0x3caa5923),
            (Inst::Ldp, &[frame, link, Operand::Mem(after)], 0xa8c27bfd),
            (Inst::Fmla, &[vector(0), vector(1), lane], 0x4fa21820),
            (
                Inst::Ld1,
                &[list, Operand::Mem(Mem::base(Reg(0), 0))],
                0x4c40a01f,
            ),
            (
                Inst::Fmov,
                &[Operand::Vector(Vreg(0), Shape::D), Operand::Real(-0.5)],
                0x1e7c1000,
            ),
            (Inst::Mrs, &[X0, Operand::System(0xde82)], 0xd53bd040),
        ] {
            let mut assembler = Assembler::default();
            assembler.emit(inst, operands).unwrap();
            let code = assembler.finish().unwrap();
            assert_eq!(words(&code), [expected], "{inst:?} {operands:?}");
        }
        for (inst, operands) in [
            (Inst::Add, [X0, W0, X1]),
            (Inst::And, [X0, X1, Operand::Imm(5)]),
            (Inst::Add, [X0, X1, Operand::Imm(0x1001000)]),
            (Inst::Sub, [Operand::Reg(Reg::ZR, Width::X), stack, stack]),
        ] {
            assert!(!Assembler::accepts(inst, &operands), "{operands:?}");
        }
    }

    #[test]
    fn constants() {
        for (width, value, expected) in [
            (Width::X, 0, &[0x52800000][..]),
            (Width::X, u64::MAX, &[0x92800000]),
            (Width::X, 0xffff_ffff, &[0x12800000]),
            (Width::X, 0x5555_5555_5555_5555, &[0xb200f3e0]),
            (Width::X, 0x1234_0000_0000_0000, &[0xd2e24680]),
            (Width::W, 0x1234_5678, &[0x528acf00, 0x72a24680]),
            (Width::X, 0xffff_1234_ffff_5678, &[0x929530e0, 0xf2c24680]),
            (Width::X, 0x5555_5555_1234_5555, &[0xb200f3e0, 0xf2a24680]),
            (
                Width::X,
                0x1234_5678_9abc_def0,
                &[0xd29bde00, 0xf2b35780, 0xf2cacf00, 0xf2e24680],
            ),
        ] {
            let mut assembler = Assembler::default();
            assembler.constant(Reg(0), width, value);
            assert_eq!(words(&assembler.finish().unwrap()), expected, "{value:#x}");
        }
    }

    #[test]
    fn bitmasks() {
        let mut count = 0;
        for size in [2, 4, 8, 16, 32, 64] {
            for ones in 1..size {
                for rotate in 0..size {
                    let element = ((1u128 << ones) - 1) as u64;
                    let mut value = 0;
                    for place in (0..64).step_by(size) {
                        value |= element << place;
                    }
                    let fields = bitmask(value.rotate_right(rotate as u32), Width::X).unwrap();
                    let length = (size as u32 * 2).wrapping_neg() & 0x3f | (ones as u32 - 1);
                    let expected = ((size == 64) as u32) << 12 | (rotate as u32) << 6 | length;
                    assert_eq!(fields, expected, "{size} {ones} {rotate}");
                    count += 1;
                }
            }
        }
        assert_eq!(count, 5334);
        for value in [0, u64::MAX, 5, 0x1234, 0xffff_0000_ffff_0001] {
            assert_eq!(bitmask(value, Width::X), None);
        }
        assert_eq!(bitmask(0xffff_ffff, Width::W), None);
        assert_eq!(bitmask(1 << 32, Width::W), None);
    }

    #[test]
    fn far_branches_jump_over() {
        let tested = [W0, Operand::Imm(3)];
        for (inst, operands, distance, expected) in [
            (Inst::Tbz, &tested[..], 32764, &[0x361bffe0][..]),
            (Inst::Tbz, &tested, 32768, &[0x37180040, 0x14002000]),
            (Inst::Tbz, &tested, -32768, &[0x361c0000]),
            (Inst::Tbz, &tested, -32772, &[0x37180040, 0x17ffdffe]),
            (Inst::Beq, &[], 1048572, &[0x547fffe0]),
            (Inst::Beq, &[], 1048576, &[0x54000041, 0x14040000]),
            (Inst::Cbz, &[X1], -1048576, &[0xb4800001]),
            (Inst::Cbz, &[X1], -1048580, &[0xb5000041, 0x17fbfffe]),
        ] {
            let mut assembler = Assembler::default();
            let label = assembler.label();
            let target = Operand::Address(Address {
                target: Target::Label(label),
                addend: 0,
                kind: RelocKind::Branch26,
            });
            let operands = [operands, &[target]].concat();
            let fill = i32::unsigned_abs(distance) as usize;
            if distance < 0 {
                assembler.bind(label);
                assembler.bytes.resize(fill, 0);
                assembler.emit(inst, &operands).unwrap();
            } else {
                assembler.emit(inst, &operands).unwrap();
                assembler.bytes.resize(fill, 0);
                assembler.bind(label);
            }
            let end = assembler.label();
            assembler.bind(end);
            let code = assembler.finish().unwrap();
            let at = if distance < 0 { fill / 4 } else { 0 };
            assert_eq!(words(&code)[at..][..expected.len()], *expected);
            let length = fill + if distance < 0 { 4 } else { 0 } + (expected.len() - 1) * 4;
            assert_eq!(code.bytes.len(), length);
            assert_eq!(code.labels[end.0 as usize], Place::At(length as u32));
        }
    }

    #[test]
    fn grown_branches_move_everything_after_them() {
        let mut assembler = Assembler::default();
        let far = assembler.label();
        let near = assembler.label();
        let table = assembler.label();
        assembler.jump(Inst::Bne, far).unwrap();
        assembler.jump(Inst::B, near).unwrap();
        assembler
            .emit(
                Inst::Bl,
                &[Operand::Address(Address {
                    target: Target::Symbol(7),
                    addend: 0,
                    kind: RelocKind::Branch26,
                })],
            )
            .unwrap();
        assembler.align(16, None, u32::MAX);
        assembler.bind(near);
        assembler.jump(Inst::Bl, near).unwrap();
        assembler.bind(table);
        assembler.difference(far, table, 0, 4);
        assembler.bytes.resize(1 << 20, 0);
        assembler.bind(far);
        let code = assembler.finish().unwrap();
        assert_eq!(
            words(&code)[..6],
            [
                0x54000040, 0x14040000, 0x14000002, 0x94000000, 0x94000000, 0xffff0
            ],
        );
        assert_eq!(code.relocs.len(), 1);
        assert_eq!((code.relocs[0].at, code.relocs[0].symbol), (12, 7));
    }

    #[test]
    fn rigid_branches_do_not_grow() {
        let mut assembler = Assembler {
            rigid: true,
            ..Assembler::default()
        };
        let label = assembler.label();
        assembler.jump(Inst::Beq, label).unwrap();
        assembler.bytes.resize(1 << 20, 0);
        assembler.bind(label);
        assert_eq!(assembler.finish().unwrap_err().message, FAR);
    }
}
