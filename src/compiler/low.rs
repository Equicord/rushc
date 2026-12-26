mod check;
#[cfg(test)]
pub mod harness;
#[cfg(test)]
mod interpret;
mod optimize;
mod print;
#[cfg(test)]
pub mod random;
pub mod split;

use super::object::{Arch, Os, SymbolId};
use std::ops::Range;

pub type Reg = u32;
pub type SlotId = u32;
pub type BlockId = u32;
pub type PadId = u32;
pub type SignatureId = u32;
pub type AsmId = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target {
    pub arch: Arch,
    pub os: Os,
    pub features: Features,
    pub shared: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Features(pub u128);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    I8,
    I16,
    I32,
    I64,
    F16,
    F32,
    F64,
    V64,
    V128,
    V256,
    V512,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    Reg(Reg),
    Bits(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Base {
    Reg(Reg),
    Slot(SlotId),
    Symbol(SymbolId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Addr {
    pub base: Base,
    pub index: Option<(Reg, u8)>,
    pub offset: i32,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct List {
    pub start: u32,
    pub len: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Unary {
    Neg,
    Not,
    SwapBytes,
    ReverseBits,
    CountOnes,
    LeadingZeros,
    TrailingZeros,
    FloatNeg,
    FloatAbs,
    Sqrt,
    Floor,
    Ceil,
    Truncate,
    RoundEven,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Binary {
    Add,
    Sub,
    Mul,
    DivSigned,
    DivUnsigned,
    RemSigned,
    RemUnsigned,
    And,
    Or,
    Xor,
    Shl,
    ShrSigned,
    ShrUnsigned,
    RotateLeft,
    RotateRight,
    MulHighSigned,
    MulHighUnsigned,
    FloatAdd,
    FloatSub,
    FloatMul,
    FloatDiv,
    FloatMin,
    FloatMax,
    CopySign,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Overflow {
    AddSigned,
    AddUnsigned,
    SubSigned,
    SubUnsigned,
    MulSigned,
    MulUnsigned,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Cond {
    Eq,
    Ne,
    LtSigned,
    LeSigned,
    GtSigned,
    GeSigned,
    LtUnsigned,
    LeUnsigned,
    GtUnsigned,
    GeUnsigned,
    FloatEq,
    FloatNe,
    FloatLt,
    FloatLe,
    FloatGt,
    FloatGe,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Convert {
    Truncate,
    ZeroExtend,
    SignExtend,
    FloatToFloat,
    SignedToFloat,
    UnsignedToFloat,
    FloatToSigned,
    FloatToUnsigned,
    FloatToSignedUnchecked,
    FloatToUnsignedUnchecked,
    Bits,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Order {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AtomicOp {
    Swap,
    Add,
    Sub,
    And,
    Nand,
    Or,
    Xor,
    MaxSigned,
    MinSigned,
    MaxUnsigned,
    MinUnsigned,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Lane {
    I8,
    I16,
    I32,
    I64,
    F16,
    F32,
    F64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reduce {
    Add,
    Mul,
    And,
    Or,
    Xor,
    MinSigned,
    MaxSigned,
    MinUnsigned,
    MaxUnsigned,
    FloatMin,
    FloatMax,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Callee {
    Symbol(SymbolId),
    Import(SymbolId),
    Reg(Reg),
}

#[derive(Clone, Copy, Debug, PartialEq, Hash)]
pub enum Inst {
    Position(u32),
    Copy {
        out: Reg,
        value: Value,
    },
    Address {
        out: Reg,
        addr: Addr,
    },
    Import {
        out: Reg,
        symbol: SymbolId,
    },
    ThreadLocal {
        out: Reg,
        symbol: SymbolId,
        import: bool,
    },
    Load {
        out: Reg,
        addr: Addr,
        volatile: bool,
    },
    Store {
        ty: Type,
        addr: Addr,
        value: Value,
        volatile: bool,
    },
    CopyMemory {
        to: Addr,
        from: Addr,
        size: u32,
        align: u8,
    },
    FillMemory {
        to: Addr,
        byte: u8,
        size: u32,
        align: u8,
    },
    Unary {
        op: Unary,
        out: Reg,
        value: Reg,
    },
    Binary {
        op: Binary,
        out: Reg,
        left: Value,
        right: Value,
    },
    MulAdd {
        out: Reg,
        a: Reg,
        b: Reg,
        c: Reg,
    },
    Overflow {
        op: Overflow,
        out: Reg,
        flag: Reg,
        left: Value,
        right: Value,
    },
    AddWide {
        out: [Reg; 2],
        left: [Value; 2],
        right: [Value; 2],
        carry: Option<Reg>,
        overflow: Option<Reg>,
    },
    SubWide {
        out: [Reg; 2],
        left: [Value; 2],
        right: [Value; 2],
        borrow: Option<Reg>,
        overflow: Option<Reg>,
    },
    MulWide {
        out: [Reg; 2],
        left: Value,
        right: Value,
        signed: bool,
    },
    Funnel {
        out: Reg,
        high: Value,
        low: Value,
        amount: Value,
        left: bool,
    },
    Compare {
        out: Reg,
        ty: Type,
        cond: Cond,
        left: Value,
        right: Value,
    },
    Convert {
        op: Convert,
        out: Reg,
        value: Reg,
    },
    Select {
        out: Reg,
        test: Reg,
        yes: Value,
        no: Value,
    },
    AtomicLoad {
        out: Reg,
        addr: Addr,
        order: Order,
    },
    AtomicStore {
        ty: Type,
        addr: Addr,
        value: Value,
        order: Order,
    },
    AtomicUpdate {
        op: AtomicOp,
        out: Reg,
        addr: Addr,
        value: Value,
        order: Order,
    },
    Exchange {
        out: Reg,
        done: Reg,
        addr: Addr,
        expected: Value,
        new: Value,
        order: Order,
        failure: Order,
        weak: bool,
    },
    ExchangeWide {
        out: [Reg; 2],
        done: Reg,
        addr: Addr,
        expected: [Reg; 2],
        new: [Reg; 2],
        order: Order,
    },
    Fence {
        order: Order,
        compiler_only: bool,
    },
    Call {
        callee: Callee,
        signature: SignatureId,
        args: List,
        results: List,
        unwind: Option<PadId>,
    },
    Catch {
        out: Reg,
        body: Reg,
        data: Reg,
        handler: Reg,
    },
    Asm(AsmId),
    Breakpoint,
    Splat {
        lane: Lane,
        out: Reg,
        value: Reg,
    },
    Extract {
        lane: Lane,
        out: Reg,
        vector: Reg,
        index: u8,
    },
    Insert {
        lane: Lane,
        out: Reg,
        vector: Reg,
        value: Reg,
        index: u8,
    },
    VectorUnary {
        op: Unary,
        lane: Lane,
        out: Reg,
        value: Reg,
    },
    VectorBinary {
        op: Binary,
        lane: Lane,
        out: Reg,
        left: Reg,
        right: Reg,
    },
    VectorShift {
        op: Binary,
        lane: Lane,
        out: Reg,
        value: Reg,
        amount: Value,
    },
    VectorMulAdd {
        lane: Lane,
        out: Reg,
        a: Reg,
        b: Reg,
        c: Reg,
    },
    VectorSaturating {
        op: Overflow,
        lane: Lane,
        out: Reg,
        left: Reg,
        right: Reg,
    },
    VectorCompare {
        cond: Cond,
        lane: Lane,
        out: Reg,
        left: Reg,
        right: Reg,
    },
    VectorSelect {
        lane: Lane,
        out: Reg,
        mask: Reg,
        yes: Reg,
        no: Reg,
    },
    VectorConvert {
        op: Convert,
        from: Lane,
        to: Lane,
        out: Reg,
        value: Reg,
    },
    Shuffle {
        lane: Lane,
        out: Reg,
        left: Reg,
        right: Reg,
        indices: List,
    },
    Bitmask {
        lane: Lane,
        out: Reg,
        value: Reg,
    },
    Reduce {
        op: Reduce,
        lane: Lane,
        out: Reg,
        value: Reg,
    },
    Machine {
        op: u16,
        out: List,
        args: List,
    },
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Hash)]
pub enum Terminator {
    Jump(BlockId),
    Test {
        value: Reg,
        yes: BlockId,
        no: BlockId,
    },
    Branch {
        ty: Type,
        cond: Cond,
        left: Value,
        right: Value,
        yes: BlockId,
        no: BlockId,
    },
    Switch {
        value: Reg,
        cases: List,
        otherwise: BlockId,
    },
    Return(List),
    Resume,
    #[default]
    Unreachable,
    Trap,
}

#[derive(Clone, Debug, Default, Hash)]
pub struct Block {
    pub insts: Range<u32>,
    pub terminator: Terminator,
    pub pad: Option<PadId>,
    pub cold: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PadKind {
    Cleanup,
    Terminate,
}

#[derive(Clone, Copy, Debug, Hash)]
pub struct Pad {
    pub kind: PadKind,
    pub entry: BlockId,
    pub outer: Option<PadId>,
}

#[derive(Clone, Copy, Debug, Hash)]
pub struct Slot {
    pub size: u32,
    pub align: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Convention {
    Rust,
    C,
    Win64,
    Sysv64,
    Vectorcall,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Extend {
    None,
    Zero,
    Sign,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Pass {
    Direct,
    Group { count: u8, even: bool },
    Grouped,
    OnStack { size: u32, align: u32 },
    ResultAddress,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Param {
    pub ty: Type,
    pub pass: Pass,
    pub extend: Extend,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Signature {
    pub convention: Convention,
    pub params: Vec<Param>,
    pub results: Vec<Param>,
    pub fixed: Option<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Place {
    Class(String),
    Named(String),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum AsmOperand {
    In(Place, Value, Type),
    Out {
        place: Place,
        out: Option<Reg>,
        ty: Type,
        late: bool,
    },
    InOut {
        place: Place,
        value: Value,
        out: Option<Reg>,
        ty: Type,
        late: bool,
    },
    Symbol(SymbolId),
    Label(BlockId),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum AsmPart {
    Text(String),
    Operand(u32, Option<char>),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct AsmOptions {
    pub att_syntax: bool,
    pub no_stack: bool,
    pub no_memory: bool,
    pub preserves_flags: bool,
    pub no_return: bool,
}

#[derive(Clone, Debug, Hash)]
pub struct Asm {
    pub parts: Vec<AsmPart>,
    pub operands: Vec<AsmOperand>,
    pub clobbers: Vec<String>,
    pub options: AsmOptions,
    pub next: Option<BlockId>,
    pub unwind: Option<PadId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FrameUse {
    Normal,
    NoUnwindInfo,
}

#[derive(Clone, Debug, Hash)]
pub struct Function {
    pub signature: SignatureId,
    pub features: Features,
    pub params: Vec<Reg>,
    pub regs: Vec<Type>,
    pub slots: Vec<Slot>,
    pub blocks: Vec<Block>,
    pub pads: Vec<Pad>,
    pub insts: Vec<Inst>,
    pub values: Vec<Value>,
    pub cases: Vec<(u64, BlockId)>,
    pub bytes: Vec<u8>,
    pub signatures: Vec<Signature>,
    pub asms: Vec<Asm>,
    pub frame: FrameUse,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Helper {
    CopyMemory,
    FillMemory,
    ProbeStack,
    Floor,
    FloorSingle,
    Ceil,
    CeilSingle,
    Truncate,
    TruncateSingle,
    RoundEven,
    RoundEvenSingle,
    MulAdd,
    MulAddSingle,
    HalfToSingle,
    SingleToHalf,
    DoubleToHalf,
    Personality,
    ThrowInfo,
    ResumeUnwind,
    TlsIndex,
    TlsAddress,
    Catch,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Referent {
    Symbol(SymbolId),
    Helper(Helper),
    Piece(u32),
}

#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct Reference {
    pub at: u32,
    pub kind: super::object::RelocKind,
    pub to: Referent,
    pub addend: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum PieceKind {
    Code,
    ReadOnly,
    UnwindInfo,
    UnwindIndex,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Piece {
    pub kind: PieceKind,
    pub align: u32,
    pub data: Vec<u8>,
    pub references: Vec<Reference>,
}

#[derive(Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Compiled {
    pub pieces: Vec<Piece>,
    pub positions: Vec<(u32, u32)>,
}

impl Helper {
    pub const ALL: [Helper; 22] = [
        Helper::CopyMemory,
        Helper::FillMemory,
        Helper::ProbeStack,
        Helper::Floor,
        Helper::FloorSingle,
        Helper::Ceil,
        Helper::CeilSingle,
        Helper::Truncate,
        Helper::TruncateSingle,
        Helper::RoundEven,
        Helper::RoundEvenSingle,
        Helper::MulAdd,
        Helper::MulAddSingle,
        Helper::HalfToSingle,
        Helper::SingleToHalf,
        Helper::DoubleToHalf,
        Helper::Personality,
        Helper::ThrowInfo,
        Helper::ResumeUnwind,
        Helper::TlsIndex,
        Helper::TlsAddress,
        Helper::Catch,
    ];
}

impl Type {
    pub fn bytes(self) -> u32 {
        match self {
            Type::I8 => 1,
            Type::I16 | Type::F16 => 2,
            Type::I32 | Type::F32 => 4,
            Type::I64 | Type::F64 | Type::V64 => 8,
            Type::V128 => 16,
            Type::V256 => 32,
            Type::V512 => 64,
        }
    }

    pub fn is_int(self) -> bool {
        self as u8 <= Type::I64 as u8
    }
}

impl Lane {
    pub fn bytes(self) -> u32 {
        self.ty().bytes()
    }

    pub fn ty(self) -> Type {
        match self {
            Lane::I8 => Type::I8,
            Lane::I16 => Type::I16,
            Lane::I32 => Type::I32,
            Lane::I64 => Type::I64,
            Lane::F16 => Type::F16,
            Lane::F32 => Type::F32,
            Lane::F64 => Type::F64,
        }
    }

    pub fn is_int(self) -> bool {
        self.ty().is_int()
    }
}

impl List {
    pub fn range(self) -> Range<usize> {
        self.start as usize..(self.start + self.len) as usize
    }
}

impl Inst {
    pub fn is_pure(&self) -> bool {
        match self {
            Inst::Load { volatile, .. } => !volatile,
            Inst::Copy { .. }
            | Inst::Address { .. }
            | Inst::Import { .. }
            | Inst::ThreadLocal { .. }
            | Inst::Unary { .. }
            | Inst::Binary { .. }
            | Inst::MulAdd { .. }
            | Inst::Overflow { .. }
            | Inst::AddWide { .. }
            | Inst::SubWide { .. }
            | Inst::MulWide { .. }
            | Inst::Funnel { .. }
            | Inst::Compare { .. }
            | Inst::Convert { .. }
            | Inst::Select { .. }
            | Inst::Splat { .. }
            | Inst::Extract { .. }
            | Inst::Insert { .. }
            | Inst::VectorUnary { .. }
            | Inst::VectorBinary { .. }
            | Inst::VectorShift { .. }
            | Inst::VectorMulAdd { .. }
            | Inst::VectorSaturating { .. }
            | Inst::VectorCompare { .. }
            | Inst::VectorSelect { .. }
            | Inst::VectorConvert { .. }
            | Inst::Shuffle { .. }
            | Inst::Bitmask { .. }
            | Inst::Reduce { .. } => true,
            _ => false,
        }
    }
}

impl Addr {
    pub fn regs(&self, mut visit: impl FnMut(Reg)) {
        if let Base::Reg(reg) = self.base {
            visit(reg);
        }
        if let Some((reg, _)) = self.index {
            visit(reg);
        }
    }
}

impl Function {
    pub fn fold_constants(&mut self, scalars: &super::ty::Map<SymbolId, (u32, u64)>) {
        #[derive(Clone, Copy)]
        enum Known {
            Exact(u64),
            AtMost(u64),
            Address(SymbolId),
        }
        let mut known = vec![None; self.regs.len()];
        for id in 0..self.blocks.len() {
            let block = &self.blocks[id];
            for i in block.range() {
                let inst = self.insts[i];
                let fact = |value| match value {
                    Value::Reg(r) => known[r as usize].and_then(|(b, n)| (b == id).then_some(n)),
                    Value::Bits(n) => Some(Known::Exact(n)),
                };
                let bits = |value| match fact(value)? {
                    Known::Exact(n) => Some(n),
                    Known::AtMost(_) | Known::Address(_) => None,
                };
                let folded = match inst {
                    Inst::Address {
                        out,
                        addr:
                            Addr {
                                base: Base::Symbol(symbol),
                                offset: 0,
                                index: None,
                            },
                    } => {
                        known[out as usize] = Some((id, Known::Address(symbol)));
                        continue;
                    }
                    Inst::Load {
                        out,
                        addr:
                            Addr {
                                base: Base::Reg(r),
                                offset: 0,
                                index: None,
                            },
                        volatile: false,
                    } if let Some(Known::Address(symbol)) = fact(Value::Reg(r)) => scalars
                        .get(&symbol)
                        .filter(|(size, _)| *size == self.regs[out as usize].bytes())
                        .map(|&(_, n)| (out, n)),
                    Inst::Convert {
                        op: Convert::ZeroExtend,
                        out,
                        value,
                    } => {
                        let value = fact(Value::Reg(value)).unwrap_or_else(|| {
                            Known::AtMost(u64::MAX >> (64 - self.regs[value as usize].bytes() * 8))
                        });
                        if let Known::Exact(n) = value {
                            Some((out, n))
                        } else {
                            known[out as usize] = Some((id, value));
                            continue;
                        }
                    }
                    Inst::Copy { out, value }
                        if let Some(n @ (Known::AtMost(_) | Known::Address(_))) = fact(value) =>
                    {
                        known[out as usize] = Some((id, n));
                        continue;
                    }
                    Inst::Copy { out, value } => bits(value).map(|n| (out, n)),
                    Inst::Compare {
                        out,
                        ty,
                        cond: Cond::LtUnsigned,
                        left,
                        right,
                    } if let Some(Known::AtMost(max)) = fact(left) => bits(right)
                        .filter(|n| max < n & (u64::MAX >> (64 - ty.bytes() * 8)))
                        .map(|_| (out, 1)),
                    Inst::Compare {
                        out,
                        ty,
                        cond,
                        left,
                        right,
                    } if ty.is_int() => bits(left).zip(bits(right)).and_then(|(a, b)| {
                        let mask = u64::MAX >> (64 - ty.bytes() * 8);
                        let (a, b) = (a & mask, b & mask);
                        let result = match cond {
                            Cond::Eq => a == b,
                            Cond::Ne => a != b,
                            Cond::LtUnsigned => a < b,
                            Cond::LeUnsigned => a <= b,
                            Cond::GtUnsigned => a > b,
                            Cond::GeUnsigned => a >= b,
                            _ => return None,
                        };
                        Some((out, u64::from(result)))
                    }),
                    Inst::Binary {
                        out,
                        left,
                        right,
                        op,
                    } => bits(left).zip(bits(right)).and_then(|(a, b)| {
                        Some((
                            out,
                            match op {
                                Binary::Add => a.wrapping_add(b),
                                Binary::Sub => a.wrapping_sub(b),
                                Binary::Mul => a.wrapping_mul(b),
                                Binary::And => a & b,
                                Binary::Or => a | b,
                                Binary::Xor => a ^ b,
                                _ => return None,
                            },
                        ))
                    }),
                    _ => None,
                };
                if let Some((out, n)) = folded
                    && self.regs[out as usize].is_int()
                {
                    let value = n & (u64::MAX >> (64 - self.regs[out as usize].bytes() * 8));
                    known[out as usize] = Some((id, Known::Exact(value)));
                    self.insts[i] = Inst::Copy {
                        out,
                        value: Value::Bits(value),
                    };
                } else {
                    self.defs(&inst, |r| known[r as usize] = None);
                }
            }
            if let Terminator::Test { value, yes, no } = block.terminator
                && let Some((at, Known::Exact(n))) = known[value as usize]
                && at == id
            {
                self.blocks[id].terminator = Terminator::Jump(if n == 0 { no } else { yes });
                continue;
            }
            if let Terminator::Switch {
                value,
                cases,
                otherwise,
            } = block.terminator
            {
                let mask = u64::MAX >> (64 - self.regs[value as usize].bytes() * 8);
                let target = |n| {
                    self.cases[cases.range()]
                        .iter()
                        .find(|(bits, _)| bits & mask == n & mask)
                        .map_or(otherwise, |&(_, to)| to)
                };
                if let Some((at, Known::Exact(n))) = known[value as usize]
                    && at == id
                {
                    self.blocks[id].terminator = Terminator::Jump(target(n));
                    continue;
                }
                let mut source = value;
                let mut insts = &self.insts[block.range()];
                if let [
                    rest @ ..,
                    Inst::Copy {
                        out,
                        value: Value::Reg(r),
                    },
                ] = insts
                    && *out == value
                {
                    source = *r;
                    insts = rest;
                }
                if let Some(&Inst::Select {
                    out,
                    test,
                    yes: Value::Bits(a),
                    no: Value::Bits(b),
                }) = insts.last()
                    && out == source
                    && test != source
                    && test != value
                {
                    self.blocks[id].terminator = Terminator::Test {
                        value: test,
                        yes: target(a),
                        no: target(b),
                    };
                }
            }
        }
    }

    pub fn uses(&self, inst: &Inst, mut visit: impl FnMut(Reg)) {
        let visit = &mut visit;
        let mut values = |values: &[Value]| {
            for value in values {
                if let Value::Reg(reg) = *value {
                    visit(reg);
                }
            }
        };
        match *inst {
            Inst::Position(_)
            | Inst::Import { .. }
            | Inst::ThreadLocal { .. }
            | Inst::Fence { .. }
            | Inst::Breakpoint => {}
            Inst::Copy { value, .. } => values(&[value]),
            Inst::Address { addr, .. }
            | Inst::Load { addr, .. }
            | Inst::AtomicLoad { addr, .. }
            | Inst::FillMemory { to: addr, .. } => addr.regs(visit),
            Inst::Store { addr, value, .. }
            | Inst::AtomicStore { addr, value, .. }
            | Inst::AtomicUpdate { addr, value, .. } => {
                values(&[value]);
                addr.regs(visit);
            }
            Inst::CopyMemory { to, from, .. } => {
                to.regs(&mut *visit);
                from.regs(visit);
            }
            Inst::Unary { value, .. }
            | Inst::Convert { value, .. }
            | Inst::Splat { value, .. }
            | Inst::VectorUnary { value, .. }
            | Inst::VectorConvert { value, .. }
            | Inst::Bitmask { value, .. }
            | Inst::Reduce { value, .. } => visit(value),
            Inst::Binary { left, right, .. }
            | Inst::Overflow { left, right, .. }
            | Inst::MulWide { left, right, .. }
            | Inst::Compare { left, right, .. } => values(&[left, right]),
            Inst::MulAdd { a, b, c, .. } | Inst::VectorMulAdd { a, b, c, .. } => {
                visit(a);
                visit(b);
                visit(c);
            }
            Inst::AddWide { left, right, .. } | Inst::SubWide { left, right, .. } => {
                values(&left);
                values(&right);
            }
            Inst::Funnel {
                high, low, amount, ..
            } => values(&[high, low, amount]),
            Inst::Select { test, yes, no, .. } => values(&[Value::Reg(test), yes, no]),
            Inst::Exchange {
                addr,
                expected,
                new,
                ..
            } => {
                values(&[expected, new]);
                addr.regs(visit);
            }
            Inst::ExchangeWide {
                addr,
                expected,
                new,
                ..
            } => {
                expected.into_iter().chain(new).for_each(&mut *visit);
                addr.regs(visit);
            }
            Inst::Call { callee, args, .. } => {
                values(&self.values[args.range()]);
                if let Callee::Reg(reg) = callee {
                    visit(reg);
                }
            }
            Inst::Catch {
                body,
                data,
                handler,
                ..
            } => {
                visit(body);
                visit(data);
                visit(handler);
            }
            Inst::Asm(id) => {
                for operand in &self.asms[id as usize].operands {
                    if let AsmOperand::In(_, value, _) | AsmOperand::InOut { value, .. } = operand {
                        values(&[*value]);
                    }
                }
            }
            Inst::Extract { vector, .. } => visit(vector),
            Inst::Insert { vector, value, .. } => {
                visit(vector);
                visit(value);
            }
            Inst::VectorBinary { left, right, .. }
            | Inst::VectorSaturating { left, right, .. }
            | Inst::VectorCompare { left, right, .. }
            | Inst::Shuffle { left, right, .. } => {
                visit(left);
                visit(right);
            }
            Inst::VectorShift { value, amount, .. } => values(&[Value::Reg(value), amount]),
            Inst::VectorSelect { mask, yes, no, .. } => {
                visit(mask);
                visit(yes);
                visit(no);
            }
            Inst::Machine { args, .. } => values(&self.values[args.range()]),
        }
    }

    pub fn defs(&self, inst: &Inst, mut visit: impl FnMut(Reg)) {
        match *inst {
            Inst::Position(_)
            | Inst::Store { .. }
            | Inst::CopyMemory { .. }
            | Inst::FillMemory { .. }
            | Inst::AtomicStore { .. }
            | Inst::Fence { .. }
            | Inst::Breakpoint => {}
            Inst::Copy { out, .. }
            | Inst::Address { out, .. }
            | Inst::Import { out, .. }
            | Inst::ThreadLocal { out, .. }
            | Inst::Load { out, .. }
            | Inst::Unary { out, .. }
            | Inst::Binary { out, .. }
            | Inst::MulAdd { out, .. }
            | Inst::Funnel { out, .. }
            | Inst::Compare { out, .. }
            | Inst::Convert { out, .. }
            | Inst::Select { out, .. }
            | Inst::AtomicLoad { out, .. }
            | Inst::AtomicUpdate { out, .. }
            | Inst::Catch { out, .. }
            | Inst::Splat { out, .. }
            | Inst::Extract { out, .. }
            | Inst::Insert { out, .. }
            | Inst::VectorUnary { out, .. }
            | Inst::VectorBinary { out, .. }
            | Inst::VectorShift { out, .. }
            | Inst::VectorMulAdd { out, .. }
            | Inst::VectorSaturating { out, .. }
            | Inst::VectorCompare { out, .. }
            | Inst::VectorSelect { out, .. }
            | Inst::VectorConvert { out, .. }
            | Inst::Shuffle { out, .. }
            | Inst::Bitmask { out, .. }
            | Inst::Reduce { out, .. } => visit(out),
            Inst::Overflow { out, flag, .. } => {
                visit(out);
                visit(flag);
            }
            Inst::AddWide {
                out,
                carry: first,
                overflow: second,
                ..
            }
            | Inst::SubWide {
                out,
                borrow: first,
                overflow: second,
                ..
            } => out
                .into_iter()
                .chain(first)
                .chain(second)
                .for_each(&mut visit),
            Inst::MulWide { out, .. } => out.into_iter().for_each(&mut visit),
            Inst::Exchange { out, done, .. } => {
                visit(out);
                visit(done);
            }
            Inst::ExchangeWide { out, done, .. } => out.into_iter().chain([done]).for_each(visit),
            Inst::Call { results: list, .. } | Inst::Machine { out: list, .. } => {
                for value in &self.values[list.range()] {
                    if let Value::Reg(reg) = *value {
                        visit(reg);
                    }
                }
            }
            Inst::Asm(id) => {
                for operand in &self.asms[id as usize].operands {
                    if let AsmOperand::Out { out: Some(out), .. }
                    | AsmOperand::InOut { out: Some(out), .. } = operand
                    {
                        visit(*out);
                    }
                }
            }
        }
    }

    pub fn end_uses(&self, end: &Terminator, mut visit: impl FnMut(Reg)) {
        let mut value = |value: Value| {
            if let Value::Reg(reg) = value {
                visit(reg);
            }
        };
        match *end {
            Terminator::Test { value: reg, .. } | Terminator::Switch { value: reg, .. } => {
                value(Value::Reg(reg));
            }
            Terminator::Branch { left, right, .. } => {
                value(left);
                value(right);
            }
            Terminator::Return(list) => self.values[list.range()].iter().for_each(|it| value(*it)),
            Terminator::Jump(_)
            | Terminator::Resume
            | Terminator::Unreachable
            | Terminator::Trap => {}
        }
    }

    pub fn successors(&self, id: BlockId, mut visit: impl FnMut(BlockId)) {
        let block = &self.blocks[id as usize];
        if let Some(Inst::Asm(id)) = self.insts[block.range()].last() {
            let asm = &self.asms[*id as usize];
            for operand in &asm.operands {
                if let AsmOperand::Label(label) = operand {
                    visit(*label);
                }
            }
            if let Some(next) = asm.next {
                return visit(next);
            }
        }
        match block.terminator {
            Terminator::Jump(to) => visit(to),
            Terminator::Test { yes, no, .. } | Terminator::Branch { yes, no, .. } => {
                visit(yes);
                visit(no);
            }
            Terminator::Switch {
                cases, otherwise, ..
            } => {
                self.cases[cases.range()].iter().for_each(|it| visit(it.1));
                visit(otherwise);
            }
            Terminator::Resume => {
                let pad = block.pad.map(|pad| &self.pads[pad as usize]);
                if let Some(outer) = pad.and_then(|pad| pad.outer) {
                    visit(self.pads[outer as usize].entry);
                }
            }
            Terminator::Return(_) | Terminator::Unreachable | Terminator::Trap => {}
        }
    }

    pub fn unwind(&self, inst: &Inst) -> Option<PadId> {
        match *inst {
            Inst::Call { unwind, .. } => unwind,
            Inst::Asm(id) => self.asms[id as usize].unwind,
            _ => None,
        }
    }
}

impl Block {
    pub fn range(&self) -> Range<usize> {
        self.insts.start as usize..self.insts.end as usize
    }
}
