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
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    Reg(Reg),
    Bits(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Base {
    Reg(Reg),
    Slot(SlotId),
    Symbol(SymbolId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Addr {
    pub base: Base,
    pub index: Option<(Reg, u8)>,
    pub offset: i32,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct List {
    pub start: u32,
    pub len: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Overflow {
    AddSigned,
    AddUnsigned,
    SubSigned,
    SubUnsigned,
    MulSigned,
    MulUnsigned,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lane {
    I8,
    I16,
    I32,
    I64,
    F16,
    F32,
    F64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Callee {
    Symbol(SymbolId),
    Import(SymbolId),
    Reg(Reg),
}

#[derive(Clone, Copy, Debug, PartialEq)]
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

#[derive(Clone, Copy, Debug, Default, PartialEq)]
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

#[derive(Clone, Debug, Default)]
pub struct Block {
    pub insts: Range<u32>,
    pub terminator: Terminator,
    pub pad: Option<PadId>,
    pub cold: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PadKind {
    Cleanup,
    Terminate,
}

#[derive(Clone, Copy, Debug)]
pub struct Pad {
    pub kind: PadKind,
    pub entry: BlockId,
    pub outer: Option<PadId>,
}

#[derive(Clone, Copy, Debug)]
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Place {
    Class(String),
    Named(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AsmPart {
    Text(String),
    Operand(u32, Option<char>),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AsmOptions {
    pub att_syntax: bool,
    pub no_stack: bool,
    pub no_memory: bool,
    pub preserves_flags: bool,
    pub no_return: bool,
}

#[derive(Clone, Debug)]
pub struct Asm {
    pub parts: Vec<AsmPart>,
    pub operands: Vec<AsmOperand>,
    pub clobbers: Vec<String>,
    pub options: AsmOptions,
    pub next: Option<BlockId>,
    pub unwind: Option<PadId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameUse {
    Normal,
    NoUnwindInfo,
}

#[derive(Debug)]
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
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
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Referent {
    Symbol(SymbolId),
    Helper(Helper),
    Piece(u32),
}

#[derive(Clone, Copy, Debug)]
pub struct Reference {
    pub at: u32,
    pub kind: super::object::RelocKind,
    pub to: Referent,
    pub addend: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PieceKind {
    Code,
    ReadOnly,
    UnwindInfo,
    UnwindIndex,
}

#[derive(Debug)]
pub struct Piece {
    pub kind: PieceKind,
    pub align: u32,
    pub data: Vec<u8>,
    pub references: Vec<Reference>,
}

#[derive(Debug, Default)]
pub struct Compiled {
    pub pieces: Vec<Piece>,
    pub positions: Vec<(u32, u32)>,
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
        match self {
            Lane::I8 => 1,
            Lane::I16 | Lane::F16 => 2,
            Lane::I32 | Lane::F32 => 4,
            Lane::I64 | Lane::F64 => 8,
        }
    }
}

impl List {
    pub fn range(self) -> Range<usize> {
        self.start as usize..(self.start + self.len) as usize
    }
}
