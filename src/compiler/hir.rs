pub use super::ast::{Binary, BlockKind, Unary};
use super::ast::{Constness, Polarity};
use super::resolve::{ItemId, ModuleId, Reach, Res};
use super::token::Symbol;
use std::rc::Rc;

pub type ExprId = u32;
pub type PatId = u32;
pub type TypeId = u32;
pub type LocalId = u32;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Span {
    pub at: u32,
    pub mark: u32,
}

#[derive(Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Tree {
    pub exprs: Vec<Expr>,
    pub pats: Vec<Pat>,
    pub types: Vec<Type>,
    pub locals: Vec<Local>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Lifetime {
    Param(u32),
    Bound(u32, u32),
    Static,
    Infer,
    ObjectDefault,
}

#[derive(Clone, Copy, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum Target {
    Def(Res),
    SelfType(ItemId),
    SelfCtor(ItemId),
    Param(u32),
    Local(LocalId),
    Qualified,
    Error,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Path {
    pub target: Target,
    pub qself: Option<TypeId>,
    pub segments: Vec<Segment>,
    pub resolved: usize,
    pub span: Span,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Segment {
    pub name: Symbol,
    pub args: Option<Box<Args>>,
}

#[derive(Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Args {
    pub args: Vec<Arg>,
    pub constraints: Vec<Constraint>,
    pub parenthesized: bool,
}

#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub enum Arg {
    Lifetime(Lifetime),
    Type(TypeId),
    Const(ExprId),
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Constraint {
    pub name: Symbol,
    pub args: Option<Box<Args>>,
    pub kind: ConstraintKind,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub enum ConstraintKind {
    Type(TypeId),
    Const(ExprId),
    Bounds(Vec<Bound>),
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Type {
    pub kind: TypeKind,
    pub span: Span,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub enum TypeKind {
    Path(Path),
    Ref(Lifetime, bool, TypeId),
    Ptr(bool, TypeId),
    Slice(TypeId),
    Array(TypeId, ExprId),
    Tuple(Vec<TypeId>),
    Fn(Box<FnPtr>),
    Opaque(Vec<Bound>),
    Dyn(Vec<Bound>, Lifetime),
    Pattern(TypeId, PatId),
    NotNull(TypeId),
    UnsafeBinder(u32, TypeId),
    Never,
    Infer,
    Error,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct FnPtr {
    pub lifetimes: u32,
    pub is_unsafe: bool,
    pub abi: Option<Symbol>,
    pub params: Vec<TypeId>,
    pub variadic: bool,
    pub output: Option<TypeId>,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub enum Bound {
    Lifetime(Lifetime),
    Trait(TraitBound),
    Use(Vec<Symbol>),
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct TraitBound {
    pub lifetimes: u32,
    pub constness: Constness,
    pub polarity: Polarity,
    pub path: Path,
}

#[derive(Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Generics {
    pub parent: Option<ItemId>,
    pub first: u32,
    pub params: Vec<GenericParam>,
    pub clauses: Vec<Clause>,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct GenericParam {
    pub name: Symbol,
    pub kind: GenericKind,
    pub span: Span,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub enum GenericKind {
    Lifetime,
    Type {
        default: Option<TypeId>,
        synthetic: bool,
    },
    Const {
        ty: TypeId,
        default: Option<ExprId>,
    },
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub enum Clause {
    Lifetime(Lifetime, Vec<Lifetime>),
    Type {
        lifetimes: u32,
        ty: TypeId,
        bounds: Vec<Bound>,
    },
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Local {
    pub name: Symbol,
    pub mutable: bool,
    pub span: Span,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Pat {
    pub kind: PatKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum BindMode {
    Move,
    Ref,
    RefMut,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub enum PatKind {
    Wild,
    Never,
    Rest,
    Bind(BindMode, LocalId, Option<PatId>),
    Value(ExprId),
    Range(Option<ExprId>, Option<ExprId>, bool),
    Path(Path),
    TupleStruct(Path, Vec<PatId>, Option<usize>),
    Struct(Path, Vec<(Symbol, PatId)>, bool),
    Tuple(Vec<PatId>, Option<usize>),
    Slice(Vec<PatId>, Option<PatId>, Vec<PatId>),
    Ref(bool, PatId),
    Box(PatId),
    Deref(PatId),
    Or(Vec<PatId>),
    Guard(PatId, ExprId),
    Error,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum Lit {
    Int(u128, Symbol),
    Float(Symbol, Symbol),
    Str(Symbol),
    Bytes(Rc<[u8]>),
    CStr(Rc<[u8]>),
    Char(char),
    Byte(u8),
    Bool(bool),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum MatchSource {
    Match,
    For,
    Try,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum LoopSource {
    Loop,
    While,
    For,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub enum ExprKind {
    Lit(Lit),
    Path(Path),
    Unary(Unary, ExprId),
    Binary(Binary, ExprId, ExprId),
    Assign(ExprId, ExprId),
    AssignOp(Binary, ExprId, ExprId),
    Cast(ExprId, TypeId),
    Ascribe(ExprId, TypeId),
    Call(ExprId, Vec<ExprId>),
    Method(ExprId, Segment, Vec<ExprId>),
    Field(ExprId, Symbol),
    Index(ExprId, ExprId),
    Ref(bool, ExprId),
    RawRef(bool, ExprId),
    Tuple(Vec<ExprId>),
    Array(Vec<ExprId>),
    Repeat(ExprId, ExprId),
    Struct(Path, Vec<(Symbol, ExprId)>, Rest),
    Block(Block),
    Const(ExprId),
    Coroutine(BlockKind, ExprId),
    If(ExprId, ExprId, Option<ExprId>),
    Let(PatId, ExprId),
    Loop(ExprId, LoopSource),
    Match(ExprId, Vec<Arm>, MatchSource),
    Closure(Box<Closure>),
    Return(Option<ExprId>),
    Break(ExprId, Option<ExprId>),
    Continue(ExprId),
    Yield(Option<ExprId>),
    Become(ExprId),
    Await(ExprId),
    Use(ExprId),
    Drop(ExprId),
    Offset(TypeId, Vec<Symbol>),
    WrapBinder(ExprId, Option<TypeId>),
    UnwrapBinder(ExprId, Option<TypeId>),
    Asm(Box<Asm>),
    Infer,
    Error,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub enum Rest {
    None,
    Defaults,
    Base(ExprId),
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Block {
    pub is_unsafe: bool,
    pub is_target: bool,
    pub module: ModuleId,
    pub stmts: Vec<Stmt>,
    pub tail: Option<ExprId>,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub enum Stmt {
    Let(Let),
    Expr(ExprId),
    Semi(ExprId),
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Let {
    pub is_super: bool,
    pub pat: PatId,
    pub ty: Option<TypeId>,
    pub init: Option<ExprId>,
    pub otherwise: Option<ExprId>,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Arm {
    pub pat: PatId,
    pub guard: Option<ExprId>,
    pub body: Option<ExprId>,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Closure {
    pub lifetimes: u32,
    pub is_static: bool,
    pub is_async: bool,
    pub is_gen: bool,
    pub moves: bool,
    pub params: Vec<(PatId, Option<TypeId>)>,
    pub output: Option<TypeId>,
    pub body: ExprId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum AsmKind {
    Inline,
    Naked,
    Global,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Asm {
    pub kind: AsmKind,
    pub template: Vec<String>,
    pub operands: Vec<(Option<Symbol>, Operand)>,
    pub options: Vec<Symbol>,
    pub clobbers: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Reg {
    Class(Symbol),
    Named(String),
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub enum Operand {
    In(Reg, ExprId),
    Out(Reg, bool, Option<ExprId>),
    InOut(Reg, bool, ExprId),
    Split(Reg, bool, ExprId, Option<ExprId>),
    Const(ExprId),
    Sym(ExprId),
    Label(ExprId),
}

#[derive(Debug, Default)]
pub struct Signature {
    pub tree: Tree,
    pub generics: Generics,
    pub kind: SignatureKind,
}

#[derive(Debug, Default)]
pub enum SignatureKind {
    Fn {
        params: Vec<TypeId>,
        output: Option<TypeId>,
        has_self: bool,
        variadic: bool,
    },
    Value(TypeId),
    Alias(Vec<Bound>, Option<TypeId>),
    Struct(Vec<Field>),
    Union(Vec<Field>),
    Enum(Vec<Variant>),
    Trait(Vec<Bound>),
    Impl(Option<Path>, TypeId),
    #[default]
    None,
}

#[derive(Debug)]
pub struct Field {
    pub name: Symbol,
    pub reach: Reach,
    pub ty: TypeId,
    pub default: Option<ExprId>,
}

#[derive(Debug)]
pub struct Variant {
    pub name: Symbol,
    pub fields: Vec<Field>,
    pub value: Option<ExprId>,
}

#[derive(Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Body {
    pub tree: Tree,
    pub params: Vec<PatId>,
    pub value: ExprId,
}
