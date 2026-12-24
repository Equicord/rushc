use super::lexer::Kind;
use super::token::{Name, Symbol};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Range {
    pub start: u32,
    pub end: u32,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Attr {
    pub inner: bool,
    pub tokens: Range,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Path {
    pub global: bool,
    pub qself: Option<Box<QSelf>>,
    pub segments: Vec<Segment>,
    pub at: u32,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct QSelf {
    pub ty: Type,
    pub trait_segments: usize,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Segment {
    pub name: Name,
    pub at: u32,
    pub args: Option<Box<Args>>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum Args {
    Angle(Vec<Arg>),
    Paren(Vec<Type>, Option<Type>),
    ReturnTypeNotation,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum Arg {
    Lifetime(Name),
    Type(Type),
    Const(Expr),
    Equals(Segment, Term),
    Bound(Segment, Vec<Bound>),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum Term {
    Type(Type),
    Const(Expr),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct MacroCall {
    pub path: Path,
    pub delimiter: u8,
    pub body: Range,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Type {
    pub kind: Box<TypeKind>,
    pub at: u32,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum TypeKind {
    Path(Path),
    Ref(Option<Name>, bool, Type),
    PinRef(Option<Name>, bool, Type),
    Ptr(bool, Type),
    Slice(Type),
    Array(Type, Expr),
    Tuple(Vec<Type>),
    Fn(FnPtr),
    Impl(Vec<Bound>),
    Dyn(Vec<Bound>),
    Never,
    Infer,
    SelfValue,
    UnsafeBinder(Vec<GenericParam>, Type),
    Macro(MacroCall),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct FnPtr {
    pub lifetimes: Vec<GenericParam>,
    pub is_unsafe: bool,
    pub abi: Option<Symbol>,
    pub params: Vec<Type>,
    pub variadic: bool,
    pub output: Option<Type>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum Bound {
    Lifetime(Name),
    Trait(Box<TraitBound>),
    Use(Vec<Name>),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct TraitBound {
    pub lifetimes: Vec<GenericParam>,
    pub constness: Constness,
    pub is_async: bool,
    pub polarity: Polarity,
    pub path: Path,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Constness {
    No,
    Always,
    Maybe,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Polarity {
    Positive,
    Maybe,
    Negative,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct GenericParam {
    pub attrs: Vec<Attr>,
    pub name: Name,
    pub kind: GenericKind,
    pub span: Range,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum GenericKind {
    Lifetime(Vec<Bound>),
    Type(Vec<Bound>, Option<Type>),
    Const(Type, Option<Expr>),
}

#[derive(Clone, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Generics {
    pub params: Vec<GenericParam>,
    pub clauses: Vec<Clause>,
    pub clause_span: Range,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum Clause {
    Lifetime(Name, Vec<Bound>),
    Type(Vec<GenericParam>, Type, Vec<Bound>),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Pat {
    pub kind: Box<PatKind>,
    pub at: u32,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum PatKind {
    Wild,
    Rest,
    Never,
    Bind {
        by_ref: bool,
        mutable: bool,
        ref_mutable: bool,
        name: Name,
        sub: Option<Pat>,
    },
    Expr(Expr),
    Range(Option<Expr>, Option<Expr>, bool),
    Path(Path),
    TupleStruct(Path, Vec<Pat>),
    Struct(Path, Vec<FieldPat>, bool),
    Tuple(Vec<Pat>),
    Slice(Vec<Pat>),
    Ref(bool, Pat),
    Box(Pat),
    Deref(Pat),
    Or(Vec<Pat>),
    Guard(Pat, Expr),
    Macro(MacroCall),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct FieldPat {
    pub attrs: Vec<Attr>,
    pub name: Name,
    pub pat: Pat,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Expr {
    pub kind: Box<ExprKind>,
    pub at: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Binary {
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    BitOr,
    BitXor,
    BitAnd,
    Shl,
    Shr,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Unary {
    Not,
    Neg,
    Deref,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum BlockKind {
    Plain,
    Unsafe,
    Const,
    Async { moves: bool },
    Gen { moves: bool, is_async: bool },
    Try,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum ExprKind {
    Lit(Kind, Symbol),
    Path(Path),
    Unary(Unary, Expr),
    Binary(Binary, Expr, Expr),
    Assign(Expr, Expr),
    AssignOp(Binary, Expr, Expr),
    Cast(Expr, Type),
    Call(Expr, Vec<Expr>),
    MethodCall(Expr, Segment, Vec<Expr>),
    Field(Expr, Name),
    Index(Expr, Expr),
    Range(Option<Expr>, Option<Expr>, bool),
    Ref(bool, Expr),
    RawRef(bool, Expr),
    PinRef(bool, Expr),
    Paren(Expr),
    Tuple(Vec<Expr>),
    Array(Vec<Expr>),
    Repeat(Expr, Expr),
    Struct(Path, Vec<FieldExpr>, Rest),
    Block(Option<Name>, BlockKind, Block),
    If(Expr, Block, Option<Expr>),
    Let(Pat, Expr),
    While(Option<Name>, Expr, Block),
    Loop(Option<Name>, Block),
    For(Option<Name>, Pat, Expr, Block),
    Match(Expr, Vec<Arm>),
    Closure(Closure),
    Return(Option<Expr>),
    Break(Option<Name>, Option<Expr>),
    Continue(Option<Name>),
    Yield(Option<Expr>),
    Yeet(Option<Expr>),
    Become(Expr),
    Try(Expr),
    Await(Expr),
    Use(Expr),
    Underscore,
    Macro(MacroCall),
    Builtin(Symbol, Range),
    Attributed(Vec<Attr>, Expr),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum Rest {
    None,
    Defaults,
    Base(Expr),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct FieldExpr {
    pub attrs: Vec<Attr>,
    pub name: Name,
    pub value: Option<Expr>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Arm {
    pub attrs: Vec<Attr>,
    pub pat: Pat,
    pub guard: Option<Expr>,
    pub body: Option<Expr>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Closure {
    pub lifetimes: Vec<GenericParam>,
    pub is_const: bool,
    pub is_static: bool,
    pub is_async: bool,
    pub is_gen: bool,
    pub moves: bool,
    pub uses: bool,
    pub params: Vec<(Vec<Attr>, Pat, Option<Type>)>,
    pub output: Option<Type>,
    pub body: Expr,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Block {
    pub attrs: Vec<Attr>,
    pub stmts: Vec<Stmt>,
    pub at: u32,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum Stmt {
    Let(Box<Let>),
    Item(Box<Item>),
    Expr(Expr),
    Semi(Expr),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Let {
    pub is_super: bool,
    pub attrs: Vec<Attr>,
    pub pat: Pat,
    pub ty: Option<Type>,
    pub init: Option<Expr>,
    pub otherwise: Option<Block>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum Vis {
    Private,
    Public,
    In(Path),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Item {
    pub attrs: Vec<Attr>,
    pub vis: Vis,
    pub is_default: bool,
    pub name: Name,
    pub kind: ItemKind,
    pub at: u32,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum ItemKind {
    ExternCrate(Name),
    Use(UseTree),
    Static {
        mutable: bool,
        ty: Type,
        value: Option<Expr>,
    },
    Const {
        generics: Generics,
        ty: Option<Type>,
        value: Option<Expr>,
    },
    Fn(Box<Fn>),
    Mod(Option<Vec<Item>>),
    Extern(Option<Symbol>, Vec<Item>),
    TypeAlias {
        generics: Generics,
        bounds: Vec<Bound>,
        ty: Option<Type>,
    },
    Enum(Generics, Vec<Variant>),
    Struct(Generics, Fields),
    Union(Generics, Fields),
    Trait(Box<Trait>),
    TraitAlias(Generics, Vec<Bound>),
    Impl(Box<Impl>),
    MacroRules(Range),
    MacroDef(Option<Range>, Range),
    Macro(MacroCall),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct UseTree {
    pub global: bool,
    pub prefix: Vec<Name>,
    pub kind: UseKind,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum UseKind {
    Single(Option<Name>),
    Glob,
    Group(Vec<UseTree>),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Fn {
    pub is_const: bool,
    pub is_async: bool,
    pub is_gen: bool,
    pub is_unsafe: bool,
    pub is_safe: bool,
    pub abi: Option<Symbol>,
    pub is_extern: bool,
    pub generics: Generics,
    pub receiver: Option<Receiver>,
    pub params: Vec<Param>,
    pub variadic: bool,
    pub output: Option<Type>,
    pub body: Option<Block>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Receiver {
    pub attrs: Vec<Attr>,
    pub name: Name,
    pub at: u32,
    pub reference: Option<Option<Name>>,
    pub pinned: bool,
    pub mutable: bool,
    pub ty: Option<Type>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Param {
    pub attrs: Vec<Attr>,
    pub pat: Option<Pat>,
    pub ty: Type,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Variant {
    pub attrs: Vec<Attr>,
    pub name: Name,
    pub fields: Fields,
    pub value: Option<Expr>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum Fields {
    Unit,
    Tuple(Vec<Field>),
    Named(Vec<Field>),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Field {
    pub attrs: Vec<Attr>,
    pub vis: Vis,
    pub name: Name,
    pub ty: Type,
    pub default: Option<Expr>,
    pub span: Range,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Trait {
    pub is_unsafe: bool,
    pub is_auto: bool,
    pub is_const: bool,
    pub generics: Generics,
    pub bounds: Vec<Bound>,
    pub items: Vec<Item>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Impl {
    pub is_unsafe: bool,
    pub is_const: bool,
    pub is_negative: bool,
    pub generics: Generics,
    pub of_trait: Option<Path>,
    pub ty: Type,
    pub items: Vec<Item>,
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum AsmPart {
    Template(Range),
    Operand(Option<Name>, AsmOperand),
    Options(Vec<Symbol>),
    Clobbers(Vec<Range>),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub enum AsmOperand {
    Register {
        direction: Symbol,
        class: Name,
        named: bool,
        first: Option<Expr>,
        second: Option<Option<Expr>>,
    },
    Const(Expr),
    Sym(Expr),
    Label(Block),
}
