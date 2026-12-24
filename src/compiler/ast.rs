use super::lexer::Kind;
use super::token::{Name, Symbol};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Range {
    pub start: u32,
    pub end: u32,
}

#[derive(Debug)]
pub struct Attr {
    pub inner: bool,
    pub tokens: Range,
}

#[derive(Debug)]
pub struct Path {
    pub global: bool,
    pub qself: Option<Box<QSelf>>,
    pub segments: Vec<Segment>,
    pub at: u32,
}

#[derive(Debug)]
pub struct QSelf {
    pub ty: Type,
    pub trait_segments: usize,
}

#[derive(Debug)]
pub struct Segment {
    pub name: Name,
    pub args: Option<Box<Args>>,
}

#[derive(Debug)]
pub enum Args {
    Angle(Vec<Arg>),
    Paren(Vec<Type>, Option<Type>),
    ReturnTypeNotation,
}

#[derive(Debug)]
pub enum Arg {
    Lifetime(Name),
    Type(Type),
    Const(Expr),
    Equals(Segment, Term),
    Bound(Segment, Vec<Bound>),
}

#[derive(Debug)]
pub enum Term {
    Type(Type),
    Const(Expr),
}

#[derive(Debug)]
pub struct MacroCall {
    pub path: Path,
    pub delimiter: u8,
    pub body: Range,
}

#[derive(Debug)]
pub struct Type {
    pub kind: Box<TypeKind>,
    pub at: u32,
}

#[derive(Debug)]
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

#[derive(Debug)]
pub struct FnPtr {
    pub lifetimes: Vec<GenericParam>,
    pub is_unsafe: bool,
    pub abi: Option<Symbol>,
    pub params: Vec<Type>,
    pub variadic: bool,
    pub output: Option<Type>,
}

#[derive(Debug)]
pub enum Bound {
    Lifetime(Name),
    Trait(Box<TraitBound>),
    Use(Vec<Name>),
}

#[derive(Debug)]
pub struct TraitBound {
    pub lifetimes: Vec<GenericParam>,
    pub constness: Constness,
    pub is_async: bool,
    pub polarity: Polarity,
    pub path: Path,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Constness {
    No,
    Always,
    Maybe,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Polarity {
    Positive,
    Maybe,
    Negative,
}

#[derive(Debug)]
pub struct GenericParam {
    pub attrs: Vec<Attr>,
    pub name: Name,
    pub kind: GenericKind,
    pub span: Range,
}

#[derive(Debug)]
pub enum GenericKind {
    Lifetime(Vec<Bound>),
    Type(Vec<Bound>, Option<Type>),
    Const(Type, Option<Expr>),
}

#[derive(Debug, Default)]
pub struct Generics {
    pub params: Vec<GenericParam>,
    pub clauses: Vec<Clause>,
    pub clause_span: Range,
}

#[derive(Debug)]
pub enum Clause {
    Lifetime(Name, Vec<Bound>),
    Type(Vec<GenericParam>, Type, Vec<Bound>),
}

#[derive(Debug)]
pub struct Pat {
    pub kind: Box<PatKind>,
    pub at: u32,
}

#[derive(Debug)]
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
    Or(Vec<Pat>),
    Guard(Pat, Expr),
    Macro(MacroCall),
}

#[derive(Debug)]
pub struct FieldPat {
    pub attrs: Vec<Attr>,
    pub name: Name,
    pub pat: Pat,
}

#[derive(Debug)]
pub struct Expr {
    pub kind: Box<ExprKind>,
    pub at: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unary {
    Not,
    Neg,
    Deref,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlockKind {
    Plain,
    Unsafe,
    Const,
    Async { moves: bool },
    Gen { moves: bool, is_async: bool },
    Try,
}

#[derive(Debug)]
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

#[derive(Debug)]
pub enum Rest {
    None,
    Defaults,
    Base(Expr),
}

#[derive(Debug)]
pub struct FieldExpr {
    pub attrs: Vec<Attr>,
    pub name: Name,
    pub value: Option<Expr>,
}

#[derive(Debug)]
pub struct Arm {
    pub attrs: Vec<Attr>,
    pub pat: Pat,
    pub guard: Option<Expr>,
    pub body: Option<Expr>,
}

#[derive(Debug)]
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

#[derive(Debug)]
pub struct Block {
    pub attrs: Vec<Attr>,
    pub stmts: Vec<Stmt>,
    pub at: u32,
}

#[derive(Debug)]
pub enum Stmt {
    Let(Box<Let>),
    Item(Box<Item>),
    Expr(Expr),
    Semi(Expr),
}

#[derive(Debug)]
pub struct Let {
    pub is_super: bool,
    pub attrs: Vec<Attr>,
    pub pat: Pat,
    pub ty: Option<Type>,
    pub init: Option<Expr>,
    pub otherwise: Option<Block>,
}

#[derive(Debug)]
pub enum Vis {
    Private,
    Public,
    In(Path),
}

#[derive(Debug)]
pub struct Item {
    pub attrs: Vec<Attr>,
    pub vis: Vis,
    pub is_default: bool,
    pub name: Name,
    pub kind: ItemKind,
    pub at: u32,
}

#[derive(Debug)]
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

#[derive(Debug)]
pub struct UseTree {
    pub global: bool,
    pub prefix: Vec<Name>,
    pub kind: UseKind,
}

#[derive(Debug)]
pub enum UseKind {
    Single(Option<Name>),
    Glob,
    Group(Vec<UseTree>),
}

#[derive(Debug)]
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

#[derive(Debug)]
pub struct Receiver {
    pub attrs: Vec<Attr>,
    pub reference: Option<Option<Name>>,
    pub pinned: bool,
    pub mutable: bool,
    pub ty: Option<Type>,
}

#[derive(Debug)]
pub struct Param {
    pub attrs: Vec<Attr>,
    pub pat: Option<Pat>,
    pub ty: Type,
}

#[derive(Debug)]
pub struct Variant {
    pub attrs: Vec<Attr>,
    pub name: Name,
    pub fields: Fields,
    pub value: Option<Expr>,
}

#[derive(Debug)]
pub enum Fields {
    Unit,
    Tuple(Vec<Field>),
    Named(Vec<Field>),
}

#[derive(Debug)]
pub struct Field {
    pub attrs: Vec<Attr>,
    pub vis: Vis,
    pub name: Name,
    pub ty: Type,
    pub default: Option<Expr>,
    pub span: Range,
}

#[derive(Debug)]
pub struct Trait {
    pub is_unsafe: bool,
    pub is_auto: bool,
    pub is_const: bool,
    pub generics: Generics,
    pub bounds: Vec<Bound>,
    pub items: Vec<Item>,
}

#[derive(Debug)]
pub struct Impl {
    pub is_unsafe: bool,
    pub is_const: bool,
    pub is_negative: bool,
    pub generics: Generics,
    pub of_trait: Option<Path>,
    pub ty: Type,
    pub items: Vec<Item>,
}
