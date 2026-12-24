use super::resolve::ItemId;
use super::token::Symbol;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::ops::{BitOr, BitOrAssign, Deref};
use std::sync::{LazyLock, Mutex};

#[derive(Clone, Copy, Default)]
pub struct Mix(u64);

impl Hasher for Mix {
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 32)
    }

    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }

    fn write_u8(&mut self, value: u8) {
        self.write_u64(value as u64);
    }

    fn write_u32(&mut self, value: u32) {
        self.write_u64(value as u64);
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(23) ^ value).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }

    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }
}

pub type Map<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;
pub type Set<K> = std::collections::HashSet<K, BuildHasherDefault<Mix>>;

pub type OpaqueId = u32;
pub type ClosureId = u32;
pub type AnonId = u32;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Flags(u16);

impl Flags {
    pub const NONE: Flags = Flags(0);
    pub const PARAM: Flags = Flags(1);
    pub const REGION_PARAM: Flags = Flags(2);
    pub const INFER: Flags = Flags(4);
    pub const PROJECTION: Flags = Flags(8);
    pub const OPAQUE: Flags = Flags(16);
    pub const UNEVALUATED: Flags = Flags(32);
    pub const FREE_REGION: Flags = Flags(64);
    pub const ERROR: Flags = Flags(128);
    pub const SELF: Flags = Flags(256);
    pub const REGION: Flags = Flags(512);
    pub const CLOSURE: Flags = Flags(1024);

    pub fn has(self, other: Flags) -> bool {
        self.0 & other.0 != 0
    }
}

impl BitOr for Flags {
    type Output = Flags;
    fn bitor(self, other: Flags) -> Flags {
        Flags(self.0 | other.0)
    }
}

impl BitOrAssign for Flags {
    fn bitor_assign(&mut self, other: Flags) {
        self.0 |= other.0;
    }
}

#[derive(Debug)]
pub struct Interned<T> {
    pub id: u32,
    pub flags: Flags,
    pub binder: u32,
    pub kind: T,
}

macro_rules! handle {
    ($name:ident, $kind:ty) => {
        #[derive(Clone, Copy)]
        pub struct $name(&'static Interned<$kind>);

        impl PartialEq for $name {
            fn eq(&self, other: &Self) -> bool {
                std::ptr::eq(self.0, other.0)
            }
        }

        impl Eq for $name {}

        impl Hash for $name {
            fn hash<H: Hasher>(&self, state: &mut H) {
                state.write_u32(self.0.id);
            }
        }

        impl $name {
            pub fn id(self) -> u32 {
                self.0.id
            }

            pub fn flags(self) -> Flags {
                self.0.flags
            }

            pub fn has(self, flags: Flags) -> bool {
                self.0.flags.has(flags)
            }

            pub fn binder(self) -> u32 {
                self.0.binder
            }
        }

        impl std::fmt::Debug for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                self.0.kind.fmt(f)
            }
        }
    };
}

handle!(Ty, TyKind);
handle!(Const, ConstKind);
handle!(Args, &'static [Arg]);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Int {
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
}

impl Int {
    pub fn signed(self) -> bool {
        (self as u8) < Int::U8 as u8
    }

    pub fn bits(self) -> u32 {
        match self {
            Int::I8 | Int::U8 => 8,
            Int::I16 | Int::U16 => 16,
            Int::I32 | Int::U32 => 32,
            Int::I64 | Int::U64 | Int::Isize | Int::Usize => 64,
            Int::I128 | Int::U128 => 128,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Float {
    F16,
    F32,
    F64,
    F128,
}

impl Float {
    pub fn bits(self) -> u32 {
        16 << self as u32
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Region {
    Erased,
    Static,
    Param(u32),
    Anon(u32),
    Bound(u32, u32),
    Var(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Arg {
    Region(Region),
    Ty(Ty),
    Const(Const),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Abi {
    Rust,
    RustCall,
    RustIntrinsic,
    RustCold,
    C { unwind: bool },
    System { unwind: bool },
    Win64 { unwind: bool },
    Sysv64 { unwind: bool },
    Vectorcall { unwind: bool },
    Efiapi,
    Unadjusted,
    Custom,
    Other(Symbol),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Sig {
    pub types: Args,
    pub is_unsafe: bool,
    pub variadic: bool,
    pub abi: Abi,
}

impl Sig {
    pub fn inputs(&self) -> impl ExactSizeIterator<Item = Ty> + DoubleEndedIterator + use<> {
        let types = self.types.list();
        types[..types.len() - 1].iter().map(|arg| arg.ty())
    }

    pub fn output(&self) -> Ty {
        self.types[self.types.len() - 1].ty()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Infer {
    Ty(u32),
    Int(u32),
    Float(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FnItem {
    Fn(ItemId),
    Struct(ItemId),
    Variant(ItemId, u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TyKind {
    Error,
    Bool,
    Char,
    Str,
    Never,
    Int(Int),
    Float(Float),
    Adt(ItemId, Args),
    Foreign(ItemId),
    Ref(Region, Ty, bool),
    Ptr(Ty, bool),
    Slice(Ty),
    Array(Ty, Const),
    Tuple(Args),
    FnDef(FnItem, Args),
    FnPtr(Sig),
    Dyn(Dyn, Region),
    Closure(ClosureId, Args),
    Coroutine(ClosureId, Args),
    Param(u32, Symbol),
    Projection(ItemId, Args),
    Opaque(OpaqueId, Args),
    Pattern(Ty, PatternRange),
    UnsafeBinder(Ty),
    Infer(Infer),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Dyn {
    pub principal: Option<(ItemId, Args)>,
    pub projections: Box<[(ItemId, Args, Arg)]>,
    pub autos: Box<[ItemId]>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PatternRange {
    Ranges(Args),
    NotNull,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    Scalar(u128),
    Str(Box<[u8]>),
    Tree(u32, Box<[Const]>),
    Ref(Const),
    Static(ItemId),
    Function(ItemId, Args),
    Closure(ClosureId, Args),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConstDef {
    Item(ItemId),
    Anon(AnonId),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ConstKind {
    Error,
    Value(Ty, Value),
    Param(u32, Symbol),
    Infer(u32),
    Unevaluated(ConstDef, Args),
}

struct Table<K: 'static> {
    ids: Map<u64, Vec<&'static Interned<K>>>,
    next: u32,
}

impl<K> Default for Table<K> {
    fn default() -> Self {
        Table {
            ids: Map::default(),
            next: 0,
        }
    }
}

fn hash<T: Hash + ?Sized>(value: &T) -> u64 {
    let mut state = Mix::default();
    value.hash(&mut state);
    state.finish()
}

static TYPES: LazyLock<Mutex<Table<TyKind>>> = LazyLock::new(Mutex::default);
static CONSTS: LazyLock<Mutex<Table<ConstKind>>> = LazyLock::new(Mutex::default);
static LISTS: LazyLock<Mutex<Table<&'static [Arg]>>> = LazyLock::new(Mutex::default);

fn region_info(region: Region) -> (Flags, u32) {
    match region {
        Region::Erased => (Flags::NONE, 0),
        Region::Static | Region::Anon(_) | Region::Var(_) => {
            (Flags::FREE_REGION | Flags::REGION, 0)
        }
        Region::Param(_) => (Flags::FREE_REGION | Flags::REGION | Flags::REGION_PARAM, 0),
        Region::Bound(depth, _) => (Flags::REGION, depth + 1),
    }
}

impl Arg {
    fn info(self) -> (Flags, u32) {
        match self {
            Arg::Region(region) => region_info(region),
            Arg::Ty(ty) => (ty.flags(), ty.binder()),
            Arg::Const(value) => (value.flags(), value.binder()),
        }
    }

    pub fn flags(self) -> Flags {
        self.info().0
    }

    pub fn ty(self) -> Ty {
        match self {
            Arg::Ty(ty) => ty,
            _ => Ty::ERROR(),
        }
    }

    pub fn konst(self) -> Const {
        match self {
            Arg::Const(value) => value,
            _ => Const::new(ConstKind::Error),
        }
    }
}

fn join(parts: impl IntoIterator<Item = (Flags, u32)>) -> (Flags, u32) {
    parts
        .into_iter()
        .fold((Flags::NONE, 0), |(flags, binder), part| {
            (flags | part.0, binder.max(part.1))
        })
}

fn under((flags, binder): (Flags, u32)) -> (Flags, u32) {
    (flags, binder.saturating_sub(1))
}

impl TyKind {
    fn info(&self) -> (Flags, u32) {
        let args = |args: &Args| (args.flags(), args.binder());
        let ty = |ty: &Ty| (ty.flags(), ty.binder());
        let konst = |value: &Const| (value.flags(), value.binder());
        match self {
            TyKind::Error => (Flags::ERROR, 0),
            TyKind::Bool
            | TyKind::Char
            | TyKind::Str
            | TyKind::Never
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Foreign(_) => (Flags::NONE, 0),
            TyKind::Adt(_, list) | TyKind::Tuple(list) | TyKind::FnDef(_, list) => args(list),
            TyKind::Closure(_, list) | TyKind::Coroutine(_, list) => {
                join([args(list), (Flags::CLOSURE, 0)])
            }
            TyKind::Ref(region, inner, _) => join([region_info(*region), ty(inner)]),
            TyKind::Ptr(inner, _) | TyKind::Slice(inner) => ty(inner),
            TyKind::Array(inner, count) => join([ty(inner), konst(count)]),
            TyKind::FnPtr(sig) => under(args(&sig.types)),
            TyKind::Dyn(data, region) => {
                let principal = data.principal.iter().map(|(_, list)| args(list));
                let projections = data
                    .projections
                    .iter()
                    .flat_map(|(_, list, term)| [args(list), term.info()]);
                join([
                    under(join(principal.chain(projections))),
                    region_info(*region),
                ])
            }
            TyKind::Param(0, _) => (Flags::PARAM | Flags::SELF, 0),
            TyKind::Param(..) => (Flags::PARAM, 0),
            TyKind::Projection(_, list) => join([args(list), (Flags::PROJECTION, 0)]),
            TyKind::Opaque(_, list) => join([args(list), (Flags::OPAQUE, 0)]),
            TyKind::Pattern(inner, range) => match range {
                PatternRange::Ranges(list) => join([ty(inner), args(list)]),
                PatternRange::NotNull => ty(inner),
            },
            TyKind::UnsafeBinder(inner) => under(ty(inner)),
            TyKind::Infer(_) => (Flags::INFER, 0),
        }
    }
}

macro_rules! intern {
    ($table:ident, $kind:expr, $info:expr) => {{
        let kind = $kind;
        let key = hash(&kind);
        let mut table = $table.lock().unwrap();
        let next = table.next;
        let found = table.ids.entry(key).or_default();
        match found.iter().find(|found| found.kind == kind) {
            Some(found) => *found,
            None => {
                let (flags, binder) = $info(&kind);
                let made: &'static _ = Box::leak(Box::new(Interned {
                    id: next,
                    flags,
                    binder,
                    kind,
                }));
                found.push(made);
                table.next += 1;
                made
            }
        }
    }};
}

macro_rules! common {
    ($($name:ident $kind:expr;)*) => {
        #[allow(non_snake_case)]
        impl Ty {
            $(pub fn $name() -> Ty {
                static MADE: LazyLock<Ty> = LazyLock::new(|| Ty::new($kind));
                *MADE
            })*
        }
    };
}

common! {
    ERROR TyKind::Error;
    BOOL TyKind::Bool;
    CHAR TyKind::Char;
    STR TyKind::Str;
    NEVER TyKind::Never;
    UNIT TyKind::Tuple(Args::empty());
    U8 TyKind::Int(Int::U8);
    I32 TyKind::Int(Int::I32);
    U32 TyKind::Int(Int::U32);
    USIZE TyKind::Int(Int::Usize);
    ISIZE TyKind::Int(Int::Isize);
    F64 TyKind::Float(Float::F64);
}

impl Ty {
    pub fn new(kind: TyKind) -> Ty {
        Ty(intern!(TYPES, kind, TyKind::info))
    }

    pub fn kind(self) -> &'static TyKind {
        &self.0.kind
    }

    pub fn float(float: Float) -> Ty {
        Ty::new(TyKind::Float(float))
    }

    pub fn int(int: Int) -> Ty {
        Ty::new(TyKind::Int(int))
    }

    pub fn reference(ty: Ty, mutable: bool) -> Ty {
        Ty::new(TyKind::Ref(Region::Erased, ty, mutable))
    }

    pub fn pointer(ty: Ty, mutable: bool) -> Ty {
        Ty::new(TyKind::Ptr(ty, mutable))
    }

    pub fn tuple(types: impl IntoIterator<Item = Ty>) -> Ty {
        Ty::new(TyKind::Tuple(Args::of_types(types)))
    }

    pub fn infer(self) -> Option<Infer> {
        match self.kind() {
            TyKind::Infer(infer) => Some(*infer),
            _ => None,
        }
    }

    pub fn is_var(self) -> bool {
        matches!(self.kind(), TyKind::Infer(Infer::Ty(_)))
    }

    pub fn is_never(self) -> bool {
        matches!(self.kind(), TyKind::Never)
    }

    pub fn is_error(self) -> bool {
        matches!(self.kind(), TyKind::Error)
    }

    pub fn is_unit(self) -> bool {
        matches!(self.kind(), TyKind::Tuple(args) if args.is_empty())
    }

    pub fn is_integral(self) -> bool {
        matches!(self.kind(), TyKind::Int(_) | TyKind::Infer(Infer::Int(_)))
    }

    pub fn is_float(self) -> bool {
        matches!(
            self.kind(),
            TyKind::Float(_) | TyKind::Infer(Infer::Float(_))
        )
    }

    pub fn is_numeric(self) -> bool {
        self.is_integral() || self.is_float()
    }

    pub fn walk(self, visit: &mut dyn FnMut(Ty)) {
        visit(self);
        let args = |args: &Args, visit: &mut dyn FnMut(Ty)| {
            for arg in args.iter() {
                if let Arg::Ty(ty) = arg {
                    ty.walk(visit);
                }
            }
        };
        match self.kind() {
            TyKind::Adt(_, list)
            | TyKind::Tuple(list)
            | TyKind::FnDef(_, list)
            | TyKind::Closure(_, list)
            | TyKind::Coroutine(_, list)
            | TyKind::Projection(_, list)
            | TyKind::Opaque(_, list) => args(list, visit),
            TyKind::FnPtr(sig) => args(&sig.types, visit),
            TyKind::Ref(_, ty, _)
            | TyKind::Ptr(ty, _)
            | TyKind::Slice(ty)
            | TyKind::Array(ty, _)
            | TyKind::Pattern(ty, _)
            | TyKind::UnsafeBinder(ty) => ty.walk(visit),
            TyKind::Dyn(data, _) => {
                if let Some((_, list)) = &data.principal {
                    args(list, visit);
                }
                for (_, list, term) in &data.projections {
                    args(list, visit);
                    if let Arg::Ty(ty) = term {
                        ty.walk(visit);
                    }
                }
            }
            _ => {}
        }
    }
}

impl Const {
    pub fn new(kind: ConstKind) -> Const {
        Const(intern!(CONSTS, kind, |kind: &ConstKind| match kind {
            ConstKind::Error => (Flags::ERROR, 0),
            ConstKind::Value(ty, value) => match value {
                Value::Tree(_, parts) => join(
                    parts
                        .iter()
                        .map(|part| (part.flags(), part.binder()))
                        .chain([(ty.flags(), ty.binder())]),
                ),
                _ => (ty.flags(), ty.binder()),
            },
            ConstKind::Param(..) => (Flags::PARAM, 0),
            ConstKind::Infer(_) => (Flags::INFER, 0),
            ConstKind::Unevaluated(_, args) =>
                join([(args.flags(), args.binder()), (Flags::UNEVALUATED, 0)]),
        }))
    }

    pub fn kind(self) -> &'static ConstKind {
        &self.0.kind
    }

    pub fn scalar(ty: Ty, bits: u128) -> Const {
        Const::new(ConstKind::Value(ty, Value::Scalar(bits)))
    }

    pub fn usize(value: u64) -> Const {
        Const::scalar(Ty::USIZE(), value as u128)
    }

    pub fn as_bits(self) -> Option<u128> {
        match self.kind() {
            ConstKind::Value(_, Value::Scalar(bits)) => Some(*bits),
            _ => None,
        }
    }
}

impl Args {
    pub fn new(list: Vec<Arg>) -> Args {
        let key = hash(&list[..]);
        let mut table = LISTS.lock().unwrap();
        let next = table.next;
        let found = table.ids.entry(key).or_default();
        if let Some(found) = found.iter().find(|found| *found.kind == list[..]) {
            return Args(found);
        }
        let (flags, binder) = join(list.iter().map(|arg| arg.info()));
        let made: &'static _ = Box::leak(Box::new(Interned {
            id: next,
            flags,
            binder,
            kind: &*Box::leak(list.into_boxed_slice()),
        }));
        found.push(made);
        table.next += 1;
        Args(made)
    }

    pub fn empty() -> Args {
        static MADE: LazyLock<Args> = LazyLock::new(|| Args::new(Vec::new()));
        *MADE
    }

    pub fn of_types(types: impl IntoIterator<Item = Ty>) -> Args {
        Args::new(types.into_iter().map(Arg::Ty).collect())
    }

    pub fn list(self) -> &'static [Arg] {
        self.0.kind
    }

    pub fn types(self) -> impl DoubleEndedIterator<Item = Ty> {
        self.list().iter().filter_map(|arg| match arg {
            Arg::Ty(ty) => Some(*ty),
            _ => None,
        })
    }

    pub fn truncated(self, count: usize) -> Args {
        if count >= self.len() {
            self
        } else {
            Args::new(self[..count].to_vec())
        }
    }
}

impl Deref for Args {
    type Target = [Arg];
    fn deref(&self) -> &'static [Arg] {
        self.list()
    }
}

pub trait Folder: Sized {
    fn ty(&mut self, ty: Ty) -> Ty {
        ty.fold_parts(self)
    }

    fn region(&mut self, region: Region) -> Region {
        region
    }

    fn konst(&mut self, value: Const) -> Const {
        value.fold_parts(self)
    }

    fn enter(&mut self) {}

    fn leave(&mut self) {}
}

pub trait Fold: Copy {
    fn fold(self, folder: &mut impl Folder) -> Self;
    fn all_flags(self) -> Flags;
}

impl Fold for Ty {
    fn fold(self, folder: &mut impl Folder) -> Ty {
        folder.ty(self)
    }

    fn all_flags(self) -> Flags {
        self.flags()
    }
}

impl Fold for Const {
    fn fold(self, folder: &mut impl Folder) -> Const {
        folder.konst(self)
    }

    fn all_flags(self) -> Flags {
        self.flags()
    }
}

impl Fold for Region {
    fn fold(self, folder: &mut impl Folder) -> Region {
        folder.region(self)
    }

    fn all_flags(self) -> Flags {
        region_info(self).0
    }
}

impl Fold for Arg {
    fn fold(self, folder: &mut impl Folder) -> Arg {
        match self {
            Arg::Region(region) => Arg::Region(folder.region(region)),
            Arg::Ty(ty) => Arg::Ty(folder.ty(ty)),
            Arg::Const(value) => Arg::Const(folder.konst(value)),
        }
    }

    fn all_flags(self) -> Flags {
        self.flags()
    }
}

impl Fold for Args {
    fn fold(self, folder: &mut impl Folder) -> Args {
        for (index, arg) in self.list().iter().enumerate() {
            let folded = arg.fold(folder);
            if folded != *arg {
                let mut list = Vec::with_capacity(self.len());
                list.extend_from_slice(&self[..index]);
                list.push(folded);
                list.extend(self[index + 1..].iter().map(|arg| arg.fold(folder)));
                return Args::new(list);
            }
        }
        self
    }

    fn all_flags(self) -> Flags {
        self.flags()
    }
}

impl Fold for Sig {
    fn fold(self, folder: &mut impl Folder) -> Sig {
        folder.enter();
        let types = self.types.fold(folder);
        folder.leave();
        Sig { types, ..self }
    }

    fn all_flags(self) -> Flags {
        self.types.flags()
    }
}

impl Ty {
    pub fn fold_parts(self, folder: &mut impl Folder) -> Ty {
        let kind = match self.kind() {
            TyKind::Error
            | TyKind::Bool
            | TyKind::Char
            | TyKind::Str
            | TyKind::Never
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Foreign(_)
            | TyKind::Param(..)
            | TyKind::Infer(_) => return self,
            TyKind::Adt(item, args) => TyKind::Adt(*item, args.fold(folder)),
            TyKind::Ref(region, ty, mutable) => {
                TyKind::Ref(folder.region(*region), folder.ty(*ty), *mutable)
            }
            TyKind::Ptr(ty, mutable) => TyKind::Ptr(folder.ty(*ty), *mutable),
            TyKind::Slice(ty) => TyKind::Slice(folder.ty(*ty)),
            TyKind::Array(ty, count) => TyKind::Array(folder.ty(*ty), folder.konst(*count)),
            TyKind::Tuple(args) => TyKind::Tuple(args.fold(folder)),
            TyKind::FnDef(item, args) => TyKind::FnDef(*item, args.fold(folder)),
            TyKind::FnPtr(sig) => TyKind::FnPtr(sig.fold(folder)),
            TyKind::Dyn(data, region) => {
                folder.enter();
                let made = Dyn {
                    principal: data.principal.map(|(item, args)| (item, args.fold(folder))),
                    projections: data
                        .projections
                        .iter()
                        .map(|(item, args, term)| (*item, args.fold(folder), term.fold(folder)))
                        .collect(),
                    autos: data.autos.clone(),
                };
                folder.leave();
                TyKind::Dyn(made, folder.region(*region))
            }
            TyKind::Closure(id, args) => TyKind::Closure(*id, args.fold(folder)),
            TyKind::Coroutine(id, args) => TyKind::Coroutine(*id, args.fold(folder)),
            TyKind::Projection(item, args) => TyKind::Projection(*item, args.fold(folder)),
            TyKind::Opaque(id, args) => TyKind::Opaque(*id, args.fold(folder)),
            TyKind::Pattern(ty, range) => {
                let range = match range {
                    PatternRange::Ranges(list) => PatternRange::Ranges(list.fold(folder)),
                    PatternRange::NotNull => PatternRange::NotNull,
                };
                TyKind::Pattern(folder.ty(*ty), range)
            }
            TyKind::UnsafeBinder(ty) => {
                folder.enter();
                let ty = folder.ty(*ty);
                folder.leave();
                TyKind::UnsafeBinder(ty)
            }
        };
        if kind == *self.kind() {
            self
        } else {
            Ty::new(kind)
        }
    }
}

impl Const {
    pub fn fold_parts(self, folder: &mut impl Folder) -> Const {
        match self.kind() {
            ConstKind::Unevaluated(def, args) => {
                let folded = args.fold(folder);
                if folded == *args {
                    self
                } else {
                    Const::new(ConstKind::Unevaluated(*def, folded))
                }
            }
            ConstKind::Value(ty, value) if ty.flags() != Flags::NONE => {
                Const::new(ConstKind::Value(folder.ty(*ty), value.clone()))
            }
            _ => self,
        }
    }
}

struct Shift {
    by: u32,
    depth: u32,
}

impl Folder for Shift {
    fn ty(&mut self, ty: Ty) -> Ty {
        if ty.binder() <= self.depth {
            ty
        } else {
            ty.fold_parts(self)
        }
    }

    fn region(&mut self, region: Region) -> Region {
        match region {
            Region::Bound(depth, index) if depth >= self.depth => {
                Region::Bound(depth + self.by, index)
            }
            _ => region,
        }
    }

    fn enter(&mut self) {
        self.depth += 1;
    }

    fn leave(&mut self) {
        self.depth -= 1;
    }
}

struct Subst<'a> {
    args: &'a [Arg],
    depth: u32,
}

const SUBST: Flags = Flags(Flags::PARAM.0 | Flags::REGION_PARAM.0);

impl Folder for Subst<'_> {
    fn ty(&mut self, ty: Ty) -> Ty {
        if !ty.has(SUBST) {
            return ty;
        }
        match ty.kind() {
            TyKind::Param(index, _) => match self.args.get(*index as usize) {
                Some(Arg::Ty(found)) if self.depth == 0 || found.binder() == 0 => *found,
                Some(Arg::Ty(found)) => found.fold(&mut Shift {
                    by: self.depth,
                    depth: 0,
                }),
                _ => Ty::ERROR(),
            },
            _ => ty.fold_parts(self),
        }
    }

    fn region(&mut self, region: Region) -> Region {
        match region {
            Region::Param(index) => match self.args.get(index as usize) {
                Some(Arg::Region(Region::Bound(depth, index))) => {
                    Region::Bound(depth + self.depth, *index)
                }
                Some(Arg::Region(region)) => *region,
                _ => Region::Erased,
            },
            _ => region,
        }
    }

    fn konst(&mut self, value: Const) -> Const {
        if !value.has(SUBST) {
            return value;
        }
        match value.kind() {
            ConstKind::Param(index, _) => match self.args.get(*index as usize) {
                Some(Arg::Const(found)) => *found,
                _ => Const::new(ConstKind::Error),
            },
            _ => value.fold_parts(self),
        }
    }

    fn enter(&mut self) {
        self.depth += 1;
    }

    fn leave(&mut self) {
        self.depth -= 1;
    }
}

struct Erase;

impl Folder for Erase {
    fn ty(&mut self, ty: Ty) -> Ty {
        if ty.has(Flags::FREE_REGION) {
            ty.fold_parts(self)
        } else {
            ty
        }
    }

    fn region(&mut self, region: Region) -> Region {
        match region {
            Region::Bound(..) => region,
            _ => Region::Erased,
        }
    }
}

pub fn subst<T: Fold>(value: T, args: &[Arg]) -> T {
    if !value.all_flags().has(SUBST) {
        return value;
    }
    value.fold(&mut Subst { args, depth: 0 })
}

pub fn erase<T: Fold>(value: T) -> T {
    if !value.all_flags().has(Flags::FREE_REGION) {
        return value;
    }
    value.fold(&mut Erase)
}

struct Strip;

impl Folder for Strip {
    fn ty(&mut self, ty: Ty) -> Ty {
        if ty.has(Flags::REGION) {
            ty.fold_parts(self)
        } else {
            ty
        }
    }

    fn region(&mut self, _: Region) -> Region {
        Region::Erased
    }
}

pub fn strip<T: Fold>(value: T) -> T {
    if !value.all_flags().has(Flags::REGION) {
        return value;
    }
    value.fold(&mut Strip)
}
