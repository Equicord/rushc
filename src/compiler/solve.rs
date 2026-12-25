use super::ast::ItemKind;
use super::collect::{Param, ParamKind, Predicate, Types};
use super::hir::Span;
use super::infer::Table;
use super::resolve::{CrateId, ItemId, Session};
use super::ty::*;
use std::mem::{replace, take};
use std::rc::Rc;

pub type EnvId = u32;

const LIMIT: u32 = 128;
const FRESH: u32 = 1 << 30;
const ABSENT: ItemId = ItemId::MAX;

macro_rules! lang {
    ($($name:ident $text:literal)*) => {
        pub struct Lang {
            $(pub $name: ItemId,)*
        }

        impl Lang {
            fn new(types: &mut Types) -> Self {
                Lang {
                    $($name: types.lang($text).unwrap_or(ABSENT),)*
                }
            }
        }
    };
}

lang! {
    sized "sized" meta_sized "meta_sized" pointee_sized "pointee_sized" unsize "unsize"
    copy "copy" clone "clone" trivial_clone "trivial_clone" destruct "destruct"
    tuple_trait "tuple_trait" fn_ptr_trait "fn_ptr_trait" transmute_trait "transmute_trait"
    no_drop "bikeshed_guaranteed_no_drop" discriminant_kind "discriminant_kind"
    discriminant_type "discriminant_type" pointee_trait "pointee_trait"
    metadata_type "metadata_type" dyn_metadata "dyn_metadata" fn_once "fn_once" fn_mut "fn_mut"
    fn_ "fn" fn_once_output "fn_once_output" future "future_trait"
    coroutine_yield "coroutine_yield" phantom_data "phantom_data" unpin "unpin"
    manually_drop "manually_drop" owned_box "owned_box" deref "deref" deref_target "deref_target"
    deref_mut "deref_mut" deref_pure "deref_pure" coerce_unsized "coerce_unsized" from "From"
    into_future "into_future" future_output "future_output" va_list "va_list" cstr "CStr"
    unsafe_cell "unsafe_cell" unsafe_pinned "unsafe_pinned" receiver "receiver" receiver_target "receiver_target" drop "drop"
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Goal {
    Trait(ItemId, Args),
    Project(ItemId, Args, Arg),
    Equal(Arg, Arg),
}

impl Goal {
    fn new(predicate: Predicate) -> Option<Goal> {
        match strip(predicate) {
            Predicate::Trait(id, args) => Some(Goal::Trait(id, args)),
            Predicate::Projection(id, args, term) => Some(Goal::Project(id, args, term)),
            _ => None,
        }
    }
}

impl Fold for Goal {
    fn fold(self, folder: &mut impl Folder) -> Goal {
        match self {
            Goal::Trait(id, args) => Goal::Trait(id, args.fold(folder)),
            Goal::Project(id, args, term) => {
                Goal::Project(id, args.fold(folder), term.fold(folder))
            }
            Goal::Equal(left, right) => Goal::Equal(left.fold(folder), right.fold(folder)),
        }
    }

    fn all_flags(self) -> Flags {
        match self {
            Goal::Trait(_, args) => args.flags(),
            Goal::Project(_, args, term) => args.flags() | term.flags(),
            Goal::Equal(left, right) => left.flags() | right.flags(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Answer {
    No,
    Maybe,
    Yes,
}

pub enum Step {
    Done(Vec<Goal>),
    Stuck,
    Fail,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Simple {
    Error,
    Bool,
    Char,
    Str,
    Never,
    Int(Int),
    Float(Float),
    Adt(ItemId),
    Foreign(ItemId),
    Ref(bool),
    Ptr(bool),
    Slice,
    Array,
    Tuple(usize),
    FnDef,
    FnPtr(usize),
    Dyn(Option<ItemId>),
    Closure,
    Coroutine,
    Pattern,
    UnsafeBinder,
}

pub fn simple(ty: Ty) -> Option<Simple> {
    Some(match ty.kind() {
        TyKind::Error => Simple::Error,
        TyKind::Bool => Simple::Bool,
        TyKind::Char => Simple::Char,
        TyKind::Str => Simple::Str,
        TyKind::Never => Simple::Never,
        TyKind::Int(int) => Simple::Int(*int),
        TyKind::Float(float) => Simple::Float(*float),
        TyKind::Adt(item, _) => Simple::Adt(*item),
        TyKind::Foreign(item) => Simple::Foreign(*item),
        TyKind::Ref(_, _, mutable) => Simple::Ref(*mutable),
        TyKind::Ptr(_, mutable) => Simple::Ptr(*mutable),
        TyKind::Slice(_) => Simple::Slice,
        TyKind::Array(..) => Simple::Array,
        TyKind::Tuple(args) => Simple::Tuple(args.len()),
        TyKind::FnDef(..) => Simple::FnDef,
        TyKind::FnPtr(sig) => Simple::FnPtr(sig.types.len()),
        TyKind::Dyn(data, _) => Simple::Dyn(data.principal.map(|principal| principal.0)),
        TyKind::Closure(..) => Simple::Closure,
        TyKind::Coroutine(..) => Simple::Coroutine,
        TyKind::Pattern(..) => Simple::Pattern,
        TyKind::UnsafeBinder(_) => Simple::UnsafeBinder,
        TyKind::Param(..) | TyKind::Projection(..) | TyKind::Opaque(..) | TyKind::Infer(_) => {
            return None;
        }
    })
}

#[derive(Default)]
struct Impls {
    by_type: Map<Simple, Vec<ItemId>>,
    blanket: Vec<ItemId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum FnKind {
    Fn,
    FnMut,
    FnOnce,
}

pub struct ClosureData {
    pub owner: ItemId,
    pub sig: Sig,
    pub kind: Option<FnKind>,
    pub captures: Option<Vec<Ty>>,
    pub resume: Ty,
    pub yields: Ty,
}

struct Env {
    goals: Rc<[Goal]>,
    has_global: bool,
}

#[derive(Clone, Debug)]
pub enum Candidate {
    Builtin(Vec<Goal>),
    Env(Args),
    Bound(Args, bool),
    Object(Args),
    Impl(ItemId),
    Auto(Vec<Ty>),
}

enum Choice {
    None,
    Maybe,
    One(Candidate),
}

enum Builtin {
    None,
    Unsure,
    Goals(Vec<Goal>),
}

struct Frame {
    env: EnvId,
    id: ItemId,
    args: Args,
    coinductive: bool,
}

#[derive(Default)]
struct Answers {
    traits: Map<(EnvId, ItemId, Args), Answer>,
    projected: Map<(EnvId, ItemId, Args), Arg>,
    drops: Map<(EnvId, Ty), bool>,
}

pub enum Found {
    Item(ItemId, Args),
    Builtin,
    Object,
    Nothing,
}

pub struct Solver<'s> {
    pub types: Types<'s>,
    pub table: Table,
    pub lang: Lang,
    pub closures: Vec<ClosureData>,
    pub body_open: bool,
    pub overflows: u32,
    pub leaks: Set<OpaqueId>,
    pub defining: Vec<(OpaqueId, Args, Ty)>,
    pub hidden: Map<OpaqueId, Ty>,
    pub missing: Set<OpaqueId>,
    world: (Vec<bool>, bool),
    worlds: Map<(Vec<bool>, bool), Answers>,
    indexed: usize,
    impls: Map<ItemId, Impls>,
    pub inherent: Map<Simple, Vec<ItemId>>,
    impl_refs: Map<ItemId, (ItemId, Args)>,
    negative: Set<ItemId>,
    fn_ptr_only: Map<ItemId, bool>,
    specialized: Map<(ItemId, ItemId), bool>,
    goals: Map<ItemId, Rc<[Goal]>>,
    all_goals: Map<ItemId, Rc<[Goal]>>,
    supers: Map<ItemId, Rc<[Goal]>>,
    item_bounds: Map<ItemId, Rc<[Goal]>>,
    opaque_bounds: Map<OpaqueId, Rc<[Goal]>>,
    fields: Map<ItemId, Rc<[Rc<[Ty]>]>>,
    sigs: Map<ItemId, Sig>,
    marker: Map<ItemId, bool>,
    env_ids: Map<ItemId, EnvId>,
    env_lists: Map<Rc<[Goal]>, EnvId>,
    envs: Vec<Env>,
    answers: Answers,
    drop_impls: Map<ItemId, Option<ItemId>>,
    stack: Vec<Frame>,
    lowest: usize,
}

struct Normalizer<'a, 's> {
    solver: &'a mut Solver<'s>,
    env: EnvId,
    depth: u32,
    nested: &'a mut Vec<Goal>,
}

fn has_alias(flags: Flags) -> bool {
    flags.has(Flags::PROJECTION) || flags.has(Flags::OPAQUE)
}

impl Folder for Normalizer<'_, '_> {
    fn ty(&mut self, ty: Ty) -> Ty {
        if !has_alias(ty.flags()) {
            return ty;
        }
        let ty = ty.fold_parts(self);
        match ty.kind() {
            TyKind::Projection(assoc, args) => {
                let args = self.solver.table.resolve(*args);
                match self
                    .solver
                    .project(self.env, *assoc, args, self.depth, self.nested)
                {
                    Some(found) => found.ty(),
                    None => {
                        let var = self.solver.table.var(Span::default());
                        self.nested.push(Goal::Project(*assoc, args, Arg::Ty(var)));
                        var
                    }
                }
            }
            TyKind::Opaque(id, args) => {
                let found =
                    self.solver
                        .project_opaque(self.env, *id, *args, self.depth, self.nested);
                match found {
                    Some(found) => found,
                    None if self.solver.world.1 && self.depth <= LIMIT => {
                        match self.solver.hidden.get(id) {
                            Some(hidden) => {
                                let hidden = subst(*hidden, args);
                                self.solver
                                    .normalize(self.env, hidden, self.depth + 1, self.nested)
                            }
                            None => {
                                self.solver.missing.insert(*id);
                                ty
                            }
                        }
                    }
                    None => ty,
                }
            }
            _ => ty,
        }
    }

    fn konst(&mut self, value: Const) -> Const {
        if has_alias(value.flags()) {
            value.fold_parts(self)
        } else {
            value
        }
    }
}

struct Freshen<'a> {
    table: &'a Table,
    seen: Vec<Ty>,
    consts: Vec<Const>,
}

impl Folder for Freshen<'_> {
    fn ty(&mut self, ty: Ty) -> Ty {
        if !ty.has(Flags::INFER) {
            return ty;
        }
        let ty = self.table.shallow(ty);
        let TyKind::Infer(var) = ty.kind() else {
            return ty.fold_parts(self);
        };
        let index = self.seen.iter().position(|seen| *seen == ty);
        let index = index.unwrap_or_else(|| {
            self.seen.push(ty);
            self.seen.len() - 1
        }) as u32
            + FRESH;
        Ty::new(TyKind::Infer(match var {
            Infer::Ty(_) => Infer::Ty(index),
            Infer::Int(_) => Infer::Int(index),
            Infer::Float(_) => Infer::Float(index),
        }))
    }

    fn konst(&mut self, value: Const) -> Const {
        if !value.has(Flags::INFER) {
            return value;
        }
        let value = self.table.shallow_const(value);
        let ConstKind::Infer(_) = value.kind() else {
            return value.fold_parts(self);
        };
        let index = self.consts.iter().position(|seen| *seen == value);
        let index = index.unwrap_or_else(|| {
            self.consts.push(value);
            self.consts.len() - 1
        });
        Const::new(ConstKind::Infer(index as u32 + FRESH))
    }
}

fn covers(pattern: Args, args: Args) -> bool {
    pattern == args
        || pattern.len() == args.len()
            && pattern.iter().zip(args.iter()).all(|pair| match pair {
                (Arg::Ty(a), Arg::Ty(b)) => covers_ty(*a, *b),
                (Arg::Const(a), Arg::Const(b)) => a == b || matches!(a.kind(), ConstKind::Infer(_)),
                _ => true,
            })
}

fn covers_ty(pattern: Ty, ty: Ty) -> bool {
    if pattern == ty || matches!(pattern.kind(), TyKind::Infer(_)) {
        return true;
    }
    if !pattern.has(Flags::INFER) {
        return false;
    }
    match (pattern.kind(), ty.kind()) {
        (TyKind::Adt(a, left), TyKind::Adt(b, right))
        | (TyKind::Projection(a, left), TyKind::Projection(b, right)) => {
            a == b && covers(*left, *right)
        }
        (TyKind::Ref(_, left, a), TyKind::Ref(_, right, b))
        | (TyKind::Ptr(left, a), TyKind::Ptr(right, b)) => a == b && covers_ty(*left, *right),
        (TyKind::Slice(left), TyKind::Slice(right))
        | (TyKind::Array(left, _), TyKind::Array(right, _)) => covers_ty(*left, *right),
        (TyKind::Tuple(left), TyKind::Tuple(right)) => covers(*left, *right),
        (TyKind::FnDef(a, left), TyKind::FnDef(b, right)) => a == b && covers(*left, *right),
        (TyKind::Closure(a, left), TyKind::Closure(b, right)) => a == b && covers(*left, *right),
        (TyKind::FnPtr(left), TyKind::FnPtr(right)) => covers(left.types, right.types),
        _ => false,
    }
}

impl<'s> Solver<'s> {
    pub fn new(session: &'s mut Session) -> Self {
        let mut types = Types::new(session);
        let lang = Lang::new(&mut types);
        let none: Rc<[Goal]> = Rc::new([]);
        let mut solver = Solver {
            types,
            table: Table::default(),
            lang,
            closures: Vec::new(),
            body_open: false,
            overflows: 0,
            leaks: Set::default(),
            defining: Vec::new(),
            hidden: Map::default(),
            missing: Set::default(),
            world: Default::default(),
            worlds: Map::default(),
            indexed: 0,
            impls: Map::default(),
            inherent: Map::default(),
            impl_refs: Map::default(),
            negative: Set::default(),
            fn_ptr_only: Map::default(),
            specialized: Map::default(),
            goals: Map::default(),
            all_goals: Map::default(),
            supers: Map::default(),
            item_bounds: Map::default(),
            opaque_bounds: Map::default(),
            fields: Map::default(),
            sigs: Map::default(),
            marker: Map::default(),
            env_ids: Map::default(),
            env_lists: Map::default(),
            envs: vec![Env {
                goals: none.clone(),
                has_global: false,
            }],
            answers: Answers::default(),
            drop_impls: Map::default(),
            stack: Vec::new(),
            lowest: usize::MAX,
        };
        solver.env_lists.insert(none, 0);
        solver.index();
        solver
    }

    pub fn index(&mut self) {
        while self.indexed < self.types.session.items.len() {
            let item = self.indexed as ItemId;
            self.indexed += 1;
            let ItemKind::Impl(data) = self.types.kind(item) else {
                continue;
            };
            let (is_negative, of_trait) = (data.is_negative, data.of_trait.is_some());
            if !of_trait {
                if let Some(key) = simple(self.types.type_of(item)) {
                    self.inherent.entry(key).or_default().push(item);
                }
                continue;
            }
            let Some((id, args)) = self.types.trait_ref(item) else {
                continue;
            };
            let args = strip(args);
            self.impl_refs.insert(item, (id, args));
            if is_negative {
                self.negative.insert(item);
            }
            let impls = self.impls.entry(id).or_default();
            match simple(args[0].ty()) {
                Some(key) => impls.by_type.entry(key).or_default().push(item),
                None => impls.blanket.push(item),
            }
        }
    }

    pub fn enter_crate(&mut self, krate: CrateId) {
        self.enter(krate, false);
    }

    pub fn enter(&mut self, krate: CrateId, reveals: bool) {
        let crates = &self.types.session.crates;
        let mut visible = vec![false; crates.len()];
        let mut list = vec![krate];
        while let Some(next) = list.pop() {
            if !replace(&mut visible[next as usize], true) {
                list.extend(crates[next as usize].externs.values());
                list.extend(&crates[next as usize].loaded);
            }
        }
        let world = (visible, reveals);
        if world != self.world {
            let answers = self.worlds.remove(&world).unwrap_or_default();
            let answers = replace(&mut self.answers, answers);
            let world = replace(&mut self.world, world);
            self.worlds.insert(world, answers);
        }
    }

    pub fn is_visible(&self, item: ItemId) -> bool {
        self.world.0[self.types.crate_of(item) as usize]
    }

    pub fn impl_ref(&self, item: ItemId) -> Option<(ItemId, Args)> {
        self.impl_refs.get(&item).copied()
    }

    pub fn drop_impl(&mut self, item: ItemId) -> Option<ItemId> {
        if let Some(found) = self.drop_impls.get(&item) {
            return *found;
        }
        let list = self.impls.get(&self.lang.drop);
        let list = list.and_then(|list| list.by_type.get(&Simple::Adt(item)));
        let made = list.and_then(|list| list.first().copied());
        self.drop_impls.insert(item, made);
        made
    }

    pub fn is_copy(&mut self, env: EnvId, ty: Ty) -> bool {
        match ty.kind() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Never
            | TyKind::Ptr(..)
            | TyKind::FnDef(..)
            | TyKind::FnPtr(_) => true,
            TyKind::Ref(_, _, mutable) => !mutable,
            TyKind::Str | TyKind::Slice(_) | TyKind::Dyn(..) | TyKind::Foreign(_) => false,
            TyKind::Array(inner, _) => self.is_copy(env, *inner),
            TyKind::Tuple(args) => args.types().all(|ty| self.is_copy(env, ty)),
            _ => {
                let goal = self.trait_goal(self.lang.copy, ty);
                self.evaluate(env, goal, 0) == Answer::Yes
            }
        }
    }

    pub fn needs_drop(&mut self, env: EnvId, ty: Ty) -> bool {
        match ty.kind() {
            TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Never
            | TyKind::Str
            | TyKind::Foreign(_)
            | TyKind::Ref(..)
            | TyKind::Ptr(..)
            | TyKind::FnDef(..)
            | TyKind::FnPtr(_)
            | TyKind::Pattern(..)
            | TyKind::Error => return false,
            TyKind::Dyn(..) | TyKind::Coroutine(..) => return true,
            TyKind::Slice(inner) => return self.needs_drop(env, *inner),
            TyKind::Array(inner, count) => {
                return count.as_bits() != Some(0) && self.needs_drop(env, *inner);
            }
            TyKind::Tuple(args) => return args.types().any(|ty| self.needs_drop(env, ty)),
            _ => {}
        }
        if let Some(found) = self.answers.drops.get(&(env, ty)) {
            return *found;
        }
        self.answers.drops.insert((env, ty), false);
        let made = match ty.kind() {
            TyKind::Adt(item, _) if *item == self.lang.manually_drop => false,
            TyKind::Adt(item, _) if *item == self.lang.owned_box => true,
            TyKind::Adt(item, args) => {
                if self.drop_impl(*item).is_some() {
                    true
                } else if let ItemKind::Union(..) = self.types.kind(*item) {
                    false
                } else {
                    let fields = self.fields(*item);
                    fields.iter().flat_map(|list| list.iter()).any(|field| {
                        let field = self.normalize_closed(env, subst(*field, args));
                        self.needs_drop(env, field)
                    })
                }
            }
            TyKind::Closure(id, args) => {
                let captures = self.closures[*id as usize].captures.clone();
                captures.into_iter().flatten().any(|ty| {
                    let ty = self.normalize_closed(env, subst(ty, args));
                    self.needs_drop(env, ty)
                })
            }
            _ => !self.is_copy(env, ty),
        };
        if self.missing.is_empty() {
            self.answers.drops.insert((env, ty), made);
        } else {
            self.answers.drops.remove(&(env, ty));
        }
        made
    }

    pub fn is_negative(&self, item: ItemId) -> bool {
        self.negative.contains(&item)
    }

    pub fn trait_goal(&self, id: ItemId, ty: Ty) -> Goal {
        Goal::Trait(id, Args::of_types([ty]))
    }

    pub fn goals(&mut self, item: ItemId) -> Rc<[Goal]> {
        if let Some(found) = self.goals.get(&item) {
            return found.clone();
        }
        let list = self.types.predicates(item);
        let made: Rc<[Goal]> = list.iter().filter_map(|goal| Goal::new(*goal)).collect();
        self.goals.insert(item, made.clone());
        made
    }

    pub fn all_goals(&mut self, item: ItemId) -> Rc<[Goal]> {
        if let Some(found) = self.all_goals.get(&item) {
            return found.clone();
        }
        let own = self.goals(item);
        let made = match self.types.signature(item).generics.parent {
            Some(parent) => {
                let parent = self.all_goals(parent);
                if own.is_empty() {
                    parent
                } else {
                    parent.iter().chain(own.iter()).copied().collect()
                }
            }
            None => own,
        };
        self.all_goals.insert(item, made.clone());
        made
    }

    pub fn supers(&mut self, item: ItemId) -> Rc<[Goal]> {
        if let Some(found) = self.supers.get(&item) {
            return found.clone();
        }
        let first = self.types.super_predicates(item);
        let mut list: Vec<Goal> = first.iter().filter_map(|goal| Goal::new(*goal)).collect();
        let mut seen: Set<Goal> = list.iter().copied().collect();
        let mut index = 0;
        while index < list.len() {
            if let Goal::Trait(id, args) = list[index]
                && id != item
            {
                for goal in self.types.super_predicates(id).iter() {
                    if let Some(goal) = Goal::new(*goal) {
                        let goal = subst(goal, &args);
                        if seen.insert(goal) {
                            list.push(goal);
                        }
                    }
                }
            }
            index += 1;
        }
        let made: Rc<[Goal]> = list.into();
        self.supers.insert(item, made.clone());
        made
    }

    fn elaborate(&mut self, goals: impl IntoIterator<Item = Goal>) -> Vec<Goal> {
        let mut seen = Set::default();
        let mut list = Vec::new();
        for goal in goals {
            if !seen.insert(goal) {
                continue;
            }
            list.push(goal);
            if let Goal::Trait(id, args) = goal {
                for above in self.supers(id).iter() {
                    let above = subst(*above, &args);
                    if seen.insert(above) {
                        list.push(above);
                    }
                }
            }
        }
        list
    }

    pub fn item_bounds(&mut self, item: ItemId) -> Rc<[Goal]> {
        if let Some(found) = self.item_bounds.get(&item) {
            return found.clone();
        }
        let list = self.types.item_bounds(item);
        let mut list: Vec<Goal> = list.iter().filter_map(|goal| Goal::new(*goal)).collect();
        if let Some(parent) = self.types.parent(item)
            && self.types.is_trait(parent)
        {
            let own = strip(self.types.identity(item));
            let own = Ty::new(TyKind::Projection(item, own));
            let above = self.goals(parent);
            list.extend(above.iter().copied().filter(|goal| match goal {
                Goal::Trait(_, args) | Goal::Project(_, args, _) => args[0] == Arg::Ty(own),
                Goal::Equal(..) => false,
            }));
        }
        let made: Rc<[Goal]> = self.elaborate(list).into();
        self.item_bounds.insert(item, made.clone());
        made
    }

    pub fn opaque_bounds(&mut self, id: OpaqueId) -> Rc<[Goal]> {
        if let Some(found) = self.opaque_bounds.get(&id) {
            return found.clone();
        }
        let list = self.types.opaques[id as usize].bounds.clone();
        let list = self.elaborate(list.iter().filter_map(|goal| Goal::new(*goal)));
        let made: Rc<[Goal]> = list.into();
        self.opaque_bounds.insert(id, made.clone());
        made
    }

    pub fn fields(&mut self, item: ItemId) -> Rc<[Rc<[Ty]>]> {
        if let Some(found) = self.fields.get(&item) {
            return found.clone();
        }
        let made: Rc<[Rc<[Ty]>]> = self
            .types
            .fields(item)
            .iter()
            .map(|list| list.iter().map(|ty| strip(*ty)).collect())
            .collect();
        self.fields.insert(item, made.clone());
        made
    }

    pub fn sig(&mut self, item: ItemId) -> Sig {
        if let Some(found) = self.sigs.get(&item) {
            return *found;
        }
        let made = strip(self.types.fn_sig(item));
        self.sigs.insert(item, made);
        made
    }

    pub fn fn_item_sig(&mut self, item: FnItem, args: Args) -> Sig {
        let (owner, variant) = match item {
            FnItem::Fn(item) => return subst(self.sig(item), &args),
            FnItem::Struct(item) => (item, 0),
            FnItem::Variant(item, variant) => (item, variant),
        };
        let fields = self.fields(owner);
        let mut types: Vec<Ty> = fields[variant as usize].to_vec();
        let identity = self.types.identity(owner);
        types.push(strip(Ty::new(TyKind::Adt(owner, identity))));
        let sig = Sig {
            types: Args::of_types(types),
            is_unsafe: false,
            variadic: false,
            abi: Abi::Rust,
        };
        subst(sig, &args)
    }

    fn add_env(&mut self, goals: Vec<Goal>) -> EnvId {
        let goals: Rc<[Goal]> = goals.into();
        if let Some(found) = self.env_lists.get(&goals) {
            return *found;
        }
        let id = self.envs.len() as EnvId;
        self.envs.push(Env {
            goals: goals.clone(),
            has_global: goals.iter().any(|goal| !goal.all_flags().has(Flags::PARAM)),
        });
        self.env_lists.insert(goals, id);
        id
    }

    pub fn env(&mut self, item: ItemId) -> EnvId {
        if let Some(found) = self.env_ids.get(&item) {
            return *found;
        }
        let goals = self.all_goals(item);
        let list = self.elaborate(goals.iter().copied());
        let mut id = self.add_env(list.clone());
        if list.iter().any(|goal| has_alias(goal.all_flags())) {
            let mut clean = Vec::with_capacity(list.len());
            for goal in list {
                let made = self.normalize_closed(id, goal);
                if !clean.contains(&made) {
                    clean.push(made);
                }
            }
            id = self.add_env(clean);
        }
        self.env_ids.insert(item, id);
        id
    }

    pub fn env_goals(&self, env: EnvId) -> Rc<[Goal]> {
        self.envs[env as usize].goals.clone()
    }

    pub fn normalize<T: Fold>(
        &mut self,
        env: EnvId,
        value: T,
        depth: u32,
        nested: &mut Vec<Goal>,
    ) -> T {
        if !has_alias(value.all_flags()) {
            return value;
        }
        value.fold(&mut Normalizer {
            solver: self,
            env,
            depth,
            nested,
        })
    }

    pub fn normalize_closed<T: Fold>(&mut self, env: EnvId, value: T) -> T {
        if !has_alias(value.all_flags()) {
            return value;
        }
        let snapshot = self.table.start();
        let mut nested = Vec::new();
        let made = self.normalize(env, value, 0, &mut nested);
        self.settle(env, &mut nested, 0);
        let made = self.table.resolve(made);
        self.table.rollback(snapshot);
        if made.all_flags().has(Flags::INFER) {
            value
        } else {
            made
        }
    }

    pub fn fresh_args(&mut self, item: ItemId, start: &[Arg], span: Span) -> Args {
        let params = self.types.params(item);
        let mut list = start.to_vec();
        for param in params.iter().skip(start.len()) {
            list.push(match param.kind {
                ParamKind::Lifetime => Arg::Region(Region::Erased),
                ParamKind::Type { .. } => Arg::Ty(self.table.var(span)),
                ParamKind::Const { .. } => Arg::Const(self.table.konst()),
            });
        }
        Args::new(list)
    }

    pub fn probe<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let snapshot = self.table.start();
        let made = run(self);
        self.table.rollback(snapshot);
        made
    }

    pub fn attempt<T>(&mut self, run: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        let snapshot = self.table.start();
        let made = run(self);
        if made.is_some() {
            self.table.commit(snapshot);
        } else {
            self.table.rollback(snapshot);
        }
        made
    }

    fn is_defining(&self, id: OpaqueId) -> bool {
        self.defining.iter().any(|known| known.0 == id)
    }

    fn may_match(&self, header: Arg, goal: Arg) -> bool {
        let (header, goal) = match (header, goal) {
            (Arg::Ty(header), Arg::Ty(goal)) => (header, self.table.shallow(goal)),
            (Arg::Const(header), Arg::Const(goal)) => {
                let goal = self.table.shallow_const(goal);
                return match (header.kind(), goal.kind()) {
                    (ConstKind::Value(..), ConstKind::Value(..)) => header == goal,
                    _ => true,
                };
            }
            _ => return true,
        };
        if header == goal {
            return true;
        }
        let all = |left: &Args, right: &Args| {
            left.len() == right.len()
                && left
                    .iter()
                    .zip(right.iter())
                    .all(|(left, right)| self.may_match(*left, *right))
        };
        let one = |left: &Ty, right: &Ty| self.may_match(Arg::Ty(*left), Arg::Ty(*right));
        match (header.kind(), goal.kind()) {
            (TyKind::Param(..) | TyKind::Projection(..) | TyKind::Error, _) => true,
            (_, TyKind::Infer(Infer::Ty(_)) | TyKind::Error) => true,
            (_, TyKind::Infer(Infer::Int(_))) => header.is_integral(),
            (_, TyKind::Infer(Infer::Float(_))) => header.is_float(),
            (_, TyKind::Opaque(id, _)) => self.is_defining(*id),
            (TyKind::Adt(a, left), TyKind::Adt(b, right)) => a == b && all(left, right),
            (TyKind::Ref(_, left, a), TyKind::Ref(_, right, b))
            | (TyKind::Ptr(left, a), TyKind::Ptr(right, b)) => a == b && one(left, right),
            (TyKind::Slice(left), TyKind::Slice(right)) => one(left, right),
            (TyKind::Array(left, a), TyKind::Array(right, b)) => {
                let b = self.table.shallow_const(*b);
                one(left, right)
                    && match (self.types.array_length(*a), self.types.array_length(b)) {
                        (Some(a), Some(b)) => a == b,
                        _ => true,
                    }
            }
            (TyKind::Tuple(left), TyKind::Tuple(right)) => all(left, right),
            (TyKind::FnPtr(left), TyKind::FnPtr(right)) => {
                left.is_unsafe == right.is_unsafe
                    && left.abi == right.abi
                    && left.variadic == right.variadic
                    && all(&left.types, &right.types)
            }
            (TyKind::Dyn(left, _), TyKind::Dyn(right, _)) => {
                left.principal.map(|principal| principal.0)
                    == right.principal.map(|principal| principal.0)
                    && left.autos == right.autos
            }
            (TyKind::Pattern(..), TyKind::Pattern(..))
            | (TyKind::UnsafeBinder(_), TyKind::UnsafeBinder(_)) => true,
            _ => false,
        }
    }

    fn relevant(&self, id: ItemId, self_ty: Ty) -> Vec<ItemId> {
        let Some(impls) = self.impls.get(&id) else {
            return Vec::new();
        };
        let mut list = Vec::new();
        match simple(self_ty) {
            Some(key) => list.extend(impls.by_type.get(&key).into_iter().flatten()),
            None => {
                for (key, found) in &impls.by_type {
                    let fits = match self_ty.kind() {
                        TyKind::Infer(Infer::Ty(_)) => true,
                        TyKind::Infer(Infer::Int(_)) => matches!(key, Simple::Int(_)),
                        TyKind::Infer(Infer::Float(_)) => matches!(key, Simple::Float(_)),
                        TyKind::Opaque(opaque, _) => self.is_defining(*opaque),
                        _ => false,
                    };
                    if fits {
                        list.extend(found);
                    }
                }
            }
        }
        list.extend(&impls.blanket);
        list.retain(|item| self.is_visible(*item));
        list
    }

    fn wants_fn_ptr(&mut self, item: ItemId) -> bool {
        if let Some(found) = self.fn_ptr_only.get(&item) {
            return *found;
        }
        let self_ty = self.impl_refs[&item].1[0].ty();
        let wanted = self.trait_goal(self.lang.fn_ptr_trait, self_ty);
        let made =
            matches!(self_ty.kind(), TyKind::Param(..)) && self.goals(item).contains(&wanted);
        self.fn_ptr_only.insert(item, made);
        made
    }

    fn match_impl(
        &mut self,
        env: EnvId,
        item: ItemId,
        args: Args,
        depth: u32,
        nested: &mut Vec<Goal>,
    ) -> Option<Args> {
        let header = self.impl_refs[&item].1;
        let fresh = self.fresh_args(item, &[], Span::default());
        let header = subst(header, &fresh);
        let header = self.normalize(env, header, depth + 1, nested);
        self.unify_args(header, args).then_some(fresh)
    }

    pub fn unify_args(&mut self, left: Args, right: Args) -> bool {
        left == right
            || left.len() == right.len()
                && left
                    .iter()
                    .zip(right.iter())
                    .all(|(left, right)| self.unify_arg(*left, *right))
    }

    pub fn unify_arg(&mut self, left: Arg, right: Arg) -> bool {
        match (left, right) {
            (Arg::Ty(left), Arg::Ty(right)) => self.unify(left, right),
            _ => self.table.unify_arg(left, right),
        }
    }

    pub fn unify(&mut self, left: Ty, right: Ty) -> bool {
        if left == right {
            return true;
        }
        if self.defining.is_empty() {
            return self.table.unify(left, right);
        }
        let (left, right) = (self.reveal(left, right), self.reveal(right, left));
        self.table.unify(left, right)
    }

    fn reveal(&self, ty: Ty, other: Ty) -> Ty {
        let ty = self.table.shallow(ty);
        let other = self.table.shallow(other);
        if other.is_var() {
            return ty;
        }
        if let TyKind::Opaque(id, args) = ty.kind()
            && !matches!(other.kind(), TyKind::Opaque(known, _) if known == id)
            && let Some(hidden) = self
                .defining
                .iter()
                .find(|known| known.0 == *id && known.1 == *args)
        {
            return hidden.2;
        }
        ty
    }

    fn cacheable(&self, flags: Flags) -> bool {
        !flags.has(Flags::INFER)
            && !(self.body_open && (flags.has(Flags::CLOSURE) || flags.has(Flags::OPAQUE)))
    }

    fn key_env(&self, env: EnvId, flags: Flags) -> EnvId {
        if flags.has(Flags::PARAM) || self.envs[env as usize].has_global {
            env
        } else {
            0
        }
    }

    fn is_coinductive(&self, id: ItemId) -> bool {
        id == self.lang.sized || id == self.lang.meta_sized || self.types.is_auto(id)
    }

    pub fn evaluate(&mut self, env: EnvId, goal: Goal, depth: u32) -> Answer {
        match goal {
            Goal::Trait(id, args) => self.evaluate_trait(env, id, args, depth),
            Goal::Equal(left, right) => {
                if self.unify_arg(left, right) {
                    Answer::Yes
                } else {
                    Answer::No
                }
            }
            Goal::Project(assoc, args, term) => {
                let args = self.table.resolve(args);
                let mut nested = Vec::new();
                match self.project(env, assoc, args, depth, &mut nested) {
                    None => Answer::Maybe,
                    Some(found) if !self.unify_arg(found, term) => Answer::No,
                    Some(_) => self.evaluate_all(env, nested, depth + 1),
                }
            }
        }
    }

    fn evaluate_all(&mut self, env: EnvId, mut goals: Vec<Goal>, depth: u32) -> Answer {
        loop {
            let mut left = Vec::new();
            let mut moved = false;
            for goal in goals {
                match self.evaluate(env, goal, depth) {
                    Answer::No => return Answer::No,
                    Answer::Maybe => left.push(goal),
                    Answer::Yes => moved |= !matches!(goal, Goal::Trait(..)),
                }
            }
            if left.is_empty() {
                return Answer::Yes;
            }
            if !moved {
                return Answer::Maybe;
            }
            goals = left;
        }
    }

    fn evaluate_trait(&mut self, env: EnvId, id: ItemId, args: Args, depth: u32) -> Answer {
        let args = self.table.resolve(args);
        if args[0].ty().is_var() {
            return Answer::Maybe;
        }
        let env = self.key_env(env, args.flags());
        let closed = self.cacheable(args.flags());
        if closed && let Some(found) = self.answers.traits.get(&(env, id, args)) {
            return *found;
        }
        if depth > LIMIT {
            self.overflows += 1;
            return Answer::Maybe;
        }
        let has_vars = args.has(Flags::INFER);
        let fresh = if has_vars {
            args.fold(&mut Freshen {
                table: &self.table,
                seen: Vec::new(),
                consts: Vec::new(),
            })
        } else {
            args
        };
        for index in (0..self.stack.len()).rev() {
            let frame = &self.stack[index];
            if frame.id != id || frame.env != env {
                continue;
            }
            if frame.args == fresh {
                self.lowest = self.lowest.min(index);
                let all = self.stack[index..].iter().all(|frame| frame.coinductive);
                return if all { Answer::Yes } else { Answer::Maybe };
            }
            if has_vars && covers(frame.args, fresh) {
                self.lowest = self.lowest.min(index);
                return Answer::Maybe;
            }
        }
        let index = self.stack.len();
        let coinductive = self.is_coinductive(id);
        self.stack.push(Frame {
            env,
            id,
            args: fresh,
            coinductive,
        });
        let outer = replace(&mut self.lowest, usize::MAX);
        let snapshot = self.table.start();
        let answer = if coinductive {
            self.evaluate_structure(env, id, args, depth)
        } else {
            match self.select(env, id, args, depth) {
                Choice::None => Answer::No,
                Choice::Maybe => Answer::Maybe,
                Choice::One(candidate) => self.evaluate_candidate(env, id, args, &candidate, depth),
            }
        };
        self.table.rollback(snapshot);
        self.stack.pop();
        let free = self.lowest >= index;
        if free && closed && self.missing.is_empty() {
            self.answers.traits.insert((env, id, args), answer);
        }
        self.lowest = if free { outer } else { outer.min(self.lowest) };
        answer
    }

    fn evaluate_candidate(
        &mut self,
        env: EnvId,
        id: ItemId,
        args: Args,
        candidate: &Candidate,
        depth: u32,
    ) -> Answer {
        let mut nested = Vec::new();
        if !self.confirm(env, id, args, candidate, depth, &mut nested) {
            return Answer::No;
        }
        self.evaluate_all(env, nested, depth + 1)
    }

    fn evaluate_structure(&mut self, env: EnvId, id: ItemId, args: Args, depth: u32) -> Answer {
        let mut seen: Set<(ItemId, Args)> = Set::default();
        let mut list = vec![(id, args)];
        seen.insert((id, args));
        let mut answer = Answer::Yes;
        let mut index = 0;
        while index < list.len() {
            let (id, args) = list[index];
            index += 1;
            let mut nested = Vec::new();
            let found = match self.select(env, id, args, depth) {
                Choice::None => Answer::No,
                Choice::Maybe => Answer::Maybe,
                Choice::One(candidate) => {
                    if self.confirm(env, id, args, &candidate, depth, &mut nested) {
                        Answer::Yes
                    } else {
                        Answer::No
                    }
                }
            };
            answer = answer.min(found);
            for goal in nested {
                match goal {
                    Goal::Trait(id, args) if self.is_coinductive(id) => {
                        let args = self.table.resolve(args);
                        let key = (self.key_env(env, args.flags()), id, args);
                        if args[0].ty().is_var() {
                            answer = answer.min(Answer::Maybe);
                        } else if let Some(known) = self.answers.traits.get(&key) {
                            answer = answer.min(*known);
                        } else if seen.insert((id, args)) {
                            list.push((id, args));
                        }
                    }
                    _ => answer = answer.min(self.evaluate(env, goal, depth + 1)),
                }
            }
            if answer == Answer::No {
                return answer;
            }
        }
        if answer == Answer::Yes && self.lowest == usize::MAX && self.missing.is_empty() {
            for (id, args) in list {
                if self.cacheable(args.flags()) {
                    let env = self.key_env(env, args.flags());
                    self.answers.traits.insert((env, id, args), answer);
                }
            }
        }
        answer
    }

    fn confirm(
        &mut self,
        env: EnvId,
        id: ItemId,
        args: Args,
        candidate: &Candidate,
        depth: u32,
        nested: &mut Vec<Goal>,
    ) -> bool {
        match candidate {
            Candidate::Builtin(goals) => {
                for goal in goals {
                    let goal = self.normalize(env, *goal, depth + 1, nested);
                    nested.push(goal);
                }
                true
            }
            Candidate::Env(found) => self.unify_args(*found, args),
            Candidate::Bound(found, _) | Candidate::Object(found) => {
                let found = self.normalize(env, *found, depth + 1, nested);
                self.unify_args(found, args)
            }
            Candidate::Impl(item) => {
                let Some(fresh) = self.match_impl(env, *item, args, depth, nested) else {
                    return false;
                };
                self.impl_goals(env, *item, fresh, depth, nested);
                true
            }
            Candidate::Auto(types) => {
                for ty in types {
                    let ty = self.normalize(env, *ty, depth + 1, nested);
                    nested.push(self.trait_goal(id, ty));
                }
                true
            }
        }
    }

    fn impl_goals(
        &mut self,
        env: EnvId,
        item: ItemId,
        args: Args,
        depth: u32,
        nested: &mut Vec<Goal>,
    ) {
        for goal in self.all_goals(item).iter() {
            let goal = self.normalize(env, subst(*goal, &args), depth + 1, nested);
            nested.push(goal);
        }
    }

    fn select(&mut self, env: EnvId, id: ItemId, args: Args, depth: u32) -> Choice {
        let args = self.table.resolve(args);
        let self_ty = args[0].ty();
        if self_ty.is_var() {
            return Choice::Maybe;
        }
        if self_ty.is_error() || id == self.lang.pointee_sized {
            return Choice::One(Candidate::Builtin(Vec::new()));
        }
        let mut list = Vec::new();
        match self.builtin(env, id, args, self_ty) {
            Builtin::Unsure => return Choice::Maybe,
            Builtin::Goals(goals) => list.push(Candidate::Builtin(goals)),
            Builtin::None => {}
        }
        let impls = self.relevant(id, self_ty);
        let has_impls = !impls.is_empty();
        for item in impls {
            let header = self.impl_refs[&item].1;
            if !header
                .iter()
                .zip(args.iter())
                .all(|(header, goal)| self.may_match(*header, *goal))
            {
                continue;
            }
            if self.wants_fn_ptr(item) {
                match self_ty.kind() {
                    TyKind::FnPtr(_) => {}
                    TyKind::Param(..) | TyKind::Projection(..) | TyKind::Opaque(..) => {
                        let goal = self.trait_goal(self.lang.fn_ptr_trait, self_ty);
                        if self.evaluate(env, goal, depth + 1) == Answer::No {
                            continue;
                        }
                    }
                    _ => continue,
                }
            }
            if self.probe(|solver| {
                solver
                    .match_impl(env, item, args, depth, &mut Vec::new())
                    .is_some()
            }) {
                list.push(Candidate::Impl(item));
            }
        }
        match self_ty.kind() {
            TyKind::Dyn(data, _) => {
                if data.autos.contains(&id) {
                    list.push(Candidate::Builtin(Vec::new()));
                }
                if let Some((principal, rest)) = data.principal {
                    let full = with_self(self_ty, rest);
                    let above = self.supers(principal);
                    let above = above.iter().map(|goal| subst(*goal, &full));
                    let mut seen = Set::default();
                    for goal in [Goal::Trait(principal, full)].into_iter().chain(above) {
                        if let Goal::Trait(found, found_args) = goal
                            && found == id
                            && seen.insert(found_args)
                            && self.matches(env, found_args, args, depth)
                        {
                            list.push(Candidate::Object(found_args));
                        }
                    }
                }
            }
            TyKind::Projection(..) | TyKind::Opaque(..) => {
                let mut seen = Set::default();
                for (goal, on_self) in self.alias_bounds(self_ty) {
                    if let Goal::Trait(found, found_args) = goal
                        && found == id
                        && seen.insert(found_args)
                        && self.matches(env, found_args, args, depth)
                    {
                        list.push(Candidate::Bound(found_args, on_self));
                    }
                }
            }
            _ => {}
        }
        let mut seen = Set::default();
        for goal in self.env_goals(env).iter() {
            if let Goal::Trait(found, found_args) = goal
                && *found == id
                && seen.insert(*found_args)
                && (*found_args == args
                    || self.probe(|solver| solver.unify_args(*found_args, args)))
            {
                list.push(Candidate::Env(*found_args));
            }
        }
        if self.types.is_auto(id) {
            match self.auto(id, self_ty, has_impls, &list) {
                None => return Choice::Maybe,
                Some(Some(types)) => list.push(Candidate::Auto(types)),
                Some(None) => {}
            }
        }
        self.winnow(env, id, args, list, depth)
    }

    fn matches(&mut self, env: EnvId, found: Args, args: Args, depth: u32) -> bool {
        self.probe(|solver| {
            let found = solver.normalize(env, found, depth + 1, &mut Vec::new());
            solver.unify_args(found, args)
        })
    }

    fn winnow(
        &mut self,
        env: EnvId,
        id: ItemId,
        args: Args,
        mut list: Vec<Candidate>,
        depth: u32,
    ) -> Choice {
        let mut answers = Vec::new();
        if list.len() > 1 {
            list.retain(|candidate| {
                let answer =
                    self.probe(|solver| solver.evaluate_candidate(env, id, args, candidate, depth));
                if answer != Answer::No {
                    answers.push(answer);
                }
                answer != Answer::No
            });
        }
        let index = if list.len() < 2 {
            0
        } else {
            match self.prefer(id, &list, &answers, args.has(Flags::INFER)) {
                Some(index) => index,
                None => return Choice::Maybe,
            }
        };
        match list.into_iter().nth(index) {
            Some(Candidate::Impl(item)) if self.is_negative(item) => Choice::None,
            Some(candidate) => Choice::One(candidate),
            None => Choice::None,
        }
    }

    fn prefer(
        &mut self,
        id: ItemId,
        list: &[Candidate],
        answers: &[Answer],
        vars: bool,
    ) -> Option<usize> {
        let find = |wanted: fn(&Candidate) -> bool| -> Vec<usize> {
            (0..list.len())
                .filter(|index| wanted(&list[*index]))
                .collect()
        };
        if id == self.lang.sized
            && let [index] = find(|candidate| matches!(candidate, Candidate::Builtin(_)))[..]
        {
            return (answers[index] == Answer::Yes).then_some(index);
        }
        if self.is_coinductive(id) {
            match find(|candidate| matches!(candidate, Candidate::Bound(_, true)))[..] {
                [] => {}
                [_, _, ..] if vars => return None,
                [index, ..] => return Some(index),
            }
        }
        let (global, local): (Vec<usize>, Vec<usize>) = find(|candidate| {
            matches!(candidate, Candidate::Env(_))
        })
        .into_iter()
        .partition(
            |index| matches!(&list[*index], Candidate::Env(args) if !args.has(Flags::PARAM)),
        );
        match local[..] {
            [] => {}
            [index] if global.is_empty() => return Some(index),
            _ => return None,
        }
        match find(|candidate| matches!(candidate, Candidate::Bound(..)))[..] {
            [] => {}
            [_, _, ..] if vars => return None,
            [index, ..] => return Some(index),
        }
        let impls = find(|candidate| matches!(candidate, Candidate::Impl(_)));
        match find(|candidate| matches!(candidate, Candidate::Object(_)))[..] {
            [] => {}
            [_, _, ..] if vars => return None,
            [_] if vars && !impls.is_empty() => return None,
            [index, ..] => return Some(index),
        }
        let mut best: Option<(usize, ItemId)> = None;
        for index in impls {
            let Candidate::Impl(item) = list[index] else {
                continue;
            };
            match best {
                None => best = Some((index, item)),
                Some((before, other)) => {
                    if self.beats(id, item, answers[index], other, vars) {
                        best = Some((index, item));
                    } else if !self.beats(id, other, answers[before], item, vars) {
                        return None;
                    }
                }
            }
        }
        let others =
            find(|candidate| matches!(candidate, Candidate::Builtin(_) | Candidate::Auto(_)));
        match (best, &others[..]) {
            (Some((index, _)), []) => Some(index),
            (None, [index]) => Some(*index),
            (None, []) if !vars => global.first().copied(),
            _ => None,
        }
    }

    fn beats(
        &mut self,
        id: ItemId,
        item: ItemId,
        answer: Answer,
        other: ItemId,
        vars: bool,
    ) -> bool {
        if answer != Answer::Yes {
            return false;
        }
        if self.specializes(item, other) {
            return true;
        }
        let is_marker = match self.marker.get(&id) {
            Some(found) => *found,
            None => {
                let found = self.types.has_attribute(id, "marker");
                self.marker.insert(id, found);
                found
            }
        };
        is_marker && !vars
    }

    fn specializes(&mut self, item: ItemId, other: ItemId) -> bool {
        if let Some(found) = self.specialized.get(&(item, other)) {
            return *found;
        }
        self.specialized.insert((item, other), false);
        let env = self.env(item);
        let args = self.impl_refs[&item].1;
        let args = self.normalize_closed(env, args);
        let made = self.probe(|solver| {
            let mut nested = Vec::new();
            let Some(fresh) = solver.match_impl(env, other, args, 0, &mut nested) else {
                return false;
            };
            solver.impl_goals(env, other, fresh, 0, &mut nested);
            solver.settle(env, &mut nested, 0) && nested.is_empty()
        });
        self.specialized.insert((item, other), made);
        made
    }

    pub fn alias_bounds(&mut self, ty: Ty) -> Vec<(Goal, bool)> {
        let mut found = Vec::new();
        let mut next = ty;
        loop {
            let (bounds, args) = match next.kind() {
                TyKind::Projection(assoc, args) => (self.item_bounds(*assoc), *args),
                TyKind::Opaque(id, args) => (self.opaque_bounds(*id), *args),
                _ => break,
            };
            let on_self = next == ty;
            found.extend(bounds.iter().map(|goal| (subst(*goal, &args), on_self)));
            if let TyKind::Opaque(..) = next.kind() {
                break;
            }
            next = self.table.shallow(args[0].ty());
        }
        found
    }

    fn auto(
        &mut self,
        id: ItemId,
        self_ty: Ty,
        has_impls: bool,
        list: &[Candidate],
    ) -> Option<Option<Vec<Ty>>> {
        let types = match self_ty.kind() {
            TyKind::Infer(_) => return None,
            TyKind::Dyn(..)
            | TyKind::Foreign(_)
            | TyKind::Param(..)
            | TyKind::Projection(..)
            | TyKind::Error => return Some(None),
            TyKind::Opaque(opaque, _) => {
                if list
                    .iter()
                    .any(|candidate| matches!(candidate, Candidate::Bound(..)))
                {
                    return Some(None);
                }
                if self.is_defining(*opaque) {
                    return None;
                }
                self.leaks.insert(*opaque);
                Vec::new()
            }
            TyKind::Coroutine(..) if id == self.lang.unpin => return Some(None),
            TyKind::Closure(closure, args) | TyKind::Coroutine(closure, args) => {
                let captures = self.closures[*closure as usize].captures.as_ref()?;
                captures.iter().map(|ty| subst(*ty, args)).collect()
            }
            _ if has_impls => return Some(None),
            TyKind::Adt(item, args) if *item == self.lang.phantom_data => args.types().collect(),
            TyKind::Adt(item, args) => {
                let fields = self.fields(*item);
                let mut seen = Set::default();
                fields
                    .iter()
                    .flat_map(|list| list.iter())
                    .filter(|ty| seen.insert(**ty))
                    .map(|ty| subst(*ty, args))
                    .collect()
            }
            TyKind::Ref(_, ty, _)
            | TyKind::Ptr(ty, _)
            | TyKind::Slice(ty)
            | TyKind::Array(ty, _)
            | TyKind::Pattern(ty, _)
            | TyKind::UnsafeBinder(ty) => vec![*ty],
            TyKind::Tuple(args) => args.types().collect(),
            _ => Vec::new(),
        };
        Some(Some(types))
    }

    fn sized(&mut self, id: ItemId, self_ty: Ty) -> Builtin {
        let last = match self_ty.kind() {
            TyKind::Str | TyKind::Slice(_) | TyKind::Dyn(..) if id == self.lang.sized => {
                return Builtin::None;
            }
            TyKind::Foreign(_)
            | TyKind::Param(..)
            | TyKind::Projection(..)
            | TyKind::Opaque(..) => {
                return Builtin::None;
            }
            TyKind::Tuple(args) => args.types().last(),
            TyKind::Adt(item, args) if matches!(self.types.kind(*item), ItemKind::Struct(..)) => {
                self.fields(*item)[0].last().map(|last| subst(*last, args))
            }
            _ => None,
        };
        Builtin::Goals(
            last.map(|last| self.trait_goal(id, last))
                .into_iter()
                .collect(),
        )
    }

    pub fn callable(&mut self, ty: Ty) -> Option<Sig> {
        match ty.kind() {
            TyKind::FnDef(item, args) => Some(self.fn_item_sig(*item, *args)),
            TyKind::FnPtr(sig) => Some(*sig),
            TyKind::Closure(id, args) => Some(subst(self.closures[*id as usize].sig, args)),
            _ => None,
        }
    }

    fn builtin(&mut self, env: EnvId, id: ItemId, args: Args, self_ty: Ty) -> Builtin {
        if let ItemKind::TraitAlias(..) = self.types.kind(id) {
            let goals = self.goals(id);
            let goals = goals.iter().map(|goal| subst(*goal, &args));
            return Builtin::Goals(
                goals
                    .filter(|goal| *goal != Goal::Trait(id, args))
                    .collect(),
            );
        }
        let lang = &self.lang;
        if id == lang.sized || id == lang.meta_sized {
            return self.sized(id, self_ty);
        }
        if id == lang.copy || id == lang.clone || id == lang.trivial_clone {
            let parts: Vec<Ty> = match self_ty.kind() {
                TyKind::FnDef(..) | TyKind::FnPtr(_) | TyKind::Infer(_) => Vec::new(),
                TyKind::Tuple(args) => args.types().collect(),
                TyKind::Pattern(ty, _) => vec![*ty],
                TyKind::Closure(closure, args) => {
                    match &self.closures[*closure as usize].captures {
                        Some(captures) => captures.iter().map(|ty| subst(*ty, args)).collect(),
                        None => return Builtin::Unsure,
                    }
                }
                _ => return Builtin::None,
            };
            return Builtin::Goals(parts.iter().map(|ty| self.trait_goal(id, *ty)).collect());
        }
        if id == lang.discriminant_kind
            || id == lang.pointee_trait
            || id == lang.destruct
            || id == lang.transmute_trait
            || id == lang.tuple_trait && matches!(self_ty.kind(), TyKind::Tuple(_))
            || id == lang.fn_ptr_trait && matches!(self_ty.kind(), TyKind::FnPtr(_))
            || id == lang.future && matches!(self_ty.kind(), TyKind::Coroutine(..))
        {
            return Builtin::Goals(Vec::new());
        }
        if id == lang.no_drop {
            return Builtin::Goals(match self_ty.kind() {
                TyKind::Ref(..) => Vec::new(),
                TyKind::Adt(item, _) if *item == lang.manually_drop => Vec::new(),
                TyKind::Tuple(args) => args.types().map(|ty| self.trait_goal(id, ty)).collect(),
                TyKind::Array(ty, _) => vec![self.trait_goal(id, *ty)],
                _ => vec![self.trait_goal(lang.copy, self_ty)],
            });
        }
        if id == lang.unsize {
            return self.unsize(env, self_ty, args[1].ty());
        }
        let wanted = if id == lang.fn_ {
            FnKind::Fn
        } else if id == lang.fn_mut {
            FnKind::FnMut
        } else if id == lang.fn_once {
            FnKind::FnOnce
        } else {
            return Builtin::None;
        };
        if let TyKind::Closure(closure, _) = self_ty.kind() {
            match self.closures[*closure as usize].kind {
                Some(kind) if kind > wanted => return Builtin::None,
                None if wanted != FnKind::FnOnce => return Builtin::Unsure,
                _ => {}
            }
        }
        let Some(sig) = self.callable(self_ty) else {
            return Builtin::None;
        };
        if sig.is_unsafe || sig.variadic || sig.abi != Abi::Rust {
            return Builtin::None;
        }
        let mut nested = Vec::new();
        let inputs = self.normalize(env, Ty::tuple(sig.inputs()), 0, &mut nested);
        nested.push(Goal::Equal(args[1], Arg::Ty(inputs)));
        Builtin::Goals(nested)
    }

    fn unsize(&mut self, env: EnvId, source: Ty, target: Ty) -> Builtin {
        match (source.kind(), target.kind()) {
            (TyKind::Dyn(from, _), TyKind::Dyn(to, region))
                if to.principal.is_none()
                    || from.principal.map(|found| found.0) == to.principal.map(|found| found.0) =>
            {
                let mut autos: Vec<ItemId> = from.autos.to_vec();
                if let Some((id, _)) = from.principal {
                    let above = self.supers(id);
                    autos.extend(above.iter().filter_map(|goal| match goal {
                        Goal::Trait(id, _) => Some(*id),
                        _ => None,
                    }));
                }
                if !to.autos.iter().all(|auto| autos.contains(auto)) {
                    return Builtin::None;
                }
                let mut made = from.clone();
                made.autos = to.autos.clone();
                if to.principal.is_none() {
                    made.principal = None;
                    made.projections = to.projections.clone();
                }
                let made = Ty::new(TyKind::Dyn(made, *region));
                Builtin::Goals(vec![Goal::Equal(Arg::Ty(made), Arg::Ty(target))])
            }
            (_, TyKind::Dyn(to, _)) => {
                let mut goals = Vec::new();
                if let TyKind::Dyn(from, _) = source.kind() {
                    let (Some((principal, _)), Some((wanted, _))) = (from.principal, to.principal)
                    else {
                        return Builtin::None;
                    };
                    let above = self.supers(principal);
                    if !above
                        .iter()
                        .any(|goal| matches!(goal, Goal::Trait(id, _) if *id == wanted))
                    {
                        return Builtin::None;
                    }
                } else {
                    goals.push(self.trait_goal(self.lang.sized, source));
                }
                if let Some((id, rest)) = to.principal {
                    goals.push(Goal::Trait(id, with_self(source, rest)));
                }
                for (assoc, rest, term) in to.projections.iter() {
                    goals.push(Goal::Project(*assoc, with_self(source, *rest), *term));
                }
                goals.extend(to.autos.iter().map(|auto| self.trait_goal(*auto, source)));
                Builtin::Goals(goals)
            }
            (_, TyKind::Infer(Infer::Ty(_))) => Builtin::Unsure,
            (TyKind::Array(from, _), TyKind::Slice(to)) => {
                Builtin::Goals(vec![Goal::Equal(Arg::Ty(*from), Arg::Ty(*to))])
            }
            (TyKind::Adt(item, from), TyKind::Adt(other, to))
                if item == other && matches!(self.types.kind(*item), ItemKind::Struct(..)) =>
            {
                let fields = self.fields(*item);
                let Some((last, rest)) = fields[0].split_last() else {
                    return Builtin::None;
                };
                let used = |ty: Ty, index: usize| {
                    let mut found = false;
                    ty.walk(&mut |part| {
                        found |=
                            matches!(part.kind(), TyKind::Param(at, _) if *at as usize == index);
                    });
                    found
                };
                let mut mixed = from.to_vec();
                let mut changed = false;
                for (index, arg) in mixed.iter_mut().enumerate() {
                    if matches!(arg, Arg::Ty(_))
                        && used(*last, index)
                        && !rest.iter().any(|ty| used(*ty, index))
                    {
                        *arg = to[index];
                        changed = true;
                    }
                }
                if !changed {
                    return Builtin::None;
                }
                let mut goals = Vec::new();
                let from_tail = self.normalize(env, subst(*last, from), 0, &mut goals);
                let to_tail = self.normalize(env, subst(*last, to), 0, &mut goals);
                goals.extend(
                    mixed
                        .iter()
                        .zip(to.iter())
                        .filter(|(left, right)| left != right)
                        .map(|(left, right)| Goal::Equal(*left, *right)),
                );
                let tails = Args::of_types([from_tail, to_tail]);
                goals.push(Goal::Trait(self.lang.unsize, tails));
                Builtin::Goals(goals)
            }
            _ => Builtin::None,
        }
    }

    pub fn step(&mut self, env: EnvId, goal: Goal, depth: u32) -> Step {
        match goal {
            Goal::Trait(id, args) => {
                let args = self.table.resolve(args);
                if self.cacheable(args.flags()) {
                    return match self.evaluate_trait(env, id, args, depth) {
                        Answer::Yes => Step::Done(Vec::new()),
                        Answer::Maybe => Step::Stuck,
                        Answer::No => Step::Fail,
                    };
                }
                if depth > LIMIT {
                    self.overflows += 1;
                    return Step::Stuck;
                }
                match self.select(env, id, args, depth) {
                    Choice::None => Step::Fail,
                    Choice::Maybe => Step::Stuck,
                    Choice::One(candidate) => {
                        let mut nested = Vec::new();
                        if self.confirm(env, id, args, &candidate, depth, &mut nested) {
                            Step::Done(nested)
                        } else {
                            Step::Fail
                        }
                    }
                }
            }
            Goal::Project(assoc, args, term) => {
                let args = self.table.resolve(args);
                let mut nested = Vec::new();
                match self.project(env, assoc, args, depth, &mut nested) {
                    None => Step::Stuck,
                    Some(found) if self.unify_arg(found, term) => Step::Done(nested),
                    Some(_) => Step::Fail,
                }
            }
            Goal::Equal(left, right) => {
                if self.unify_arg(left, right) {
                    Step::Done(Vec::new())
                } else {
                    Step::Fail
                }
            }
        }
    }

    pub fn settle(&mut self, env: EnvId, goals: &mut Vec<Goal>, depth: u32) -> bool {
        let mut list: Vec<_> = goals.drain(..).map(|goal| (goal, depth)).collect();
        let mut fine = true;
        loop {
            let mut moved = false;
            for (goal, depth) in take(&mut list) {
                match self.step(env, goal, depth) {
                    Step::Done(nested) => {
                        moved = true;
                        list.extend(nested.into_iter().map(|goal| (goal, depth + 1)));
                    }
                    Step::Stuck => list.push((goal, depth)),
                    Step::Fail => fine = false,
                }
            }
            if !moved || list.is_empty() {
                break;
            }
        }
        goals.extend(list.into_iter().map(|(goal, _)| goal));
        fine
    }

    pub fn project(
        &mut self,
        env: EnvId,
        assoc: ItemId,
        args: Args,
        depth: u32,
        nested: &mut Vec<Goal>,
    ) -> Option<Arg> {
        if depth > LIMIT {
            self.overflows += 1;
            return Some(self.rigid(assoc, args));
        }
        if !self.cacheable(args.flags()) {
            return self.project_open(env, assoc, args, depth, nested);
        }
        let key = (self.key_env(env, args.flags()), assoc, args);
        if let Some(found) = self.answers.projected.get(&key) {
            return Some(*found);
        }
        let outer = replace(&mut self.lowest, usize::MAX);
        let snapshot = self.table.start();
        let mut more = Vec::new();
        let found = self
            .project_open(env, assoc, args, depth, &mut more)
            .and_then(|found| {
                self.settle(env, &mut more, depth + 1);
                let found = self.table.resolve(found);
                (!found.flags().has(Flags::INFER)).then_some(found)
            });
        self.table.rollback(snapshot);
        let free = self.lowest == usize::MAX;
        self.lowest = self.lowest.min(outer);
        match found {
            Some(found) => {
                if free && self.missing.is_empty() {
                    self.answers.projected.insert(key, found);
                }
                Some(found)
            }
            None => self.project_open(env, assoc, args, depth, nested),
        }
    }

    fn is_const(&self, item: ItemId) -> bool {
        matches!(self.types.kind(item), ItemKind::Const { .. })
    }

    fn rigid(&self, assoc: ItemId, args: Args) -> Arg {
        if self.is_const(assoc) {
            let def = ConstDef::Item(assoc);
            Arg::Const(Const::new(ConstKind::Unevaluated(def, args)))
        } else {
            Arg::Ty(Ty::new(TyKind::Projection(assoc, args)))
        }
    }

    fn project_open(
        &mut self,
        env: EnvId,
        assoc: ItemId,
        args: Args,
        depth: u32,
        nested: &mut Vec<Goal>,
    ) -> Option<Arg> {
        let self_ty = args[0].ty();
        if self_ty.is_error() {
            return Some(Arg::Ty(Ty::ERROR()));
        }
        if self_ty.is_var() {
            return None;
        }
        let vars = args.has(Flags::INFER);
        let mut found: Vec<(Args, Arg)> = Vec::new();
        for goal in self.env_goals(env).iter() {
            if let Goal::Project(id, known, term) = goal
                && *id == assoc
                && !found.contains(&(*known, *term))
                && self.probe(|solver| solver.unify_args(*known, args))
            {
                found.push((*known, *term));
            }
        }
        if let Some(exact) = found.iter().find(|found| found.0 == args) {
            return Some(exact.1);
        }
        if found.is_empty() {
            let mut bounds = Vec::new();
            match self_ty.kind() {
                TyKind::Projection(..) | TyKind::Opaque(..) => {
                    bounds.extend(self.alias_bounds(self_ty).into_iter().map(|bound| bound.0));
                }
                TyKind::Dyn(data, _) => {
                    for (id, rest, term) in data.projections.iter() {
                        bounds.push(Goal::Project(*id, with_self(self_ty, *rest), *term));
                    }
                }
                _ => {}
            }
            for goal in bounds {
                if let Goal::Project(id, known, term) = goal
                    && id == assoc
                    && !found.contains(&(known, term))
                    && self.matches(env, known, args, depth)
                {
                    found.push((known, term));
                }
            }
        }
        if found.len() > 1 && vars {
            return None;
        }
        if let Some((known, term)) = found.first() {
            let known = self.normalize(env, *known, depth + 1, nested);
            self.unify_args(known, args);
            return Some(self.normalize(env, *term, depth + 1, nested));
        }
        if assoc == self.lang.discriminant_type {
            let ty = match self_ty.kind() {
                TyKind::Param(..) | TyKind::Projection(..) | TyKind::Opaque(..) => {
                    return Some(self.rigid(assoc, args));
                }
                TyKind::Adt(item, _) if matches!(self.types.kind(*item), ItemKind::Enum(..)) => {
                    self.types.discriminant(*item)
                }
                _ => Ty::U8(),
            };
            return Some(Arg::Ty(ty));
        }
        if assoc == self.lang.metadata_type {
            return self.metadata(env, args, depth, nested);
        }
        let Some(trait_id) = self.types.parent(assoc) else {
            return Some(self.rigid(assoc, args));
        };
        let count = self.types.params(trait_id).len();
        let trait_args = args.truncated(count);
        match self.select(env, trait_id, trait_args, depth + 1) {
            Choice::Maybe => None,
            Choice::One(Candidate::Impl(item)) => {
                let Some(fresh) = self.match_impl(env, item, trait_args, depth, nested) else {
                    return Some(self.rigid(assoc, args));
                };
                self.impl_goals(env, item, fresh, depth, nested);
                Some(self.impl_term(env, (item, fresh), assoc, args, count, depth, nested))
            }
            Choice::One(Candidate::Builtin(goals)) => {
                nested.extend(goals);
                if assoc == self.lang.fn_once_output
                    && let Some(sig) = self.callable(self_ty)
                {
                    let output = self.normalize(env, sig.output(), depth + 1, nested);
                    return Some(Arg::Ty(output));
                }
                if let TyKind::Coroutine(id, args) = self_ty.kind() {
                    let data = &self.closures[*id as usize];
                    let ty = if assoc == self.lang.coroutine_yield {
                        data.yields
                    } else {
                        data.sig.output()
                    };
                    return Some(Arg::Ty(subst(ty, args)));
                }
                Some(self.rigid(assoc, args))
            }
            _ => Some(self.rigid(assoc, args)),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn impl_term(
        &mut self,
        env: EnvId,
        (item, fresh): (ItemId, Args),
        assoc: ItemId,
        args: Args,
        count: usize,
        depth: u32,
        nested: &mut Vec<Goal>,
    ) -> Arg {
        let is_const = self.is_const(assoc);
        let name = self.types.name(assoc);
        let (from, args) = match self.types.member(item, name, !is_const) {
            Some(member) if self.types.is_default(member) && !self.world.1 => {
                return self.rigid(assoc, args);
            }
            Some(member) => {
                let mut list = fresh.to_vec();
                list.extend_from_slice(&args[count..]);
                (member, Args::new(list))
            }
            None if is_const || self.types.has_type(assoc) => (assoc, args),
            None => {
                let trait_args = args.truncated(count);
                let trait_id = self.impl_refs[&item].0;
                for other in self.relevant(trait_id, trait_args[0].ty()) {
                    if other != item
                        && self.types.member(other, name, true).is_some()
                        && self.specializes(item, other)
                        && let Some(fresh) = self.match_impl(env, other, trait_args, depth, nested)
                    {
                        return self.impl_term(
                            env,
                            (other, fresh),
                            assoc,
                            args,
                            count,
                            depth,
                            nested,
                        );
                    }
                }
                return self.rigid(assoc, args);
            }
        };
        if is_const {
            return self.rigid(from, args);
        }
        let ty = strip(self.types.type_of(from));
        Arg::Ty(self.normalize(env, subst(ty, &args), depth + 1, nested))
    }

    fn metadata(
        &mut self,
        env: EnvId,
        args: Args,
        depth: u32,
        nested: &mut Vec<Goal>,
    ) -> Option<Arg> {
        let mut tail = args[0].ty();
        loop {
            tail = self.table.shallow(tail);
            tail = match tail.kind() {
                TyKind::Adt(item, args)
                    if matches!(self.types.kind(*item), ItemKind::Struct(..)) =>
                {
                    match self.fields(*item)[0].last() {
                        Some(last) => self.normalize(env, subst(*last, args), depth + 1, nested),
                        None => return Some(Arg::Ty(Ty::UNIT())),
                    }
                }
                TyKind::Tuple(args) if !args.is_empty() => args[args.len() - 1].ty(),
                TyKind::Str | TyKind::Slice(_) => return Some(Arg::Ty(Ty::USIZE())),
                TyKind::Dyn(..) => {
                    let args = Args::of_types([tail]);
                    let made = Ty::new(TyKind::Adt(self.lang.dyn_metadata, args));
                    return Some(Arg::Ty(made));
                }
                TyKind::Param(..) | TyKind::Projection(..) | TyKind::Opaque(..) => {
                    let goal = self.trait_goal(self.lang.sized, tail);
                    return if self.evaluate(env, goal, depth + 1) == Answer::Yes {
                        Some(Arg::Ty(Ty::UNIT()))
                    } else {
                        Some(self.rigid(self.lang.metadata_type, Args::of_types([tail])))
                    };
                }
                TyKind::Infer(Infer::Ty(_)) => return None,
                _ => return Some(Arg::Ty(Ty::UNIT())),
            }
        }
    }

    fn project_opaque(
        &mut self,
        env: EnvId,
        id: OpaqueId,
        args: Args,
        depth: u32,
        nested: &mut Vec<Goal>,
    ) -> Option<Ty> {
        let owner = self.types.opaques[id as usize].owner;
        let trait_id = self.types.parent(owner)?;
        if !self.types.is_trait(trait_id) || depth > LIMIT {
            return None;
        }
        let count = self.types.params(trait_id).len();
        let args = self.table.resolve(args);
        let trait_args = args.truncated(count);
        let Choice::One(Candidate::Impl(item)) = self.select(env, trait_id, trait_args, depth + 1)
        else {
            return None;
        };
        let name = self.types.name(owner);
        let member = self.types.member(item, name, false)?;
        let fresh = self.match_impl(env, item, trait_args, depth, nested)?;
        let wanted = self.sig(owner).output();
        let given = self.sig(member).output();
        let found = opposite(wanted, id, given)?;
        let mut list = fresh.to_vec();
        list.extend_from_slice(&args[count..]);
        Some(self.normalize(env, subst(found, &list), depth + 1, nested))
    }

    pub fn is_sized(&mut self, env: EnvId, ty: Ty) -> bool {
        let goal = self.trait_goal(self.lang.sized, ty);
        self.evaluate(env, goal, 0) == Answer::Yes
    }

    pub fn find_member(&mut self, member: ItemId, args: Args) -> Found {
        let Some(id) = self
            .types
            .parent(member)
            .filter(|id| self.types.is_trait(*id))
        else {
            return Found::Item(member, args);
        };
        let count = self.types.params(id).len();
        let trait_args = args.truncated(count);
        let snapshot = self.table.start();
        let found = match self.select(0, id, trait_args, 0) {
            Choice::One(Candidate::Impl(item)) => {
                let name = self.types.name(member);
                let types = matches!(self.types.kind(member), ItemKind::TypeAlias { .. });
                let mut best = self
                    .types
                    .member(item, name, types)
                    .map(|made| (item, made));
                if best.is_none() {
                    for other in self.relevant(id, trait_args[0].ty()) {
                        if self.specializes(item, other)
                            && best.is_none_or(|best| self.specializes(other, best.0))
                            && let Some(made) = self.types.member(other, name, types)
                        {
                            best = Some((other, made));
                        }
                    }
                }
                match best {
                    None => Found::Item(member, args),
                    Some((item, made)) => {
                        let mut nested = Vec::new();
                        match self.match_impl(0, item, trait_args, 0, &mut nested) {
                            Some(fresh) => {
                                self.impl_goals(0, item, fresh, 0, &mut nested);
                                self.settle(0, &mut nested, 0);
                                let mut list = self.table.resolve(fresh).to_vec();
                                list.extend_from_slice(&args[count..]);
                                Found::Item(made, Args::new(list))
                            }
                            None => Found::Nothing,
                        }
                    }
                }
            }
            Choice::One(Candidate::Object(_)) => Found::Object,
            Choice::One(Candidate::Builtin(_) | Candidate::Auto(_)) => Found::Builtin,
            _ => Found::Nothing,
        };
        self.table.rollback(snapshot);
        found
    }

    pub fn show_goal(&self, goal: Goal, names: &[Param]) -> String {
        let predicate = match goal {
            Goal::Trait(id, args) => Predicate::Trait(id, args),
            Goal::Project(id, args, term) => Predicate::Projection(id, args, term),
            Goal::Equal(left, right) => {
                let left = self.types.show_arg(left, names);
                return format!("{left} == {}", self.types.show_arg(right, names));
            }
        };
        self.types.show_predicate(predicate, names)
    }
}

fn opposite(wanted: Ty, id: OpaqueId, given: Ty) -> Option<Ty> {
    let all = |left: &Args, right: &Args| {
        left.iter()
            .zip(right.iter())
            .find_map(|(left, right)| match (left, right) {
                (Arg::Ty(left), Arg::Ty(right)) => opposite(*left, id, *right),
                _ => None,
            })
    };
    match (wanted.kind(), given.kind()) {
        (TyKind::Opaque(found, _), _) if *found == id => Some(given),
        (TyKind::Adt(_, left), TyKind::Adt(_, right))
        | (TyKind::Tuple(left), TyKind::Tuple(right))
        | (TyKind::Projection(_, left), TyKind::Projection(_, right)) => all(left, right),
        (TyKind::FnPtr(left), TyKind::FnPtr(right)) => all(&left.types, &right.types),
        (TyKind::Ref(_, left, _), TyKind::Ref(_, right, _))
        | (TyKind::Ptr(left, _), TyKind::Ptr(right, _))
        | (TyKind::Slice(left), TyKind::Slice(right))
        | (TyKind::Array(left, _), TyKind::Array(right, _)) => opposite(*left, id, *right),
        _ => None,
    }
}

pub fn with_self(self_ty: Ty, rest: Args) -> Args {
    let mut list = vec![Arg::Ty(self_ty)];
    list.extend_from_slice(&rest);
    Args::new(list)
}

#[cfg(test)]
pub fn check_impls(solver: &mut Solver) {
    use std::time::Instant;
    let start = Instant::now();
    let (mut asked, mut unsure, mut failed) = (0, 0, 0);
    let mut slow = Vec::new();
    for krate in 0..solver.types.session.crates.len() {
        let krate = krate as CrateId;
        solver.enter_crate(krate);
        for item in 0..solver.types.session.items.len() as ItemId {
            if solver.types.crate_of(item) != krate || solver.is_negative(item) {
                continue;
            }
            let Some((id, args)) = solver.impl_ref(item) else {
                continue;
            };
            let began = Instant::now();
            let env = solver.env(item);
            let mut goals: Vec<Goal> = solver.goals(id).to_vec();
            for assoc in 0..solver.types.session.items[id as usize].members.len() {
                let assoc = solver.types.session.items[id as usize].members[assoc];
                if matches!(solver.types.kind(assoc), ItemKind::TypeAlias { .. })
                    && solver.types.own_params(assoc) == 0
                {
                    goals.extend(solver.item_bounds(assoc).iter());
                }
            }
            for goal in goals {
                let goal = subst(goal, &args);
                asked += 1;
                let answer = solver.probe(|solver| {
                    let mut nested = Vec::new();
                    let goal = solver.normalize(env, goal, 0, &mut nested);
                    nested.push(goal);
                    if !solver.settle(env, &mut nested, 0) {
                        Answer::No
                    } else if nested.is_empty() {
                        Answer::Yes
                    } else {
                        Answer::Maybe
                    }
                });
                match answer {
                    Answer::Yes => continue,
                    Answer::Maybe => unsure += 1,
                    Answer::No => failed += 1,
                }
                let names = solver.types.params(item);
                let place = solver.types.item_place(item);
                let goal = solver.show_goal(goal, &names);
                println!("{answer:?} {place}: {goal}");
            }
            slow.push((began.elapsed(), item));
        }
    }
    println!(
        "{asked} impl bounds in {:?}, {failed} failed, {unsure} unsure, {} too deep, {} guessed, {} answers saved",
        start.elapsed(),
        solver.overflows,
        solver.table.guessed,
        solver.answers.traits.len()
    );
    slow.sort_by_key(|entry| std::cmp::Reverse(entry.0));
    for (time, item) in slow.iter().take(5) {
        println!("slow {time:?} {}", solver.types.item_place(*item));
    }
}
