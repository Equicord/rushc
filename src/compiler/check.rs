use super::ast::{Binary, Fields, ItemKind, Unary};
use super::collect::{Holes, Lowering, Origin, Param};
use super::hir::*;
use super::infer::Table;
use super::resolve::{ItemId, ModuleId, Res};
use super::solve::{Answer, Goal, Simple, Solver, Step};
use super::token::{Symbol, word};
use super::ty::{
    AnonId, Arg as Term, Args, ClosureId, Const, Flags, Float, FnItem, Fold, Folder, Infer, Int,
    Map, OpaqueId, Set, Sig, Ty, TyKind, strip, subst,
};
use std::mem::{replace, take};
use std::rc::Rc;

#[derive(Clone, Copy, Debug)]
pub enum Expect {
    None,
    Has(Ty),
    Cast(Ty),
    Hint(Ty),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdjustKind {
    Never,
    Deref,
    Overloaded(bool),
    Ref(bool),
    Raw(bool),
    Unsize,
    Reify,
    Closure,
    Unsafe,
    MutToConst,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Adjust {
    pub kind: AdjustKind,
    pub ty: Ty,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Named {
    Local(LocalId),
    Fn(ItemId),
    Const(ItemId),
    Static(ItemId),
    Ctor(FnItem),
    Param(u32),
    Error,
}

#[derive(Default)]
pub struct Typed {
    pub exprs: Vec<Option<Ty>>,
    pub pats: Vec<Option<Ty>>,
    pub locals: Vec<Option<Ty>>,
    pub adjusts: Map<ExprId, Vec<Adjust>>,
    pub peels: Map<PatId, Vec<Ty>>,
    pub modes: Map<PatId, BindMode>,
    pub callees: Map<ExprId, (ItemId, Args)>,
    pub values: Map<ExprId, (Named, Args)>,
    pub pat_values: Map<PatId, (Named, Args)>,
    pub fields: Map<ExprId, Vec<u32>>,
    pub pat_fields: Map<PatId, Vec<u32>>,
    pub closures: Map<ExprId, ClosureId>,
    pub captures: Map<ClosureId, Vec<super::capture::Capture>>,
    pub types: Map<TypeId, Ty>,
    pub coerced_casts: Set<ExprId>,
    pub output: Option<Ty>,
    pub opaques: Vec<(OpaqueId, Args, Ty)>,
    pub anons: Vec<AnonId>,
}

#[derive(Default)]
pub struct Index {
    indexed: usize,
    pub traits: Map<Symbol, Vec<(ItemId, ItemId)>>,
    pub inherent: Map<(Simple, Symbol), Vec<(ItemId, ItemId)>>,
    pub scopes: Map<ModuleId, Rc<Set<ItemId>>>,
    pub ops: Map<&'static str, (ItemId, ItemId)>,
    pub skipped: Map<ItemId, Vec<Symbol>>,
    pub unstable: Map<ItemId, Option<Symbol>>,
}

const OPS: &[(&str, &str, &str)] = &[
    ("add", "add", "add"),
    ("sub", "sub", "sub"),
    ("mul", "mul", "mul"),
    ("div", "div", "div"),
    ("rem", "rem", "rem"),
    ("bitxor", "bitxor", "bitxor"),
    ("bitand", "bitand", "bitand"),
    ("bitor", "bitor", "bitor"),
    ("shl", "shl", "shl"),
    ("shr", "shr", "shr"),
    ("add_assign", "add_assign", "add_assign"),
    ("sub_assign", "sub_assign", "sub_assign"),
    ("mul_assign", "mul_assign", "mul_assign"),
    ("div_assign", "div_assign", "div_assign"),
    ("rem_assign", "rem_assign", "rem_assign"),
    ("bitxor_assign", "bitxor_assign", "bitxor_assign"),
    ("bitand_assign", "bitand_assign", "bitand_assign"),
    ("bitor_assign", "bitor_assign", "bitor_assign"),
    ("shl_assign", "shl_assign", "shl_assign"),
    ("shr_assign", "shr_assign", "shr_assign"),
    ("eq", "eq", "eq"),
    ("ne", "eq", "ne"),
    ("lt", "partial_ord", "lt"),
    ("le", "partial_ord", "le"),
    ("gt", "partial_ord", "gt"),
    ("ge", "partial_ord", "ge"),
    ("neg", "neg", "neg"),
    ("not", "not", "not"),
    ("index", "index", "index"),
    ("index_mut", "index_mut", "index_mut"),
    ("deref", "deref", "deref"),
    ("deref_mut", "deref_mut", "deref_mut"),
    ("fn", "fn", "call"),
    ("fn_mut", "fn_mut", "call_mut"),
    ("fn_once", "fn_once", "call_once"),
    ("async_fn", "async_fn", "async_call"),
    ("async_fn_mut", "async_fn_mut", "async_call_mut"),
    ("async_fn_once", "async_fn_once", "async_call_once"),
];

impl Index {
    pub fn new(solver: &mut Solver) -> Self {
        let mut made = Index::default();
        made.update(solver);
        for (key, lang, method) in OPS {
            let method = solver.types.session.interner.intern(method);
            if let Some(item) = solver.types.lang(lang)
                && let Some(member) = solver.types.member(item, method, false)
            {
                made.ops.insert(key, (item, member));
            }
        }
        made
    }

    pub fn update(&mut self, solver: &mut Solver) {
        solver.index();
        while self.indexed < solver.types.session.items.len() {
            let item = self.indexed as ItemId;
            self.indexed += 1;
            let key = match solver.types.kind(item) {
                ItemKind::Impl(data) if data.of_trait.is_none() => {
                    let Some(key) = super::solve::simple(solver.types.type_of(item)) else {
                        continue;
                    };
                    Some(key)
                }
                _ if solver.types.is_trait(item) => None,
                _ => continue,
            };
            for &member in &solver.types.session.items[item as usize].members {
                if let ItemKind::Fn(_) | ItemKind::Const { .. } = solver.types.kind(member) {
                    let name = solver.types.name(member);
                    let list = match key {
                        Some(key) => self.inherent.entry((key, name)).or_default(),
                        None => self.traits.entry(name).or_default(),
                    };
                    list.push((item, member));
                }
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Wanted {
    Goal(Goal),
    Coerce(Ty, Ty),
}

pub struct Pending {
    pub wanted: Wanted,
    pub span: Span,
    depth: u32,
    fresh: bool,
    stalled: Vec<Term>,
}

pub struct Merge {
    pub expected: Ty,
    merged: Option<Ty>,
    exprs: Vec<ExprId>,
}

struct Breakable {
    id: ExprId,
    merge: Option<Merge>,
    may_break: bool,
}

pub struct ClosureFrame {
    pub mentions: Vec<LocalId>,
}

pub struct LateCall {
    pub id: ExprId,
    pub callee: ExprId,
    pub closure: Ty,
    pub steps: Vec<Adjust>,
}

pub struct Checker<'a, 's, 't> {
    pub solver: &'a mut Solver<'s>,
    pub index: &'a mut Index,
    pub tree: &'t Tree,
    pub owner: ItemId,
    origin: Origin,
    pub env: super::solve::EnvId,
    pub module: ModuleId,
    pub names: Rc<[Param]>,
    pub typed: Typed,
    pub depths: Vec<u32>,
    pub pending: Vec<Pending>,
    pub diverges: bool,
    pub unread: Set<ExprId>,
    breakables: Vec<Breakable>,
    pub returns: Option<Merge>,
    pub frames: Vec<ClosureFrame>,
    pub mentioned: Map<ClosureId, Vec<LocalId>>,
    pub coroutines: Vec<(Ty, Ty)>,
    pub closures: Vec<(ExprId, ClosureId)>,
    pub casts: Vec<(ExprId, ExprId, Ty, Ty)>,
    pub calls: Vec<LateCall>,
    pub sized: Vec<(Ty, Span)>,
    pub diverging: Vec<Ty>,
    pub own_traits: Vec<ItemId>,
    pub failed: bool,
    binds: u32,
}

struct Fresh<'a> {
    table: &'a mut Table,
}

impl Holes for Fresh<'_> {
    fn ty(&mut self, span: Span) -> Ty {
        self.table.var(span)
    }

    fn konst(&mut self, _: Ty, _: Span) -> Const {
        self.table.konst()
    }
}

struct Hide<'a> {
    defining: &'a [(OpaqueId, Args, Ty)],
}

impl Folder for Hide<'_> {
    fn ty(&mut self, ty: Ty) -> Ty {
        if !ty.has(Flags::OPAQUE) {
            return ty;
        }
        if let TyKind::Opaque(id, args) = ty.kind()
            && let Some(known) = self
                .defining
                .iter()
                .find(|known| known.0 == *id && known.1 == *args)
        {
            return known.2;
        }
        ty.fold_parts(self)
    }
}

impl<'a, 's, 't> Checker<'a, 's, 't> {
    fn new(
        solver: &'a mut Solver<'s>,
        index: &'a mut Index,
        tree: &'t Tree,
        owner: ItemId,
    ) -> Self {
        let env = solver.env(owner);
        solver.table.clear();
        solver.defining.clear();
        solver.body_open = true;
        let module = solver.types.session.items[owner as usize].module;
        let mut own_traits = Vec::new();
        let mut next = Some(owner);
        while let Some(item) = next {
            next = solver.types.parent(item);
            if solver.types.is_trait(item) {
                own_traits.push(item);
            } else if let Some((id, _)) = solver.impl_ref(item) {
                own_traits.push(id);
            }
        }
        Checker {
            env,
            module,
            own_traits,
            names: solver.types.params(owner),
            typed: Typed {
                exprs: vec![None; tree.exprs.len()],
                pats: vec![None; tree.pats.len()],
                locals: vec![None; tree.locals.len()],
                ..Typed::default()
            },
            depths: vec![0; tree.locals.len()],
            pending: Vec::new(),
            diverges: false,
            unread: Set::default(),
            breakables: Vec::new(),
            returns: None,
            frames: Vec::new(),
            mentioned: Map::default(),
            coroutines: Vec::new(),
            closures: Vec::new(),
            casts: Vec::new(),
            calls: Vec::new(),
            sized: Vec::new(),
            diverging: Vec::new(),
            failed: false,
            binds: 0,
            solver,
            index,
            tree,
            owner,
            origin: Origin::Body,
        }
    }

    pub fn problem(&mut self, span: Span, message: impl Into<String>) {
        self.failed = true;
        self.solver.types.session.problem(span.at, message);
    }

    pub fn show(&self, ty: Ty) -> String {
        let ty = self.solver.table.resolve(ty);
        self.solver.types.show(ty, &self.names)
    }

    pub fn var(&mut self, span: Span) -> Ty {
        self.solver.table.var(span)
    }

    pub fn shallow(&self, ty: Ty) -> Ty {
        self.solver.table.shallow(ty)
    }

    pub fn resolve<T: Fold>(&self, value: T) -> T {
        self.solver.table.resolve(value)
    }

    pub fn known(&mut self, ty: Ty) -> Ty {
        let ty = self.shallow(ty);
        if !ty.has(Flags::INFER) {
            return ty;
        }
        self.process();
        self.shallow(ty)
    }

    pub fn unify(&mut self, left: Ty, right: Ty) -> bool {
        self.solver.unify(left, right)
    }

    pub fn same(&mut self, span: Span, want: Ty, got: Ty) -> bool {
        let fine = self.attempt(|this| this.unify(want, got).then_some(()));
        if fine.is_none() {
            self.mismatch(span, want, got);
        }
        fine.is_some()
    }

    pub fn mismatch(&mut self, span: Span, want: Ty, got: Ty) {
        let (want, got) = (self.resolve(want), self.resolve(got));
        if want.has(Flags::ERROR) || got.has(Flags::ERROR) {
            self.failed = true;
            return;
        }
        let message = format!("expected {}, found {}", self.show(want), self.show(got));
        self.problem(span, message);
    }

    pub fn attempt<T>(&mut self, run: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        let snapshot = self.solver.table.start();
        let count = self.pending.len();
        let made = run(self);
        if made.is_some() {
            self.solver.table.commit(snapshot);
        } else {
            self.solver.table.rollback(snapshot);
            self.pending.truncate(count);
        }
        made
    }

    pub fn require(&mut self, goal: Goal, span: Span) {
        self.pending.push(Pending {
            wanted: Wanted::Goal(goal),
            span,
            depth: 0,
            fresh: true,
            stalled: Vec::new(),
        });
    }

    pub fn require_trait(&mut self, id: ItemId, ty: Ty, span: Span) {
        let goal = self.solver.trait_goal(id, ty);
        self.require(goal, span);
    }

    pub fn require_coerce(&mut self, from: Ty, to: Ty, span: Span) {
        self.pending.push(Pending {
            wanted: Wanted::Coerce(from, to),
            span,
            depth: 0,
            fresh: true,
            stalled: Vec::new(),
        });
    }

    pub fn require_item(&mut self, item: ItemId, args: Args, span: Span) {
        let goals = self.solver.all_goals(item);
        for goal in goals.iter() {
            let goal = subst(*goal, &args);
            let goal = self.normal(goal, span);
            self.require(goal, span);
        }
    }

    pub fn normal<T: Fold>(&mut self, value: T, span: Span) -> T {
        let mut nested = Vec::new();
        let made = self.solver.normalize(self.env, value, 0, &mut nested);
        for goal in nested {
            self.require(goal, span);
        }
        made
    }

    pub fn holds(&mut self, goal: Goal) -> Answer {
        let env = self.env;
        self.solver.probe(|solver| solver.evaluate(env, goal, 0))
    }

    pub fn has_trait(&mut self, id: ItemId, ty: Ty) -> bool {
        let ty = self.resolve(ty);
        let goal = self.solver.trait_goal(id, ty);
        self.holds(goal) == Answer::Yes
    }

    pub fn wake(&mut self) {
        self.binds = self.solver.table.binds.wrapping_sub(1);
    }

    pub fn process(&mut self) {
        loop {
            if self.solver.table.binds == self.binds && !self.pending.iter().any(|goal| goal.fresh)
            {
                return;
            }
            self.binds = self.solver.table.binds;
            let mut moved = false;
            for mut item in take(&mut self.pending) {
                let table = &self.solver.table;
                let changed = item.fresh
                    || item.stalled.is_empty()
                    || item.stalled.iter().any(|arg| match arg {
                        Term::Ty(ty) => table.shallow(*ty) != *ty,
                        Term::Const(value) => table.shallow_const(*value) != *value,
                        Term::Region(_) => false,
                    });
                if !changed {
                    self.pending.push(item);
                    continue;
                }
                item.fresh = false;
                match item.wanted {
                    Wanted::Coerce(from, to) => {
                        let (from, to) = (self.shallow(from), self.shallow(to));
                        if from.is_var() && to.is_var() && from != to {
                            item.stalled = vec![Term::Ty(from), Term::Ty(to)];
                            self.pending.push(item);
                        } else {
                            moved = true;
                            self.same(item.span, to, from);
                        }
                    }
                    Wanted::Goal(goal) => match self.solver.step(self.env, goal, item.depth) {
                        Step::Done(nested) => {
                            moved = true;
                            for goal in nested {
                                self.pending.push(Pending {
                                    wanted: Wanted::Goal(goal),
                                    span: item.span,
                                    depth: item.depth + 1,
                                    fresh: true,
                                    stalled: Vec::new(),
                                });
                            }
                        }
                        Step::Stuck => {
                            item.stalled = self.vars_of(goal);
                            self.pending.push(item);
                        }
                        Step::Fail => {
                            moved = true;
                            self.unmet(goal, item.span);
                        }
                    },
                }
            }
            if !moved {
                return;
            }
        }
    }

    fn unmet(&mut self, goal: Goal, span: Span) {
        let goal = self.resolve(goal);
        if goal.all_flags().has(Flags::ERROR) {
            self.failed = true;
            return;
        }
        let text = self.solver.show_goal(goal, &self.names);
        self.problem(span, format!("this isn't true: {text}"));
    }

    fn vars_of(&self, goal: Goal) -> Vec<Term> {
        let goal = self.resolve(goal);
        let mut found = Vec::new();
        if goal.all_flags().has(Flags::CLOSURE) {
            return found;
        }
        let args = match goal {
            Goal::Trait(_, args) | Goal::Project(_, args, _) => {
                if let Some(Term::Ty(ty)) = args.first()
                    && ty.is_var()
                {
                    return vec![Term::Ty(*ty)];
                }
                args.to_vec()
            }
            Goal::Equal(left, right) => vec![left, right],
        };
        for arg in args {
            match arg {
                Term::Ty(ty) => ty.walk(&mut |part| match part.kind() {
                    TyKind::Infer(_) => found.push(Term::Ty(part)),
                    TyKind::Array(_, count) if count.has(Flags::INFER) => {
                        found.push(Term::Const(*count));
                    }
                    _ => {}
                }),
                Term::Const(value) if value.has(Flags::INFER) => found.push(arg),
                _ => {}
            }
        }
        found
    }

    pub fn lowered<T>(&mut self, run: impl FnOnce(&mut Lowering<'_, 's, 't>) -> T) -> T {
        let Solver { types, table, .. } = &mut *self.solver;
        let mut holes = Fresh { table };
        run(&mut types.in_body(self.owner, self.tree, &mut holes, self.origin))
    }

    pub fn written(&mut self, id: TypeId) -> Ty {
        let ty = strip(self.lowered(|lowering| lowering.ty(id)));
        let ty = self.normal(ty, self.tree.types[id as usize].span);
        self.typed.types.insert(id, ty);
        ty
    }

    pub fn args(
        &mut self,
        item: ItemId,
        start: &[Term],
        given: Option<&'t super::hir::Args>,
        infer: bool,
        span: Span,
    ) -> Args {
        let args = strip(self.lowered(|lowering| lowering.args(item, start, given, infer, span)));
        self.normal(args, span)
    }

    pub fn scope(&mut self) -> Rc<Set<ItemId>> {
        if let Some(found) = self.index.scopes.get(&self.module) {
            return found.clone();
        }
        let list = self.solver.types.session.traits_in_scope(self.module);
        let made: Rc<Set<ItemId>> = Rc::new(list.into_iter().collect());
        self.index.scopes.insert(self.module, made.clone());
        made
    }

    fn close(&mut self) {
        self.process();
        self.fall_back();
        self.process();
        for (id, value, from, to) in take(&mut self.casts) {
            self.check_cast(id, value, from, to);
        }
        self.process();
        self.analyze_closures();
        for (ty, span) in take(&mut self.sized) {
            self.require_trait(self.solver.lang.sized, ty, span);
        }
        self.process();
        self.fall_back();
        self.process();
        for item in take(&mut self.pending) {
            if self.failed {
                break;
            }
            match item.wanted {
                Wanted::Coerce(..) => self.problem(item.span, "the type here isn't known"),
                Wanted::Goal(goal) => {
                    let goal = self.resolve(goal);
                    let text = self.solver.show_goal(goal, &self.names);
                    self.problem(
                        item.span,
                        format!("can't tell whether this is true: {text}"),
                    );
                }
            }
        }
        self.finish();
    }

    fn fall_back(&mut self) {
        for ty in take(&mut self.diverging) {
            let ty = self.shallow(ty);
            if ty.is_var() {
                self.unify(ty, Ty::NEVER());
            }
        }
        let unbound = self.solver.table.unbound();
        if unbound.is_empty() {
            return;
        }
        let from = self.solver.lang.from;
        for ty in unbound {
            match ty.infer() {
                Some(Infer::Int(_)) => {
                    self.unify(ty, Ty::I32());
                }
                Some(Infer::Float(_)) => {
                    let narrow = self.pending.iter().any(|goal| {
                        matches!(goal.wanted, Wanted::Goal(Goal::Trait(id, args))
                            if id == from
                                && self.shallow(args[0].ty()) == Ty::float(Float::F32)
                                && self.shallow(args[1].ty()) == ty)
                    });
                    let wanted = if narrow {
                        Ty::float(Float::F32)
                    } else {
                        Ty::F64()
                    };
                    self.unify(ty, wanted);
                }
                _ => {}
            }
        }
    }

    fn settle_type(&mut self, ty: Ty, span: Span) -> Ty {
        let ty = self.resolve(ty);
        if ty.has(Flags::INFER) && !self.failed {
            let text = self.show(ty);
            self.problem(span, format!("the type here isn't fully known: {text}"));
        }
        ty
    }

    fn finish(&mut self) {
        let tree = self.tree;
        for index in 0..tree.exprs.len() {
            if let Some(ty) = self.typed.exprs[index] {
                let ty = self.settle_type(ty, tree.exprs[index].span);
                self.typed.exprs[index] = Some(ty);
            }
        }
        for index in 0..tree.pats.len() {
            if let Some(ty) = self.typed.pats[index] {
                let ty = self.settle_type(ty, tree.pats[index].span);
                self.typed.pats[index] = Some(ty);
            }
        }
        for index in 0..tree.locals.len() {
            if let Some(ty) = self.typed.locals[index] {
                let ty = self.settle_type(ty, tree.locals[index].span);
                self.typed.locals[index] = Some(ty);
            }
        }
        let table = &self.solver.table;
        for list in self.typed.adjusts.values_mut() {
            for adjust in list {
                adjust.ty = table.resolve(adjust.ty);
            }
        }
        for ty in self.typed.peels.values_mut().flatten() {
            *ty = table.resolve(*ty);
        }
        for ty in self.typed.types.values_mut() {
            *ty = table.resolve(*ty);
        }
        for (_, args) in self.typed.callees.values_mut() {
            *args = table.resolve(*args);
        }
        for (_, args) in self.typed.values.values_mut() {
            *args = table.resolve(*args);
        }
        for (_, args) in self.typed.pat_values.values_mut() {
            *args = table.resolve(*args);
        }
        for &(_, id) in &self.closures {
            let data = &mut self.solver.closures[id as usize];
            data.sig = table.resolve(data.sig);
            data.resume = table.resolve(data.resume);
            data.yields = table.resolve(data.yields);
            for ty in data.captures.iter_mut().flatten() {
                *ty = table.resolve(*ty);
            }
        }
        for list in self.typed.captures.values_mut() {
            for capture in list {
                capture.resolve(table);
            }
        }
        self.simplify();
    }

    fn simplify(&mut self) {
        let is_scalar = |ty: Ty| {
            matches!(
                ty.kind(),
                TyKind::Bool
                    | TyKind::Char
                    | TyKind::Int(_)
                    | TyKind::Float(_)
                    | TyKind::Ptr(..)
                    | TyKind::FnDef(..)
                    | TyKind::FnPtr(_)
            )
        };
        let tree = self.tree;
        for (index, expr) in tree.exprs.iter().enumerate() {
            let id = index as ExprId;
            if !self.typed.callees.contains_key(&id) {
                continue;
            }
            match expr.kind {
                ExprKind::Unary(Unary::Not | Unary::Neg, value) => {
                    if self.typed.exprs[value as usize].is_some_and(is_scalar) {
                        self.typed.callees.remove(&id);
                    }
                }
                ExprKind::Binary(op, left, right) | ExprKind::AssignOp(op, left, right) => {
                    let assigns = matches!(expr.kind, ExprKind::AssignOp(..));
                    let left_ty = self.typed.exprs[left as usize];
                    let right_ty = self.typed.exprs[right as usize];
                    if !left_ty.is_some_and(is_scalar) || !right_ty.is_some_and(is_scalar) {
                        continue;
                    }
                    self.typed.callees.remove(&id);
                    if assigns || is_comparison(op) {
                        self.pop_adjust(left);
                    }
                    if !assigns && is_comparison(op) {
                        self.pop_adjust(right);
                    }
                }
                ExprKind::Index(base, value) => {
                    if self.adjusted(value) != Ty::USIZE() {
                        continue;
                    }
                    let Some(list) = self.typed.adjusts.get(&base) else {
                        continue;
                    };
                    let mut list = list.clone();
                    let mut last = list.pop();
                    if last.is_some_and(|adjust| adjust.kind == AdjustKind::Unsize) {
                        last = list.pop();
                    }
                    if !last.is_some_and(|adjust| matches!(adjust.kind, AdjustKind::Ref(_))) {
                        continue;
                    }
                    let ty = match list.last() {
                        Some(adjust) => adjust.ty,
                        None => self.typed.exprs[base as usize].unwrap(),
                    };
                    if let TyKind::Array(..) | TyKind::Slice(_) = ty.kind() {
                        self.typed.callees.remove(&id);
                        self.typed.adjusts.insert(base, list);
                    }
                }
                _ => {}
            }
        }
    }

    fn pop_adjust(&mut self, id: ExprId) {
        if let Some(list) = self.typed.adjusts.get_mut(&id) {
            list.pop();
        }
    }

    pub fn adjusted(&self, id: ExprId) -> Ty {
        match self.typed.adjusts.get(&id).and_then(|list| list.last()) {
            Some(adjust) => self.shallow(adjust.ty),
            None => self.shallow(self.typed.exprs[id as usize].unwrap_or(Ty::ERROR())),
        }
    }

    pub fn is_place(&self, id: ExprId) -> bool {
        match &self.tree.exprs[id as usize].kind {
            ExprKind::Path(path) => match path.target {
                Target::Local(_) => true,
                Target::Def(Res::Item(item)) => {
                    matches!(self.solver.types.kind(item), ItemKind::Static { .. })
                }
                _ => false,
            },
            ExprKind::Field(..)
            | ExprKind::Index(..)
            | ExprKind::Unary(Unary::Deref, _)
            | ExprKind::UnwrapBinder(..) => true,
            _ => false,
        }
    }

    pub fn reads(&self, id: ExprId) -> bool {
        !self.unread.contains(&id) || !self.is_place(id)
    }

    fn only(&mut self, expect: Expect) -> Option<Ty> {
        match expect {
            Expect::Has(ty) => Some(self.shallow(ty)),
            _ => None,
        }
    }

    pub fn any(&mut self, expect: Expect) -> Option<Ty> {
        match expect {
            Expect::Has(ty) | Expect::Cast(ty) | Expect::Hint(ty) => Some(self.shallow(ty)),
            Expect::None => None,
        }
    }

    fn target(&mut self, expect: Expect, span: Span) -> Ty {
        match self.only(expect) {
            Some(ty) => ty,
            None => self.var(span),
        }
    }

    fn for_branches(&mut self, expect: Expect) -> Expect {
        match expect {
            Expect::Has(ty) => {
                let ty = self.known(ty);
                if ty.is_var() {
                    Expect::None
                } else {
                    Expect::Has(ty)
                }
            }
            Expect::Hint(_) => expect,
            _ => Expect::None,
        }
    }

    pub fn tail_of(&mut self, ty: Ty) -> Ty {
        let mut ty = self.shallow(ty);
        for _ in 0..64 {
            let next = match ty.kind() {
                TyKind::Adt(item, args)
                    if matches!(self.solver.types.kind(*item), ItemKind::Struct(..)) =>
                {
                    let fields = self.solver.fields(*item);
                    match fields[0].last() {
                        Some(last) => {
                            let last = subst(*last, args);
                            self.solver.normalize_closed(self.env, last)
                        }
                        None => return ty,
                    }
                }
                TyKind::Tuple(args) => match args.last() {
                    Some(last) => last.ty(),
                    None => return ty,
                },
                TyKind::Pattern(inner, _) => *inner,
                _ => return ty,
            };
            ty = self.shallow(next);
        }
        ty
    }

    pub fn value_hint(&mut self, ty: Ty) -> Expect {
        match self.tail_of(ty).kind() {
            TyKind::Slice(_) | TyKind::Str | TyKind::Dyn(..) => Expect::Hint(ty),
            _ => Expect::Has(ty),
        }
    }

    pub fn expr(&mut self, id: ExprId, expect: Expect) -> Ty {
        let before = replace(&mut self.diverges, false);
        let ty = self.expr_kind(id, expect);
        let ty = self.known(ty);
        if ty.is_never() && self.reads(id) {
            self.diverges = true;
        }
        self.typed.exprs[id as usize] = Some(ty);
        self.diverges |= before;
        ty
    }

    pub fn expr_is(&mut self, id: ExprId, want: Ty) -> Ty {
        let mut ty = self.expr(id, Expect::Has(want));
        let span = self.tree.exprs[id as usize].span;
        if ty.is_never() && self.reads(id) {
            let target = self.var(span);
            self.adjust(
                id,
                vec![Adjust {
                    kind: AdjustKind::Never,
                    ty: target,
                }],
            );
            ty = target;
        }
        self.same(span, want, ty);
        ty
    }

    pub fn expr_coerces(&mut self, id: ExprId, want: Ty) -> Ty {
        let ty = self.expr(id, Expect::Has(want));
        self.coerce(id, ty, want)
    }

    pub fn expr_needs(&mut self, id: ExprId, expect: Expect, mutable: bool) -> Ty {
        let ty = self.expr(id, expect);
        if mutable {
            self.make_mutable(id);
        }
        ty
    }

    pub fn adjust(&mut self, id: ExprId, list: Vec<Adjust>) {
        if list.is_empty() {
            return;
        }
        if list[0].kind == AdjustKind::Never {
            let target = self.shallow(list[0].ty);
            if target.is_var() {
                self.diverging.push(target);
            }
        }
        let mutable = list
            .iter()
            .any(|adjust| adjust.kind == AdjustKind::Ref(true));
        match self.typed.adjusts.get_mut(&id) {
            Some(known) if !known.is_empty() => match known[..] {
                [one] if one.kind == AdjustKind::Never => {
                    if let Some(last) = list.last() {
                        known[0].ty = last.ty;
                    }
                }
                _ => *known = list,
            },
            _ => {
                self.typed.adjusts.insert(id, list);
            }
        }
        if mutable {
            self.make_mutable(id);
        }
    }

    pub fn write_callee(&mut self, id: ExprId, method: ItemId, args: Args) {
        self.typed.callees.insert(id, (method, args));
    }

    fn expr_kind(&mut self, id: ExprId, expect: Expect) -> Ty {
        let tree = self.tree;
        let expr = &tree.exprs[id as usize];
        let span = expr.span;
        match &expr.kind {
            ExprKind::Lit(lit) => self.literal(lit, expect),
            ExprKind::Path(path) => {
                let (named, args, ty) = self.value_path(path);
                self.typed.values.insert(id, (named, args));
                ty
            }
            ExprKind::Unary(op, value) => self.unary(id, *op, *value, expect),
            ExprKind::Binary(op, left, right) => self.binary(id, *op, *left, *right, expect),
            ExprKind::AssignOp(op, left, right) => self.assign_op(id, *op, *left, *right),
            ExprKind::Assign(left, right) => {
                self.unread.insert(*left);
                let ty = self.expr_needs(*left, Expect::None, true);
                self.expr_coerces(*right, ty);
                self.require_trait(self.solver.lang.sized, ty, span);
                Ty::UNIT()
            }
            ExprKind::Cast(value, ty) => {
                let to = self.written(*ty);
                let to = self.known(to);
                let from = self.expr(*value, Expect::Cast(to));
                let from = self.known(from);
                self.casts.push((id, *value, from, to));
                to
            }
            ExprKind::Ascribe(value, ty) => {
                let ty = self.written(*ty);
                self.expr_is(*value, ty);
                ty
            }
            ExprKind::Call(callee, args) => self.call(id, *callee, args, expect),
            ExprKind::Method(receiver, segment, args) => {
                self.method_call(id, *receiver, segment, args, expect)
            }
            ExprKind::Field(base, name) => {
                if self.unread.contains(&id) {
                    self.unread.insert(*base);
                }
                self.field(id, *base, *name)
            }
            ExprKind::Index(base, value) => self.index_expr(id, *base, *value),
            ExprKind::Ref(mutable, value) | ExprKind::RawRef(mutable, value) => {
                let hint = match self.only(expect).map(|ty| ty.kind()) {
                    Some(TyKind::Ref(_, inner, _) | TyKind::Ptr(inner, _)) => {
                        if self.is_place(*value) {
                            Expect::Has(*inner)
                        } else {
                            self.value_hint(*inner)
                        }
                    }
                    _ => Expect::None,
                };
                self.unread.insert(*value);
                let ty = self.expr_needs(*value, hint, *mutable);
                match expr.kind {
                    ExprKind::Ref(..) => Ty::reference(ty, *mutable),
                    _ => Ty::pointer(ty, *mutable),
                }
            }
            ExprKind::Tuple(values) => {
                let wanted = match self.only(expect).map(|ty| ty.kind()) {
                    Some(TyKind::Tuple(args)) => Some(*args),
                    _ => None,
                };
                let mut types = Vec::new();
                for (index, value) in values.iter().enumerate() {
                    let ty = match wanted.and_then(|args| args.get(index).copied()) {
                        Some(ty) => ty.ty(),
                        None => self.var(span),
                    };
                    self.expr_coerces(*value, ty);
                    types.push(ty);
                }
                Ty::tuple(types)
            }
            ExprKind::Array(values) => {
                let wanted = self.any(expect).and_then(|ty| match ty.kind() {
                    TyKind::Array(inner, _) | TyKind::Slice(inner) => Some(self.shallow(*inner)),
                    _ => None,
                });
                let target = match wanted {
                    Some(ty) if !ty.is_var() => ty,
                    _ => self.var(span),
                };
                let mut merge = Merge::new(target);
                for value in values {
                    let ty = self.expr(*value, Expect::Has(target));
                    self.merge(&mut merge, *value, ty);
                }
                let element = if values.is_empty() {
                    target
                } else {
                    merge.complete()
                };
                Ty::new(TyKind::Array(element, Const::usize(values.len() as u64)))
            }
            ExprKind::Repeat(value, count) => {
                let count_id = *count;
                let count = strip(self.lowered(|lowering| lowering.konst(count_id, Ty::USIZE())));
                let wanted = match self.only(expect).map(|ty| ty.kind()) {
                    Some(TyKind::Array(inner, _) | TyKind::Slice(inner)) => Some(*inner),
                    _ => None,
                };
                let element = match wanted {
                    Some(ty) => {
                        self.expr_coerces(*value, ty);
                        ty
                    }
                    None => {
                        let ty = self.var(span);
                        self.expr_is(*value, ty);
                        ty
                    }
                };
                let is_const = match &tree.exprs[*value as usize].kind {
                    ExprKind::Const(_) => true,
                    ExprKind::Path(_) => {
                        matches!(self.typed.values.get(value), Some((Named::Const(_), _)))
                    }
                    _ => false,
                };
                if !is_const && !count.as_bits().is_some_and(|count| count <= 1) {
                    self.require_trait(self.solver.lang.copy, element, span);
                }
                Ty::new(TyKind::Array(element, count))
            }
            ExprKind::Struct(path, fields, rest) => {
                self.struct_expr(id, path, fields, rest, expect)
            }
            ExprKind::Block(block) => self.block(id, block, expect),
            ExprKind::Const(value) => {
                let target = self.target(expect, span);
                self.nested(|this| {
                    this.expr_coerces(*value, target);
                });
                target
            }
            ExprKind::Coroutine(kind, body) => self.coroutine(id, kind, *body, expect),
            ExprKind::If(cond, then, otherwise) => {
                self.expr_is(*cond, Ty::BOOL());
                let after_cond = replace(&mut self.diverges, false);
                let expect = self.for_branches(expect);
                let mut merge = Merge::new(self.target(expect, span));
                let ty = self.expr(*then, expect);
                let after_then = replace(&mut self.diverges, false);
                self.merge(&mut merge, *then, ty);
                match otherwise {
                    Some(otherwise) => {
                        let ty = self.expr(*otherwise, expect);
                        let after_else = self.diverges;
                        self.merge(&mut merge, *otherwise, ty);
                        self.diverges = after_cond || after_then && after_else;
                    }
                    None => {
                        self.merge_unit(&mut merge, span);
                        self.diverges = after_cond;
                    }
                }
                merge.complete()
            }
            ExprKind::Let(pat, value) => {
                self.declare(*pat, None, Some(*value), true, span);
                Ty::BOOL()
            }
            ExprKind::Loop(body, source) => {
                let merge = match source {
                    LoopSource::Loop => Some(Merge::new(self.target(expect, span))),
                    _ => None,
                };
                self.breakables.push(Breakable {
                    id,
                    merge,
                    may_break: false,
                });
                self.expr_is(*body, Ty::UNIT());
                let done = self.breakables.pop().unwrap();
                self.diverges = !done.may_break;
                match done.merge {
                    Some(merge) => merge.complete(),
                    None => Ty::UNIT(),
                }
            }
            ExprKind::Match(value, arms, _) => self.match_expr(id, *value, arms, expect),
            ExprKind::Closure(closure) => self.closure(id, closure, expect),
            ExprKind::Return(value) => {
                let Some(merge) = &self.returns else {
                    self.problem(span, "return can only be used inside a function");
                    if let Some(value) = value {
                        self.expr(*value, Expect::None);
                    }
                    return Ty::NEVER();
                };
                let wanted = merge.expected;
                match value {
                    Some(value) => {
                        let ty = self.expr(*value, Expect::Has(wanted));
                        let mut merge = self.returns.take().unwrap();
                        self.merge(&mut merge, *value, ty);
                        self.returns = Some(merge);
                    }
                    None => {
                        let mut merge = self.returns.take().unwrap();
                        self.merge_unit(&mut merge, span);
                        self.returns = Some(merge);
                    }
                }
                Ty::NEVER()
            }
            ExprKind::Break(target, value) => {
                let find = |list: &[Breakable]| list.iter().position(|known| known.id == *target);
                let Some(index) = find(&self.breakables) else {
                    if let Some(value) = value {
                        self.expr(*value, Expect::None);
                    }
                    self.problem(
                        span,
                        "break can only be used inside a loop or a labeled block",
                    );
                    return Ty::NEVER();
                };
                let wanted = self.breakables[index]
                    .merge
                    .as_ref()
                    .map(|merge| merge.expected);
                match value {
                    Some(value) => {
                        let expect = wanted.map_or(Expect::None, Expect::Has);
                        let ty = self.expr(*value, expect);
                        if let Some(mut merge) = self.breakables[index].merge.take() {
                            self.merge(&mut merge, *value, ty);
                            self.breakables[index].merge = Some(merge);
                        }
                    }
                    None => {
                        if let Some(mut merge) = self.breakables[index].merge.take() {
                            self.merge_unit(&mut merge, span);
                            self.breakables[index].merge = Some(merge);
                        }
                    }
                }
                self.breakables[index].may_break |= !self.diverges;
                Ty::NEVER()
            }
            ExprKind::Continue(_) => Ty::NEVER(),
            ExprKind::Yield(value) => {
                let Some(&(resume, yields)) = self.coroutines.last() else {
                    self.problem(span, "yield can only be used inside a coroutine");
                    return Ty::ERROR();
                };
                match value {
                    Some(value) => {
                        self.expr_coerces(*value, yields);
                    }
                    None => {
                        self.same(span, yields, Ty::UNIT());
                    }
                }
                resume
            }
            ExprKind::Become(value) => {
                let wanted = self.returns.as_ref().map(|merge| merge.expected);
                let ty = self.expr(*value, wanted.map_or(Expect::None, Expect::Has));
                if let Some(wanted) = wanted {
                    self.same(span, wanted, ty);
                }
                Ty::NEVER()
            }
            ExprKind::Await(value) => {
                let ty = self.expr(*value, Expect::None);
                let method = self.solver.lang.into_future;
                let Some(owner) = self.solver.types.parent(method) else {
                    return Ty::ERROR();
                };
                let args = Args::of_types([ty]);
                self.require(Goal::Trait(owner, args), span);
                let sig = subst(self.solver.sig(method), &args);
                let future = self.normal(sig.output(), span);
                let output = self.solver.lang.future_output;
                let output = Ty::new(TyKind::Projection(output, Args::of_types([future])));
                self.normal(output, span)
            }
            ExprKind::Use(value) => self.expr(*value, expect),
            ExprKind::Drop(value) => {
                self.expr(*value, Expect::None);
                Ty::UNIT()
            }
            ExprKind::Offset(ty, names) => self.offset(id, *ty, names, span),
            ExprKind::WrapBinder(value, ty) => {
                let wanted = match ty {
                    Some(ty) => Some(self.written(*ty)),
                    None => self.any(expect),
                };
                match wanted.map(|ty| (ty, ty.kind())) {
                    Some((ty, TyKind::UnsafeBinder(inner))) => {
                        self.expr_is(*value, *inner);
                        ty
                    }
                    _ => {
                        let ty = self.expr(*value, Expect::None);
                        Ty::new(TyKind::UnsafeBinder(ty))
                    }
                }
            }
            ExprKind::UnwrapBinder(value, ty) => {
                let wanted = ty.map(|ty| self.written(ty));
                let ty = match wanted {
                    Some(ty) => {
                        self.expr_is(*value, ty);
                        ty
                    }
                    None => self.expr(*value, Expect::None),
                };
                match self.known(ty).kind() {
                    TyKind::UnsafeBinder(inner) => *inner,
                    _ => {
                        self.problem(span, "an unsafe binder is needed here");
                        Ty::ERROR()
                    }
                }
            }
            ExprKind::Asm(asm) => self.asm(asm),
            ExprKind::Infer => {
                self.problem(span, "an underscore can't be used as a value");
                Ty::ERROR()
            }
            ExprKind::Error => Ty::ERROR(),
        }
    }

    fn asm(&mut self, asm: &'t Asm) -> Ty {
        let mut diverges = asm
            .options
            .iter()
            .any(|option| self.solver.types.session.interner.text(*option) == "noreturn")
            || asm.kind == AsmKind::Naked;
        for (_, operand) in &asm.operands {
            match operand {
                Operand::In(_, value) => {
                    self.asm_value(*value, true);
                }
                Operand::InOut(_, _, value) => {
                    self.asm_value(*value, true);
                    self.make_mutable(*value);
                }
                Operand::Out(_, _, value) => {
                    if let Some(value) = value {
                        self.asm_value(*value, false);
                    }
                }
                Operand::Split(_, _, value, output) => {
                    self.asm_value(*value, true);
                    if let Some(output) = output {
                        self.asm_value(*output, false);
                    }
                }
                Operand::Const(value) | Operand::Sym(value) => {
                    self.nested(|this| {
                        this.expr(*value, Expect::None);
                    });
                }
                Operand::Label(value) => {
                    let before = replace(&mut self.diverges, false);
                    let ty = self.expr(*value, Expect::None);
                    if !ty.is_never() {
                        self.same(self.tree.exprs[*value as usize].span, Ty::UNIT(), ty);
                        diverges = false;
                    }
                    self.diverges = before;
                }
            }
        }
        if diverges { Ty::NEVER() } else { Ty::UNIT() }
    }

    fn asm_value(&mut self, id: ExprId, is_input: bool) {
        if !is_input {
            self.unread.insert(id);
        }
        let ty = self.expr_needs(id, Expect::None, !is_input);
        let ty = self.known(ty);
        let span = self.tree.exprs[id as usize].span;
        match ty.kind() {
            TyKind::FnDef(..) if is_input => {
                if let Some(sig) = self.solver.callable(ty) {
                    let sig = self.normal(sig, span);
                    self.coerce(id, ty, Ty::new(TyKind::FnPtr(sig)));
                }
            }
            TyKind::Ref(_, inner, mutable) if is_input => {
                self.coerce(id, ty, Ty::pointer(*inner, *mutable));
            }
            _ => {}
        }
    }

    pub fn nested(&mut self, run: impl FnOnce(&mut Self)) {
        let diverges = replace(&mut self.diverges, false);
        let returns = self.returns.take();
        let breakables = take(&mut self.breakables);
        run(self);
        self.diverges = diverges;
        self.returns = returns;
        self.breakables = breakables;
    }

    pub fn literal(&mut self, lit: &Lit, expect: Expect) -> Ty {
        match lit {
            Lit::Int(_, suffix) if *suffix != word::EMPTY => {
                match super::collect::int_named(*suffix) {
                    Some(int) => Ty::int(int),
                    None => match super::collect::float_named(*suffix) {
                        Some(float) => Ty::float(float),
                        None => Ty::ERROR(),
                    },
                }
            }
            Lit::Int(..) => match self.any(expect) {
                Some(ty) if ty.is_integral() => ty,
                Some(ty) => match ty.kind() {
                    TyKind::Char => Ty::U8(),
                    TyKind::Ptr(..) | TyKind::FnDef(..) | TyKind::FnPtr(_) => Ty::USIZE(),
                    TyKind::Pattern(inner, _) if inner.is_integral() => ty,
                    _ => self.solver.table.int(),
                },
                None => self.solver.table.int(),
            },
            Lit::Float(_, suffix) if *suffix != word::EMPTY => {
                super::collect::float_named(*suffix).map_or(Ty::ERROR(), Ty::float)
            }
            Lit::Float(..) => match self.any(expect) {
                Some(ty) if ty.is_float() => ty,
                _ => self.solver.table.float(),
            },
            Lit::Str(_) => Ty::reference(Ty::STR(), false),
            Lit::Bytes(bytes) => {
                let count = Const::usize(bytes.len() as u64);
                Ty::reference(Ty::new(TyKind::Array(Ty::U8(), count)), false)
            }
            Lit::CStr(_) => {
                let ty = Ty::new(TyKind::Adt(self.solver.lang.cstr, Args::empty()));
                Ty::reference(ty, false)
            }
            Lit::Char(_) => Ty::CHAR(),
            Lit::Byte(_) => Ty::U8(),
            Lit::Bool(_) => Ty::BOOL(),
        }
    }

    fn block(&mut self, id: ExprId, block: &'t Block, expect: Expect) -> Ty {
        let module = replace(&mut self.module, block.module);
        let span = self.tree.exprs[id as usize].span;
        let before = self.diverges;
        let merge = Merge::new(self.target(expect, span));
        self.breakables.push(Breakable {
            id,
            merge: Some(merge),
            may_break: false,
        });
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let(stmt) => {
                    let span = self.tree.pats[stmt.pat as usize].span;
                    self.declare_let(stmt, span);
                }
                Stmt::Expr(value) => {
                    self.expr_is(*value, Ty::UNIT());
                }
                Stmt::Semi(value) => {
                    self.expr(*value, Expect::None);
                }
            }
        }
        match block.tail {
            Some(tail) => {
                let ty = self.expr(tail, expect);
                let index = self.breakables.len() - 1;
                let mut merge = self.breakables[index].merge.take().unwrap();
                self.merge(&mut merge, tail, ty);
                self.breakables[index].merge = Some(merge);
            }
            None if !self.diverges => {
                let index = self.breakables.len() - 1;
                let mut merge = self.breakables[index].merge.take().unwrap();
                self.merge_unit(&mut merge, span);
                self.breakables[index].merge = Some(merge);
            }
            None => {}
        }
        let done = self.breakables.pop().unwrap();
        if done.may_break {
            self.diverges = before;
        }
        self.module = module;
        done.merge.unwrap().complete()
    }

    fn declare_let(&mut self, stmt: &'t Let, span: Span) {
        let ty = stmt.ty.map(|ty| self.written(ty));
        let simple = stmt.otherwise.is_none();
        self.declare(stmt.pat, ty, stmt.init, !simple, span);
        if let Some(otherwise) = stmt.otherwise {
            let before = replace(&mut self.diverges, false);
            let ty = self.expr(otherwise, Expect::None);
            self.same(self.tree.exprs[otherwise as usize].span, Ty::NEVER(), ty);
            self.diverges = before;
        }
    }

    fn declare(
        &mut self,
        pat: PatId,
        ty: Option<Ty>,
        init: Option<ExprId>,
        refutable: bool,
        span: Span,
    ) {
        let ty = match ty {
            Some(ty) => ty,
            None => self.var(span),
        };
        if let Some(init) = init {
            if !self.pat_reads(pat) {
                self.unread.insert(init);
            }
            match self.explicit_ref(pat) {
                Some(mutable) => {
                    let found = self.expr_needs(init, Expect::Has(ty), mutable);
                    if found.is_never() && self.reads(init) {
                        self.coerce(init, found, ty);
                    } else {
                        self.same(span, ty, found);
                    }
                }
                None => {
                    self.expr_coerces(init, ty);
                }
            }
        }
        self.pat_top(pat, ty, !refutable);
    }

    fn match_expr(&mut self, id: ExprId, value: ExprId, arms: &'t [Arm], expect: Expect) -> Ty {
        let span = self.tree.exprs[id as usize].span;
        if arms.is_empty() {
            self.unread.remove(&value);
            self.expr(value, Expect::None);
            self.diverges = true;
            return Ty::NEVER();
        }
        if !arms.iter().any(|arm| self.pat_reads(arm.pat)) {
            self.unread.insert(value);
        }
        let mutable = arms
            .iter()
            .filter_map(|arm| self.explicit_ref(arm.pat))
            .max();
        let ty = match mutable {
            Some(mutable) => self.expr_needs(value, Expect::None, mutable),
            None => {
                let ty = self.var(span);
                self.expr_is(value, ty);
                ty
            }
        };
        let after_value = replace(&mut self.diverges, false);
        for arm in arms {
            self.pat_top(arm.pat, ty, false);
        }
        let expect = self.for_branches(expect);
        let target = match self.only(expect) {
            Some(ty) if !ty.is_unit() => ty,
            _ => self.var(span),
        };
        let mut merge = Merge::new(target);
        let mut all = true;
        for arm in arms {
            self.diverges = false;
            if let Some(guard) = arm.guard {
                self.expr_is(guard, Ty::BOOL());
                self.diverges = false;
            }
            let Some(body) = arm.body else {
                continue;
            };
            let ty = self.expr(body, expect);
            all &= self.diverges;
            self.merge(&mut merge, body, ty);
        }
        self.diverges = after_value || all;
        merge.complete()
    }

    pub fn local(&mut self, id: LocalId) -> Ty {
        if let Some(ty) = self.typed.locals[id as usize] {
            return ty;
        }
        let ty = self.var(self.tree.locals[id as usize].span);
        self.typed.locals[id as usize] = Some(ty);
        self.depths[id as usize] = self.frames.len() as u32;
        ty
    }

    pub fn value_path(&mut self, path: &'t Path) -> (Named, Args, Ty) {
        let span = path.span;
        let none = Args::empty();
        let error = (Named::Error, none, Ty::ERROR());
        let count = path.segments.len();
        if path.resolved == count {
            let last = |index: usize| {
                count
                    .checked_sub(index)
                    .and_then(|index| path.segments[index].args.as_deref())
            };
            match path.target {
                Target::Local(id) => {
                    let ty = self.local(id);
                    let depth = self.depths[id as usize] as usize;
                    for frame in self.frames.iter_mut().skip(depth) {
                        if !frame.mentions.contains(&id) {
                            frame.mentions.push(id);
                        }
                    }
                    return (Named::Local(id), none, ty);
                }
                Target::Param(index) => {
                    let ty = match self.names[index as usize].kind {
                        super::collect::ParamKind::Const { ty, .. } => {
                            let owner = self.names[index as usize].owner;
                            self.param_type(owner, ty)
                        }
                        _ => {
                            self.problem(span, "a value is needed here, not a type");
                            Ty::ERROR()
                        }
                    };
                    return (Named::Param(index), none, ty);
                }
                Target::SelfCtor(item) => {
                    let ty = strip(self.solver.types.type_of(item));
                    let ty = self.normal(ty, span);
                    let TyKind::Adt(item, args) = ty.kind() else {
                        self.problem(span, "Self isn't a struct with a constructor here");
                        return error;
                    };
                    return self.ctor(FnItem::Struct(*item), *args, span);
                }
                Target::Def(Res::Ctor(item)) => {
                    let args = self.args(item, &[], last(1), true, span);
                    return self.ctor(FnItem::Struct(item), args, span);
                }
                Target::Def(Res::Variant(item, index)) => {
                    let given = last(1).or_else(|| last(2));
                    let args = self.args(item, &[], given, true, span);
                    return self.ctor(FnItem::Variant(item, index), args, span);
                }
                Target::Def(Res::Item(item)) => {
                    let parent = self.solver.types.parent(item);
                    let start = match parent {
                        Some(id) if self.solver.types.is_trait(id) => {
                            let start = [Term::Ty(self.var(span))];
                            self.args(id, &start, last(2), true, span)
                        }
                        _ => none,
                    };
                    let args = self.args(item, &start, last(1), true, span);
                    return self.item_value(item, args, span);
                }
                Target::Error => return error,
                _ => {
                    self.problem(span, "a value is needed here");
                    return error;
                }
            }
        }
        if let Target::Error = path.target {
            return error;
        }
        let segment = &path.segments[count - 1];
        if let Target::Def(res) = path.target
            && self.solver.types.session.is_trait(res)
            && path.resolved + 1 == count
        {
            let id = self.solver.types.res_item(res).unwrap();
            let Some(member) = self.solver.types.member(id, segment.name, false) else {
                self.problem(span, "the trait has no function or constant with this name");
                return error;
            };
            let self_ty = match path.qself {
                Some(ty) => self.written(ty),
                None => self.var(span),
            };
            let given = path.segments[path.resolved - 1].args.as_deref();
            let args = self.args(id, &[Term::Ty(self_ty)], given, false, span);
            let args = self.args(member, &args, segment.args.as_deref(), true, span);
            return self.item_value(member, args, span);
        }
        let base = self.base_type(path, count - 1);
        let base = self.known(base);
        if base.is_error() {
            return error;
        }
        let mut variant = None;
        if let TyKind::Adt(item, args) = base.kind()
            && let ItemKind::Enum(_, variants) = self.solver.types.kind(*item)
            && let Some(index) = variants
                .iter()
                .position(|variant| variant.name.text == segment.name)
        {
            if !matches!(variants[index].fields, Fields::Named(_)) {
                return self.ctor(FnItem::Variant(*item, index as u32), *args, span);
            }
            variant = Some(index);
        }
        match self.associated(base, segment, span) {
            Some((item, args)) => self.item_value(item, args, span),
            None => {
                let name = self.solver.types.session.interner.text(segment.name);
                let message = match variant {
                    Some(_) => format!("{name} has named fields and can't be used as a value"),
                    None => format!("{} has nothing called {name}", self.show(base)),
                };
                self.problem(span, message);
                error
            }
        }
    }

    pub fn param_type(&mut self, owner: ItemId, ty: TypeId) -> Ty {
        let signature = self.solver.types.signature(owner);
        let Solver { types, table, .. } = &mut *self.solver;
        let mut holes = Fresh { table };
        strip(
            types
                .in_body(owner, &signature.tree, &mut holes, Origin::Signature)
                .ty(ty),
        )
    }

    fn base_type(&mut self, path: &'t Path, count: usize) -> Ty {
        let ty = strip(self.lowered(|lowering| {
            lowering.loose = true;
            let (mut ty, used) = lowering.path_base(path);
            for index in used..count {
                ty = lowering.projection(path, index, ty);
            }
            ty
        }));
        self.normal(ty, path.span)
    }

    fn ctor(&mut self, item: FnItem, args: Args, span: Span) -> (Named, Args, Ty) {
        let (id, fields) = match item {
            FnItem::Struct(id) => match self.solver.types.kind(id) {
                ItemKind::Struct(_, fields) => (id, fields),
                _ => {
                    self.problem(span, "this has no constructor");
                    return (Named::Error, args, Ty::ERROR());
                }
            },
            FnItem::Variant(id, index) => match self.solver.types.kind(id) {
                ItemKind::Enum(_, variants) => (id, &variants[index as usize].fields),
                _ => unreachable!(),
            },
            FnItem::Fn(_) => unreachable!(),
        };
        let ty = match fields {
            Fields::Unit => Ty::new(TyKind::Adt(id, args)),
            Fields::Tuple(_) => Ty::new(TyKind::FnDef(item, args)),
            Fields::Named(_) => {
                self.problem(span, "this has named fields and can't be used as a value");
                return (Named::Error, args, Ty::ERROR());
            }
        };
        self.require_item(id, args, span);
        (Named::Ctor(item), args, ty)
    }

    pub fn item_value(&mut self, item: ItemId, args: Args, span: Span) -> (Named, Args, Ty) {
        self.require_item(item, args, span);
        let named = match self.solver.types.kind(item) {
            ItemKind::Fn(_) => {
                let ty = Ty::new(TyKind::FnDef(FnItem::Fn(item), args));
                return (Named::Fn(item), args, ty);
            }
            ItemKind::Const { .. } => Named::Const(item),
            ItemKind::Static { .. } => Named::Static(item),
            _ => {
                self.problem(span, "a value is needed here");
                return (Named::Error, args, Ty::ERROR());
            }
        };
        let ty = strip(self.solver.types.type_of(item));
        let ty = self.normal(subst(ty, &args), span);
        (named, args, ty)
    }

    pub fn struct_path(&mut self, path: &'t Path) -> Option<(ItemId, u32, Args)> {
        let span = path.span;
        let count = path.segments.len();
        if let Target::Error = path.target {
            self.failed = true;
            return None;
        }
        if path.resolved == count
            && let Target::Def(Res::Variant(item, index)) = path.target
        {
            let given = path.segments[count - 1].args.as_deref().or_else(|| {
                let before = count.checked_sub(2)?;
                path.segments[before].args.as_deref()
            });
            let args = self.args(item, &[], given, true, span);
            return Some((item, index, args));
        }
        if path.resolved < count
            && !matches!(path.target, Target::Def(res) if self.solver.types.session.is_trait(res))
        {
            let base = self.base_type(path, count - 1);
            let base = self.known(base);
            if let TyKind::Adt(item, args) = base.kind()
                && let ItemKind::Enum(_, variants) = self.solver.types.kind(*item)
                && let Some(index) = variants
                    .iter()
                    .position(|variant| variant.name.text == path.segments[count - 1].name)
            {
                return Some((*item, index as u32, *args));
            }
        }
        let ty = self.base_type(path, count);
        let ty = self.known(ty);
        if let TyKind::Adt(item, args) = ty.kind()
            && !matches!(self.solver.types.kind(*item), ItemKind::Enum(..))
        {
            return Some((*item, 0, *args));
        }
        if !ty.is_error() {
            self.problem(span, "a struct, variant or union is needed here");
        }
        self.failed = true;
        None
    }

    pub fn fields_of(
        &mut self,
        item: ItemId,
        variant: u32,
    ) -> Rc<[(Symbol, super::resolve::Reach)]> {
        let signature = self.solver.types.signature(item);
        let fields = match &signature.kind {
            SignatureKind::Struct(fields) | SignatureKind::Union(fields) => fields,
            SignatureKind::Enum(variants) => &variants[variant as usize].fields,
            _ => return Rc::new([]),
        };
        fields
            .iter()
            .map(|field| (field.name, field.reach))
            .collect()
    }

    pub fn field_type(
        &mut self,
        item: ItemId,
        variant: u32,
        index: u32,
        args: Args,
        span: Span,
    ) -> Ty {
        let ty = self.solver.fields(item)[variant as usize][index as usize];
        self.normal(subst(ty, &args), span)
    }

    fn struct_expr(
        &mut self,
        id: ExprId,
        path: &'t Path,
        fields: &'t [(Symbol, ExprId)],
        rest: &'t Rest,
        expect: Expect,
    ) -> Ty {
        let span = self.tree.exprs[id as usize].span;
        let Some((item, variant, args)) = self.struct_path(path) else {
            for (_, value) in fields {
                self.expr(*value, Expect::None);
            }
            if let Rest::Base(value) = rest {
                self.expr(*value, Expect::None);
            }
            return Ty::ERROR();
        };
        self.require_item(item, args, span);
        self.typed
            .values
            .insert(id, (Named::Ctor(FnItem::Variant(item, variant)), args));
        let ty = Ty::new(TyKind::Adt(item, args));
        let mut hint_args = args;
        if let Some(wanted) = self.only(expect) {
            let snapshot = self.solver.table.start();
            if self.unify(wanted, ty) {
                let hint = self.solver.table.fudge(snapshot, ty, false);
                if let TyKind::Adt(_, args) = hint.kind() {
                    hint_args = *args;
                }
                self.same(span, hint, ty);
            } else {
                self.solver.table.rollback(snapshot);
            }
        }
        let known = self.fields_of(item, variant);
        let mut seen = vec![false; known.len()];
        let mut indexes = Vec::new();
        for (name, value) in fields {
            let Some(index) = known.iter().position(|field| field.0 == *name) else {
                let name = self.solver.types.session.interner.text(*name);
                let message = format!("{} has no field called {name}", self.show(ty));
                self.problem(span, message);
                self.expr(*value, Expect::None);
                continue;
            };
            if replace(&mut seen[index], true) {
                self.problem(span, "a field is given twice");
            }
            indexes.push(index as u32);
            let hint = self.field_type(item, variant, index as u32, hint_args, span);
            let want = self.field_type(item, variant, index as u32, args, span);
            let found = self.expr(*value, Expect::Has(hint));
            self.coerce(*value, found, want);
        }
        self.typed.fields.insert(id, indexes);
        match rest {
            Rest::Base(base) => {
                self.expr_is(*base, ty);
            }
            Rest::Defaults => {}
            Rest::None => {
                let is_union = matches!(self.solver.types.kind(item), ItemKind::Union(..));
                if !is_union && let Some(index) = seen.iter().position(|seen| !seen) {
                    let name = self.solver.types.session.interner.text(known[index].0);
                    let message = format!("the field {name} is missing");
                    self.problem(span, message);
                }
            }
        }
        ty
    }

    pub fn sees_field(&self, reach: super::resolve::Reach, span: Span) -> bool {
        span.mark != 0 || self.solver.types.session.sees(self.module, reach)
    }

    fn field(&mut self, id: ExprId, base: ExprId, name: Symbol) -> Ty {
        let span = self.tree.exprs[id as usize].span;
        let start = self.expr(base, Expect::None);
        let mut ty = self.known(start);
        let mut steps = Vec::new();
        let mut private = false;
        loop {
            match ty.kind() {
                TyKind::Adt(item, args)
                    if !matches!(self.solver.types.kind(*item), ItemKind::Enum(..)) =>
                {
                    let fields = self.fields_of(*item, 0);
                    if let Some(index) = fields.iter().position(|field| field.0 == name) {
                        if self.sees_field(fields[index].1, span) {
                            self.adjust(base, steps);
                            self.typed.fields.insert(id, vec![index as u32]);
                            return self.field_type(*item, 0, index as u32, *args, span);
                        }
                        private = true;
                    }
                }
                TyKind::Tuple(args) => {
                    let text = self.solver.types.session.interner.text(name);
                    if let Ok(index) = text.parse::<usize>()
                        && let Some(field) = args.get(index)
                    {
                        self.adjust(base, steps);
                        self.typed.fields.insert(id, vec![index as u32]);
                        return field.ty();
                    }
                }
                _ => {}
            }
            let Some((next, overloaded)) = self.next_deref(ty, false) else {
                break;
            };
            let kind = if overloaded {
                AdjustKind::Overloaded(false)
            } else {
                AdjustKind::Deref
            };
            steps.push(Adjust { kind, ty: next });
            if steps.len() > 128 {
                break;
            }
            ty = self.known(next);
        }
        if ty.is_error() || start.is_error() {
            self.failed = true;
            return Ty::ERROR();
        }
        let name = self.solver.types.session.interner.text(name);
        let message = if ty.is_var() {
            format!("the type here has to be known to use the field {name}")
        } else if private {
            format!("the field {name} of {} is private", self.show(start))
        } else {
            format!("{} has no field called {name}", self.show(start))
        };
        self.problem(span, message);
        Ty::ERROR()
    }

    fn offset(&mut self, id: ExprId, ty: TypeId, names: &[Symbol], span: Span) -> Ty {
        let mut ty = self.written(ty);
        let mut indexes = Vec::new();
        let mut names = names.iter();
        while let Some(name) = names.next() {
            ty = self.known(ty);
            let text = self.solver.types.session.interner.text(*name).to_owned();
            match ty.kind() {
                TyKind::Tuple(args)
                    if let Some(field) =
                        text.parse::<usize>().ok().and_then(|index| args.get(index)) =>
                {
                    indexes.push(text.parse().unwrap());
                    ty = field.ty();
                    continue;
                }
                TyKind::Adt(item, args) => {
                    let mut variant = 0;
                    let mut wanted = *name;
                    if let ItemKind::Enum(_, variants) = self.solver.types.kind(*item) {
                        let index = variants
                            .iter()
                            .position(|variant| variant.name.text == *name);
                        if let (Some(index), Some(next)) = (index, names.next()) {
                            variant = index as u32;
                            indexes.push(variant);
                            wanted = *next;
                        }
                    }
                    let fields = self.fields_of(*item, variant);
                    if let Some(index) = fields.iter().position(|field| field.0 == wanted) {
                        indexes.push(index as u32);
                        ty = self.field_type(*item, variant, index as u32, *args, span);
                        continue;
                    }
                }
                _ => {}
            }
            let message = format!("{} has no field called {text}", self.show(ty));
            self.problem(span, message);
            break;
        }
        self.typed.fields.insert(id, indexes);
        Ty::USIZE()
    }

    pub fn operator(
        &mut self,
        name: &str,
        self_ty: Ty,
        rest: &[Ty],
        span: Span,
    ) -> Option<(ItemId, Args, Sig)> {
        let (id, method) = *self.index.ops.get(name)?;
        let mut start = vec![Term::Ty(self_ty)];
        start.extend(rest.iter().map(|ty| Term::Ty(*ty)));
        let args = self.solver.fresh_args(id, &start, span);
        let args = self.resolve(args);
        if self.holds(Goal::Trait(id, args)) == Answer::No {
            return None;
        }
        let sig = subst(self.solver.sig(method), &args);
        let sig = self.normal(sig, span);
        self.require_item(method, args, span);
        Some((method, args, sig))
    }

    fn unary(&mut self, id: ExprId, op: Unary, value: ExprId, expect: Expect) -> Ty {
        let span = self.tree.exprs[id as usize].span;
        let inner = match op {
            Unary::Deref => Expect::None,
            _ => expect,
        };
        if op == Unary::Deref && self.unread.contains(&id) {
            self.unread.insert(value);
        }
        let ty = self.expr(value, inner);
        let ty = self.known(ty);
        if ty.is_error() {
            return ty;
        }
        if op == Unary::Deref {
            match ty.kind() {
                TyKind::Ref(_, inner, _) | TyKind::Ptr(inner, _) => return *inner,
                TyKind::Adt(item, args) if *item == self.solver.lang.owned_box => {
                    return args[0].ty();
                }
                _ => {}
            }
            if let Some((method, args, sig)) = self.operator("deref", ty, &[], span) {
                self.adjust(
                    value,
                    vec![Adjust {
                        kind: AdjustKind::Ref(false),
                        ty: Ty::reference(ty, false),
                    }],
                );
                self.write_callee(id, method, args);
                if let TyKind::Ref(_, inner, _) = self.shallow(sig.output()).kind() {
                    return *inner;
                }
            }
            let message = format!("{} can't be dereferenced", self.show(ty));
            self.problem(span, message);
            return Ty::ERROR();
        }
        let name = if op == Unary::Not { "not" } else { "neg" };
        let result = match self.operator(name, ty, &[], span) {
            Some((method, args, sig)) => {
                self.write_callee(id, method, args);
                self.process();
                sig.output()
            }
            None => {
                let message = format!("{name} doesn't work on {}", self.show(ty));
                self.problem(span, message);
                Ty::ERROR()
            }
        };
        let builtin = match op {
            Unary::Not => ty.is_integral() || *ty.kind() == TyKind::Bool,
            _ => ty.is_numeric(),
        };
        if builtin { ty } else { result }
    }

    fn overloaded(
        &mut self,
        id: ExprId,
        op: Binary,
        left: ExprId,
        right: ExprId,
        assigns: bool,
    ) -> (Ty, Ty, Ty) {
        let tree = self.tree;
        let span = tree.exprs[id as usize].span;
        let left_ty = if assigns {
            self.expr(left, Expect::None)
        } else {
            let ty = self.expr(left, Expect::None);
            let fresh = self.var(tree.exprs[left as usize].span);
            self.coerce(left, ty, fresh)
        };
        let left_ty = self.known(left_ty);
        let right_var = self.var(tree.exprs[right as usize].span);
        let name = op_name(op, assigns);
        let found = if left_ty.is_error() {
            None
        } else {
            self.operator(name, left_ty, &[right_var], span)
        };
        if found.is_some() {
            self.process();
        }
        let right_ty = self.expr_coerces(right, right_var);
        let right_ty = self.known(right_ty);
        let Some((method, args, sig)) = found else {
            if !left_ty.is_error() && !right_ty.is_error() {
                let message = format!(
                    "{name} doesn't work on {} and {}",
                    self.show(left_ty),
                    self.show(right_ty)
                );
                self.problem(span, message);
            }
            self.failed = true;
            return (left_ty, right_ty, Ty::ERROR());
        };
        let by_ref = assigns || is_comparison(op);
        if by_ref {
            self.adjust(
                left,
                vec![Adjust {
                    kind: AdjustKind::Ref(assigns),
                    ty: Ty::reference(left_ty, assigns),
                }],
            );
        }
        if is_comparison(op) && !assigns {
            let borrow = Adjust {
                kind: AdjustKind::Ref(false),
                ty: Ty::reference(right_ty, false),
            };
            self.typed.adjusts.entry(right).or_default().push(borrow);
        }
        self.write_callee(id, method, args);
        (left_ty, right_ty, sig.output())
    }

    fn enforce(&mut self, span: Span, left: Ty, right: Ty, op: Binary) -> Ty {
        let (left, right) = (self.through_ref(left), self.through_ref(right));
        match op {
            Binary::Shl | Binary::Shr => left,
            _ if is_comparison(op) => {
                self.same(span, left, right);
                Ty::BOOL()
            }
            _ => {
                self.same(span, left, right);
                left
            }
        }
    }

    fn through_ref(&self, ty: Ty) -> Ty {
        let ty = self.shallow(ty);
        match ty.kind() {
            TyKind::Ref(_, inner, _) => self.shallow(*inner),
            _ => ty,
        }
    }

    fn is_builtin(&self, left: Ty, right: Ty, op: Binary) -> bool {
        let (left, right) = (self.through_ref(left), self.through_ref(right));
        let is_scalar = |ty: Ty| {
            matches!(
                ty.kind(),
                TyKind::Bool
                    | TyKind::Char
                    | TyKind::Int(_)
                    | TyKind::Float(_)
                    | TyKind::Ptr(..)
                    | TyKind::FnDef(..)
                    | TyKind::FnPtr(_)
                    | TyKind::Infer(Infer::Int(_) | Infer::Float(_))
            )
        };
        let integral = left.is_integral() && right.is_integral();
        match op {
            Binary::Shl | Binary::Shr => integral,
            Binary::Add | Binary::Sub | Binary::Mul | Binary::Div | Binary::Rem => {
                integral || left.is_float() && right.is_float()
            }
            Binary::BitOr | Binary::BitXor | Binary::BitAnd => {
                integral || *left.kind() == TyKind::Bool && *right.kind() == TyKind::Bool
            }
            Binary::And | Binary::Or => true,
            _ => is_scalar(left) && is_scalar(right),
        }
    }

    fn binary(&mut self, id: ExprId, op: Binary, left: ExprId, right: ExprId, _: Expect) -> Ty {
        let span = self.tree.exprs[id as usize].span;
        if let Binary::And | Binary::Or = op {
            self.expr_coerces(left, Ty::BOOL());
            let before = self.diverges;
            self.expr_coerces(right, Ty::BOOL());
            self.diverges = before;
            return Ty::BOOL();
        }
        let (left_ty, right_ty, result) = self.overloaded(id, op, left, right, false);
        if !left_ty.is_var() && !right_ty.is_var() && self.is_builtin(left_ty, right_ty, op) {
            let builtin = self.enforce(span, left_ty, right_ty, op);
            self.same(span, builtin, result);
            return builtin;
        }
        result
    }

    fn assign_op(&mut self, id: ExprId, op: Binary, left: ExprId, right: ExprId) -> Ty {
        let span = self.tree.exprs[id as usize].span;
        let (left_ty, right_ty, result) = self.overloaded(id, op, left, right, true);
        if !left_ty.is_var() && !right_ty.is_var() && self.is_builtin(left_ty, right_ty, op) {
            self.enforce(span, left_ty, right_ty, op);
            return Ty::UNIT();
        }
        result
    }

    fn index_expr(&mut self, id: ExprId, base: ExprId, value: ExprId) -> Ty {
        if self.unread.contains(&id) {
            self.unread.insert(base);
        }
        let span = self.tree.exprs[id as usize].span;
        let start = self.expr(base, Expect::None);
        let value_ty = self.expr(value, Expect::None);
        if start.is_error() || value_ty.is_error() {
            return Ty::ERROR();
        }
        let mut ty = self.known(start);
        let mut steps: Vec<Adjust> = Vec::new();
        loop {
            for unsize in [false, true] {
                let self_ty = match (unsize, ty.kind()) {
                    (false, _) => ty,
                    (true, TyKind::Array(inner, _)) => Ty::new(TyKind::Slice(*inner)),
                    _ => continue,
                };
                if self_ty.is_var() {
                    continue;
                }
                let input = self.var(self.tree.exprs[value as usize].span);
                let Some((method, args, sig)) = self.operator("index", self_ty, &[input], span)
                else {
                    continue;
                };
                steps.push(Adjust {
                    kind: AdjustKind::Ref(false),
                    ty: Ty::reference(ty, false),
                });
                if unsize {
                    steps.push(Adjust {
                        kind: AdjustKind::Unsize,
                        ty: Ty::reference(self_ty, false),
                    });
                }
                self.adjust(base, steps);
                self.write_callee(id, method, args);
                self.coerce(value, value_ty, input);
                self.process();
                return match self.shallow(sig.output()).kind() {
                    TyKind::Ref(_, inner, _) => *inner,
                    _ => Ty::ERROR(),
                };
            }
            let Some((next, overloaded)) = self.next_deref(ty, false) else {
                break;
            };
            let kind = if overloaded {
                AdjustKind::Overloaded(false)
            } else {
                AdjustKind::Deref
            };
            steps.push(Adjust { kind, ty: next });
            if steps.len() > 128 {
                break;
            }
            ty = self.known(next);
        }
        let message = format!("{} can't be indexed", self.show(start));
        self.problem(span, message);
        Ty::ERROR()
    }

    pub fn make_mutable(&mut self, id: ExprId) {
        let mut chain = vec![id];
        while let ExprKind::Field(base, _)
        | ExprKind::Index(base, _)
        | ExprKind::Unary(Unary::Deref, base) =
            self.tree.exprs[*chain.last().unwrap() as usize].kind
        {
            chain.push(base);
        }
        for id in chain.into_iter().rev() {
            let Some(mut source) = self.typed.exprs[id as usize] else {
                continue;
            };
            let span = self.tree.exprs[id as usize].span;
            if let Some(mut list) = self.typed.adjusts.get(&id).cloned() {
                let mut changed = false;
                for adjust in &mut list {
                    if adjust.kind == AdjustKind::Overloaded(false)
                        && self.operator("deref_mut", source, &[], span).is_some()
                    {
                        adjust.kind = AdjustKind::Overloaded(true);
                        changed = true;
                    }
                    source = adjust.ty;
                }
                if changed {
                    self.typed.adjusts.insert(id, list);
                }
            }
            match self.tree.exprs[id as usize].kind {
                ExprKind::Index(base, _) => self.place_op_mutable("index_mut", id, base),
                ExprKind::Unary(Unary::Deref, base) => self.place_op_mutable("deref_mut", id, base),
                _ => {}
            }
        }
    }

    fn place_op_mutable(&mut self, name: &str, id: ExprId, base: ExprId) {
        let Some((_, args)) = self.typed.callees.get(&id).copied() else {
            return;
        };
        let span = self.tree.exprs[id as usize].span;
        let TyKind::Ref(_, base_ty, _) = self.adjusted(base).kind() else {
            return;
        };
        let rest: Vec<Ty> = args[1..].iter().map(|arg| arg.ty()).collect();
        let Some((method, args, sig)) = self.operator(name, *base_ty, &rest, span) else {
            return;
        };
        self.write_callee(id, method, args);
        let mut source = self.typed.exprs[base as usize].unwrap();
        if let Some(list) = self.typed.adjusts.get_mut(&base) {
            for adjust in list.iter_mut() {
                if let AdjustKind::Ref(_) = adjust.kind {
                    *adjust = Adjust {
                        kind: AdjustKind::Ref(true),
                        ty: Ty::reference(source, true),
                    };
                }
                source = adjust.ty;
            }
            if let [.., borrow, unsize] = &mut list[..]
                && matches!(borrow.kind, AdjustKind::Ref(_))
                && unsize.kind == AdjustKind::Unsize
                && let Some(input) = sig.inputs().next()
            {
                unsize.ty = input;
            }
        }
    }

    fn call(&mut self, id: ExprId, callee: ExprId, args: &'t [ExprId], expect: Expect) -> Ty {
        let span = self.tree.exprs[id as usize].span;
        let start = self.expr(callee, Expect::None);
        let mut ty = self.known(start);
        let mut steps: Vec<Adjust> = Vec::new();
        loop {
            match ty.kind() {
                TyKind::Error => {
                    for arg in args {
                        self.expr(*arg, Expect::None);
                    }
                    self.failed = true;
                    return Ty::ERROR();
                }
                TyKind::Infer(Infer::Ty(_)) => {
                    for arg in args {
                        self.expr(*arg, Expect::None);
                    }
                    self.problem(span, "the type of what is called here isn't known");
                    return Ty::ERROR();
                }
                TyKind::FnDef(..) | TyKind::FnPtr(_) => {
                    let sig = self.solver.callable(ty).unwrap();
                    let sig = self.normal(sig, span);
                    self.adjust(callee, steps);
                    let inputs: Vec<Ty> = sig.inputs().collect();
                    return self.check_args(
                        span,
                        args,
                        inputs,
                        sig.output(),
                        expect,
                        sig.variadic,
                        false,
                    );
                }
                TyKind::Closure(closure, _)
                    if self.solver.closures[*closure as usize].kind.is_none() =>
                {
                    let sig = self.solver.callable(ty).unwrap();
                    self.calls.push(LateCall {
                        id,
                        callee,
                        closure: ty,
                        steps,
                    });
                    let inputs: Vec<Ty> = sig.inputs().collect();
                    return self.check_args(span, args, inputs, sig.output(), expect, false, false);
                }
                TyKind::Ref(..) if steps.is_empty() => {}
                TyKind::Bool
                | TyKind::Int(_)
                | TyKind::Float(_)
                | TyKind::Str
                | TyKind::Slice(_)
                | TyKind::Array(..)
                | TyKind::Tuple(_)
                | TyKind::Ptr(..)
                | TyKind::Infer(_) => {}
                _ => {
                    let types: Vec<Ty> = args.iter().map(|_| self.var(span)).collect();
                    let tuple = Ty::tuple(types);
                    let mut found = None;
                    for (name, borrow) in [
                        ("fn", Some(false)),
                        ("fn_mut", Some(true)),
                        ("fn_once", None),
                        ("async_fn", Some(false)),
                        ("async_fn_mut", Some(true)),
                        ("async_fn_once", None),
                    ] {
                        if let Some(method) = self.operator(name, ty, &[tuple], span) {
                            found = Some((method, borrow));
                            break;
                        }
                    }
                    if let Some(((method, method_args, sig), borrow)) = found {
                        if let Some(mutable) = borrow {
                            steps.push(Adjust {
                                kind: AdjustKind::Ref(mutable),
                                ty: Ty::reference(ty, mutable),
                            });
                        }
                        self.adjust(callee, steps);
                        self.write_callee(id, method, method_args);
                        let inputs: Vec<Ty> = sig.inputs().skip(1).collect();
                        return self.check_args(
                            span,
                            args,
                            inputs,
                            sig.output(),
                            expect,
                            false,
                            true,
                        );
                    }
                }
            }
            let Some((next, overloaded)) = self.next_deref(ty, false) else {
                break;
            };
            let kind = if overloaded {
                AdjustKind::Overloaded(false)
            } else {
                AdjustKind::Deref
            };
            steps.push(Adjust { kind, ty: next });
            if steps.len() > 128 {
                break;
            }
            ty = self.known(next);
        }
        for arg in args {
            self.expr(*arg, Expect::None);
        }
        let message = format!("{} can't be called", self.show(start));
        self.problem(span, message);
        Ty::ERROR()
    }

    #[allow(clippy::too_many_arguments)]
    pub fn check_args(
        &mut self,
        span: Span,
        args: &'t [ExprId],
        mut formal: Vec<Ty>,
        output: Ty,
        expect: Expect,
        variadic: bool,
        tupled: bool,
    ) -> Ty {
        let mut wanted = formal.clone();
        if let Some(target) = self.only(expect) {
            let snapshot = self.solver.table.start();
            let count = self.pending.len();
            if self.unify(target, output) {
                let inputs = Args::of_types(formal.iter().copied());
                let inputs = self.solver.table.fudge(snapshot, inputs, true);
                wanted = inputs.types().collect();
            } else {
                self.solver.table.rollback(snapshot);
            }
            self.pending.truncate(count);
        }
        if tupled {
            let last = formal.pop();
            let hint = wanted.pop();
            let last = last.map(|ty| self.known(ty));
            match last.map(|ty| ty.kind()) {
                Some(TyKind::Tuple(parts)) => {
                    let hint = hint.map(|ty| self.shallow(ty));
                    match hint.map(|ty| ty.kind()) {
                        Some(TyKind::Tuple(hints)) if hints.len() == parts.len() => {
                            wanted.extend(hints.types());
                        }
                        _ => wanted.extend(parts.types()),
                    }
                    formal.extend(parts.types());
                }
                _ => {
                    self.problem(span, "the arguments of this call aren't a tuple");
                }
            }
        }
        if args.len() != formal.len() && !(variadic && args.len() > formal.len()) {
            let message = format!(
                "{} arguments are needed here, {} are given",
                formal.len(),
                args.len()
            );
            self.problem(span, message);
            for arg in args {
                self.expr(*arg, Expect::None);
            }
            return output;
        }
        let tree = self.tree;
        for closures in [false, true] {
            if closures {
                self.process();
            }
            for (index, arg) in args.iter().enumerate() {
                let is_closure = matches!(tree.exprs[*arg as usize].kind, ExprKind::Closure(_));
                if is_closure != closures {
                    continue;
                }
                let Some(&formal) = formal.get(index) else {
                    let ty = self.expr(*arg, Expect::None);
                    self.variadic_arg(*arg, ty);
                    continue;
                };
                let hint = self.value_hint(wanted[index]);
                let ty = self.expr(*arg, hint);
                let target = match hint {
                    Expect::Has(ty) => self.known(ty),
                    _ => self.known(formal),
                };
                let target = self.coerce(*arg, ty, target);
                self.same(tree.exprs[*arg as usize].span, formal, target);
            }
        }
        output
    }

    fn variadic_arg(&mut self, id: ExprId, ty: Ty) {
        let ty = self.known(ty);
        let wanted = match ty.kind() {
            TyKind::Float(Float::F32) => "f64",
            TyKind::Int(Int::I8 | Int::I16) | TyKind::Bool => "i32",
            TyKind::Int(Int::U8 | Int::U16) => "u32",
            TyKind::FnDef(..) => "a function pointer",
            _ => return,
        };
        let span = self.tree.exprs[id as usize].span;
        self.problem(span, format!("this has to be cast to {wanted} first"));
    }

    fn constant(&mut self, id: ExprId, ty: Ty) {
        self.nested(|this| {
            this.expr_coerces(id, ty);
        });
    }

    fn constants(&mut self, mut first: usize) {
        while first < self.solver.types.anons.len() {
            let anon = self.solver.types.anons[first];
            first += 1;
            if anon.owner == self.owner && anon.origin == self.origin {
                let ty = self.normal(strip(anon.ty), Span::default());
                self.constant(anon.expr, ty);
            }
        }
    }

    fn open_opaques(&mut self, value: Ty, span: Span) -> Ty {
        if !value.has(Flags::OPAQUE) {
            return value;
        }
        let named = self
            .solver
            .types
            .attribute_words(self.owner, "define_opaque");
        let mut waiting = vec![value];
        let mut found = Vec::new();
        while let Some(next) = waiting.pop() {
            let mut list = Vec::new();
            next.walk(&mut |part| {
                if let TyKind::Opaque(id, args) = part.kind() {
                    list.push((*id, *args));
                }
            });
            for (id, args) in list {
                let known = found
                    .iter()
                    .any(|known: &(OpaqueId, Args, Ty)| known.0 == id);
                let owner = self.solver.types.opaques[id as usize].owner;
                let defines = owner == self.owner
                    || !named.is_empty() && named.contains(&self.solver.types.name(owner));
                if known || !defines {
                    continue;
                }
                let hidden = self.var(span);
                found.push((id, args, hidden));
                for goal in self.solver.opaque_bounds(id).iter() {
                    match subst(*goal, &args) {
                        Goal::Trait(_, args) => waiting.extend(args.types()),
                        Goal::Project(_, args, term) => {
                            waiting.extend(args.types());
                            if let Term::Ty(ty) = term {
                                waiting.push(ty);
                            }
                        }
                        Goal::Equal(..) => {}
                    }
                }
            }
        }
        for index in 0..found.len() {
            let (id, args, _) = found[index];
            for goal in self.solver.opaque_bounds(id).iter() {
                let goal = subst(*goal, &args);
                let goal = goal.fold(&mut Hide { defining: &found });
                let goal = self.normal(goal, span);
                self.require(goal, span);
            }
        }
        self.solver.defining = found;
        let defining = take(&mut self.solver.defining);
        let made = value.fold(&mut Hide {
            defining: &defining,
        });
        self.solver.defining = defining;
        made
    }
}

impl Merge {
    pub fn new(expected: Ty) -> Self {
        Merge {
            expected,
            merged: None,
            exprs: Vec::new(),
        }
    }

    pub fn complete(self) -> Ty {
        self.merged.unwrap_or(Ty::NEVER())
    }
}

impl Checker<'_, '_, '_> {
    pub fn merge(&mut self, merge: &mut Merge, id: ExprId, ty: Ty) {
        let ty = self.known(ty);
        let span = self.tree.exprs[id as usize].span;
        if ty.is_error() || merge.merged.is_some_and(|ty| ty.is_error()) {
            merge.merged = Some(Ty::ERROR());
            return;
        }
        let known = merge.merged.unwrap_or(merge.expected);
        let made = if merge.exprs.is_empty() && merge.merged.is_none() {
            self.try_coerce(id, ty, known)
        } else {
            self.join(&merge.exprs, known, id, ty)
        };
        merge.merged = Some(made.unwrap_or_else(|| {
            self.mismatch(span, known, ty);
            Ty::ERROR()
        }));
        merge.exprs.push(id);
    }

    pub fn merge_unit(&mut self, merge: &mut Merge, span: Span) {
        let known = merge.merged.unwrap_or(merge.expected);
        let fine = self.same(span, known, Ty::UNIT());
        merge.merged = Some(if fine { Ty::UNIT() } else { Ty::ERROR() });
    }
}

pub fn is_comparison(op: Binary) -> bool {
    matches!(
        op,
        Binary::Eq | Binary::Ne | Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge
    )
}

fn op_name(op: Binary, assigns: bool) -> &'static str {
    match (op, assigns) {
        (Binary::Add, false) => "add",
        (Binary::Sub, false) => "sub",
        (Binary::Mul, false) => "mul",
        (Binary::Div, false) => "div",
        (Binary::Rem, false) => "rem",
        (Binary::BitXor, false) => "bitxor",
        (Binary::BitAnd, false) => "bitand",
        (Binary::BitOr, false) => "bitor",
        (Binary::Shl, false) => "shl",
        (Binary::Shr, false) => "shr",
        (Binary::Add, true) => "add_assign",
        (Binary::Sub, true) => "sub_assign",
        (Binary::Mul, true) => "mul_assign",
        (Binary::Div, true) => "div_assign",
        (Binary::Rem, true) => "rem_assign",
        (Binary::BitXor, true) => "bitxor_assign",
        (Binary::BitAnd, true) => "bitand_assign",
        (Binary::BitOr, true) => "bitor_assign",
        (Binary::Shl, true) => "shl_assign",
        (Binary::Shr, true) => "shr_assign",
        (Binary::Eq, _) => "eq",
        (Binary::Ne, _) => "ne",
        (Binary::Lt, _) => "lt",
        (Binary::Le, _) => "le",
        (Binary::Gt, _) => "gt",
        (Binary::Ge, _) => "ge",
        (Binary::And | Binary::Or, _) => "",
    }
}

pub fn check_body(solver: &mut Solver, index: &mut Index, item: ItemId, body: &Body) -> Typed {
    let first = solver.types.anons.len();
    let mut check = Checker::new(solver, index, &body.tree, item);
    let span = body.tree.exprs[body.value as usize].span;
    if let ItemKind::Fn(_) = check.solver.types.kind(item) {
        let sig = check.solver.sig(item);
        let sig = check.normal(sig, span);
        let output = check.open_opaques(sig.output(), span);
        let mut inputs: Vec<Ty> = sig.inputs().collect();
        if sig.variadic && inputs.len() < body.params.len() {
            let list = check.solver.lang.va_list;
            let args = check.solver.fresh_args(list, &[], span);
            inputs.push(Ty::new(TyKind::Adt(list, args)));
        }
        for (pat, ty) in body.params.iter().zip(inputs) {
            check.pat_top(*pat, ty, true);
            check.sized.push((ty, body.tree.pats[*pat as usize].span));
        }
        let krate = check.solver.types.crate_of(item);
        let session = &mut *check.solver.types.session;
        let feature = session.interner.intern("unsized_fn_params");
        if session.crates[krate as usize].features.contains(&feature) {
            check.sized.clear();
        }
        check.returns = Some(Merge::new(output));
        let ty = check.expr(body.value, Expect::Has(output));
        let mut merge = check.returns.take().unwrap();
        check.merge(&mut merge, body.value, ty);
        check.same(span, output, merge.complete());
        check.typed.output = Some(output);
    } else {
        let ty = strip(check.solver.types.type_of(item));
        let ty = check.normal(ty, span);
        check.expr_coerces(body.value, ty);
        check.typed.output = Some(ty);
    }
    check.constants(first);
    check.close();
    let mut typed = check.typed;
    let table = &solver.table;
    typed.output = typed.output.map(|ty| table.resolve(ty));
    typed.opaques = take(&mut solver.defining);
    for (_, args, ty) in &mut typed.opaques {
        *args = solver.table.resolve(*args);
        *ty = solver.table.resolve(*ty);
    }
    typed.anons = (first as AnonId..solver.types.anons.len() as AnonId)
        .filter(|id| {
            let anon = &solver.types.anons[*id as usize];
            anon.owner == item && anon.origin == Origin::Body
        })
        .collect();
    solver.body_open = false;
    typed
}

pub fn check_signature(solver: &mut Solver, index: &mut Index, item: ItemId) -> Option<Typed> {
    let signature = solver.types.signature(item);
    let mut list: Vec<(ExprId, Ty)> = solver
        .types
        .anons
        .iter()
        .filter(|anon| anon.owner == item && anon.origin == Origin::Signature)
        .map(|anon| (anon.expr, strip(anon.ty)))
        .collect();
    match &signature.kind {
        SignatureKind::Enum(variants) => {
            let ty = solver.types.discriminant(item);
            list.extend(
                variants
                    .iter()
                    .filter_map(|variant| Some((variant.value?, ty))),
            );
        }
        SignatureKind::Struct(fields) => {
            let types = solver.fields(item);
            for (index, field) in fields.iter().enumerate() {
                if let Some(value) = field.default {
                    list.push((value, types[0][index]));
                }
            }
        }
        _ => {}
    }
    if list.is_empty() {
        return None;
    }
    let mut check = Checker::new(solver, index, &signature.tree, item);
    check.origin = Origin::Nested;
    let first = check.solver.types.anons.len();
    for (id, ty) in list {
        let ty = check.normal(ty, signature.tree.exprs[id as usize].span);
        check.constant(id, ty);
    }
    check.constants(first);
    check.close();
    let mut typed = check.typed;
    solver.body_open = false;
    typed.anons = (first as AnonId..solver.types.anons.len() as AnonId)
        .filter(|id| {
            let anon = &solver.types.anons[*id as usize];
            anon.owner == item && anon.origin == Origin::Nested
        })
        .collect();
    Some(typed)
}
