use super::ast::ItemKind;
use super::capture::Part as Captured;
use super::check::{Adjust, AdjustKind, Index, Typed};
use super::collect::Origin;
use super::hir::{self, *};
use super::mir::{
    self, BlockId, Body, Borrow, End, Literal, Operand, Place, RETURN, Source, VarId,
};
use super::region::{Regions, Scope, Walker};
use super::resolve::{CrateId, ItemId};
use super::scope::{Breakable, DropKind, Drops, IfThen, Open};
use super::solve::{EnvId, FnKind, Solver};
use super::ty::{Args, ClosureId, Map, Ty, TyKind, subst};
use std::mem::{replace, take};

#[derive(Clone, Copy)]
pub struct Node {
    pub id: ExprId,
    pub steps: usize,
    pub wrap: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Base {
    Var(VarId),
    Upvar(LocalId),
}

#[derive(Clone, Debug)]
pub struct Spot {
    pub base: Base,
    pub parts: Vec<mir::Part>,
    pub ty: Ty,
}

#[derive(Clone, Copy)]
pub struct Known {
    pub var: VarId,
    pub guard: Option<VarId>,
}

pub struct Builder<'a, 's, 't> {
    pub solver: &'a mut Solver<'s>,
    pub index: &'t Index,
    pub tree: &'t Tree,
    pub typed: &'t Typed,
    pub regions: &'t Regions,
    pub item: ItemId,
    pub krate: CrateId,
    pub env: EnvId,
    pub checks: bool,
    pub body: Body,
    pub span: Span,
    pub at: BlockId,
    pub scopes: Vec<Open>,
    pub unwinds: Drops,
    pub if_then: Option<IfThen>,
    pub breakables: Vec<Breakable>,
    pub vars: Map<LocalId, Known>,
    pub guarded: Vec<LocalId>,
    pub closure: Option<ClosureId>,
    pub inline: Vec<ExprId>,
    pub problems: Vec<(Span, String)>,
}

pub struct Made {
    pub bodies: Vec<Body>,
    pub problems: Vec<(Span, String)>,
}

struct Job {
    source: Source,
    params: Vec<PatId>,
    inputs: Vec<Ty>,
    output: Ty,
    value: ExprId,
    closure: Option<ClosureId>,
    checks: bool,
}

struct Tasks<'t> {
    item: ItemId,
    tree: &'t Tree,
    typed: &'t Typed,
    regions: Regions,
    jobs: Vec<Job>,
    checks: bool,
}

pub fn build_item(
    solver: &mut Solver,
    index: &Index,
    item: ItemId,
    body: &hir::Body,
    typed: &Typed,
    checks: bool,
) -> Made {
    let is_const = !matches!(solver.types.kind(item), ItemKind::Fn(_));
    let mut regions = Regions::default();
    let mut walker = Walker {
        tree: &body.tree,
        session: solver.types.session,
        krate: solver.types.crate_of(item),
        made: &mut regions,
    };
    walker.body(&body.params, body.value, is_const);
    for anon in &typed.anons {
        walker.body(&[], solver.types.anons[*anon as usize].expr, true);
    }
    let env = solver.env(item);
    let mut inputs = Vec::new();
    if !is_const {
        let sig = solver.sig(item);
        inputs = solver.normalize_closed(env, sig).inputs().collect();
        if inputs.len() < body.params.len() {
            let last = body.params[inputs.len()];
            inputs.push(typed.pats[last as usize].unwrap_or(Ty::ERROR()));
        }
    }
    let has_checks = checks
        || is_const
        || solver
            .types
            .has_attribute(item, "rustc_inherit_overflow_checks");
    let jobs = vec![Job {
        source: Source::Item(item),
        params: body.params.clone(),
        inputs,
        output: typed.output.unwrap_or(Ty::ERROR()),
        value: body.value,
        closure: None,
        checks: has_checks,
    }];
    Tasks {
        item,
        tree: &body.tree,
        typed,
        regions,
        jobs,
        checks: has_checks,
    }
    .run(solver, index)
}

pub fn build_signature(solver: &mut Solver, index: &Index, item: ItemId, typed: &Typed) -> Made {
    let signature = solver.types.signature(item);
    let mut list = Vec::new();
    for (id, anon) in solver.types.anons.iter().enumerate() {
        if anon.owner == item && anon.origin == Origin::Signature {
            list.push((Source::Anon(id as u32), anon.expr));
        }
    }
    match &signature.kind {
        SignatureKind::Enum(variants) => {
            for (index, variant) in variants.iter().enumerate() {
                if let Some(value) = variant.value {
                    list.push((Source::Discriminant(item, index as u32), value));
                }
            }
        }
        SignatureKind::Struct(fields) => {
            for (index, field) in fields.iter().enumerate() {
                if let Some(value) = field.default {
                    list.push((Source::Default(item, index as u32), value));
                }
            }
        }
        _ => {}
    }
    let mut regions = Regions::default();
    let mut walker = Walker {
        tree: &signature.tree,
        session: solver.types.session,
        krate: solver.types.crate_of(item),
        made: &mut regions,
    };
    let inner = typed
        .anons
        .iter()
        .map(|anon| solver.types.anons[*anon as usize].expr);
    for value in list.iter().map(|(_, value)| *value).chain(inner) {
        walker.body(&[], value, true);
    }
    let jobs = list.into_iter().map(|(source, value)| Job {
        source,
        params: Vec::new(),
        inputs: Vec::new(),
        output: adjusted(typed, value),
        value,
        closure: None,
        checks: true,
    });
    Tasks {
        item,
        tree: &signature.tree,
        typed,
        regions,
        jobs: jobs.collect(),
        checks: true,
    }
    .run(solver, index)
}

impl Tasks<'_> {
    fn run(self, solver: &mut Solver, index: &Index) -> Made {
        let Tasks {
            item,
            tree,
            typed,
            regions,
            mut jobs,
            checks,
        } = self;
        let env = solver.env(item);
        let mut made = Made {
            bodies: Vec::new(),
            problems: Vec::new(),
        };
        let mut closures: Vec<(ClosureId, ExprId)> = typed
            .closures
            .iter()
            .map(|(id, made)| (*made, *id))
            .collect();
        closures.sort_unstable();
        for (id, expr) in closures {
            let data = &solver.closures[id as usize];
            let ExprKind::Closure(closure) = &tree.exprs[expr as usize].kind else {
                let span = tree.exprs[expr as usize].span;
                let text = "coroutine bodies aren't lowered yet".to_owned();
                made.problems.push((span, text));
                continue;
            };
            let itself = typed.exprs[expr as usize].unwrap_or(Ty::ERROR());
            let itself = match data.kind {
                Some(FnKind::Fn) => Ty::reference(itself, false),
                Some(FnKind::FnMut) => Ty::reference(itself, true),
                _ => itself,
            };
            jobs.push(Job {
                source: Source::Closure(id),
                params: closure.params.iter().map(|param| param.0).collect(),
                inputs: [itself].into_iter().chain(data.sig.inputs()).collect(),
                output: data.sig.output(),
                value: closure.body,
                closure: Some(id),
                checks,
            });
        }
        for &anon in &typed.anons {
            let data = solver.types.anons[anon as usize];
            let ty = typed.exprs[data.expr as usize].unwrap_or(Ty::ERROR());
            jobs.push(Job {
                source: Source::Anon(anon),
                params: Vec::new(),
                inputs: Vec::new(),
                output: ty,
                value: data.expr,
                closure: None,
                checks: true,
            });
        }
        let mut index_of_job = 0;
        while index_of_job < jobs.len() {
            let job = &jobs[index_of_job];
            index_of_job += 1;
            let mut builder = Builder {
                index,
                tree,
                typed,
                regions: &regions,
                item,
                krate: solver.types.crate_of(item),
                env,
                checks: job.checks,
                body: Body {
                    source: job.source,
                    vars: Vec::new(),
                    args: job.inputs.len() as u32,
                    blocks: Vec::new(),
                },
                span: tree.exprs[job.value as usize].span,
                at: 0,
                scopes: Vec::new(),
                unwinds: Drops::default(),
                if_then: None,
                breakables: Vec::new(),
                vars: Map::default(),
                guarded: Vec::new(),
                closure: job.closure,
                inline: Vec::new(),
                problems: take(&mut made.problems),
                solver: &mut *solver,
            };
            builder.run(job);
            made.problems = builder.problems;
            made.bodies.push(builder.body);
            for expr in builder.inline {
                let source = Source::Inline(item, expr);
                if jobs.iter().any(|job| job.source == source) {
                    continue;
                }
                jobs.push(Job {
                    source,
                    params: Vec::new(),
                    inputs: Vec::new(),
                    output: adjusted(typed, expr),
                    value: expr,
                    closure: None,
                    checks: true,
                });
            }
        }
        made
    }
}

fn adjusted(typed: &Typed, id: ExprId) -> Ty {
    let last = typed.adjusts.get(&id).and_then(|list| list.last());
    last.map(|adjust| adjust.ty)
        .or(typed.exprs[id as usize])
        .unwrap_or(Ty::ERROR())
}

impl<'t> Builder<'_, '_, 't> {
    fn run(&mut self, job: &Job) {
        self.new_var(job.output);
        for ty in &job.inputs {
            self.new_var(*ty);
        }
        self.at = self.block();
        let result = Place::var(RETURN);
        let first = job.inputs.len() - job.params.len();
        self.breakable(None, result.clone(), None, |this| {
            this.within(Scope::Args, |this| {
                for var in 1..=first as VarId {
                    this.schedule(Some(Scope::Args), var, DropKind::Value);
                }
                for (index, pat) in job.params.iter().enumerate() {
                    let var = (first + index) as VarId + 1;
                    this.schedule(Some(Scope::Args), var, DropKind::Value);
                    if let Some(local) = this.plain_binding(*pat) {
                        let data = &this.tree.locals[local as usize];
                        let made = &mut this.body.vars[var as usize];
                        made.name = Some(data.name);
                        made.mutable = data.mutable;
                        made.span = data.span;
                        this.vars.insert(local, Known { var, guard: None });
                        continue;
                    }
                    this.declare(*pat, false);
                    let spot = this.spot(var);
                    this.irrefutable(*pat, spot);
                }
                let value = this.node(job.value);
                this.into(&result, value);
            });
        });
        self.end(End::Return);
        self.finish_unwinds();
        self.body.prune();
    }

    pub fn problem(&mut self, message: String) {
        self.problems.push((self.span, message));
    }

    pub fn needs_drop(&mut self, ty: Ty) -> bool {
        self.solver.needs_drop(self.env, ty)
    }

    pub fn node(&self, id: ExprId) -> Node {
        Node {
            id,
            steps: match self.typed.adjusts.get(&id) {
                Some(list)
                    if list.first().is_some_and(|first| {
                        first.kind == AdjustKind::Never && first.ty.is_never()
                    }) =>
                {
                    0
                }
                Some(list) => list.len(),
                None => 0,
            },
            wrap: true,
        }
    }

    pub fn adjust(&self, node: Node) -> Adjust {
        self.typed.adjusts[&node.id][node.steps - 1]
    }

    pub fn ty_of(&self, node: Node) -> Ty {
        match node.steps {
            0 => self.typed.exprs[node.id as usize].unwrap_or(Ty::ERROR()),
            _ => self.adjust(node).ty,
        }
    }

    pub fn kind(&self, id: ExprId) -> &'t ExprKind {
        &self.tree.exprs[id as usize].kind
    }

    pub fn scoped<T>(&mut self, node: Node, run: impl FnOnce(&mut Self, Node) -> T) -> T {
        let span = self.tree.exprs[node.id as usize].span;
        let before = replace(&mut self.span, span);
        let made = self.within(Scope::Expr(node.id), |this| {
            run(
                this,
                Node {
                    wrap: false,
                    ..node
                },
            )
        });
        self.span = before;
        made
    }

    pub fn new_var(&mut self, ty: Ty) -> VarId {
        self.body.vars.push(mir::Var {
            ty,
            name: None,
            mutable: true,
            span: self.span,
        });
        self.body.vars.len() as VarId - 1
    }

    pub fn spot(&self, var: VarId) -> Spot {
        Spot {
            base: Base::Var(var),
            parts: Vec::new(),
            ty: self.body.vars[var as usize].ty,
        }
    }

    pub fn deref(&mut self, mut spot: Spot) -> Spot {
        match mir::Part::Deref.after(self.solver, spot.ty) {
            Some(ty) => spot.ty = ty,
            None => {
                let ty = self.solver.types.show(spot.ty, &[]);
                self.problem(format!("{ty} can't be dereferenced"));
                spot.ty = Ty::ERROR();
            }
        }
        spot.parts.push(mir::Part::Deref);
        spot
    }

    pub fn field_ty(&mut self, ty: Ty, variant: u32, index: u32) -> Ty {
        match ty.kind() {
            TyKind::Tuple(types) => types[index as usize].ty(),
            TyKind::Adt(item, args) => {
                let field = self.solver.fields(*item)[variant as usize][index as usize];
                let field = subst(field, args);
                self.solver.normalize_closed(self.env, field)
            }
            _ => Ty::ERROR(),
        }
    }

    pub fn is_enum(&self, ty: Ty) -> bool {
        match ty.kind() {
            TyKind::Adt(item, _) => matches!(self.solver.types.kind(*item), ItemKind::Enum(..)),
            _ => false,
        }
    }

    pub fn local(&mut self, local: LocalId) -> Spot {
        if let Some(known) = self.vars.get(&local) {
            return match known.guard {
                Some(guard) if self.guarded.contains(&local) => {
                    let spot = self.spot(guard);
                    self.deref(spot)
                }
                _ => self.spot(known.var),
            };
        }
        Spot {
            base: Base::Upvar(local),
            parts: Vec::new(),
            ty: self.typed.locals[local as usize].unwrap_or(Ty::ERROR()),
        }
    }

    pub fn resolve(&mut self, spot: &Spot) -> Option<Place> {
        let local = match spot.base {
            Base::Var(var) => {
                return Some(Place {
                    var,
                    parts: spot.parts.clone(),
                });
            }
            Base::Upvar(local) => local,
        };
        let id = self.closure?;
        let captures = self.typed.captures.get(&id)?;
        let (index, used) = captures.iter().enumerate().find_map(|(index, capture)| {
            if capture.local != local {
                return None;
            }
            let mut wanted = capture.parts.iter();
            let mut used = 0;
            let mut next = wanted.next();
            while let Some((part, _)) = next {
                match (part, spot.parts.get(used)?) {
                    (_, mir::Part::Downcast(_)) => {
                        used += 1;
                        continue;
                    }
                    (Captured::Deref, mir::Part::Deref) => {}
                    (Captured::Field(field, _), mir::Part::Field(found, _)) if field == found => {}
                    _ => return None,
                }
                used += 1;
                next = wanted.next();
            }
            Some((index, used))
        })?;
        let mut place = Place::var(1);
        if self.solver.closures[id as usize].kind != Some(FnKind::FnOnce) {
            place.parts.push(mir::Part::Deref);
        }
        let capture = &captures[index];
        let ty = capture.ty();
        place.parts.push(mir::Part::Field(index as u32, ty));
        if capture.hold != super::capture::Hold::Value {
            place.parts.push(mir::Part::Deref);
        }
        place.parts.extend_from_slice(&spot.parts[used..]);
        Some(place)
    }

    pub fn resolved(&mut self, spot: &Spot) -> Place {
        match self.resolve(spot) {
            Some(place) => place,
            None => {
                self.problem("this place isn't captured by the closure".to_owned());
                Place::var(RETURN)
            }
        }
    }

    pub fn captured(&mut self, id: ClosureId) -> Vec<Operand> {
        let captures = self.typed.captures.get(&id).map_or(&[][..], Vec::as_slice);
        let scope = self.top();
        let mut made = Vec::with_capacity(captures.len());
        for capture in captures {
            let mut spot = self.local(capture.local);
            for (part, ty) in &capture.parts {
                match part {
                    Captured::Deref => spot.parts.push(mir::Part::Deref),
                    Captured::Field(field, variant) => {
                        if self.is_enum(spot.ty) {
                            spot.parts.push(mir::Part::Downcast(*variant));
                        }
                        spot.parts.push(mir::Part::Field(*field, *ty));
                    }
                    _ => self.problem("a closure can't capture a part of an array".to_owned()),
                }
                spot.ty = *ty;
            }
            let place = self.resolved(&spot);
            let borrow = match capture.hold {
                super::capture::Hold::Value => {
                    made.push(self.consume(place, spot.ty));
                    continue;
                }
                super::capture::Hold::Shared => Borrow::Shared,
                super::capture::Hold::Unique => Borrow::Unique,
                super::capture::Hold::Mutable => Borrow::Mutable,
            };
            let var = self.new_var(capture.ty());
            self.push(mir::Stmt::Live(var));
            self.schedule(scope, var, DropKind::Storage);
            self.assign(Place::var(var), mir::Value::Ref(borrow, place));
            made.push(Operand::Move(Place::var(var)));
        }
        made
    }

    pub fn consume(&mut self, place: Place, ty: Ty) -> Operand {
        match self.solver.is_copy(self.env, ty) {
            true => Operand::Copy(place),
            false => Operand::Move(place),
        }
    }

    pub fn assign(&mut self, place: Place, value: mir::Value) {
        self.push(mir::Stmt::Assign(place, value));
    }

    pub fn assign_unit(&mut self, place: &Place) {
        let unit = mir::Constant::zero(Ty::UNIT());
        self.assign(place.clone(), mir::Value::Use(Operand::Const(unit)));
    }

    pub fn hold(&mut self, ty: Ty, value: mir::Value) -> Place {
        let place = Place::var(self.new_var(ty));
        self.assign(place.clone(), value);
        place
    }

    pub fn plain_binding(&self, pat: PatId) -> Option<LocalId> {
        match &self.tree.pats[pat as usize].kind {
            PatKind::Bind(_, local, None)
                if !self.typed.peels.contains_key(&pat)
                    && self.typed.modes.get(&pat) == Some(&BindMode::Move) =>
            {
                Some(*local)
            }
            _ => None,
        }
    }

    pub fn bound(&self, pat: PatId, found: &mut Vec<LocalId>) {
        let (lists, one): ([&[PatId]; 2], Option<PatId>) = match &self.tree.pats[pat as usize].kind
        {
            PatKind::Bind(_, local, inner) => {
                found.push(*local);
                ([&[], &[]], *inner)
            }
            PatKind::TupleStruct(_, pats, _) | PatKind::Tuple(pats, _) => ([pats, &[]], None),
            PatKind::Struct(_, fields, _) => {
                fields.iter().for_each(|field| self.bound(field.1, found));
                return;
            }
            PatKind::Or(pats) => ([&pats[..1], &[]], None),
            PatKind::Slice(before, middle, after) => {
                before.iter().for_each(|pat| self.bound(*pat, found));
                ([&[], after], *middle)
            }
            PatKind::Ref(_, inner)
            | PatKind::Box(inner)
            | PatKind::Deref(inner)
            | PatKind::Guard(inner, _) => ([&[], &[]], Some(*inner)),
            _ => return,
        };
        lists[0].iter().for_each(|pat| self.bound(*pat, found));
        one.iter().for_each(|pat| self.bound(*pat, found));
        lists[1].iter().for_each(|pat| self.bound(*pat, found));
    }

    pub fn declare(&mut self, pat: PatId, has_guard: bool) {
        let mut found = Vec::new();
        self.bound(pat, &mut found);
        for local in found {
            let data = &self.tree.locals[local as usize];
            let ty = self.typed.locals[local as usize].unwrap_or(Ty::ERROR());
            let made = mir::Var {
                ty,
                name: Some(data.name),
                mutable: data.mutable,
                span: data.span,
            };
            self.body.vars.push(made);
            let var = self.body.vars.len() as VarId - 1;
            let guard = has_guard.then(|| self.new_var(Ty::reference(ty, false)));
            self.vars.insert(local, Known { var, guard });
        }
    }

    pub fn live(&mut self, local: LocalId, is_guard: bool, schedules: bool) -> VarId {
        let known = self.vars[&local];
        let var = match is_guard {
            true => known.guard.unwrap(),
            false => known.var,
        };
        self.push(mir::Stmt::Live(var));
        if schedules {
            let scope = self.regions.vars[local as usize];
            self.schedule(scope, var, DropKind::Storage);
        }
        var
    }

    pub fn block_into(&mut self, id: ExprId, block: &'t hir::Block, dest: &Place) {
        if block.is_target {
            self.breakable(Some(id), dest.clone(), None, |this| {
                this.statements(id, block, dest);
            });
        } else {
            self.statements(id, block, dest);
        }
    }

    fn statements(&mut self, id: ExprId, block: &'t hir::Block, dest: &Place) {
        let depth = self.depth();
        for (index, stmt) in block.stmts.iter().enumerate() {
            let scope = Scope::Stmt(id, index as u32);
            let stmt = match stmt {
                hir::Stmt::Expr(inner) | hir::Stmt::Semi(inner) => {
                    let node = self.node(*inner);
                    self.within(scope, |this| this.statement(node, scope));
                    continue;
                }
                hir::Stmt::Let(stmt) => stmt,
            };
            if let (Some(init), Some(otherwise)) = (stmt.init, stmt.otherwise) {
                let unused = Place::var(self.new_var(Ty::NEVER()));
                let entry = self.block();
                let before = replace(&mut self.at, entry);
                let node = self.node(otherwise);
                self.into(&unused, node);
                self.end(End::Unreachable);
                self.at = before;
                let outside = self.depth();
                self.open(Scope::Rest(id, index as u32));
                let failure = self.if_then(outside, |this| {
                    this.within(scope, |this| this.fallible_let(stmt.pat, init));
                });
                self.end_at(failure, End::Goto(entry));
                continue;
            }
            self.open(Scope::Rest(id, index as u32));
            self.within(scope, |this| {
                this.declare(stmt.pat, false);
                match stmt.init {
                    Some(init) => this.let_value(stmt.pat, init),
                    None => {
                        let mut found = Vec::new();
                        this.bound(stmt.pat, &mut found);
                        for local in found {
                            let var = this.live(local, false, true);
                            let scope = this.regions.vars[local as usize];
                            this.schedule(scope, var, DropKind::Value);
                        }
                    }
                }
            });
        }
        if let Some(tail) = block.tail {
            let tail = self.node(tail);
            self.into(dest, tail);
        } else if self.typed.exprs[id as usize].is_some_and(Ty::is_unit) {
            self.assign_unit(dest);
        }
        while self.depth() > depth {
            self.close();
        }
    }

    fn let_value(&mut self, pat: PatId, init: ExprId) {
        let init = self.node(init);
        let Some(local) = self.plain_binding(pat) else {
            let spot = self.place(init);
            self.irrefutable(pat, spot);
            return;
        };
        let var = self.live(local, false, true);
        self.into(&Place::var(var), init);
        let scope = self.regions.vars[local as usize];
        self.schedule(scope, var, DropKind::Value);
    }

    fn statement(&mut self, node: Node, scope: Scope) {
        if node.wrap {
            return self.scoped(node, |this, node| this.statement(node, scope));
        }
        if !self.action(node) {
            self.temp(node, Some(scope));
        }
    }

    pub fn action(&mut self, node: Node) -> bool {
        if node.steps > 0 {
            return false;
        }
        match self.kind(node.id) {
            ExprKind::Assign(left, right) => {
                let (left, right) = (self.node(*left), self.node(*right));
                let ty = self.ty_of(left);
                let scope = self.top();
                let value = self.rvalue(right, scope);
                let spot = self.place(left);
                let place = self.resolved(&spot);
                if !self.needs_drop(ty) {
                    self.assign(place, value);
                    return true;
                }
                let (next, cleanup) = (self.block(), self.block());
                self.body.blocks[cleanup as usize].cleanup = true;
                self.end(End::Drop {
                    place: place.clone(),
                    next,
                    unwind: mir::Unwind::To(cleanup),
                });
                self.at = cleanup;
                self.assign(place.clone(), value.clone());
                self.end(End::Resume);
                self.may_unwind(cleanup);
                self.at = next;
                self.assign(place, value);
            }
            ExprKind::AssignOp(op, left, right) if !self.typed.callees.contains_key(&node.id) => {
                let (left, right) = (self.node(*left), self.node(*right));
                let ty = self.ty_of(left);
                let scope = self.top();
                let right_ty = self.ty_of(right);
                let value = self.operand(right, scope);
                let spot = self.place(left);
                let place = self.resolved(&spot);
                let before = Operand::Copy(place.clone());
                let made = self.binary(*op, ty, before, right_ty, value);
                self.assign(place, made);
            }
            ExprKind::Return(value) => self.leave(0, *value),
            ExprKind::Break(target, value) => {
                if let Some(index) = self.target(*target) {
                    self.leave(index, *value);
                }
            }
            ExprKind::Continue(target) => {
                if let Some(index) = self.target(*target) {
                    self.jump(index, true);
                }
            }
            _ => return false,
        }
        true
    }

    fn target(&mut self, target: ExprId) -> Option<usize> {
        let found = self
            .breakables
            .iter()
            .rposition(|open| open.target == Some(target));
        if found.is_none() {
            self.problem("there is no loop or block to leave here".to_owned());
        }
        found
    }

    fn leave(&mut self, index: usize, value: Option<ExprId>) {
        let dest = self.breakables[index].dest.clone();
        match value {
            Some(value) => {
                let node = self.node(value);
                self.into(&dest, node);
            }
            None => self.assign_unit(&dest),
        }
        self.jump(index, false);
    }

    pub fn condition(&mut self, node: Node) {
        if node.wrap {
            return self.scoped(node, |this, node| this.condition(node));
        }
        let has_callee = self.typed.callees.contains_key(&node.id);
        match self.kind(node.id) {
            _ if node.steps > 0 => {}
            ExprKind::Binary(Binary::And, left, right) => {
                let (left, right) = (self.node(*left), self.node(*right));
                self.condition(left);
                return self.condition(right);
            }
            ExprKind::Binary(Binary::Or, left, right) => {
                let (left, right) = (self.node(*left), self.node(*right));
                let mut success = 0;
                self.at = self.if_then(self.depth(), |this| {
                    this.condition(left);
                    success = this.at;
                });
                self.condition(right);
                let join = self.block();
                self.goto(join);
                self.end_at(success, End::Goto(join));
                self.at = join;
                return;
            }
            ExprKind::Unary(Unary::Not, inner) if !has_callee => {
                let inner = self.node(*inner);
                let mut success = 0;
                let failure = self.if_then(self.depth(), |this| {
                    this.condition(inner);
                    success = this.at;
                });
                self.break_else(success);
                self.at = failure;
                return;
            }
            ExprKind::Let(pat, init) => return self.fallible_let(*pat, *init),
            ExprKind::Drop(inner) | ExprKind::Use(inner) => {
                let inner = self.node(*inner);
                return self.condition(inner);
            }
            _ => {}
        }
        let scope = self.top();
        let value = self.operand(node, scope);
        let (yes, no) = (self.block(), self.block());
        self.end(End::Switch {
            value,
            cases: vec![(0, no)],
            otherwise: yes,
        });
        self.break_else(no);
        self.at = yes;
    }

    pub fn item_args(&mut self) -> Args {
        super::ty::strip(self.solver.types.identity(self.item))
    }

    pub fn inline_const(&mut self, id: ExprId) -> mir::Constant {
        self.inline.push(id);
        let args = self.item_args();
        mir::Constant {
            ty: adjusted(self.typed, id),
            kind: Literal::Body(Source::Inline(self.item, id), args),
        }
    }
}
