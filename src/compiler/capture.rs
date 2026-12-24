use super::ast::{BlockKind, ItemKind, Unary};
use super::check::{Adjust, AdjustKind, Checker, ClosureFrame, Expect, Merge, Named, Wanted};
use super::hir::{
    BindMode, Closure, ExprId, ExprKind, LocalId, Operand, PatId, PatKind, Rest, Stmt,
};
use super::infer::Table;
use super::solve::{ClosureData, FnKind, Goal, with_self};
use super::ty::{Abi, Args, ClosureId, FnItem, Sig, Ty, TyKind, strip, subst};
use std::mem::take;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Hold {
    Shared,
    Unique,
    Mutable,
    Value,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Part {
    Deref,
    Field(u32, u32),
    Index,
    Subslice,
}

#[derive(Clone, Debug)]
pub struct Capture {
    pub local: LocalId,
    pub base: Ty,
    pub parts: Vec<(Part, Ty)>,
    pub hold: Hold,
}

#[derive(Clone, Debug)]
struct Place {
    local: Option<LocalId>,
    base: Ty,
    parts: Vec<(Part, Ty)>,
}

impl Place {
    fn value(ty: Ty) -> Self {
        Place {
            local: None,
            base: ty,
            parts: Vec::new(),
        }
    }

    fn ty(&self) -> Ty {
        self.parts.last().map_or(self.base, |part| part.1)
    }

    fn then(&self, part: Part, ty: Ty) -> Self {
        let mut made = self.clone();
        made.parts.push((part, ty));
        made
    }
}

impl Capture {
    pub fn resolve(&mut self, table: &Table) {
        self.base = table.resolve(self.base);
        for part in &mut self.parts {
            part.1 = table.resolve(part.1);
        }
    }

    fn before(&self, index: usize) -> Ty {
        match index {
            0 => self.base,
            _ => self.parts[index - 1].1,
        }
    }

    fn cut(&mut self, count: usize) {
        if self.hold == Hold::Mutable
            && (count..self.parts.len()).any(|index| {
                self.parts[index].0 == Part::Deref
                    && matches!(self.before(index).kind(), TyKind::Ref(_, _, true))
            })
        {
            self.hold = Hold::Unique;
        }
        self.parts.truncate(count);
    }

    pub fn ty(&self) -> Ty {
        let ty = self.before(self.parts.len());
        match self.hold {
            Hold::Value => ty,
            Hold::Shared => Ty::reference(ty, false),
            Hold::Unique | Hold::Mutable => Ty::reference(ty, true),
        }
    }
}

struct Uses<'m> {
    mentions: &'m [LocalId],
    found: Vec<Capture>,
}

type Guess = (Option<Vec<Ty>>, Option<Ty>, Option<FnKind>);

impl<'t> Checker<'_, '_, 't> {
    fn guess_from_goals(&mut self, itself: Ty, goals: Vec<Goal>) -> Guess {
        let lang = &self.solver.lang;
        let (fn_, fn_mut, fn_once) = (lang.fn_, lang.fn_mut, lang.fn_once);
        let output = lang.fn_once_output;
        let mut sig = None;
        let mut kind: Option<FnKind> = None;
        let mut waiting = goals;
        let mut index = 0;
        while index < waiting.len() {
            let goal = waiting[index];
            index += 1;
            match goal {
                Goal::Project(id, args, term) => {
                    if id != output || sig.is_some() {
                        continue;
                    }
                    let inputs = self.resolve(args[1].ty());
                    let result = self.resolve(term.ty());
                    let mut own = false;
                    inputs.walk(&mut |ty| own |= ty == itself);
                    result.walk(&mut |ty| own |= ty == itself);
                    if let TyKind::Tuple(parts) = inputs.kind()
                        && !own
                    {
                        sig = Some((parts.types().collect(), result));
                    }
                }
                Goal::Trait(id, args) => {
                    let found = if id == fn_ {
                        Some(FnKind::Fn)
                    } else if id == fn_mut {
                        Some(FnKind::FnMut)
                    } else if id == fn_once {
                        Some(FnKind::FnOnce)
                    } else {
                        None
                    };
                    if let Some(found) = found {
                        kind = Some(kind.map_or(found, |kind| kind.min(found)));
                        continue;
                    }
                    for goal in self.solver.supers(id).iter() {
                        let goal = subst(*goal, &args);
                        let own = match goal {
                            Goal::Trait(_, args) | Goal::Project(_, args, _) => {
                                self.shallow(args[0].ty()) == itself
                            }
                            Goal::Equal(..) => false,
                        };
                        if own && !waiting.contains(&goal) {
                            waiting.push(goal);
                        }
                    }
                }
                Goal::Equal(..) => {}
            }
        }
        match sig {
            Some((inputs, output)) => (Some(inputs), Some(output), kind),
            None => (None, None, kind),
        }
    }

    fn waiting_on(&self, var: Ty) -> Vec<Goal> {
        let list = self.pending.iter().rev();
        list.filter_map(|item| match item.wanted {
            Wanted::Goal(goal @ (Goal::Trait(_, args) | Goal::Project(_, args, _)))
                if self.shallow(args[0].ty()) == var =>
            {
                Some(goal)
            }
            _ => None,
        })
        .collect()
    }

    fn guess(&mut self, expect: Expect) -> Guess {
        let none = (None, None, None);
        let Some(want) = self.any(expect) else {
            return none;
        };
        let want = self.known(want);
        match want.kind() {
            TyKind::Infer(_) => {
                let goals = self.waiting_on(want);
                self.guess_from_goals(want, goals)
            }
            TyKind::Opaque(id, args) => {
                let goals = self.solver.opaque_bounds(*id);
                let goals = goals.iter().map(|goal| subst(*goal, args)).collect();
                self.guess_from_goals(want, goals)
            }
            TyKind::Dyn(data, _) => {
                let mut goals = Vec::new();
                for (id, args, term) in &data.projections {
                    goals.push(Goal::Project(*id, with_self(want, *args), *term));
                }
                if let Some((id, args)) = data.principal {
                    goals.push(Goal::Trait(id, with_self(want, args)));
                }
                self.guess_from_goals(want, goals)
            }
            TyKind::FnPtr(sig) => (
                Some(sig.inputs().collect()),
                Some(sig.output()),
                Some(FnKind::Fn),
            ),
            _ => none,
        }
    }

    pub fn closure(&mut self, id: ExprId, closure: &'t Closure, expect: Expect) -> Ty {
        let span = self.tree.exprs[id as usize].span;
        if closure.is_async || closure.is_gen {
            self.problem(span, "async closures aren't supported yet");
            return Ty::ERROR();
        }
        let (inputs, output, kind) = self.guess(expect);
        let mut types = Vec::new();
        for (pat, ty) in &closure.params {
            types.push(match ty {
                Some(ty) => self.written(*ty),
                None => self.var(self.tree.pats[*pat as usize].span),
            });
        }
        types.push(match closure.output {
            Some(ty) => self.written(ty),
            None => self.var(self.tree.exprs[closure.body as usize].span),
        });
        if let (Some(mut wanted), Some(output)) = (inputs, output) {
            if wanted.len() + 1 != types.len() {
                let message = format!(
                    "this closure takes {} arguments, {} are needed",
                    types.len() - 1,
                    wanted.len()
                );
                self.problem(span, message);
            } else {
                wanted.push(output);
                let fine = self.attempt(|this| {
                    types
                        .iter()
                        .zip(&wanted)
                        .all(|(ty, want)| this.unify(*want, *ty))
                        .then_some(())
                });
                if fine.is_none() {
                    self.problem(span, "this closure doesn't have the needed signature");
                }
            }
        }
        let output = *types.last().unwrap();
        let made = self.solver.closures.len() as ClosureId;
        self.solver.closures.push(ClosureData {
            owner: self.owner,
            sig: Sig {
                types: Args::of_types(types.iter().copied()),
                is_unsafe: false,
                variadic: false,
                abi: Abi::Rust,
            },
            kind,
            captures: None,
            resume: Ty::UNIT(),
            yields: Ty::UNIT(),
        });
        let args = strip(self.solver.types.identity(self.owner));
        self.frames.push(ClosureFrame {
            mentions: Vec::new(),
        });
        for ((pat, _), ty) in closure.params.iter().zip(&types) {
            self.pat_top(*pat, *ty, true);
            let span = self.tree.pats[*pat as usize].span;
            self.sized.push((*ty, span));
        }
        self.nested(|this| {
            this.returns = Some(Merge::new(output));
            let ty = this.expr(closure.body, Expect::Has(output));
            let mut merge = this.returns.take().unwrap();
            this.merge(&mut merge, closure.body, ty);
            let ty = merge.complete();
            this.same(span, output, ty);
        });
        self.finish_frame(id, made);
        Ty::new(TyKind::Closure(made, args))
    }

    fn finish_frame(&mut self, id: ExprId, made: ClosureId) {
        let frame = self.frames.pop().unwrap();
        self.mentioned.insert(made, frame.mentions);
        self.typed.closures.insert(id, made);
        self.closures.push((id, made));
    }

    pub fn coroutine(&mut self, id: ExprId, kind: &BlockKind, body: ExprId, expect: Expect) -> Ty {
        let span = self.tree.exprs[id as usize].span;
        let mut output = None;
        if let Some(want) = self.any(expect) {
            let want = self.known(want);
            let goals = match want.kind() {
                TyKind::Infer(_) => self.waiting_on(want),
                TyKind::Opaque(id, args) => {
                    let goals = self.solver.opaque_bounds(*id);
                    goals.iter().map(|goal| subst(*goal, args)).collect()
                }
                _ => Vec::new(),
            };
            let wanted = self.solver.lang.future_output;
            output = goals.iter().find_map(|goal| match goal {
                Goal::Project(id, _, term) if *id == wanted => Some(term.ty()),
                _ => None,
            });
        }
        let is_async = matches!(kind, BlockKind::Async { .. });
        let output = match output {
            Some(output) => output,
            None => self.var(span),
        };
        let yields = if is_async { Ty::UNIT() } else { self.var(span) };
        let made = self.solver.closures.len() as ClosureId;
        self.solver.closures.push(ClosureData {
            owner: self.owner,
            sig: Sig {
                types: Args::of_types([output]),
                is_unsafe: false,
                variadic: false,
                abi: Abi::Rust,
            },
            kind: Some(FnKind::FnOnce),
            captures: None,
            resume: Ty::UNIT(),
            yields,
        });
        let args = strip(self.solver.types.identity(self.owner));
        self.frames.push(ClosureFrame {
            mentions: Vec::new(),
        });
        self.coroutines.push((Ty::UNIT(), yields));
        self.nested(|this| {
            this.returns = Some(Merge::new(output));
            let ty = this.expr(body, Expect::Has(output));
            let mut merge = this.returns.take().unwrap();
            this.merge(&mut merge, body, ty);
            let ty = merge.complete();
            this.same(span, output, ty);
        });
        self.coroutines.pop();
        self.finish_frame(id, made);
        Ty::new(TyKind::Coroutine(made, args))
    }

    pub fn analyze_closures(&mut self) {
        let list = self.closures.clone();
        for (id, closure) in list {
            let (body, moves) = match &self.tree.exprs[id as usize].kind {
                ExprKind::Closure(data) => (data.body, data.moves),
                ExprKind::Coroutine(kind, body) => {
                    let moves = matches!(
                        kind,
                        BlockKind::Async { moves: true } | BlockKind::Gen { moves: true, .. }
                    );
                    (*body, moves)
                }
                _ => unreachable!(),
            };
            self.analyze(id, closure, body, moves);
        }
    }

    fn analyze(&mut self, id: ExprId, closure: ClosureId, body: ExprId, moves: bool) {
        let mentions = self.mentioned[&closure].clone();
        let mut uses = Uses {
            mentions: &mentions,
            found: Vec::new(),
        };
        if let ExprKind::Closure(data) = &self.tree.exprs[id as usize].kind {
            for (pat, _) in &data.params {
                let place = Place::value(self.pat_type(*pat));
                self.walk_pat(&mut uses, &place, *pat);
            }
        }
        self.consume(&mut uses, body);
        let mut kind = FnKind::Fn;
        let mut list = Vec::new();
        for mut capture in uses.found {
            self.limit(&mut capture);
            kind = kind.max(match capture.hold {
                Hold::Shared => FnKind::Fn,
                Hold::Unique | Hold::Mutable => FnKind::FnMut,
                Hold::Value => FnKind::FnOnce,
            });
            let first = capture.parts.iter().position(|part| part.0 == Part::Deref);
            if moves || capture.hold == Hold::Value {
                if let Some(first) = first {
                    capture.cut(first);
                }
                capture.hold = Hold::Value;
            }
            if capture.hold == Hold::Value {
                let drop = self.solver.lang.drop;
                let cut = (0..capture.parts.len()).find(|index| {
                    let ty = capture.before(*index);
                    matches!(ty.kind(), TyKind::Adt(..)) && self.has_trait(drop, ty)
                });
                if let Some(cut) = cut
                    && !self.has_trait(self.solver.lang.copy, capture.before(capture.parts.len()))
                {
                    capture.cut(cut);
                }
            }
            list.push(capture);
        }
        let krate = self.solver.types.crate_of(self.owner);
        let mark = self.tree.exprs[id as usize].span.mark;
        if self.solver.types.session.edition_at(mark, krate) < 2021 {
            for local in &mentions {
                list.push(Capture {
                    local: *local,
                    base: self.resolve(self.typed.locals[*local as usize].unwrap()),
                    parts: Vec::new(),
                    hold: if moves { Hold::Value } else { Hold::Shared },
                });
            }
        }
        let captures = combine(list);
        let types = captures.iter().map(Capture::ty).collect();
        let data = &mut self.solver.closures[closure as usize];
        data.captures = Some(types);
        data.kind.get_or_insert(kind);
        self.typed.captures.insert(closure, captures);
        self.wake();
        for call in take(&mut self.calls) {
            if !matches!(call.closure.kind(), TyKind::Closure(id, _) if *id == closure) {
                self.calls.push(call);
                continue;
            }
            let span = self.tree.exprs[call.id as usize].span;
            let sig = self.solver.callable(call.closure).unwrap();
            let inputs = Ty::tuple(sig.inputs());
            let mut steps = call.steps;
            for (name, borrow) in [
                ("fn", Some(false)),
                ("fn_mut", Some(true)),
                ("fn_once", None),
            ] {
                let Some((method, args, _)) = self.operator(name, call.closure, &[inputs], span)
                else {
                    continue;
                };
                if let Some(mutable) = borrow {
                    steps.push(Adjust {
                        kind: AdjustKind::Ref(mutable),
                        ty: Ty::reference(call.closure, mutable),
                    });
                }
                self.adjust(call.callee, take(&mut steps));
                self.write_callee(call.id, method, args);
                break;
            }
        }
    }

    fn limit(&mut self, capture: &mut Capture) {
        for index in 0..capture.parts.len() {
            let before = capture.before(index);
            let is_union = matches!(before.kind(), TyKind::Adt(item, _)
                if matches!(self.solver.types.kind(*item), ItemKind::Union(..)));
            if is_union
                || matches!(before.kind(), TyKind::Ptr(..))
                || matches!(capture.parts[index].0, Part::Index | Part::Subslice)
            {
                capture.cut(index);
                break;
            }
        }
        let last = capture.parts.iter().rposition(|part| part.0 == Part::Deref);
        if let Some(last) = last
            && matches!(capture.before(last).kind(), TyKind::Ref(_, _, false))
        {
            capture.cut(last + 1);
        }
    }

    fn pat_type(&self, id: PatId) -> Ty {
        let ty = match self.typed.peels.get(&id).and_then(|list| list.first()) {
            Some(ty) => *ty,
            None => self.typed.pats[id as usize].unwrap_or(Ty::ERROR()),
        };
        self.resolve(ty)
    }

    fn use_place(&mut self, uses: &mut Uses, place: &Place, hold: Hold) {
        let Some(local) = place.local else {
            return;
        };
        if !uses.mentions.contains(&local) {
            return;
        }
        let mut capture = Capture {
            local,
            base: place.base,
            parts: place.parts.clone(),
            hold,
        };
        if hold != Hold::Value {
            let packed = (0..capture.parts.len()).find(|index| {
                matches!(capture.parts[*index].0, Part::Field(..))
                    && matches!(capture.before(*index).kind(), TyKind::Adt(item, _)
                        if self.is_packed(*item))
            });
            if let Some(packed) = packed {
                capture.cut(packed);
            }
            let raw = (0..capture.parts.len()).any(|index| {
                capture.parts[index].0 == Part::Deref
                    && matches!(capture.before(index).kind(), TyKind::Ptr(..))
            });
            if raw {
                capture.hold = Hold::Shared;
            }
        }
        uses.found.push(capture);
    }

    fn is_packed(&self, item: super::resolve::ItemId) -> bool {
        let types = &self.solver.types;
        types
            .attribute_words(item, "repr")
            .iter()
            .any(|word| types.session.interner.text(*word) == "packed")
    }

    fn take_place(&mut self, uses: &mut Uses, place: &Place) {
        if place.local.is_none() {
            return;
        }
        let copies = self.has_trait(self.solver.lang.copy, place.ty());
        let hold = if copies { Hold::Shared } else { Hold::Value };
        self.use_place(uses, place, hold);
    }

    fn steps(&self, id: ExprId) -> Vec<Adjust> {
        self.typed.adjusts.get(&id).cloned().unwrap_or_default()
    }

    fn place(&mut self, id: ExprId) -> Place {
        let mut place = self.bare_place(id);
        for step in self.steps(id) {
            place = self.stepped(place, step);
        }
        place
    }

    fn stepped(&mut self, place: Place, step: Adjust) -> Place {
        let ty = self.resolve(step.ty);
        match step.kind {
            AdjustKind::Deref => place.then(Part::Deref, ty),
            _ => Place::value(ty),
        }
    }

    fn bare_place(&mut self, id: ExprId) -> Place {
        let ty = self.resolve(self.typed.exprs[id as usize].unwrap_or(Ty::ERROR()));
        match &self.tree.exprs[id as usize].kind {
            ExprKind::Path(_) => match self.typed.values.get(&id) {
                Some((Named::Local(local), _)) => Place {
                    local: Some(*local),
                    base: ty,
                    parts: Vec::new(),
                },
                _ => Place::value(ty),
            },
            ExprKind::Field(base, _) => {
                let field = self.typed.fields.get(&id).map_or(0, |list| list[0]);
                self.place(*base).then(Part::Field(field, 0), ty)
            }
            ExprKind::Index(base, _) if !self.typed.callees.contains_key(&id) => {
                self.place(*base).then(Part::Index, ty)
            }
            ExprKind::Unary(Unary::Deref, base) if !self.typed.callees.contains_key(&id) => {
                self.place(*base).then(Part::Deref, ty)
            }
            _ => Place::value(ty),
        }
    }

    fn consume(&mut self, uses: &mut Uses, id: ExprId) {
        let place = self.place(id);
        self.take_place(uses, &place);
        self.walk(uses, id);
    }

    fn borrow(&mut self, uses: &mut Uses, id: ExprId, mutable: bool) {
        let place = self.place(id);
        let hold = if mutable { Hold::Mutable } else { Hold::Shared };
        self.use_place(uses, &place, hold);
        self.walk(uses, id);
    }

    fn walk(&mut self, uses: &mut Uses, id: ExprId) {
        let mut place = self.bare_place(id);
        for step in self.steps(id) {
            match step.kind {
                AdjustKind::Deref => {}
                AdjustKind::Overloaded(mutable)
                | AdjustKind::Ref(mutable)
                | AdjustKind::Raw(mutable) => {
                    let hold = if mutable { Hold::Mutable } else { Hold::Shared };
                    self.use_place(uses, &place, hold);
                }
                _ => self.take_place(uses, &place),
            }
            place = self.stepped(place, step);
        }
        let tree = self.tree;
        match &tree.exprs[id as usize].kind {
            ExprKind::Lit(_)
            | ExprKind::Path(_)
            | ExprKind::Continue(_)
            | ExprKind::Const(_)
            | ExprKind::Offset(..)
            | ExprKind::Infer
            | ExprKind::Error => {}
            ExprKind::Unary(Unary::Deref, base) | ExprKind::Field(base, _) => {
                self.walk(uses, *base);
            }
            ExprKind::Index(base, value) => {
                self.walk(uses, *base);
                self.consume(uses, *value);
            }
            ExprKind::Call(callee, args) | ExprKind::Method(callee, _, args) => {
                self.consume(uses, *callee);
                for arg in args {
                    self.consume(uses, *arg);
                }
            }
            ExprKind::Struct(_, fields, rest) => {
                for (_, value) in fields {
                    self.consume(uses, *value);
                }
                if let Rest::Base(base) = rest {
                    let place = self.place(*base);
                    let given = self.typed.fields.get(&id).cloned().unwrap_or_default();
                    if let TyKind::Adt(item, args) = place.ty().kind() {
                        let count = self.fields_of(*item, 0).len() as u32;
                        for index in (0..count).filter(|index| !given.contains(index)) {
                            let span = tree.exprs[id as usize].span;
                            let ty = self.field_type(*item, 0, index, *args, span);
                            let ty = self.resolve(ty);
                            self.take_place(uses, &place.then(Part::Field(index, 0), ty));
                        }
                    }
                    self.walk(uses, *base);
                }
            }
            ExprKind::Tuple(values) | ExprKind::Array(values) => {
                for value in values {
                    self.consume(uses, *value);
                }
            }
            ExprKind::If(cond, then, otherwise) => {
                self.consume(uses, *cond);
                self.consume(uses, *then);
                if let Some(otherwise) = otherwise {
                    self.consume(uses, *otherwise);
                }
            }
            ExprKind::Let(pat, value) => {
                self.walk(uses, *value);
                let place = self.place(*value);
                self.walk_pat(uses, &place, *pat);
            }
            ExprKind::Match(value, arms, _) => {
                self.walk(uses, *value);
                let place = self.place(*value);
                for arm in arms {
                    self.walk_pat(uses, &place, arm.pat);
                    if let Some(guard) = arm.guard {
                        self.consume(uses, guard);
                    }
                    if let Some(body) = arm.body {
                        self.consume(uses, body);
                    }
                }
            }
            ExprKind::Ref(mutable, value) | ExprKind::RawRef(mutable, value) => {
                self.borrow(uses, *value, *mutable);
            }
            ExprKind::Assign(left, right) => {
                self.borrow(uses, *left, true);
                self.consume(uses, *right);
            }
            ExprKind::AssignOp(_, left, right) | ExprKind::Binary(_, left, right) => {
                self.consume(uses, *left);
                self.consume(uses, *right);
            }
            ExprKind::Unary(_, value)
            | ExprKind::Cast(value, _)
            | ExprKind::Ascribe(value, _)
            | ExprKind::Repeat(value, _)
            | ExprKind::Become(value)
            | ExprKind::Await(value)
            | ExprKind::Use(value)
            | ExprKind::Drop(value)
            | ExprKind::WrapBinder(value, _)
            | ExprKind::UnwrapBinder(value, _)
            | ExprKind::Loop(value, _) => self.consume(uses, *value),
            ExprKind::Return(value) | ExprKind::Break(_, value) | ExprKind::Yield(value) => {
                if let Some(value) = value {
                    self.consume(uses, *value);
                }
            }
            ExprKind::Block(block) => {
                for stmt in &block.stmts {
                    match stmt {
                        Stmt::Let(stmt) => {
                            if let Some(init) = stmt.init {
                                self.walk(uses, init);
                                let place = self.place(init);
                                self.walk_pat(uses, &place, stmt.pat);
                            }
                            if let Some(otherwise) = stmt.otherwise {
                                self.consume(uses, otherwise);
                            }
                        }
                        Stmt::Expr(value) | Stmt::Semi(value) => self.consume(uses, *value),
                    }
                }
                if let Some(tail) = block.tail {
                    self.consume(uses, tail);
                }
            }
            ExprKind::Asm(asm) => {
                for (_, operand) in &asm.operands {
                    match operand {
                        Operand::In(_, value) | Operand::Label(value) => {
                            self.consume(uses, *value);
                        }
                        Operand::InOut(_, _, value) | Operand::Out(_, _, Some(value)) => {
                            self.borrow(uses, *value, true);
                        }
                        Operand::Split(_, _, value, output) => {
                            self.consume(uses, *value);
                            if let Some(output) = output {
                                self.borrow(uses, *output, true);
                            }
                        }
                        Operand::Out(..) | Operand::Const(_) | Operand::Sym(_) => {}
                    }
                }
            }
            ExprKind::Closure(_) | ExprKind::Coroutine(..) => {
                let Some(closure) = self.typed.closures.get(&id) else {
                    return;
                };
                let captures = self.typed.captures.get(closure).cloned();
                for capture in captures.into_iter().flatten() {
                    let place = Place {
                        local: Some(capture.local),
                        base: capture.base,
                        parts: capture.parts,
                    };
                    match capture.hold {
                        Hold::Value => self.take_place(uses, &place),
                        hold => self.use_place(uses, &place, hold),
                    }
                }
            }
        }
    }

    fn walk_pat(&mut self, uses: &mut Uses, place: &Place, id: PatId) {
        let tree = self.tree;
        let mut place = place.clone();
        for ty in self.typed.peels.get(&id).cloned().unwrap_or_default() {
            if let TyKind::Ref(_, inner, _) = self.resolve(ty).kind() {
                place = place.then(Part::Deref, *inner);
            }
        }
        let ty = place.ty();
        let several = matches!(ty.kind(), TyKind::Adt(item, _)
            if matches!(self.solver.types.kind(*item),
                ItemKind::Enum(_, variants) if variants.len() > 1));
        match &tree.pats[id as usize].kind {
            PatKind::Wild | PatKind::Never | PatKind::Rest | PatKind::Error => {}
            PatKind::Bind(_, _, inner) => {
                match self.typed.modes.get(&id) {
                    Some(BindMode::Ref) => self.use_place(uses, &place, Hold::Shared),
                    Some(BindMode::RefMut) => self.use_place(uses, &place, Hold::Mutable),
                    _ => self.take_place(uses, &place),
                }
                if let Some(inner) = inner {
                    self.walk_pat(uses, &place, *inner);
                }
            }
            PatKind::Value(_) | PatKind::Range(..) => self.use_place(uses, &place, Hold::Shared),
            PatKind::Path(_) => {
                let is_const = matches!(self.typed.pat_values.get(&id), Some((Named::Const(_), _)));
                if is_const || several {
                    self.use_place(uses, &place, Hold::Shared);
                }
            }
            PatKind::TupleStruct(_, pats, rest) => {
                if several {
                    self.use_place(uses, &place, Hold::Shared);
                }
                let (Some((Named::Ctor(ctor), _)), TyKind::Adt(item, args)) =
                    (self.typed.pat_values.get(&id).copied(), ty.kind())
                else {
                    return;
                };
                let variant = match ctor {
                    FnItem::Variant(_, variant) => variant,
                    _ => 0,
                };
                let count = self.fields_of(*item, variant).len();
                for (index, pat) in pats.iter().enumerate() {
                    let field = super::pattern::place(index, pats.len(), count, *rest) as u32;
                    self.walk_field(uses, &place, (*item, variant, *args), field, *pat);
                }
            }
            PatKind::Struct(_, fields, _) => {
                if several {
                    self.use_place(uses, &place, Hold::Shared);
                }
                let (Some((Named::Ctor(ctor), _)), TyKind::Adt(item, args)) =
                    (self.typed.pat_values.get(&id).copied(), ty.kind())
                else {
                    return;
                };
                let variant = match ctor {
                    FnItem::Variant(_, variant) => variant,
                    _ => 0,
                };
                let indexes = self.typed.pat_fields.get(&id).cloned().unwrap_or_default();
                for ((_, pat), field) in fields.iter().zip(indexes) {
                    self.walk_field(uses, &place, (*item, variant, *args), field, *pat);
                }
            }
            PatKind::Tuple(pats, rest) => {
                let TyKind::Tuple(parts) = ty.kind() else {
                    return;
                };
                for (index, pat) in pats.iter().enumerate() {
                    let field = super::pattern::place(index, pats.len(), parts.len(), *rest);
                    let ty = self.resolve(parts[field].ty());
                    let place = place.then(Part::Field(field as u32, 0), ty);
                    self.walk_pat(uses, &place, *pat);
                }
            }
            PatKind::Slice(before, middle, after) => {
                let (TyKind::Slice(element) | TyKind::Array(element, _)) = ty.kind() else {
                    return;
                };
                if let TyKind::Slice(_) = ty.kind()
                    && !(before.is_empty() && after.is_empty() && middle.is_some())
                {
                    self.use_place(uses, &place, Hold::Shared);
                }
                for pat in before.iter().chain(after) {
                    self.walk_pat(uses, &place.then(Part::Index, *element), *pat);
                }
                if let Some(middle) = middle {
                    let ty = self.pat_type(*middle);
                    self.walk_pat(uses, &place.then(Part::Subslice, ty), *middle);
                }
            }
            PatKind::Ref(_, inner) | PatKind::Box(inner) => {
                let ty = self.pat_type(*inner);
                self.walk_pat(uses, &place.then(Part::Deref, ty), *inner);
            }
            PatKind::Deref(inner) => {
                let mutable = self.explicit_ref(*inner) == Some(true);
                let hold = if mutable { Hold::Mutable } else { Hold::Shared };
                self.use_place(uses, &place, hold);
                let ty = self.pat_type(*inner);
                self.walk_pat(uses, &Place::value(ty), *inner);
            }
            PatKind::Or(pats) => {
                for pat in pats {
                    self.walk_pat(uses, &place, *pat);
                }
            }
            PatKind::Guard(inner, cond) => {
                self.walk_pat(uses, &place, *inner);
                self.consume(uses, *cond);
            }
        }
    }

    fn walk_field(
        &mut self,
        uses: &mut Uses,
        place: &Place,
        (item, variant, args): (super::resolve::ItemId, u32, Args),
        field: u32,
        pat: PatId,
    ) {
        let span = self.tree.pats[pat as usize].span;
        let ty = self.field_type(item, variant, field, args, span);
        let ty = self.resolve(ty);
        self.walk_pat(uses, &place.then(Part::Field(field, variant), ty), pat);
    }
}

fn combine(list: Vec<Capture>) -> Vec<Capture> {
    let mut order = Vec::new();
    for capture in &list {
        if !order.contains(&capture.local) {
            order.push(capture.local);
        }
    }
    let mut made = Vec::new();
    for local in order {
        let mut kept: Vec<Capture> = Vec::new();
        for capture in list.iter().filter(|capture| capture.local == local) {
            let mut capture = capture.clone();
            let mut covered = false;
            let mut rest = Vec::new();
            for mut known in take(&mut kept) {
                let common = known.parts.len().min(capture.parts.len());
                let related = known.parts[..common]
                    .iter()
                    .zip(&capture.parts[..common])
                    .all(|(left, right)| left.0 == right.0);
                if !related || covered {
                    rest.push(known);
                } else if known.parts.len() > capture.parts.len() {
                    known.cut(common);
                    capture.hold = capture.hold.max(known.hold);
                } else {
                    capture.cut(common);
                    known.hold = known.hold.max(capture.hold);
                    covered = true;
                    rest.push(known);
                }
            }
            if !covered {
                rest.push(capture);
            }
            kept = rest;
        }
        kept.sort_by(|left, right| {
            let parts = |capture: &Capture| -> Vec<Part> {
                capture.parts.iter().map(|part| part.0).collect()
            };
            parts(left).cmp(&parts(right))
        });
        made.extend(kept);
    }
    made
}
