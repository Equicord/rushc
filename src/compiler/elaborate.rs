use super::ast::ItemKind;
use super::hir::Span;
use super::mir::{
    AsmOperand, Block, BlockId, Body, Borrow, Call, Constant, End, OneOp, Op, Operand, Part, Place,
    RETURN, Source, Stmt, Unwind, Value, Var, VarId, fn_constant,
};
use super::moves::{Moves, PathId, State};
use super::resolve::ItemId;
use super::solve::{EnvId, Solver};
use super::ty::{Args, Ty, TyKind, subst};

struct Elaborator<'a, 's> {
    solver: &'a mut Solver<'s>,
    env: EnvId,
    body: &'a mut Body,
    moves: Moves,
    state: State,
    flags: Vec<Option<VarId>>,
    resume: Option<BlockId>,
    span: Span,
}

type Spot = (Place, Option<PathId>);

pub fn drops(solver: &mut Solver, env: EnvId, body: &mut Body) {
    let mut wanted = vec![false; body.vars.len()];
    for block in &body.blocks {
        if let End::Drop { place, .. } = &block.end {
            wanted[place.var as usize] = true;
        }
    }
    if !wanted.contains(&true) {
        return;
    }
    let moves = Moves::gather(solver, body, &wanted, &mut |solver, ty| {
        solver.needs_drop(env, ty)
    });
    let entries = moves.flow(solver, body);
    let mut flags = vec![None; moves.paths.len()];
    let mut found = Vec::new();
    for (index, entry) in entries.into_iter().enumerate() {
        let block = &body.blocks[index];
        let (Some(mut state), End::Drop { place, .. }) = (entry, &block.end) else {
            continue;
        };
        let Some(path) = moves.exact(solver, &body.vars, place) else {
            continue;
        };
        for (stmt, _) in &block.stmts {
            moves.stmt(solver, &body.vars, stmt, &mut |path, present| {
                state.set(moves.tree(path), present)
            });
        }
        for child in moves.tree(path) {
            if state.init(child) && state.gone(child) && flags[child as usize].is_none() {
                flags[child as usize] = Some(body.vars.len() as VarId);
                body.vars.push(Var {
                    ty: Ty::BOOL(),
                    name: None,
                    mutable: true,
                    span: block.span,
                });
            }
        }
        found.push((index, path, state));
    }
    let span = body.vars[RETURN as usize].span;
    let mut elaborator = Elaborator {
        state: State::new(moves.paths.len()),
        solver,
        env,
        body,
        moves,
        flags,
        resume: None,
        span,
    };
    if elaborator.flags.iter().any(Option::is_some) {
        elaborator.track();
    }
    for (index, path, state) in found {
        elaborator.state = state;
        let block = &mut elaborator.body.blocks[index];
        elaborator.span = block.span;
        let end = std::mem::replace(&mut block.end, End::Open);
        let End::Drop {
            place,
            next,
            unwind,
        } = end
        else {
            unreachable!()
        };
        let unwind = (!block.cleanup).then_some(unwind);
        let entry = elaborator.whole(&place, path, next, unwind);
        elaborator.body.blocks[index].end = End::Goto(entry);
    }
    body.prune();
}

pub fn glue(solver: &mut Solver, ty: Ty, span: Span) -> Body {
    let vars = [Ty::UNIT(), Ty::pointer(ty, true)].map(|ty| Var {
        ty,
        name: None,
        mutable: true,
        span,
    });
    let mut body = Body {
        source: Source::Drop(ty),
        vars: vars.to_vec(),
        args: 1,
        blocks: Vec::new(),
    };
    let entry = body.new_block(span);
    let done = body.new_block(span);
    body.blocks[done as usize].end = End::Return;
    let mut elaborator = Elaborator {
        solver,
        env: 0,
        body: &mut body,
        moves: Moves::default(),
        state: State::new(0),
        flags: Vec::new(),
        resume: None,
        span,
    };
    let place = Place::var(1).with(Part::Deref);
    let first = elaborator.open(&place, None, done, Some(Unwind::Continue));
    body.blocks[entry as usize].end = End::Goto(first);
    body.prune();
    body
}

impl Elaborator<'_, '_> {
    fn track(&mut self) {
        for index in 0..self.body.blocks.len() {
            let block = &mut self.body.blocks[index];
            let (span, cleanup) = (block.span, block.cleanup);
            let old = std::mem::take(&mut block.stmts);
            let mut end = std::mem::replace(&mut block.end, End::Open);
            let mut stmts = Vec::with_capacity(old.len());
            let vars = &self.body.vars;
            let mark = |path: PathId, present: bool, stmts: &mut Vec<(Stmt, Span)>| {
                for child in self.moves.tree(path) {
                    if let Some(flag) = self.flags[child as usize] {
                        stmts.push((set(flag, present), span));
                    }
                }
            };
            if index == 0 {
                for flag in self.flags.iter().flatten() {
                    stmts.push((set(*flag, false), span));
                }
                for arg in 1..=self.body.args {
                    if let Some(path) = self.moves.root(arg) {
                        mark(path, true, &mut stmts);
                    }
                }
            }
            let mut marks = Vec::new();
            for (stmt, span) in old {
                let visit = &mut |path, present| mark(path, present, &mut marks);
                self.moves.stmt(self.solver, vars, &stmt, visit);
                stmts.push((stmt, span));
                stmts.append(&mut marks);
            }
            let visit = &mut |path, present| mark(path, present, &mut stmts);
            self.moves.end(self.solver, vars, &end, visit);
            let visit = &mut |path, present| mark(path, present, &mut marks);
            self.moves.made(self.solver, vars, &end, visit);
            if !marks.is_empty() {
                let mut wrap = |next: &mut BlockId| {
                    self.body.blocks.push(Block {
                        stmts: marks.clone(),
                        end: End::Goto(*next),
                        span,
                        cleanup,
                    });
                    *next = self.body.blocks.len() as BlockId - 1;
                };
                if let End::Call(call) = &mut end {
                    call.next.iter_mut().for_each(&mut wrap);
                } else if let End::Asm(asm) = &mut end {
                    asm.next.iter_mut().for_each(&mut wrap);
                    for operand in &mut asm.operands {
                        if let AsmOperand::Label(block) = &mut operand.1 {
                            wrap(block);
                        }
                    }
                }
            }
            self.body.blocks[index].stmts = stmts;
            self.body.blocks[index].end = end;
        }
    }

    fn block(&mut self, unwind: Option<Unwind>, stmts: Vec<Stmt>, end: End) -> BlockId {
        self.body.blocks.push(Block {
            stmts: stmts.into_iter().map(|stmt| (stmt, self.span)).collect(),
            end,
            span: self.span,
            cleanup: unwind.is_none(),
        });
        self.body.blocks.len() as BlockId - 1
    }

    fn var(&mut self, ty: Ty) -> Place {
        self.body.vars.push(Var {
            ty,
            name: None,
            mutable: true,
            span: self.span,
        });
        Place::var(self.body.vars.len() as VarId - 1)
    }

    fn pad(&mut self, unwind: Option<Unwind>) -> Option<BlockId> {
        match unwind? {
            Unwind::To(block) => Some(block),
            Unwind::Terminate => None,
            Unwind::Continue => {
                if self.resume.is_none() {
                    self.resume = Some(self.block(None, Vec::new(), End::Resume));
                }
                self.resume
            }
        }
    }

    fn whole(
        &mut self,
        place: &Place,
        path: PathId,
        next: BlockId,
        unwind: Option<Unwind>,
    ) -> BlockId {
        let tree = self.moves.tree(path);
        if !self.moves.held(&self.state, path) {
            return next;
        }
        let entry = match tree.len() > 1 && tree.clone().any(|path| self.state.gone(path)) {
            true => self.open(place, Some(path), next, unwind),
            false => self.drop(place, Vec::new(), next, unwind),
        };
        if entry == next || !self.state.gone(path) {
            return entry;
        }
        let end = End::Switch {
            value: Operand::Copy(Place::var(self.flags[path as usize].unwrap())),
            cases: vec![(0, next)],
            otherwise: entry,
        };
        self.block(unwind, Vec::new(), end)
    }

    fn drop(
        &mut self,
        place: &Place,
        stmts: Vec<Stmt>,
        next: BlockId,
        unwind: Option<Unwind>,
    ) -> BlockId {
        let end = End::Drop {
            place: place.clone(),
            next,
            unwind: unwind.unwrap_or(Unwind::Terminate),
        };
        self.block(unwind, stmts, end)
    }

    fn ladder(
        &mut self,
        spots: &[Spot],
        next: BlockId,
        unwind: Option<Unwind>,
    ) -> (BlockId, Option<Unwind>) {
        let mut below = (next, unwind);
        for (place, path) in spots.iter().rev() {
            let mut entries = [Some((below.0, below.1)), None];
            if let Some(pad) = self.pad(below.1) {
                entries[1] = Some((pad, None));
            }
            let made = entries.map(|entry| {
                let (next, unwind) = entry?;
                Some(match path {
                    Some(path) => self.whole(place, *path, next, unwind),
                    None => self.drop(place, Vec::new(), next, unwind),
                })
            });
            below.0 = made[0].unwrap();
            below.1 = made[1].map_or(below.1, |pad| Some(Unwind::To(pad)));
        }
        below
    }

    fn spots(&mut self, base: &Place, path: Option<PathId>, tys: &[Ty]) -> Vec<Spot> {
        let mut spots = Vec::new();
        for (index, ty) in tys.iter().enumerate() {
            let ty = self.solver.normalize_closed(self.env, *ty);
            let part = Part::Field(index as u32, ty);
            let child = path.and_then(|path| self.moves.child(path, &part));
            if child.is_some() || self.solver.needs_drop(self.env, ty) {
                spots.push((base.clone().with(part), child));
            }
        }
        spots
    }

    fn open(
        &mut self,
        place: &Place,
        path: Option<PathId>,
        next: BlockId,
        unwind: Option<Unwind>,
    ) -> BlockId {
        let ty = place
            .ty(self.solver, &self.body.vars)
            .unwrap_or(Ty::ERROR());
        let ty = self.solver.normalize_closed(self.env, ty);
        let tys: Vec<Ty> = match ty.kind() {
            TyKind::Tuple(args) => args.types().collect(),
            TyKind::Closure(id, args) | TyKind::Coroutine(id, args) => {
                let captures = self.solver.closures[*id as usize].captures.clone();
                let captures = captures.into_iter().flatten();
                captures.map(|ty| subst(ty, args)).collect()
            }
            TyKind::Adt(item, args) => return self.adt(place, path, *item, *args, next, unwind),
            TyKind::Array(_, count) => {
                let Some(path) = path else {
                    let len = Operand::Const(Constant::konst(Ty::USIZE(), *count));
                    return self.each(place, len, next, unwind);
                };
                let mut spots = Vec::new();
                for offset in 0..count.as_bits().unwrap_or(0) as u64 {
                    let from_end = false;
                    let part = Part::At { offset, from_end };
                    spots.push((place.clone().with(part), self.moves.child(path, &part)));
                }
                return self.ladder(&spots, next, unwind).0;
            }
            TyKind::Slice(_) => {
                let mut pointer = place.clone();
                pointer.parts.pop();
                let len = self.var(Ty::USIZE());
                let value = Value::Unary(OneOp::Metadata, Operand::Copy(pointer));
                let first = self.each(place, Operand::Copy(len.clone()), next, unwind);
                let stmts = vec![Stmt::Assign(len, value)];
                return self.block(unwind, stmts, End::Goto(first));
            }
            _ => return self.drop(place, Vec::new(), next, unwind),
        };
        let spots = self.spots(place, path, &tys);
        self.ladder(&spots, next, unwind).0
    }

    fn each(
        &mut self,
        place: &Place,
        len: Operand,
        next: BlockId,
        unwind: Option<Unwind>,
    ) -> BlockId {
        let (at, now) = (self.var(Ty::USIZE()), self.var(Ty::USIZE()));
        let mut below = (next, unwind);
        if let Some(pad) = self.pad(unwind) {
            let test = self.step(place, &len, (&at, &now), pad, None);
            below.1 = Some(Unwind::To(test));
        }
        below.0 = self.step(place, &len, (&at, &now), below.0, below.1);
        let zero = Constant::scalar(Ty::USIZE(), 0);
        let stmts = vec![Stmt::Assign(at, Value::Use(Operand::Const(zero)))];
        self.block(unwind, stmts, End::Goto(below.0))
    }

    fn step(
        &mut self,
        place: &Place,
        len: &Operand,
        (at, now): (&Place, &Place),
        next: BlockId,
        unwind: Option<Unwind>,
    ) -> BlockId {
        let done = self.var(Ty::BOOL());
        let value = Value::Binary(Op::Eq, Operand::Copy(at.clone()), len.clone());
        let test = self.block(
            unwind,
            vec![Stmt::Assign(done.clone(), value)],
            End::Unreachable,
        );
        let one = Operand::Const(Constant::scalar(Ty::USIZE(), 1));
        let after = Value::Binary(Op::Add, Operand::Copy(at.clone()), one);
        let stmts = vec![
            Stmt::Assign(now.clone(), Value::Use(Operand::Copy(at.clone()))),
            Stmt::Assign(at.clone(), after),
        ];
        let item = place.clone().with(Part::Index(now.var));
        let drop = self.drop(&item, stmts, test, unwind);
        self.body.blocks[test as usize].end = End::Switch {
            value: Operand::Copy(done),
            cases: vec![(0, drop)],
            otherwise: next,
        };
        test
    }

    fn adt(
        &mut self,
        place: &Place,
        path: Option<PathId>,
        item: ItemId,
        args: Args,
        next: BlockId,
        unwind: Option<Unwind>,
    ) -> BlockId {
        let kind = self.solver.types.kind(item);
        let is_enum = matches!(kind, ItemKind::Enum(..));
        let mut below = (next, unwind);
        if !matches!(kind, ItemKind::Union(..)) && item != self.solver.lang.manually_drop {
            let fields = self.solver.fields(item);
            if fields.is_empty() {
                return self.block(unwind, Vec::new(), End::Unreachable);
            }
            let mut variants = fields
                .iter()
                .map(|list| list.iter().map(|ty| subst(*ty, &args)).collect());
            below = match is_enum {
                true => {
                    let variants: Vec<Vec<Ty>> = variants.collect();
                    self.variants(place, path, &variants, next, unwind)
                }
                false => {
                    let tys: Vec<Ty> = variants.next().unwrap();
                    let spots = self.spots(place, path, &tys);
                    self.ladder(&spots, next, unwind)
                }
            };
        }
        if self.solver.drop_impl(item).is_none() {
            return below.0;
        }
        let done = self.destroy(place, below.0, below.1);
        if item != self.solver.lang.owned_box {
            return done;
        }
        if let Some(pad) = self.pad(below.1) {
            below.1 = Some(Unwind::To(self.destroy(place, pad, None)));
        }
        let inner = place.clone().with(Part::Deref);
        match path.and_then(|path| self.moves.child(path, &Part::Deref)) {
            Some(child) => self.whole(&inner, child, done, below.1),
            None if self.solver.needs_drop(self.env, args[0].ty()) => {
                self.drop(&inner, Vec::new(), done, below.1)
            }
            None => done,
        }
    }

    fn destroy(&mut self, place: &Place, next: BlockId, unwind: Option<Unwind>) -> BlockId {
        let ty = place
            .ty(self.solver, &self.body.vars)
            .unwrap_or(Ty::ERROR());
        let this = self.var(Ty::reference(ty, true));
        let value = Value::Ref(Borrow::Mutable, place.clone());
        let stmts = vec![Stmt::Assign(this.clone(), value)];
        let types = &self.solver.types;
        let members = &types.session.items[self.solver.lang.drop as usize].members;
        let method = members
            .iter()
            .find(|member| types.session.interner.text(types.name(**member)) == "drop");
        let call = Call {
            func: fn_constant(*method.unwrap(), Args::of_types([ty])),
            args: vec![Operand::Move(this)],
            dest: self.var(Ty::UNIT()),
            next: Some(next),
            unwind: unwind.unwrap_or(Unwind::Terminate),
        };
        self.block(unwind, stmts, End::Call(Box::new(call)))
    }

    fn variants(
        &mut self,
        place: &Place,
        path: Option<PathId>,
        variants: &[Vec<Ty>],
        next: BlockId,
        unwind: Option<Unwind>,
    ) -> (BlockId, Option<Unwind>) {
        let pad = self.pad(unwind);
        let (mut cases, mut pads) = (Vec::new(), Vec::new());
        let (mut others, mut dropping) = (false, false);
        for (index, tys) in variants.iter().enumerate() {
            let part = Part::Downcast(index as u32);
            let child = path.and_then(|path| self.moves.child(path, &part));
            let spots = self.spots(&place.clone().with(part), child, tys);
            if spots.is_empty()
                || path.is_some() && !child.is_some_and(|child| self.state.init(child))
            {
                others = true;
                dropping |= !spots.is_empty() && child.is_none();
                continue;
            }
            cases.push((index as u128, self.ladder(&spots, next, unwind).0));
            if let Some(pad) = pad {
                pads.push((index as u128, self.ladder(&spots, pad, None).0));
            }
        }
        let mut rest = (next, pad);
        if dropping {
            rest.0 = self.drop(place, Vec::new(), next, unwind);
            rest.1 = pad.map(|pad| self.drop(place, Vec::new(), pad, None));
        }
        let entry = self.switch(place, cases, rest.0, others, unwind);
        let unwind = match rest.1 {
            Some(rest) => Some(Unwind::To(self.switch(place, pads, rest, others, None))),
            None => unwind,
        };
        (entry, unwind)
    }

    fn switch(
        &mut self,
        place: &Place,
        mut cases: Vec<(u128, BlockId)>,
        mut otherwise: BlockId,
        others: bool,
        unwind: Option<Unwind>,
    ) -> BlockId {
        if !others {
            otherwise = cases.pop().unwrap().1;
        }
        if cases.iter().all(|case| case.1 == otherwise) {
            return otherwise;
        }
        let value = self.var(Ty::U32());
        let stmts = vec![Stmt::Assign(value.clone(), Value::Variant(place.clone()))];
        let end = End::Switch {
            value: Operand::Copy(value),
            cases,
            otherwise,
        };
        self.block(unwind, stmts, end)
    }
}

fn set(flag: VarId, present: bool) -> Stmt {
    let value = Constant::scalar(Ty::BOOL(), present as u128);
    Stmt::Assign(Place::var(flag), Value::Use(Operand::Const(value)))
}
