use super::ast::ItemKind;
use super::hir::Span;
use super::mir::{AsmOperand, Body, End, Operand, Part, Place, Stmt, Unwind, Value, Var, VarId};
use super::solve::Solver;
use super::ty::{Map, Ty, TyKind, subst};
use std::ops::Range;

pub type PathId = u32;

const NONE: PathId = PathId::MAX;

#[derive(Default)]
pub struct Moves {
    pub paths: Vec<Path>,
    roots: Vec<PathId>,
}

pub struct Path {
    pub part: Option<Part>,
    pub parent: Option<PathId>,
    pub children: Vec<PathId>,
    pub end: PathId,
    pub whole: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct State {
    init: Vec<u64>,
    gone: Vec<u64>,
}

impl State {
    pub fn new(paths: usize) -> State {
        State {
            init: vec![0; paths.div_ceil(64)],
            gone: vec![0; paths.div_ceil(64)],
        }
    }

    pub fn set(&mut self, range: Range<PathId>, present: bool) {
        let (on, off) = match present {
            true => (&mut self.init, &mut self.gone),
            false => (&mut self.gone, &mut self.init),
        };
        for path in range {
            let (word, bit) = (path as usize / 64, 1 << (path % 64));
            on[word] |= bit;
            off[word] &= !bit;
        }
    }

    pub fn init(&self, path: PathId) -> bool {
        self.init[path as usize / 64] >> (path % 64) & 1 == 1
    }

    pub fn gone(&self, path: PathId) -> bool {
        self.gone[path as usize / 64] >> (path % 64) & 1 == 1
    }

    fn join(&mut self, other: &State) -> bool {
        let mut changed = false;
        let left = self.init.iter_mut().chain(&mut self.gone);
        for (left, right) in left.zip(other.init.iter().chain(&other.gone)) {
            changed |= *right & !*left != 0;
            *left |= right;
        }
        changed
    }
}

fn plain(part: &Part, ty: Ty) -> Part {
    if let (Part::At { offset, from_end }, TyKind::Array(_, count)) = (part, ty.kind())
        && *from_end
        && let Some(count) = count.as_bits()
    {
        let offset = count as u64 - offset;
        let from_end = false;
        return Part::At { offset, from_end };
    }
    *part
}

fn each(solver: &Solver, vars: &[Var], place: &Place, visit: &mut dyn FnMut(&Place)) {
    if let Some(Part::Subslice { from, to, from_end }) = place.parts.last() {
        let mut base = place.clone();
        base.parts.pop();
        if let Some(TyKind::Array(_, count)) = base.ty(solver, vars).map(Ty::kind)
            && let Some(count) = count.as_bits()
        {
            let end = match from_end {
                true => count as u64 - to,
                false => *to,
            };
            for offset in *from..end {
                let from_end = false;
                visit(&base.clone().with(Part::At { offset, from_end }));
            }
            return;
        }
    }
    visit(place);
}

impl Moves {
    pub fn gather(
        solver: &mut Solver,
        body: &Body,
        wanted: &[bool],
        keep: &mut dyn FnMut(&mut Solver, Ty) -> bool,
    ) -> Moves {
        let mut moves = Moves {
            paths: Vec::new(),
            roots: vec![NONE; body.vars.len()],
        };
        for (var, wanted) in wanted.iter().enumerate() {
            if *wanted {
                moves.roots[var] = moves.add(None, None);
            }
        }
        let mut found = Vec::new();
        for block in &body.blocks {
            let mut visit = |operand: &Operand| {
                if let Operand::Move(place) = operand
                    && !place.parts.is_empty()
                    && wanted[place.var as usize]
                {
                    each(solver, &body.vars, place, &mut |place| {
                        found.push(place.clone())
                    });
                }
            };
            for (stmt, _) in &block.stmts {
                if let Stmt::Assign(_, value) = stmt {
                    value.operands(&mut visit);
                }
            }
            block.end.operands(&mut visit);
        }
        let mut known: Map<Ty, bool> = Map::default();
        let mut keep = |solver: &mut Solver, ty: Ty| match known.get(&ty) {
            Some(known) => *known,
            None => {
                let kept = keep(solver, ty);
                known.insert(ty, kept);
                kept
            }
        };
        'places: for place in found {
            let mut ty = body.vars[place.var as usize].ty;
            let mut steps = Vec::new();
            for part in &place.parts {
                if matches!(part, Part::Index(_) | Part::Subslice { .. })
                    || matches!(part, Part::Deref) && !matches!(ty.kind(), TyKind::Adt(..))
                {
                    continue 'places;
                }
                steps.push(plain(part, ty));
                let Some(next) = part.after(solver, ty) else {
                    continue 'places;
                };
                ty = next;
            }
            if !keep(solver, ty) {
                continue;
            }
            let mut path = moves.roots[place.var as usize];
            for part in steps {
                path = match moves.child(path, &part) {
                    Some(next) => next,
                    None => moves.add(Some(path), Some(part)),
                };
            }
        }
        moves.sort();
        for (var, root) in moves.roots.clone().into_iter().enumerate() {
            if root != NONE {
                moves.divide(solver, root, body.vars[var].ty, &mut keep);
            }
        }
        moves
    }

    fn add(&mut self, parent: Option<PathId>, part: Option<Part>) -> PathId {
        let id = self.paths.len() as PathId;
        self.paths.push(Path {
            part,
            parent,
            children: Vec::new(),
            end: id + 1,
            whole: true,
        });
        if let Some(parent) = parent {
            self.paths[parent as usize].children.push(id);
        }
        id
    }

    fn sort(&mut self) {
        if self.paths.iter().all(|path| path.parent.is_none()) {
            return;
        }
        let old = std::mem::take(&mut self.paths);
        let mut places = vec![0; old.len()];
        let mut todo: Vec<PathId> = (0..old.len() as PathId)
            .rev()
            .filter(|path| old[*path as usize].parent.is_none())
            .collect();
        while let Some(path) = todo.pop() {
            let data = &old[path as usize];
            let parent = data.parent.map(|parent| places[parent as usize]);
            places[path as usize] = self.add(parent, data.part);
            todo.extend(data.children.iter().rev());
        }
        for path in (0..self.paths.len()).rev() {
            if let Some(last) = self.paths[path].children.last() {
                self.paths[path].end = self.paths[*last as usize].end;
            }
        }
        for root in &mut self.roots {
            if *root != NONE {
                *root = places[*root as usize];
            }
        }
    }

    fn divide(
        &mut self,
        solver: &mut Solver,
        path: PathId,
        ty: Ty,
        keep: &mut dyn FnMut(&mut Solver, Ty) -> bool,
    ) {
        let children = self.paths[path as usize].children.clone();
        if children.is_empty() {
            return;
        }
        for child in &children {
            let part = self.paths[*child as usize].part.unwrap();
            if let Some(ty) = part.after(solver, ty) {
                self.divide(solver, *child, ty, keep);
            }
        }
        let own = self.paths[path as usize].part;
        let fields: Vec<(Part, Vec<Ty>)> = match (ty.kind(), own) {
            (TyKind::Tuple(args), _) => vec![(Part::Deref, args.types().collect())],
            (TyKind::Closure(id, args), _) => {
                let captures = solver.closures[*id as usize].captures.clone();
                let captures = captures.into_iter().flatten();
                let tys = captures.map(|ty| subst(ty, args)).collect();
                vec![(Part::Deref, tys)]
            }
            (TyKind::Adt(item, args), own)
                if *item != solver.lang.manually_drop
                    && !matches!(solver.types.kind(*item), ItemKind::Union(..))
                    && solver.drop_impl(*item).is_none() =>
            {
                let is_enum = matches!(solver.types.kind(*item), ItemKind::Enum(..));
                let lists = solver.fields(*item);
                let lists = lists.iter().enumerate().map(|(variant, list)| {
                    let tys = list.iter().map(|ty| subst(*ty, args)).collect();
                    match is_enum {
                        true => (Part::Downcast(variant as u32), tys),
                        false => (Part::Deref, tys),
                    }
                });
                match own {
                    Some(own @ Part::Downcast(_)) if is_enum => {
                        let mut lists = lists.filter(|list| list.0 == own);
                        lists
                            .next()
                            .map(|list| (Part::Deref, list.1))
                            .into_iter()
                            .collect()
                    }
                    _ => lists.collect(),
                }
            }
            _ => return,
        };
        self.paths[path as usize].whole = fields.into_iter().any(|(within, tys)| {
            if within != Part::Deref && self.child(path, &within).is_some() {
                return false;
            }
            tys.into_iter().enumerate().any(|(index, ty)| {
                let part = Part::Field(index as u32, ty);
                (within != Part::Deref || self.child(path, &part).is_none()) && keep(solver, ty)
            })
        });
    }

    pub fn held(&self, state: &State, path: PathId) -> bool {
        let mut tree = self.tree(path);
        tree.any(|path| self.paths[path as usize].whole && state.init(path))
    }

    pub fn child(&self, path: PathId, part: &Part) -> Option<PathId> {
        let children = &self.paths[path as usize].children;
        children.iter().copied().find(|child| {
            match (&self.paths[*child as usize].part, Some(part)) {
                (Some(Part::Field(left, _)), Some(Part::Field(right, _))) => left == right,
                (left, right) => left.as_ref() == right,
            }
        })
    }

    pub fn root(&self, var: VarId) -> Option<PathId> {
        let path = self.roots.get(var as usize).copied();
        path.filter(|path| *path != NONE)
    }

    pub fn tree(&self, path: PathId) -> Range<PathId> {
        path..self.paths[path as usize].end
    }

    pub fn exact(&self, solver: &Solver, vars: &[Var], place: &Place) -> Option<PathId> {
        let mut path = self.root(place.var)?;
        let mut ty = vars[place.var as usize].ty;
        for part in &place.parts {
            path = self.child(path, &plain(part, ty))?;
            ty = part.after(solver, ty)?;
        }
        Some(path)
    }

    fn taken(
        &self,
        solver: &Solver,
        vars: &[Var],
        operand: &Operand,
        visit: &mut dyn FnMut(PathId, bool),
    ) {
        if let Operand::Move(place) = operand
            && self.root(place.var).is_some()
        {
            each(solver, vars, place, &mut |place| {
                if let Some(path) = self.exact(solver, vars, place) {
                    visit(path, false);
                }
            });
        }
    }

    pub fn stmt(
        &self,
        solver: &Solver,
        vars: &[Var],
        stmt: &Stmt,
        visit: &mut dyn FnMut(PathId, bool),
    ) {
        match stmt {
            Stmt::Live(_) => {}
            Stmt::Dead(var) => {
                if let Some(path) = self.root(*var) {
                    visit(path, false);
                }
            }
            Stmt::Assign(place, value) => {
                value.operands(&mut |operand| self.taken(solver, vars, operand, visit));
                if let Some(path) = self.exact(solver, vars, place) {
                    visit(path, true);
                }
            }
        }
    }

    pub fn end(
        &self,
        solver: &Solver,
        vars: &[Var],
        end: &End,
        visit: &mut dyn FnMut(PathId, bool),
    ) {
        end.operands(&mut |operand| self.taken(solver, vars, operand, visit));
    }

    pub fn made(
        &self,
        solver: &Solver,
        vars: &[Var],
        end: &End,
        visit: &mut dyn FnMut(PathId, bool),
    ) {
        let mut place = |place: &Place| {
            if let Some(path) = self.exact(solver, vars, place) {
                visit(path, true);
            }
        };
        match end {
            End::Call(call) => place(&call.dest),
            End::Asm(asm) => {
                for (_, operand) in &asm.operands {
                    if let AsmOperand::Out(_, _, Some(to)) | AsmOperand::InOut(_, _, _, Some(to)) =
                        operand
                    {
                        place(to);
                    }
                }
            }
            _ => {}
        }
    }

    pub fn flow(&self, solver: &Solver, body: &Body) -> Vec<Option<State>> {
        let mut first = State::new(self.paths.len());
        first.set(0..self.paths.len() as PathId, false);
        for var in 1..=body.args {
            if let Some(path) = self.root(var) {
                first.set(self.tree(path), true);
            }
        }
        let mut blocks = Vec::with_capacity(body.blocks.len());
        let mut seen = vec![false; body.blocks.len()];
        let mut open = vec![(0, false)];
        while let Some((block, done)) = open.pop() {
            if done {
                blocks.push(block);
                continue;
            }
            if std::mem::replace(&mut seen[block as usize], true) {
                continue;
            }
            open.push((block, true));
            let end = &body.blocks[block as usize].end;
            end.targets(&mut |next| open.push((next, false)));
        }
        blocks.reverse();
        let mut order = vec![0; body.blocks.len()];
        for (place, block) in blocks.iter().enumerate() {
            order[*block as usize] = place;
        }
        let mut states: Vec<Option<State>> = vec![None; body.blocks.len()];
        let mut dirty = vec![false; blocks.len()];
        states[0] = Some(first);
        dirty[0] = true;
        let mut at = 0;
        while at < blocks.len() {
            if !std::mem::replace(&mut dirty[at], false) {
                at += 1;
                continue;
            }
            let block = &body.blocks[blocks[at] as usize];
            let mut state = states[blocks[at] as usize].clone().unwrap();
            for (stmt, _) in &block.stmts {
                self.stmt(solver, &body.vars, stmt, &mut |path, present| {
                    state.set(self.tree(path), present)
                });
            }
            self.end(solver, &body.vars, &block.end, &mut |path, present| {
                state.set(self.tree(path), present)
            });
            let mut back = at + 1;
            let mut push = |next: u32, state: &State| {
                let changed = match &mut states[next as usize] {
                    Some(known) => known.join(state),
                    empty => {
                        *empty = Some(state.clone());
                        true
                    }
                };
                if changed {
                    dirty[order[next as usize]] = true;
                    back = back.min(order[next as usize]);
                }
            };
            match &block.end {
                End::Drop {
                    place,
                    next,
                    unwind,
                } => {
                    let mut unwinds = true;
                    if let Some(path) = self.exact(solver, &body.vars, place) {
                        unwinds = self.held(&state, path);
                        state.set(self.tree(path), false);
                    }
                    push(*next, &state);
                    if let Unwind::To(pad) = unwind
                        && unwinds
                    {
                        push(*pad, &state);
                    }
                }
                End::Call(_) | End::Asm(_) => {
                    let unwind = match &block.end {
                        End::Call(call) => call.unwind,
                        End::Asm(asm) => asm.unwind,
                        _ => Unwind::Continue,
                    };
                    if let Unwind::To(pad) = unwind {
                        push(pad, &state);
                    }
                    self.made(solver, &body.vars, &block.end, &mut |path, present| {
                        state.set(self.tree(path), present)
                    });
                    block.end.targets(&mut |next| {
                        if unwind != Unwind::To(next) {
                            push(next, &state);
                        }
                    });
                }
                End::Switch {
                    value: Operand::Copy(value) | Operand::Move(value),
                    cases,
                    otherwise,
                } if let Some(path) = self.tested(solver, body, &block.stmts, value) => {
                    let variants: Vec<(u128, PathId)> = self.paths[path as usize]
                        .children
                        .iter()
                        .filter_map(|child| match self.paths[*child as usize].part {
                            Some(Part::Downcast(variant)) => Some((variant as u128, *child)),
                            _ => None,
                        })
                        .collect();
                    for (case, next) in cases {
                        let mut state = state.clone();
                        for (_, child) in variants.iter().filter(|child| child.0 != *case) {
                            state.set(self.tree(*child), false);
                        }
                        push(*next, &state);
                    }
                    for (variant, child) in &variants {
                        if cases.iter().any(|case| case.0 == *variant) {
                            state.set(self.tree(*child), false);
                        }
                    }
                    push(*otherwise, &state);
                }
                end => end.targets(&mut |next| push(next, &state)),
            }
            at = back;
        }
        states
    }

    fn tested(
        &self,
        solver: &Solver,
        body: &Body,
        stmts: &[(Stmt, Span)],
        value: &Place,
    ) -> Option<PathId> {
        let mut assigns = stmts.iter().rev().filter_map(|stmt| match &stmt.0 {
            Stmt::Assign(place, value) => Some((place, value)),
            _ => None,
        });
        match assigns.next()? {
            (place, Value::Variant(from)) if place == value => self.exact(solver, &body.vars, from),
            _ => None,
        }
    }
}
