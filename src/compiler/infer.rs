use super::hir::Span;
use super::ty::*;

#[derive(Clone, Copy)]
enum Undo {
    Ty(u32),
    Int(u32),
    Float(u32),
    Const(u32),
}

#[derive(Clone, Copy)]
pub struct Snapshot {
    log: usize,
    types: usize,
    ints: usize,
    floats: usize,
    consts: usize,
}

#[derive(Default)]
pub struct Table {
    types: Vec<Option<Ty>>,
    spans: Vec<Span>,
    ints: Vec<Option<Ty>>,
    floats: Vec<Option<Ty>>,
    consts: Vec<Option<Const>>,
    log: Vec<Undo>,
    open: u32,
    pub binds: u32,
    pub guessed: u32,
}

impl Table {
    pub fn clear(&mut self) {
        self.types.clear();
        self.spans.clear();
        self.ints.clear();
        self.floats.clear();
        self.consts.clear();
        self.log.clear();
        self.open = 0;
    }

    pub fn start(&mut self) -> Snapshot {
        self.open += 1;
        Snapshot {
            log: self.log.len(),
            types: self.types.len(),
            ints: self.ints.len(),
            floats: self.floats.len(),
            consts: self.consts.len(),
        }
    }

    pub fn commit(&mut self, _: Snapshot) {
        self.open -= 1;
        if self.open == 0 {
            self.log.clear();
        }
    }

    pub fn rollback(&mut self, snapshot: Snapshot) {
        self.open -= 1;
        for undo in self.log.drain(snapshot.log..) {
            match undo {
                Undo::Ty(var) => self.types[var as usize] = None,
                Undo::Int(var) => self.ints[var as usize] = None,
                Undo::Float(var) => self.floats[var as usize] = None,
                Undo::Const(var) => self.consts[var as usize] = None,
            }
        }
        self.types.truncate(snapshot.types);
        self.spans.truncate(snapshot.types);
        self.ints.truncate(snapshot.ints);
        self.floats.truncate(snapshot.floats);
        self.consts.truncate(snapshot.consts);
    }

    pub fn fudge<T: Fold>(&mut self, snapshot: Snapshot, value: T, keep: bool) -> T {
        let value = value.fold(&mut Resolve { table: self, keep });
        self.rollback(snapshot);
        value.fold(&mut Fudge {
            table: self,
            snapshot,
            types: Map::default(),
            ints: Map::default(),
            floats: Map::default(),
            consts: Map::default(),
        })
    }

    fn note(&mut self, undo: Undo) {
        self.binds = self.binds.wrapping_add(1);
        if self.open > 0 {
            self.log.push(undo);
        }
    }

    pub fn var(&mut self, span: Span) -> Ty {
        self.types.push(None);
        self.spans.push(span);
        Ty::new(TyKind::Infer(Infer::Ty(self.types.len() as u32 - 1)))
    }

    pub fn int(&mut self) -> Ty {
        self.ints.push(None);
        Ty::new(TyKind::Infer(Infer::Int(self.ints.len() as u32 - 1)))
    }

    pub fn float(&mut self) -> Ty {
        self.floats.push(None);
        Ty::new(TyKind::Infer(Infer::Float(self.floats.len() as u32 - 1)))
    }

    pub fn konst(&mut self) -> Const {
        self.consts.push(None);
        Const::new(ConstKind::Infer(self.consts.len() as u32 - 1))
    }

    pub fn vars(&self) -> usize {
        self.types.len()
    }

    pub fn span(&self, var: u32) -> Span {
        self.spans[var as usize]
    }

    pub fn unbound(&self) -> Vec<Ty> {
        let types = (0..self.types.len() as u32).map(Infer::Ty);
        let ints = (0..self.ints.len() as u32).map(Infer::Int);
        let floats = (0..self.floats.len() as u32).map(Infer::Float);
        types
            .chain(ints)
            .chain(floats)
            .filter(|var| self.slot(*var).is_none())
            .map(|var| Ty::new(TyKind::Infer(var)))
            .collect()
    }

    fn slot(&self, var: Infer) -> Option<Ty> {
        match var {
            Infer::Ty(var) => *self.types.get(var as usize)?,
            Infer::Int(var) => *self.ints.get(var as usize)?,
            Infer::Float(var) => *self.floats.get(var as usize)?,
        }
    }

    pub fn shallow(&self, mut ty: Ty) -> Ty {
        while let Some(var) = ty.infer()
            && let Some(next) = self.slot(var)
        {
            ty = next;
        }
        ty
    }

    pub fn shallow_const(&self, mut value: Const) -> Const {
        while let ConstKind::Infer(var) = value.kind()
            && let Some(Some(next)) = self.consts.get(*var as usize)
        {
            value = *next;
        }
        value
    }

    pub fn resolve<T: Fold>(&self, value: T) -> T {
        if !value.all_flags().has(Flags::INFER) {
            return value;
        }
        value.fold(&mut Resolve {
            table: self,
            keep: false,
        })
    }

    fn occurs(&self, var: Ty, ty: Ty) -> bool {
        if !ty.has(Flags::INFER) {
            return false;
        }
        let mut found = false;
        ty.walk(&mut |part| {
            if found || !part.has(Flags::INFER) {
                return;
            }
            let part_now = self.shallow(part);
            found = part_now == var || part_now != part && self.occurs(var, part_now);
        });
        found
    }

    pub fn unify(&mut self, left: Ty, right: Ty) -> bool {
        if left == right {
            return true;
        }
        let (left, right) = (self.shallow(left), self.shallow(right));
        if left == right {
            return true;
        }
        match (left.kind(), right.kind()) {
            (TyKind::Infer(Infer::Ty(a)), TyKind::Infer(Infer::Ty(b))) => {
                let (from, to) = if a > b { (*a, right) } else { (*b, left) };
                self.types[from as usize] = Some(to);
                self.note(Undo::Ty(from));
                true
            }
            (TyKind::Infer(Infer::Ty(var)), _) => self.bind(*var, left, right),
            (_, TyKind::Infer(Infer::Ty(var))) => self.bind(*var, right, left),
            (TyKind::Infer(Infer::Int(var)), _) if right.is_integral() => {
                self.ints[*var as usize] = Some(right);
                self.note(Undo::Int(*var));
                true
            }
            (_, TyKind::Infer(Infer::Int(_))) if left.is_integral() => self.unify(right, left),
            (TyKind::Infer(Infer::Float(var)), _) if right.is_float() => {
                self.floats[*var as usize] = Some(right);
                self.note(Undo::Float(*var));
                true
            }
            (_, TyKind::Infer(Infer::Float(_))) if left.is_float() => self.unify(right, left),
            (TyKind::Error, _) | (_, TyKind::Error) => true,
            (TyKind::Adt(a, left), TyKind::Adt(b, right))
            | (TyKind::Projection(a, left), TyKind::Projection(b, right)) => {
                a == b && self.unify_args(*left, *right)
            }
            (TyKind::Ref(_, left, a), TyKind::Ref(_, right, b))
            | (TyKind::Ptr(left, a), TyKind::Ptr(right, b)) => a == b && self.unify(*left, *right),
            (TyKind::Slice(left), TyKind::Slice(right))
            | (TyKind::UnsafeBinder(left), TyKind::UnsafeBinder(right)) => {
                self.unify(*left, *right)
            }
            (TyKind::Array(left, a), TyKind::Array(right, b)) => {
                self.unify(*left, *right) && self.unify_const(*a, *b)
            }
            (TyKind::Tuple(left), TyKind::Tuple(right)) => self.unify_args(*left, *right),
            (TyKind::FnDef(a, left), TyKind::FnDef(b, right)) => {
                a == b && self.unify_args(*left, *right)
            }
            (TyKind::FnPtr(left), TyKind::FnPtr(right)) => {
                left.is_unsafe == right.is_unsafe
                    && left.abi == right.abi
                    && left.variadic == right.variadic
                    && self.unify_args(left.types, right.types)
            }
            (TyKind::Closure(a, left), TyKind::Closure(b, right))
            | (TyKind::Coroutine(a, left), TyKind::Coroutine(b, right))
            | (TyKind::Opaque(a, left), TyKind::Opaque(b, right)) => {
                a == b && self.unify_args(*left, *right)
            }
            (TyKind::Pattern(left, a), TyKind::Pattern(right, b)) => {
                self.unify(*left, *right)
                    && match (a, b) {
                        (PatternRange::Ranges(a), PatternRange::Ranges(b)) => {
                            self.unify_args(*a, *b)
                        }
                        _ => a == b,
                    }
            }
            (TyKind::Dyn(left, _), TyKind::Dyn(right, _)) => {
                left.autos == right.autos
                    && match (left.principal, right.principal) {
                        (Some(a), Some(b)) => a.0 == b.0 && self.unify_args(a.1, b.1),
                        (None, None) => true,
                        _ => false,
                    }
                    && left.projections.len() == right.projections.len()
                    && left
                        .projections
                        .iter()
                        .zip(&right.projections)
                        .all(|(a, b)| {
                            a.0 == b.0 && self.unify_args(a.1, b.1) && self.unify_arg(a.2, b.2)
                        })
            }
            _ => false,
        }
    }

    fn bind(&mut self, var: u32, itself: Ty, ty: Ty) -> bool {
        if self.occurs(itself, ty) {
            return false;
        }
        self.types[var as usize] = Some(ty);
        self.note(Undo::Ty(var));
        true
    }

    pub fn unify_const(&mut self, left: Const, right: Const) -> bool {
        let (left, right) = (self.shallow_const(left), self.shallow_const(right));
        if left == right {
            return true;
        }
        match (left.kind(), right.kind()) {
            (ConstKind::Infer(var), _) => {
                self.consts[*var as usize] = Some(right);
                self.note(Undo::Const(*var));
                true
            }
            (_, ConstKind::Infer(_)) => self.unify_const(right, left),
            (ConstKind::Error, _) | (_, ConstKind::Error) => true,
            (ConstKind::Unevaluated(..), _) | (_, ConstKind::Unevaluated(..)) => {
                self.guessed += 1;
                true
            }
            _ => false,
        }
    }

    pub fn unify_arg(&mut self, left: Arg, right: Arg) -> bool {
        match (left, right) {
            (Arg::Ty(left), Arg::Ty(right)) => self.unify(left, right),
            (Arg::Const(left), Arg::Const(right)) => self.unify_const(left, right),
            (Arg::Region(_), Arg::Region(_)) => true,
            _ => false,
        }
    }

    pub fn unify_args(&mut self, left: Args, right: Args) -> bool {
        left == right
            || left.len() == right.len()
                && left
                    .iter()
                    .zip(right.iter())
                    .all(|(left, right)| self.unify_arg(*left, *right))
    }
}

struct Fudge<'a> {
    table: &'a mut Table,
    snapshot: Snapshot,
    types: Map<u32, Ty>,
    ints: Map<u32, Ty>,
    floats: Map<u32, Ty>,
    consts: Map<u32, Const>,
}

impl Folder for Fudge<'_> {
    fn ty(&mut self, ty: Ty) -> Ty {
        if !ty.has(Flags::INFER) {
            return ty;
        }
        match ty.infer() {
            Some(Infer::Ty(var)) if var as usize >= self.snapshot.types => {
                let table = &mut *self.table;
                *self
                    .types
                    .entry(var)
                    .or_insert_with(|| table.var(Span::default()))
            }
            Some(Infer::Int(var)) if var as usize >= self.snapshot.ints => {
                let table = &mut *self.table;
                *self.ints.entry(var).or_insert_with(|| table.int())
            }
            Some(Infer::Float(var)) if var as usize >= self.snapshot.floats => {
                let table = &mut *self.table;
                *self.floats.entry(var).or_insert_with(|| table.float())
            }
            Some(_) => ty,
            None => ty.fold_parts(self),
        }
    }

    fn konst(&mut self, value: Const) -> Const {
        if !value.has(Flags::INFER) {
            return value;
        }
        match value.kind() {
            ConstKind::Infer(var) if *var as usize >= self.snapshot.consts => {
                let table = &mut *self.table;
                *self.consts.entry(*var).or_insert_with(|| table.konst())
            }
            ConstKind::Infer(_) => value,
            _ => value.fold_parts(self),
        }
    }
}

struct Resolve<'a> {
    table: &'a Table,
    keep: bool,
}

impl Folder for Resolve<'_> {
    fn ty(&mut self, ty: Ty) -> Ty {
        if !ty.has(Flags::INFER) {
            return ty;
        }
        let found = self.table.shallow(ty);
        if found.infer().is_some() {
            if self.keep { ty } else { found }
        } else if found.has(Flags::INFER) {
            found.fold_parts(self)
        } else {
            found
        }
    }

    fn konst(&mut self, value: Const) -> Const {
        if !value.has(Flags::INFER) {
            return value;
        }
        self.table.shallow_const(value).fold_parts(self)
    }
}
