use super::ast::ItemKind;
use super::check::{Adjust, AdjustKind, Checker, Wanted};
use super::hir::{ExprId, Span};
use super::resolve::ItemId;
use super::solve::{Answer, Goal, Step};
use super::ty::{Args, FnItem, Infer, Int, Sig, Ty, TyKind};

#[derive(Clone, Copy, PartialEq, Debug)]
enum Pointee {
    Thin,
    Length,
    Table(Option<ItemId>),
    Of(Ty),
}

impl Checker<'_, '_, '_> {
    pub fn next_deref(&mut self, ty: Ty, raw: bool) -> Option<(Ty, bool)> {
        match ty.kind() {
            TyKind::Ref(_, inner, _) => return Some((*inner, false)),
            TyKind::Ptr(inner, _) if raw => return Some((*inner, false)),
            TyKind::Adt(item, args) if *item == self.solver.lang.owned_box => {
                return Some((args[0].ty(), false));
            }
            TyKind::Adt(..)
            | TyKind::Param(..)
            | TyKind::Projection(..)
            | TyKind::Opaque(..)
            | TyKind::Dyn(..) => {}
            _ => return None,
        }
        let goal = self.solver.trait_goal(self.solver.lang.deref, ty);
        if self.holds(goal) == Answer::No {
            return None;
        }
        let target = self.solver.lang.deref_target;
        let target = Ty::new(TyKind::Projection(target, Args::of_types([ty])));
        Some((self.normal(target, Span::default()), true))
    }

    pub fn coerce(&mut self, id: ExprId, from: Ty, to: Ty) -> Ty {
        if self.try_coerce(id, from, to).is_none() {
            self.mismatch(self.tree.exprs[id as usize].span, to, from);
            return Ty::ERROR();
        }
        if from.is_error() { from } else { to }
    }

    pub fn try_coerce(&mut self, id: ExprId, from: Ty, to: Ty) -> Option<Ty> {
        let from = self.known(from);
        let reads = self.reads(id);
        let span = self.tree.exprs[id as usize].span;
        let (list, target) = self.attempt(|this| this.coercion(from, to, reads, false, span))?;
        self.adjust(id, list);
        Some(target)
    }

    fn coercion(
        &mut self,
        from: Ty,
        to: Ty,
        reads: bool,
        joins: bool,
        span: Span,
    ) -> Option<(Vec<Adjust>, Ty)> {
        let (from, to) = (self.shallow(from), self.shallow(to));
        if from.is_error() || to.is_error() {
            self.failed = true;
            return Some((Vec::new(), to));
        }
        if from.is_never() && reads {
            let list = vec![Adjust {
                kind: AdjustKind::Never,
                ty: to,
            }];
            return Some((list, to));
        }
        if from.is_var() {
            if !to.is_var() {
                return self.unify(from, to).then_some((Vec::new(), to));
            }
            if !joins {
                self.require_coerce(from, to, span);
                return Some((Vec::new(), to));
            }
            let target = self.var(span);
            self.require_coerce(from, target, span);
            self.require_coerce(to, target, span);
            return Some((Vec::new(), target));
        }
        if let Some(list) = self.attempt(|this| this.unsize(from, to, span)) {
            return Some((list, to));
        }
        match (from.kind(), to.kind()) {
            (TyKind::Ref(_, inner, source), TyKind::Ptr(_, mutable)) => {
                let raw = Ty::pointer(*inner, *mutable);
                if *mutable && !source || !self.unify(raw, to) {
                    return None;
                }
                let list = vec![
                    Adjust {
                        kind: AdjustKind::Deref,
                        ty: *inner,
                    },
                    Adjust {
                        kind: AdjustKind::Raw(*mutable),
                        ty: raw,
                    },
                ];
                return Some((list, to));
            }
            (TyKind::Ptr(inner, true), TyKind::Ptr(_, false)) => {
                let raw = Ty::pointer(*inner, false);
                let list = vec![Adjust {
                    kind: AdjustKind::MutToConst,
                    ty: raw,
                }];
                return self.unify(raw, to).then_some((list, to));
            }
            (TyKind::Ref(_, _, source), TyKind::Ref(_, _, mutable)) => {
                if *mutable && !source {
                    return None;
                }
                return self.reborrow(from, to, *mutable, joins);
            }
            (TyKind::FnDef(item, _), TyKind::FnPtr(wanted)) => {
                let sig = self.reified(*item, from, span);
                return self.fn_pointer(sig, Some(AdjustKind::Reify), to, wanted);
            }
            (TyKind::FnPtr(sig), TyKind::FnPtr(wanted)) => {
                return self.fn_pointer(*sig, None, to, wanted);
            }
            (TyKind::Closure(id, _), TyKind::FnPtr(wanted))
                if self.mentioned.get(id).is_some_and(|list| list.is_empty()) =>
            {
                let mut sig = self.solver.callable(from)?;
                sig.is_unsafe = wanted.is_unsafe;
                let pointer = Ty::new(TyKind::FnPtr(sig));
                let list = vec![Adjust {
                    kind: AdjustKind::Closure,
                    ty: pointer,
                }];
                return self.unify(pointer, to).then_some((list, to));
            }
            _ => {}
        }
        self.unify(from, to).then_some((Vec::new(), to))
    }

    fn reborrow(
        &mut self,
        from: Ty,
        to: Ty,
        mutable: bool,
        joins: bool,
    ) -> Option<(Vec<Adjust>, Ty)> {
        let mut steps = Vec::new();
        let mut ty = from;
        while steps.len() < 128 {
            let (next, overloaded) = self.next_deref(ty, false)?;
            let kind = if overloaded {
                AdjustKind::Overloaded(false)
            } else {
                AdjustKind::Deref
            };
            steps.push(Adjust { kind, ty: next });
            ty = self.shallow(next);
            let target = Ty::reference(ty, mutable);
            if self
                .attempt(|this| this.unify(target, to).then_some(()))
                .is_some()
            {
                if joins
                    && steps.len() == 1
                    && self.resolve(target) == self.resolve(from)
                    && !mutable
                {
                    return Some((Vec::new(), to));
                }
                steps.push(Adjust {
                    kind: AdjustKind::Ref(mutable),
                    ty: target,
                });
                return Some((steps, to));
            }
        }
        None
    }

    fn reified(&mut self, item: FnItem, ty: Ty, span: Span) -> Sig {
        let sig = self.solver.callable(ty).unwrap();
        let mut sig = self.normal(sig, span);
        if let FnItem::Fn(item) = item {
            let types = &self.solver.types;
            let needed = types.attribute_words(item, "target_feature");
            if !needed.is_empty() {
                let known = types.attribute_words(self.owner, "target_feature");
                sig.is_unsafe |= needed.iter().any(|word| !known.contains(word));
            }
        }
        sig
    }

    fn fn_pointer(
        &mut self,
        sig: Sig,
        reify: Option<AdjustKind>,
        to: Ty,
        wanted: &Sig,
    ) -> Option<(Vec<Adjust>, Ty)> {
        let is_unsafe = sig.is_unsafe || wanted.is_unsafe;
        let ty = Ty::new(TyKind::FnPtr(Sig { is_unsafe, ..sig }));
        let kind = reify.or((is_unsafe && !sig.is_unsafe).then_some(AdjustKind::Unsafe));
        let list = kind.map(|kind| Adjust { kind, ty }).into_iter().collect();
        self.unify(ty, to).then_some((list, to))
    }

    fn may_unsize(&self, from: Ty, to: Ty) -> bool {
        let (from, to) = (self.shallow(from), self.shallow(to));
        match (from.kind(), to.kind()) {
            (_, TyKind::Dyn(..)) => true,
            (TyKind::Array(..), TyKind::Slice(_)) => true,
            (_, TyKind::Slice(_)) => false,
            (TyKind::Adt(left, _), TyKind::Adt(right, _)) => left == right,
            (_, TyKind::Param(..) | TyKind::Projection(..) | TyKind::Opaque(..)) => true,
            _ => false,
        }
    }

    fn unsize(&mut self, from: Ty, to: Ty, span: Span) -> Option<Vec<Adjust>> {
        let mut list = Vec::new();
        let mut source = from;
        match (from.kind(), to.kind()) {
            (TyKind::Ref(_, left, held), TyKind::Ref(_, right, wanted)) => {
                if *wanted && !held || !self.may_unsize(*left, *right) {
                    return None;
                }
                source = Ty::reference(*left, *wanted);
                list.push(Adjust {
                    kind: AdjustKind::Deref,
                    ty: *left,
                });
                list.push(Adjust {
                    kind: AdjustKind::Ref(*wanted),
                    ty: source,
                });
            }
            (TyKind::Ref(_, left, held), TyKind::Ptr(right, wanted)) => {
                if *wanted && !held || !self.may_unsize(*left, *right) {
                    return None;
                }
                source = Ty::pointer(*left, *wanted);
                list.push(Adjust {
                    kind: AdjustKind::Deref,
                    ty: *left,
                });
                list.push(Adjust {
                    kind: AdjustKind::Raw(*wanted),
                    ty: source,
                });
            }
            (TyKind::Ptr(left, _), TyKind::Ptr(right, _)) if self.may_unsize(*left, *right) => {}
            (TyKind::Adt(left, _), TyKind::Adt(right, _)) if left == right => {}
            (_, TyKind::Param(..) | TyKind::Projection(..) | TyKind::Opaque(..)) => {}
            (TyKind::Pattern(..), TyKind::Pattern(..)) => {}
            _ => return None,
        }
        let (coerce, unsize) = (self.solver.lang.coerce_unsized, self.solver.lang.unsize);
        let mut waiting = vec![Goal::Trait(coerce, Args::of_types([source, to]))];
        while let Some(goal) = waiting.pop() {
            let goal = self.resolve(goal);
            match goal {
                Goal::Trait(id, args) if id == coerce || id == unsize => {
                    match self.solver.step(self.env, goal, 0) {
                        Step::Done(nested) => waiting.extend(nested.into_iter().rev()),
                        Step::Fail => return None,
                        Step::Stuck => {
                            let (from, to) = (args[0].ty(), args[1].ty());
                            let waits = id == unsize
                                && matches!(to.kind(), TyKind::Dyn(..))
                                && from.is_var()
                                && self.is_sized_var(from);
                            if !waits {
                                return None;
                            }
                            self.require(goal, span);
                        }
                    }
                }
                Goal::Equal(left, right) => {
                    if !self.solver.unify_arg(left, right) {
                        return None;
                    }
                }
                _ => self.require(goal, span),
            }
        }
        list.push(Adjust {
            kind: AdjustKind::Unsize,
            ty: to,
        });
        Some(list)
    }

    fn is_sized_var(&self, var: Ty) -> bool {
        let sized = self.solver.lang.sized;
        self.pending.iter().any(|item| {
            matches!(item.wanted, Wanted::Goal(Goal::Trait(id, args))
                if id == sized && self.shallow(args[0].ty()) == var)
        })
    }

    fn reify_kind(&self, ty: Ty) -> Option<AdjustKind> {
        match ty.kind() {
            TyKind::FnDef(..) => Some(AdjustKind::Reify),
            TyKind::Closure(id, _)
                if self.mentioned.get(id).is_some_and(|list| list.is_empty()) =>
            {
                Some(AdjustKind::Closure)
            }
            _ => None,
        }
    }

    pub fn join(&mut self, before: &[ExprId], known: Ty, id: ExprId, ty: Ty) -> Option<Ty> {
        let (known, ty) = (self.known(known), self.known(ty));
        if self.resolve(known) == self.resolve(ty) && !matches!(ty.kind(), TyKind::Ref(_, _, true))
        {
            return Some(known);
        }
        let span = self.tree.exprs[id as usize].span;
        if let (Some(left), Some(right)) = (self.reify_kind(known), self.reify_kind(ty)) {
            if left == right
                && self
                    .attempt(|this| this.unify(known, ty).then_some(()))
                    .is_some()
            {
                return Some(known);
            }
            let mut sigs = Vec::new();
            for ty in [known, ty] {
                sigs.push(match ty.kind() {
                    TyKind::FnDef(item, _) => self.reified(*item, ty, span),
                    _ => {
                        let sig = self.solver.callable(ty)?;
                        self.normal(sig, span)
                    }
                });
            }
            let is_unsafe = sigs.iter().any(|sig| sig.is_unsafe);
            let [left_pointer, right_pointer] =
                [sigs[0], sigs[1]].map(|sig| Ty::new(TyKind::FnPtr(Sig { is_unsafe, ..sig })));
            self.attempt(|this| this.unify(left_pointer, right_pointer).then_some(()))?;
            for before in before {
                self.adjust(
                    *before,
                    vec![Adjust {
                        kind: left,
                        ty: left_pointer,
                    }],
                );
            }
            self.adjust(
                id,
                vec![Adjust {
                    kind: right,
                    ty: left_pointer,
                }],
            );
            return Some(left_pointer);
        }
        if self
            .typed
            .adjusts
            .get(&id)
            .is_none_or(|list| list.is_empty())
            && let Some((list, target)) =
                self.attempt(|this| this.coercion(ty, known, true, true, span))
        {
            self.adjust(id, list);
            return Some(target);
        }
        let (list, target) = self.attempt(|this| this.coercion(known, ty, true, true, span))?;
        for before in before {
            self.adjust(*before, list.clone());
        }
        Some(target)
    }

    fn pointee(&mut self, ty: Ty) -> Option<Pointee> {
        let ty = self.resolve(ty);
        if self.has_trait(self.solver.lang.sized, ty) {
            return Some(Pointee::Thin);
        }
        let tail = self.tail_of(ty);
        Some(match tail.kind() {
            TyKind::Slice(_) | TyKind::Str => Pointee::Length,
            TyKind::Dyn(data, _) => Pointee::Table(data.principal.map(|principal| principal.0)),
            TyKind::Foreign(_) => Pointee::Thin,
            TyKind::Param(..) | TyKind::Projection(..) | TyKind::Opaque(..) => {
                if self.has_trait(self.solver.lang.sized, tail) {
                    Pointee::Thin
                } else {
                    Pointee::Of(tail)
                }
            }
            TyKind::Infer(_) | TyKind::Error => return None,
            _ => Pointee::Thin,
        })
    }

    pub fn check_cast(&mut self, id: ExprId, value: ExprId, from: Ty, to: Ty) {
        let (from, to) = (self.known(from), self.known(to));
        if from.is_error() || to.is_error() {
            self.failed = true;
            return;
        }
        if self.try_coerce(value, from, to).is_some() {
            if !matches!((from.kind(), to.kind()), (TyKind::Ptr(..), TyKind::Ptr(..))) {
                self.typed.coerced_casts.insert(id);
            }
            return;
        }
        let (from, to) = (self.resolve(from), self.resolve(to));
        if !self.may_cast(value, from, to) {
            let message = format!("{} can't be cast to {}", self.show(from), self.show(to));
            self.problem(self.tree.exprs[id as usize].span, message);
        }
    }

    fn may_cast(&mut self, value: ExprId, from: Ty, to: Ty) -> bool {
        let mut from = from;
        if let TyKind::FnDef(item, _) = from.kind() {
            let span = self.tree.exprs[value as usize].span;
            let sig = self.reified(*item, from, span);
            let pointer = Ty::new(TyKind::FnPtr(sig));
            if self.try_coerce(value, from, pointer).is_none() {
                return false;
            }
            from = pointer;
        }
        let is_int = |ty: Ty| ty.is_integral();
        match (from.kind(), to.kind()) {
            (_, TyKind::Int(_)) if is_int(from) || from.is_float() => true,
            (_, TyKind::Float(_)) => is_int(from) || from.is_float(),
            (TyKind::Bool | TyKind::Char | TyKind::FnPtr(_), TyKind::Int(_)) => true,
            (TyKind::Int(Int::U8) | TyKind::Infer(Infer::Int(_)), TyKind::Char) => true,
            (TyKind::Adt(item, args), TyKind::Int(_)) => {
                let ItemKind::Enum(_, variants) = self.solver.types.kind(*item) else {
                    return false;
                };
                let plain = variants.iter().all(|variant| match &variant.fields {
                    super::ast::Fields::Unit => true,
                    super::ast::Fields::Tuple(fields) | super::ast::Fields::Named(fields) => {
                        fields.is_empty()
                    }
                });
                let ty = Ty::new(TyKind::Adt(*item, *args));
                plain && !variants.is_empty() && !self.has_trait(self.solver.lang.drop, ty)
            }
            (TyKind::Ptr(left, _), TyKind::Ptr(right, _)) => {
                let Some(right) = self.pointee(*right) else {
                    return false;
                };
                if right == Pointee::Thin {
                    return true;
                }
                match (self.pointee(*left), right) {
                    (Some(Pointee::Table(_)), Pointee::Table(None)) => true,
                    (left, right) => left == Some(right),
                }
            }
            (TyKind::Ptr(inner, _), TyKind::Int(_)) => self.pointee(*inner) == Some(Pointee::Thin),
            (TyKind::FnPtr(_), TyKind::Ptr(inner, _)) => {
                self.pointee(*inner) == Some(Pointee::Thin)
            }
            (_, TyKind::Ptr(inner, _)) if is_int(from) => {
                self.pointee(*inner) == Some(Pointee::Thin)
            }
            (TyKind::Ref(_, inner, held), TyKind::Ptr(target, wanted)) if *held || !wanted => {
                let TyKind::Array(element, _) = inner.kind() else {
                    return false;
                };
                let raw = Ty::pointer(*inner, *held);
                self.try_coerce(value, from, raw).is_some()
                    && self
                        .attempt(|this| this.unify(*element, *target).then_some(()))
                        .is_some()
            }
            _ => false,
        }
    }
}
