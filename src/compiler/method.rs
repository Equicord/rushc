use super::ast::{Item, ItemKind};
use super::check::{Adjust, AdjustKind, Checker, Expect};
use super::hir::{ExprId, Segment, Span};
use super::resolve::ItemId;
use super::solve::{Answer, Goal, simple, with_self};
use super::token::Symbol;
use super::ty::{Arg, Args, Flags, Ty, TyKind, subst};
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Source {
    Impl(ItemId),
    Trait(ItemId),
    Bound(Args),
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct Candidate {
    item: ItemId,
    source: Source,
}

struct Place {
    ty: Ty,
    kind: AdjustKind,
    raw: bool,
    unsized_array: bool,
}

struct Pick {
    candidate: Candidate,
    steps: usize,
    borrow: Option<AdjustKind>,
    unsize: bool,
}

enum Found {
    None,
    One(Candidate),
    Many(Vec<Candidate>),
}

impl<'t> Checker<'_, '_, 't> {
    fn places(&mut self, start: Ty) -> Vec<Place> {
        let mut found = vec![Place {
            ty: self.resolve(start),
            kind: AdjustKind::Deref,
            raw: false,
            unsized_array: false,
        }];
        let mut raw = false;
        while found.len() < 128 {
            let last = found.last().unwrap().ty;
            raw |= matches!(last.kind(), TyKind::Ptr(..));
            let Some((next, overloaded)) = self.next_deref(last, true) else {
                break;
            };
            let next = self.known(next);
            found.push(Place {
                ty: self.resolve(next),
                kind: if overloaded {
                    AdjustKind::Overloaded(false)
                } else {
                    AdjustKind::Deref
                },
                raw,
                unsized_array: false,
            });
        }
        if let TyKind::Array(inner, _) = found.last().unwrap().ty.kind() {
            found.push(Place {
                ty: Ty::new(TyKind::Slice(*inner)),
                kind: AdjustKind::Unsize,
                raw,
                unsized_array: true,
            });
        }
        found
    }

    fn usable(&self, item: ItemId, path: bool) -> bool {
        match self.solver.types.kind(item) {
            ItemKind::Fn(data) => path || data.receiver.is_some(),
            ItemKind::Const { .. } => path,
            _ => false,
        }
    }

    fn accessible(&mut self, item: ItemId) -> bool {
        let data = &self.solver.types.session.items[item as usize];
        let (item, module): (Rc<Item>, _) = (data.item.clone(), data.module);
        let session = &mut self.solver.types.session;
        let reach = session.reach(module, &item.vis);
        session.sees(self.module, reach)
    }

    fn bounds_with(&self, goals: &[Goal], name: Symbol, path: bool, found: &mut Vec<Candidate>) {
        for goal in goals {
            if let Goal::Trait(id, args) = *goal
                && let Some(item) = self.solver.types.member(id, name, false)
                && self.usable(item, path)
            {
                let candidate = Candidate {
                    item,
                    source: Source::Bound(args),
                };
                if !found.contains(&candidate) {
                    found.push(candidate);
                }
            }
        }
    }

    fn inherent(&mut self, ty: Ty, name: Symbol, path: bool, found: &mut Vec<Candidate>) {
        match ty.kind() {
            TyKind::Dyn(data, _) => {
                if let Some((id, args)) = data.principal {
                    let args = with_self(ty, args);
                    let supers = self.solver.supers(id);
                    let mut goals = vec![Goal::Trait(id, args)];
                    goals.extend(supers.iter().map(|goal| subst(*goal, &args)));
                    let goals: Vec<Goal> = goals
                        .into_iter()
                        .filter(
                            |goal| matches!(goal, Goal::Trait(_, args) if args[0] == Arg::Ty(ty)),
                        )
                        .collect();
                    self.bounds_with(&goals, name, path, found);
                }
            }
            TyKind::Param(..) => {
                let goals: Vec<Goal> = self
                    .solver
                    .env_goals(self.env)
                    .iter()
                    .filter(|goal| matches!(goal, Goal::Trait(_, args) if args[0] == Arg::Ty(ty)))
                    .copied()
                    .collect();
                self.bounds_with(&goals, name, path, found);
                return;
            }
            _ => {}
        }
        let Some(key) = simple(ty) else {
            return;
        };
        let Some(list) = self.index.inherent.get(&(key, name)) else {
            return;
        };
        for (id, item) in list.clone() {
            let candidate = Candidate {
                item,
                source: Source::Impl(id),
            };
            if self.solver.is_visible(id)
                && self.usable(item, path)
                && !found.contains(&candidate)
                && self.accessible(item)
            {
                found.push(candidate);
            }
        }
    }

    fn extensions(&mut self, name: Symbol, path: bool) -> Vec<Candidate> {
        let scope = self.scope();
        let Some(list) = self.index.traits.get(&name) else {
            return Vec::new();
        };
        list.iter()
            .filter(|(id, item)| {
                (scope.contains(id) || self.own_traits.contains(id)) && self.usable(*item, path)
            })
            .map(|(id, item)| Candidate {
                item: *item,
                source: Source::Trait(*id),
            })
            .collect()
    }

    fn skips(&mut self, id: ItemId, ty: Ty, span: Span) -> bool {
        let word = match ty.kind() {
            TyKind::Array(..) => ("array", 2021),
            TyKind::Adt(item, args)
                if *item == self.solver.lang.owned_box
                    && matches!(self.shallow(args[0].ty()).kind(), TyKind::Slice(_)) =>
            {
                ("boxed_slice", 2024)
            }
            _ => return false,
        };
        let types = &self.solver.types;
        let words = self
            .index
            .skipped
            .entry(id)
            .or_insert_with(|| types.attribute_words(id, "rustc_skip_during_method_dispatch"));
        let skips = words
            .iter()
            .any(|known| types.session.interner.text(*known) == word.0);
        let krate = types.crate_of(self.owner);
        skips && types.session.edition_at(span.mark, krate) < word.1
    }

    fn applies(&mut self, candidate: Candidate, ty: Ty, path: bool, span: Span) -> bool {
        if let Source::Trait(id) = candidate.source
            && self.skips(id, ty, span)
        {
            return false;
        }
        let env = self.env;
        self.solver.probe(|solver| {
            let mut nested = Vec::new();
            let args = match candidate.source {
                Source::Impl(id) | Source::Trait(id) => solver.fresh_args(id, &[], span),
                Source::Bound(args) => args,
            };
            let wanted = if path {
                match candidate.source {
                    Source::Impl(id) => {
                        let ty = super::ty::strip(solver.types.type_of(id));
                        subst(ty, &args)
                    }
                    _ => args[0].ty(),
                }
            } else {
                let args = solver.fresh_args(candidate.item, &args, span);
                subst(solver.sig(candidate.item), &args)
                    .inputs()
                    .next()
                    .unwrap()
            };
            let wanted = solver.normalize(env, wanted, 0, &mut nested);
            if !solver.unify(wanted, ty) {
                return false;
            }
            match candidate.source {
                Source::Impl(id) => {
                    for goal in solver.all_goals(id).iter() {
                        let goal = subst(*goal, &args);
                        let goal = solver.normalize(env, goal, 0, &mut nested);
                        nested.push(goal);
                    }
                    solver.settle(env, &mut nested, 0)
                }
                Source::Trait(id) => {
                    let args = solver.table.resolve(args);
                    solver.evaluate(env, Goal::Trait(id, args), 0) != Answer::No
                }
                Source::Bound(_) => true,
            }
        })
    }

    fn feature_of(&mut self, item: ItemId) -> Option<Symbol> {
        if let Some(found) = self.index.unstable.get(&item) {
            return *found;
        }
        let types = &self.solver.types;
        let words = types.attribute_words(item, "unstable");
        let text = |word: &Symbol| types.session.interner.text(*word);
        let made: Option<String> =
            if let Some(at) = words.iter().position(|word| text(word) == "feature") {
                words[at + 1..].iter().find_map(|word| {
                    let name = text(word).strip_prefix('"')?.strip_suffix('"')?;
                    Some(name.to_owned())
                })
            } else if types.has_attribute(item, "stable") {
                None
            } else if let Some(parent) = types.parent(item) {
                let found = self.feature_of(parent);
                self.index.unstable.insert(item, found);
                return found;
            } else {
                None
            };
        let made = made.map(|name| self.solver.types.session.interner.intern(&name));
        self.index.unstable.insert(item, made);
        made
    }

    fn is_unstable(&mut self, item: ItemId) -> bool {
        let krate = self.solver.types.crate_of(self.owner);
        if self.solver.types.crate_of(item) == krate {
            return false;
        }
        let Some(feature) = self.feature_of(item) else {
            return false;
        };
        let known = &self.solver.types.session.crates[krate as usize].features;
        !known.contains(&feature)
    }

    fn choose(
        &mut self,
        list: &[Candidate],
        ty: Ty,
        path: bool,
        stable: bool,
        span: Span,
    ) -> Found {
        let mut fits = Vec::new();
        for candidate in list {
            if self.applies(*candidate, ty, path, span) {
                fits.push(*candidate);
            }
        }
        if fits.len() > 1
            && let Some(id) = self.trait_of(fits[0])
            && fits
                .iter()
                .all(|candidate| self.trait_of(*candidate) == Some(id))
        {
            return Found::One(Candidate {
                item: fits[0].item,
                source: Source::Trait(id),
            });
        }
        if stable {
            fits.retain(|candidate| !self.is_unstable(candidate.item));
        }
        match fits[..] {
            [] => Found::None,
            [one] => Found::One(one),
            _ => Found::Many(fits),
        }
    }

    fn trait_of(&self, candidate: Candidate) -> Option<ItemId> {
        match candidate.source {
            Source::Impl(_) => None,
            _ => self.solver.types.parent(candidate.item),
        }
    }

    fn pick(
        &mut self,
        places: &[Place],
        inherent: &[Candidate],
        extension: &[Candidate],
        span: Span,
    ) -> Result<Option<Pick>, Vec<Candidate>> {
        for stable in [true, false] {
            for (steps, place) in places.iter().enumerate() {
                if place.raw || place.ty.has(Flags::ERROR) {
                    continue;
                }
                let ty = place.ty;
                let steps = steps - place.unsized_array as usize;
                let mut tries = vec![
                    (Ty::reference(ty, false), Some(AdjustKind::Ref(false))),
                    (Ty::reference(ty, true), Some(AdjustKind::Ref(true))),
                ];
                if !place.unsized_array {
                    tries.insert(0, (ty, None));
                    if let TyKind::Ptr(inner, true) = ty.kind() {
                        tries.push((Ty::pointer(*inner, false), Some(AdjustKind::MutToConst)));
                    }
                }
                for (ty, borrow) in tries {
                    for list in [inherent, extension] {
                        let candidate = match self.choose(list, ty, false, stable, span) {
                            Found::None => continue,
                            Found::Many(list) => return Err(list),
                            Found::One(candidate) => candidate,
                        };
                        if borrow.is_none()
                            && let TyKind::Ref(_, _, mutable) = ty.kind()
                        {
                            return Ok(Some(Pick {
                                candidate,
                                steps: steps + 1,
                                borrow: Some(AdjustKind::Ref(*mutable)),
                                unsize: false,
                            }));
                        }
                        return Ok(Some(Pick {
                            candidate,
                            steps,
                            borrow,
                            unsize: place.unsized_array,
                        }));
                    }
                }
            }
        }
        Ok(None)
    }

    pub fn method_call(
        &mut self,
        id: ExprId,
        receiver: ExprId,
        segment: &'t Segment,
        args: &'t [ExprId],
        expect: Expect,
    ) -> Ty {
        let span = self.tree.exprs[id as usize].span;
        let start = self.expr(receiver, Expect::None);
        let start = self.known(start);
        match self.method(id, receiver, start, segment, span) {
            Some(sig) => {
                let inputs: Vec<Ty> = sig.inputs().skip(1).collect();
                self.check_args(
                    span,
                    args,
                    inputs,
                    sig.output(),
                    expect,
                    sig.variadic,
                    false,
                )
            }
            None => {
                self.failed = true;
                for arg in args {
                    self.expr(*arg, Expect::None);
                }
                Ty::ERROR()
            }
        }
    }

    fn method(
        &mut self,
        id: ExprId,
        receiver: ExprId,
        start: Ty,
        segment: &'t Segment,
        span: Span,
    ) -> Option<super::ty::Sig> {
        if start.is_error() {
            return None;
        }
        if start.is_var() && self.diverging.iter().any(|ty| self.shallow(*ty) == start) {
            self.unify(start, Ty::NEVER());
        }
        let name = segment.name;
        let places = self.places(start);
        let last = places.last().unwrap().ty;
        if last.is_var() {
            let name = self.solver.types.session.interner.text(name);
            let message = format!("the type here has to be known to call {name}");
            self.problem(span, message);
            return None;
        }
        let mut inherent = Vec::new();
        for place in &places {
            self.inherent(place.ty, name, false, &mut inherent);
        }
        let extension = self.extensions(name, false);
        let pick = match self.pick(&places, &inherent, &extension, span) {
            Ok(Some(pick)) => pick,
            Ok(None) => {
                let name = self.solver.types.session.interner.text(name);
                let message = format!("{} has no method called {name}", self.show(start));
                self.problem(span, message);
                return None;
            }
            Err(list) => {
                self.ambiguous(&list, start, name, span);
                return None;
            }
        };
        let mut steps = Vec::new();
        let mut ty = start;
        for place in &places[1..] {
            if steps.len() == pick.steps {
                break;
            }
            ty = place.ty;
            steps.push(Adjust {
                kind: place.kind,
                ty,
            });
        }
        match pick.borrow {
            Some(AdjustKind::Ref(mutable)) => {
                ty = Ty::reference(ty, mutable);
                steps.push(Adjust {
                    kind: AdjustKind::Ref(mutable),
                    ty,
                });
                if pick.unsize {
                    ty = Ty::reference(places.last().unwrap().ty, mutable);
                    steps.push(Adjust {
                        kind: AdjustKind::Unsize,
                        ty,
                    });
                }
            }
            Some(kind) => {
                if let TyKind::Ptr(inner, _) = ty.kind() {
                    ty = Ty::pointer(*inner, false);
                }
                steps.push(Adjust { kind, ty });
            }
            None => {}
        }
        let item = pick.candidate.item;
        let start = match pick.candidate.source {
            Source::Impl(id) | Source::Trait(id) => self.solver.fresh_args(id, &[], span),
            Source::Bound(args) => args,
        };
        let args = self.args(item, &start, segment.args.as_deref(), true, span);
        let sig = subst(self.solver.sig(item), &args);
        let sig = self.normal(sig, span);
        self.same(span, sig.inputs().next().unwrap(), ty);
        self.write_callee(id, item, args);
        self.adjust(receiver, steps);
        self.require_item(item, args, span);
        Some(sig)
    }

    fn ambiguous(&mut self, list: &[Candidate], ty: Ty, name: Symbol, span: Span) {
        let places: Vec<String> = list
            .iter()
            .map(|candidate| self.solver.types.item_place(candidate.item))
            .collect();
        let name = self.solver.types.session.interner.text(name);
        let message = format!(
            "{name} on {} could mean several things: {}",
            self.show(ty),
            places.join(", ")
        );
        self.problem(span, message);
    }

    pub fn associated(
        &mut self,
        base: Ty,
        segment: &'t Segment,
        span: Span,
    ) -> Option<(ItemId, Args)> {
        let base = self.resolve(base);
        let name = segment.name;
        let mut inherent = Vec::new();
        self.inherent(base, name, true, &mut inherent);
        let extension = self.extensions(name, true);
        for stable in [true, false] {
            for list in [&inherent, &extension] {
                let candidate = match self.choose(list, base, true, stable, span) {
                    Found::None => continue,
                    Found::Many(list) => {
                        self.ambiguous(&list, base, name, span);
                        return Some((list[0].item, Args::empty()));
                    }
                    Found::One(candidate) => candidate,
                };
                let item = candidate.item;
                let start = match candidate.source {
                    Source::Impl(id) => {
                        let args = self.solver.fresh_args(id, &[], span);
                        let ty = super::ty::strip(self.solver.types.type_of(id));
                        let ty = self.normal(subst(ty, &args), span);
                        self.same(span, ty, base);
                        args
                    }
                    _ => {
                        let id = self.solver.types.parent(item).unwrap();
                        self.solver.fresh_args(id, &[Arg::Ty(base)], span)
                    }
                };
                let args = self.args(item, &start, segment.args.as_deref(), true, span);
                return Some((item, args));
            }
        }
        None
    }
}
