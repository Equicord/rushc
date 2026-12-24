use super::ast::{Fields, ItemKind};
use super::check::{Checker, Expect, Named};
use super::hir::*;
use super::resolve::ItemId;
use super::token::Symbol;
use super::ty::{Args, Const, FnItem, Ty, TyKind};

impl<'t> Checker<'_, '_, 't> {
    pub fn pat_reads(&self, id: PatId) -> bool {
        match &self.tree.pats[id as usize].kind {
            PatKind::Wild => false,
            PatKind::Or(list) => list.iter().all(|pat| self.pat_reads(*pat)),
            _ => true,
        }
    }

    pub fn explicit_ref(&self, id: PatId) -> Option<bool> {
        let list = |list: &[PatId]| list.iter().filter_map(|pat| self.explicit_ref(*pat)).max();
        match &self.tree.pats[id as usize].kind {
            PatKind::Bind(mode, _, inner) => {
                let own = match mode {
                    BindMode::Move => None,
                    BindMode::Ref => Some(false),
                    BindMode::RefMut => Some(true),
                };
                own.max(inner.and_then(|inner| self.explicit_ref(inner)))
            }
            PatKind::TupleStruct(_, pats, _) | PatKind::Tuple(pats, _) | PatKind::Or(pats) => {
                list(pats)
            }
            PatKind::Struct(_, fields, _) => fields
                .iter()
                .filter_map(|field| self.explicit_ref(field.1))
                .max(),
            PatKind::Slice(before, middle, after) => list(before)
                .max(middle.and_then(|middle| self.explicit_ref(middle)))
                .max(list(after)),
            PatKind::Ref(_, inner)
            | PatKind::Box(inner)
            | PatKind::Deref(inner)
            | PatKind::Guard(inner, _) => self.explicit_ref(*inner),
            _ => None,
        }
    }

    pub fn pat_top(&mut self, id: PatId, want: Ty, fixed: bool) {
        self.pat(id, want, BindMode::Move, fixed);
    }

    fn pat(&mut self, id: PatId, want: Ty, mode: BindMode, fixed: bool) {
        let tree = self.tree;
        let pat = &tree.pats[id as usize];
        let span = pat.span;
        let mut want = want;
        let mut mode = mode;
        let mut value = None;
        let mut literal = None;
        let peels = match &pat.kind {
            PatKind::Path(path) => {
                let found = self.value_path(path);
                let peels = !matches!(found.0, Named::Const(_));
                value = Some(found);
                peels
            }
            PatKind::TupleStruct(path, ..) => {
                value = Some(self.value_path(path));
                true
            }
            PatKind::Value(expr) => {
                let ty = self.expr(*expr, Expect::None);
                let ty = self.shallow(ty);
                literal = Some(ty);
                !matches!(ty.kind(), TyKind::Ref(..))
            }
            PatKind::Range(..)
            | PatKind::Struct(..)
            | PatKind::Tuple(..)
            | PatKind::Slice(..)
            | PatKind::Never => true,
            _ => false,
        };
        if peels {
            let mut peeled = Vec::new();
            loop {
                want = self.known(want);
                let TyKind::Ref(_, inner, mutable) = want.kind() else {
                    break;
                };
                peeled.push(want);
                mode = match mode {
                    BindMode::Ref => BindMode::Ref,
                    _ if *mutable => BindMode::RefMut,
                    _ => BindMode::Ref,
                };
                want = *inner;
            }
            if !peeled.is_empty() {
                self.typed.peels.insert(id, peeled);
            }
        }
        let ty = match &pat.kind {
            PatKind::Wild | PatKind::Never | PatKind::Rest => want,
            PatKind::Error => Ty::ERROR(),
            PatKind::Bind(explicit, local, inner) => {
                let mutable = tree.locals[*local as usize].mutable;
                let made = match explicit {
                    BindMode::Move if mutable => BindMode::Move,
                    BindMode::Move => mode,
                    _ => *explicit,
                };
                self.typed.modes.insert(id, made);
                let is_new = self.typed.locals[*local as usize].is_none();
                let ty = self.local(*local);
                let bound = match made {
                    BindMode::Move => want,
                    BindMode::Ref => Ty::reference(want, false),
                    BindMode::RefMut => Ty::reference(want, true),
                };
                self.same(span, bound, ty);
                if is_new {
                    self.sized.push((ty, span));
                }
                if let Some(inner) = inner {
                    self.pat(*inner, want, mode, fixed);
                }
                ty
            }
            PatKind::Value(expr) => {
                let mut ty = literal.unwrap();
                want = self.known(want);
                if let ExprKind::Lit(Lit::Bytes(_)) = &tree.exprs[*expr as usize].kind
                    && let TyKind::Ref(_, inner, _) = want.kind()
                    && let TyKind::Slice(_) = self.known(*inner).kind()
                {
                    ty = Ty::reference(Ty::new(TyKind::Slice(Ty::U8())), false);
                }
                self.same(span, want, ty);
                ty
            }
            PatKind::Range(low, high, _) => {
                for end in [low, high].into_iter().flatten() {
                    let ty = self.expr(*end, Expect::None);
                    self.same(span, want, ty);
                }
                let ty = self.known(want);
                if !ty.is_numeric() && !matches!(ty.kind(), TyKind::Char | TyKind::Error) {
                    let message = format!("ranges of {} can't be matched", self.show(ty));
                    self.problem(span, message);
                }
                ty
            }
            PatKind::Path(_) => {
                let (named, args, ty) = value.unwrap();
                self.typed.pat_values.insert(id, (named, args));
                if let Named::Fn(_) | Named::Static(_) | Named::Local(_) = named {
                    self.problem(span, "this can't be used as a pattern");
                }
                if let (Named::Ctor(_), TyKind::FnDef(..)) = (named, ty.kind()) {
                    self.problem(span, "the fields of this are missing");
                    Ty::ERROR()
                } else {
                    self.same(span, want, ty);
                    ty
                }
            }
            PatKind::TupleStruct(_, pats, rest) => {
                let (named, args, ty) = value.unwrap();
                self.typed.pat_values.insert(id, (named, args));
                let (Named::Ctor(ctor), TyKind::FnDef(..)) = (named, ty.kind()) else {
                    if !ty.is_error() {
                        self.problem(span, "a tuple struct or variant is needed here");
                    }
                    self.skip(pats);
                    return self.set(id, Ty::ERROR());
                };
                let (item, variant) = match ctor {
                    FnItem::Struct(item) => (item, 0),
                    FnItem::Variant(item, index) => (item, index),
                    FnItem::Fn(_) => unreachable!(),
                };
                let ty = Ty::new(TyKind::Adt(item, args));
                self.same(span, want, ty);
                let count = self.solver.fields(item)[variant as usize].len();
                if pats.len() > count || rest.is_none() && pats.len() < count {
                    let message = format!("this has {count} fields, not {}", pats.len());
                    self.problem(span, message);
                    self.skip(pats);
                    return self.set(id, ty);
                }
                for (index, pat) in pats.iter().enumerate() {
                    let field = place(index, pats.len(), count, *rest);
                    let want = self.field_type(item, variant, field as u32, args, span);
                    self.pat(*pat, want, mode, fixed);
                }
                ty
            }
            PatKind::Struct(path, fields, has_rest) => {
                let Some((item, variant, args)) = self.struct_path(path) else {
                    for field in fields {
                        self.pat(field.1, Ty::ERROR(), mode, fixed);
                    }
                    return self.set(id, Ty::ERROR());
                };
                self.require_item(item, args, span);
                let ty = Ty::new(TyKind::Adt(item, args));
                self.same(span, want, ty);
                let named = Named::Ctor(FnItem::Variant(item, variant));
                self.typed.pat_values.insert(id, (named, args));
                self.struct_fields(id, (item, variant, args), fields, *has_rest, mode, fixed);
                ty
            }
            PatKind::Tuple(pats, rest) => {
                let mut count = pats.len();
                if rest.is_some() {
                    want = self.known(want);
                    if let TyKind::Tuple(parts) = want.kind() {
                        count = count.max(parts.len());
                    }
                }
                let types: Vec<Ty> = (0..count).map(|_| self.var(span)).collect();
                let ty = Ty::tuple(types.iter().copied());
                if !self.same(span, want, ty) {
                    self.skip(pats);
                    return self.set(id, Ty::ERROR());
                }
                for (index, pat) in pats.iter().enumerate() {
                    let field = place(index, pats.len(), count, *rest);
                    self.pat(*pat, types[field], mode, fixed);
                }
                ty
            }
            PatKind::Slice(before, middle, after) => {
                let least = before.len() + after.len();
                want = self.known(want);
                if fixed && want.is_var() && middle.is_none() {
                    let element = self.var(span);
                    let ty = Ty::new(TyKind::Array(element, Const::usize(least as u64)));
                    self.same(span, want, ty);
                    want = ty;
                }
                let (element, inner) = match want.kind() {
                    TyKind::Slice(element) => (*element, want),
                    TyKind::Array(element, count) => {
                        let count = self.solver.table.shallow_const(*count);
                        let rest = match count.as_bits() {
                            Some(count) if count == least as u128 => 0,
                            Some(count) if count > least as u128 && middle.is_some() => {
                                count as u64 - least as u64
                            }
                            None if middle.is_none() => {
                                let ty =
                                    Ty::new(TyKind::Array(*element, Const::usize(least as u64)));
                                self.same(span, want, ty);
                                0
                            }
                            _ => {
                                let message =
                                    format!("{} doesn't fit this pattern", self.show(want));
                                self.problem(span, message);
                                0
                            }
                        };
                        (
                            *element,
                            Ty::new(TyKind::Array(*element, Const::usize(rest))),
                        )
                    }
                    _ => {
                        if !want.is_error() {
                            let message = format!(
                                "an array or slice is needed here, found {}",
                                self.show(want)
                            );
                            self.problem(span, message);
                        }
                        (Ty::ERROR(), Ty::ERROR())
                    }
                };
                for pat in before.iter().chain(after) {
                    self.pat(*pat, element, mode, fixed);
                }
                if let Some(middle) = middle {
                    self.pat(*middle, inner, mode, fixed);
                }
                want
            }
            PatKind::Ref(mutable, inner) => {
                want = self.known(want);
                let (ty, target) = match want.kind() {
                    TyKind::Ref(_, target, held) if held == mutable => (want, *target),
                    _ => {
                        let target = self.var(span);
                        let ty = Ty::reference(target, *mutable);
                        self.same(span, want, ty);
                        (ty, target)
                    }
                };
                self.pat(*inner, target, BindMode::Move, fixed);
                ty
            }
            PatKind::Box(inner) => {
                let owned = self.solver.lang.owned_box;
                let args = self.solver.fresh_args(owned, &[], span);
                let ty = Ty::new(TyKind::Adt(owned, args));
                self.same(span, want, ty);
                self.pat(*inner, args[0].ty(), mode, fixed);
                ty
            }
            PatKind::Deref(inner) => {
                want = self.known(want);
                self.require_trait(self.solver.lang.deref_pure, want, span);
                let target = self.solver.lang.deref_target;
                let target = Ty::new(TyKind::Projection(target, Args::of_types([want])));
                let target = self.normal(target, span);
                self.pat(*inner, target, mode, fixed);
                want
            }
            PatKind::Or(pats) => {
                for pat in pats {
                    self.pat(*pat, want, mode, fixed);
                }
                want
            }
            PatKind::Guard(inner, cond) => {
                self.pat(*inner, want, mode, fixed);
                self.expr_is(*cond, Ty::BOOL());
                want
            }
        };
        self.set(id, ty);
    }

    fn set(&mut self, id: PatId, ty: Ty) {
        self.typed.pats[id as usize] = Some(ty);
    }

    fn skip(&mut self, pats: &[PatId]) {
        for pat in pats {
            self.pat(*pat, Ty::ERROR(), BindMode::Move, false);
        }
    }

    fn struct_fields(
        &mut self,
        id: PatId,
        (item, variant, args): (ItemId, u32, Args),
        fields: &'t [(Symbol, PatId)],
        has_rest: bool,
        mode: BindMode,
        fixed: bool,
    ) {
        let span = self.tree.pats[id as usize].span;
        let known = self.fields_of(item, variant);
        let mut seen = vec![false; known.len()];
        let mut indexes = Vec::new();
        for (name, pat) in fields {
            let Some(index) = known.iter().position(|field| field.0 == *name) else {
                let name = self.solver.types.session.interner.text(*name);
                self.problem(span, format!("there is no field called {name}"));
                self.pat(*pat, Ty::ERROR(), mode, fixed);
                continue;
            };
            seen[index] = true;
            indexes.push(index as u32);
            let want = self.field_type(item, variant, index as u32, args, span);
            self.pat(*pat, want, mode, fixed);
        }
        self.typed.pat_fields.insert(id, indexes);
        let whole = match self.solver.types.kind(item) {
            ItemKind::Union(..) => true,
            ItemKind::Struct(_, Fields::Unit) => true,
            _ => has_rest,
        };
        if !whole && let Some(index) = seen.iter().position(|seen| !seen) {
            let name = self.solver.types.session.interner.text(known[index].0);
            self.problem(span, format!("the field {name} isn't mentioned"));
        }
    }
}

pub fn place(index: usize, given: usize, count: usize, rest: Option<usize>) -> usize {
    match rest {
        Some(at) if index >= at => index + count - given,
        _ => index,
    }
}
