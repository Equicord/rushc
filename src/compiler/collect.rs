use super::ast::{ItemKind, Polarity};
use super::hir::{self, GenericKind, Lifetime, Signature, SignatureKind, Target, Tree, TypeKind};
use super::resolve::{CrateId, ItemId, Res, Session};
use super::token::{Symbol, word};
use super::ty::*;
use std::mem::replace;
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Predicate {
    Trait(ItemId, Args),
    Projection(ItemId, Args, Arg),
    TypeOutlives(Ty, Region),
    RegionOutlives(Region, Region),
    ConstType(Const, Ty),
}

impl Fold for Predicate {
    fn fold(self, folder: &mut impl Folder) -> Predicate {
        folder.enter();
        let made = match self {
            Predicate::Trait(id, args) => Predicate::Trait(id, args.fold(folder)),
            Predicate::Projection(id, args, term) => {
                Predicate::Projection(id, args.fold(folder), term.fold(folder))
            }
            Predicate::TypeOutlives(ty, region) => {
                Predicate::TypeOutlives(ty.fold(folder), region.fold(folder))
            }
            Predicate::RegionOutlives(left, right) => {
                Predicate::RegionOutlives(left.fold(folder), right.fold(folder))
            }
            Predicate::ConstType(value, ty) => {
                Predicate::ConstType(value.fold(folder), ty.fold(folder))
            }
        };
        folder.leave();
        made
    }

    fn all_flags(self) -> Flags {
        match self {
            Predicate::Trait(_, args) => args.flags(),
            Predicate::Projection(_, args, term) => args.flags() | term.flags(),
            Predicate::TypeOutlives(ty, region) => ty.flags() | region.all_flags(),
            Predicate::RegionOutlives(left, right) => left.all_flags() | right.all_flags(),
            Predicate::ConstType(value, ty) => value.flags() | ty.flags(),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum ParamKind {
    Lifetime,
    Type {
        default: Option<hir::TypeId>,
        synthetic: bool,
    },
    Const {
        ty: hir::TypeId,
        default: Option<hir::ExprId>,
    },
}

#[derive(Clone, Copy, Debug)]
pub struct Param {
    pub name: Symbol,
    pub kind: ParamKind,
    pub owner: ItemId,
}

pub struct OpaqueData {
    pub owner: ItemId,
    pub ty: hir::TypeId,
    pub bounds: Rc<[Predicate]>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Origin {
    Signature,
    Nested,
    Body,
}

#[derive(Clone, Copy, Debug)]
pub struct AnonData {
    pub owner: ItemId,
    pub origin: Origin,
    pub expr: hir::ExprId,
    pub ty: Ty,
}

pub trait Holes {
    fn ty(&mut self, span: hir::Span) -> Ty;
    fn konst(&mut self, ty: Ty, span: hir::Span) -> Const;
}

pub const ASYNC_OUTPUT: hir::TypeId = u32::MAX;
const DYN_SELF: u32 = u32::MAX;

pub struct Types<'s> {
    pub session: &'s mut Session,
    signatures: Map<ItemId, Rc<Signature>>,
    params: Map<ItemId, Rc<[Param]>>,
    types: Map<ItemId, Option<Ty>>,
    fields: Map<ItemId, Rc<[Rc<[Ty]>]>>,
    sigs: Map<ItemId, Sig>,
    predicates: Map<ItemId, Rc<[Predicate]>>,
    supers: Map<ItemId, Rc<[Predicate]>>,
    item_bounds: Map<ItemId, Rc<[Predicate]>>,
    trait_refs: Map<ItemId, Option<(ItemId, Args)>>,
    pub opaques: Vec<OpaqueData>,
    opaque_ids: Map<(ItemId, hir::TypeId), OpaqueId>,
    pub anons: Vec<AnonData>,
    anon_ids: Map<(ItemId, Origin, hir::ExprId), AnonId>,
}

#[derive(Clone, Copy)]
enum Elide {
    Fresh,
    Bound,
    Is(Region, u32),
    Erased,
}

pub struct Lowering<'a, 's, 't> {
    pub types: &'a mut Types<'s>,
    owner: ItemId,
    tree: &'t Tree,
    in_body: bool,
    origin: Origin,
    counts: Vec<u32>,
    frames: Vec<(u32, u32)>,
    elide: Elide,
    fresh: u32,
    seen: Vec<(Region, u32)>,
    object: Option<(Region, u32)>,
    holes: Option<&'a mut dyn Holes>,
    pub loose: bool,
    params_seen: usize,
}

pub fn literal_text(session: &Session, symbol: Symbol) -> &str {
    session.interner.text(symbol).trim_matches('"')
}

impl<'s> Types<'s> {
    pub fn new(session: &'s mut Session) -> Self {
        Types {
            session,
            signatures: Map::default(),
            params: Map::default(),
            types: Map::default(),
            fields: Map::default(),
            sigs: Map::default(),
            predicates: Map::default(),
            supers: Map::default(),
            item_bounds: Map::default(),
            trait_refs: Map::default(),
            opaques: Vec::new(),
            opaque_ids: Map::default(),
            anons: Vec::new(),
            anon_ids: Map::default(),
        }
    }

    pub fn array_length(&self, count: Const) -> Option<u64> {
        use hir::ExprKind;
        fn literal_usize(tree: &Tree, id: hir::ExprId) -> Option<u64> {
            use hir::Binary;
            match tree.exprs[id as usize].kind {
                ExprKind::Lit(hir::Lit::Int(value, word::EMPTY | word::USIZE)) => {
                    u64::try_from(value).ok()
                }
                ExprKind::Binary(op, left, right) => {
                    let a = literal_usize(tree, left)?;
                    let b = literal_usize(tree, right)?;
                    match op {
                        Binary::Add => a.checked_add(b),
                        Binary::Sub => a.checked_sub(b),
                        Binary::Mul => a.checked_mul(b),
                        Binary::Div => a.checked_div(b),
                        Binary::Rem => a.checked_rem(b),
                        Binary::BitAnd => Some(a & b),
                        Binary::BitOr => Some(a | b),
                        Binary::BitXor => Some(a ^ b),
                        Binary::Shl => a.checked_shl(b.try_into().ok()?),
                        Binary::Shr => a.checked_shr(b.try_into().ok()?),
                        _ => None,
                    }
                }
                _ => None,
            }
        }
        let ConstKind::Unevaluated(ConstDef::Anon(id), _) = *count.kind() else {
            return u64::try_from(count.as_bits()?).ok();
        };
        let data = self.anons[id as usize];
        if data.origin != Origin::Signature || data.ty != Ty::USIZE() {
            return None;
        }
        literal_usize(&self.signatures.get(&data.owner)?.tree, data.expr)
    }

    pub fn kind(&self, item: ItemId) -> &ItemKind {
        &self.session.items[item as usize].item.kind
    }

    pub fn name(&self, item: ItemId) -> Symbol {
        self.session.items[item as usize].item.name.text
    }

    pub fn parent(&self, item: ItemId) -> Option<ItemId> {
        self.session.items[item as usize].parent
    }

    pub fn crate_of(&self, item: ItemId) -> CrateId {
        let module = self.session.items[item as usize].module;
        self.session.modules[module as usize].krate
    }

    pub fn is_default(&self, item: ItemId) -> bool {
        self.session.items[item as usize].item.is_default
    }

    pub fn discriminant(&self, item: ItemId) -> Ty {
        self.attribute_words(item, "repr")
            .into_iter()
            .find_map(int_named)
            .map_or(Ty::ISIZE(), Ty::int)
    }

    pub fn attribute_words(&self, item: ItemId, name: &str) -> Vec<Symbol> {
        let data = &self.session.items[item as usize];
        let tokens = &self.session.buffers[data.buffer as usize];
        data.metas
            .iter()
            .map(|meta| &tokens[meta.start as usize..meta.end as usize])
            .filter(|meta| self.session.interner.text(meta[0].symbol) == name)
            .flat_map(|meta| meta.iter().map(|token| token.symbol))
            .collect()
    }

    pub fn has_attribute(&self, item: ItemId, name: &str) -> bool {
        !self.attribute_words(item, name).is_empty()
    }

    pub fn is_trait(&self, item: ItemId) -> bool {
        matches!(
            self.kind(item),
            ItemKind::Trait(_) | ItemKind::TraitAlias(..)
        )
    }

    pub fn is_foreign(&self, item: ItemId) -> bool {
        self.parent(item)
            .is_some_and(|parent| matches!(self.kind(parent), ItemKind::Extern(..)))
    }

    pub fn is_auto(&self, item: ItemId) -> bool {
        matches!(self.kind(item), ItemKind::Trait(data) if data.is_auto)
    }

    pub fn res_item(&self, res: Res) -> Option<ItemId> {
        match res {
            Res::Item(item) | Res::Ctor(item) | Res::Variant(item, _) => Some(item),
            Res::Module(module) => self.session.modules[module as usize].item,
            _ => None,
        }
    }

    pub fn lang(&mut self, name: &str) -> Option<ItemId> {
        let name = self.session.interner.intern(name);
        let res = *self.session.lang.get(&name)?;
        self.res_item(res)
    }

    pub fn signature(&mut self, item: ItemId) -> Rc<Signature> {
        if let Some(found) = self.signatures.get(&item) {
            return found.clone();
        }
        let made = Rc::new(self.session.signature(item));
        self.signatures.insert(item, made.clone());
        made
    }

    pub fn params(&mut self, item: ItemId) -> Rc<[Param]> {
        if let Some(found) = self.params.get(&item) {
            return found.clone();
        }
        let signature = self.signature(item);
        let mut list = match signature.generics.parent {
            Some(parent) => self.params(parent).to_vec(),
            None => Vec::new(),
        };
        for param in &signature.generics.params {
            list.push(Param {
                name: param.name,
                kind: match param.kind {
                    GenericKind::Lifetime => ParamKind::Lifetime,
                    GenericKind::Type { default, synthetic } => {
                        ParamKind::Type { default, synthetic }
                    }
                    GenericKind::Const { ty, default } => ParamKind::Const { ty, default },
                },
                owner: item,
            });
        }
        let list: Rc<[Param]> = list.into();
        self.params.insert(item, list.clone());
        list
    }

    pub fn identity(&mut self, item: ItemId) -> Args {
        let list = self.params(item);
        let list = list.iter().enumerate().map(|(index, param)| {
            let index = index as u32;
            match param.kind {
                ParamKind::Lifetime => Arg::Region(Region::Param(index)),
                ParamKind::Type { .. } => Arg::Ty(Ty::new(TyKind::Param(index, param.name))),
                ParamKind::Const { .. } => {
                    Arg::Const(Const::new(ConstKind::Param(index, param.name)))
                }
            }
        });
        Args::new(list.collect())
    }

    pub fn own_params(&mut self, item: ItemId) -> usize {
        let first = self.signature(item).generics.first as usize;
        self.params(item).len() - first
    }

    fn lowering<'a, 't>(
        &'a mut self,
        owner: ItemId,
        tree: &'t Tree,
        elide: Elide,
    ) -> Lowering<'a, 's, 't> {
        Lowering {
            types: self,
            owner,
            tree,
            in_body: false,
            origin: Origin::Signature,
            counts: vec![0],
            frames: Vec::new(),
            elide,
            fresh: 0,
            seen: Vec::new(),
            object: None,
            holes: None,
            loose: false,
            params_seen: usize::MAX,
        }
    }

    pub fn in_body<'a, 't>(
        &'a mut self,
        owner: ItemId,
        tree: &'t Tree,
        holes: &'a mut dyn Holes,
        origin: Origin,
    ) -> Lowering<'a, 's, 't> {
        let mut lowering = self.lowering(owner, tree, Elide::Erased);
        lowering.in_body = true;
        lowering.origin = origin;
        lowering.holes = Some(holes);
        lowering
    }

    pub fn type_of(&mut self, item: ItemId) -> Ty {
        match self.types.get(&item) {
            Some(Some(ty)) => return *ty,
            Some(None) => {
                let at = self.item_start(item);
                self.session.problem(at, "this type refers to itself");
                return Ty::ERROR();
            }
            None => {}
        }
        self.types.insert(item, None);
        let signature = self.signature(item);
        let fixed = Elide::Is(Region::Static, 0);
        let ty = match &signature.kind {
            SignatureKind::Value(ty) => self.lowering(item, &signature.tree, fixed).ty(*ty),
            SignatureKind::Alias(_, Some(ty)) => {
                self.lowering(item, &signature.tree, fixed).ty(*ty)
            }
            SignatureKind::Impl(_, ty) => {
                self.lowering(item, &signature.tree, Elide::Fresh).ty(*ty)
            }
            SignatureKind::Struct(_) | SignatureKind::Union(_) | SignatureKind::Enum(_) => {
                let args = self.identity(item);
                Ty::new(TyKind::Adt(item, args))
            }
            _ if self.is_foreign(item) => Ty::new(TyKind::Foreign(item)),
            _ => Ty::ERROR(),
        };
        self.types.insert(item, Some(ty));
        ty
    }

    pub fn has_type(&mut self, item: ItemId) -> bool {
        !matches!(
            self.signature(item).kind,
            SignatureKind::Alias(_, None) | SignatureKind::None
        )
    }

    fn item_start(&self, item: ItemId) -> u32 {
        let data = &self.session.items[item as usize];
        self.session.buffers[data.buffer as usize]
            .get(data.item.at as usize)
            .map_or(0, |token| token.start)
    }

    pub fn fields(&mut self, item: ItemId) -> Rc<[Rc<[Ty]>]> {
        if let Some(found) = self.fields.get(&item) {
            return found.clone();
        }
        let signature = self.signature(item);
        let mut lists: Vec<&[hir::Field]> = Vec::new();
        match &signature.kind {
            SignatureKind::Struct(fields) | SignatureKind::Union(fields) => lists.push(fields),
            SignatureKind::Enum(variants) => {
                lists.extend(variants.iter().map(|variant| &variant.fields[..]))
            }
            _ => {}
        }
        let fixed = Elide::Is(Region::Static, 0);
        let mut lowering = self.lowering(item, &signature.tree, fixed);
        let made: Rc<[Rc<[Ty]>]> = lists
            .iter()
            .map(|list| list.iter().map(|field| lowering.ty(field.ty)).collect())
            .collect();
        self.fields.insert(item, made.clone());
        made
    }

    pub fn abi(&mut self, name: Option<Symbol>) -> Abi {
        let Some(name) = name else {
            return Abi::Rust;
        };
        if name == word::EXTERN {
            return Abi::C { unwind: false };
        }
        let text = literal_text(self.session, name).to_string();
        let (base, unwind) = match text.strip_suffix("-unwind") {
            Some(base) => (base, true),
            None => (&text[..], false),
        };
        match base {
            "Rust" => Abi::Rust,
            "rust-call" => Abi::RustCall,
            "rust-intrinsic" => Abi::RustIntrinsic,
            "rust-cold" => Abi::RustCold,
            "C" | "cdecl" => Abi::C { unwind },
            "system" => Abi::System { unwind },
            "win64" => Abi::Win64 { unwind },
            "sysv64" => Abi::Sysv64 { unwind },
            "vectorcall" => Abi::Vectorcall { unwind },
            "efiapi" => Abi::Efiapi,
            "unadjusted" => Abi::Unadjusted,
            "custom" => Abi::Custom,
            _ => Abi::Other(self.session.interner.intern(&text)),
        }
    }

    pub fn fn_sig(&mut self, item: ItemId) -> Sig {
        if let Some(found) = self.sigs.get(&item) {
            return *found;
        }
        let signature = self.signature(item);
        let data = self.session.items[item as usize].item.clone();
        let (
            SignatureKind::Fn {
                params,
                output,
                has_self,
                variadic,
            },
            ItemKind::Fn(data),
        ) = (&signature.kind, &data.kind)
        else {
            return Sig {
                types: Args::of_types([Ty::ERROR()]),
                is_unsafe: false,
                variadic: false,
                abi: Abi::Rust,
            };
        };
        let foreign = self
            .parent(item)
            .and_then(|parent| match self.kind(parent) {
                ItemKind::Extern(abi, _) => Some(*abi),
                _ => None,
            });
        let abi = match foreign {
            Some(abi) => self.abi(Some(abi.unwrap_or(word::EXTERN))),
            None if data.is_extern => self.abi(Some(data.abi.unwrap_or(word::EXTERN))),
            None => Abi::Rust,
        };
        let self_ty = match self.parent(item) {
            Some(parent) if matches!(self.kind(parent), ItemKind::Impl(_)) => {
                Some(self.type_of(parent))
            }
            Some(parent) if self.is_trait(parent) => Some(self.identity(parent)[0].ty()),
            _ => None,
        };
        let mut lowering = self.lowering(item, &signature.tree, Elide::Fresh);
        let mut types: Vec<_> = params.iter().map(|ty| lowering.ty(*ty)).collect();
        let mut chosen = None;
        if *has_self && let Some(self_ty) = self_ty {
            let bare = erase(self_ty);
            types[0].walk(&mut |ty| {
                if let TyKind::Ref(region, inner, _) = ty.kind()
                    && chosen.is_none()
                    && erase(*inner) == bare
                {
                    chosen = Some(*region);
                }
            });
        }
        let chosen = chosen.or_else(|| lowering.only(0));
        lowering.elide = Elide::Is(chosen.unwrap_or(Region::Static), 0);
        let mut result = match output {
            Some(output) => lowering.ty(*output),
            None => Ty::UNIT(),
        };
        if data.is_async {
            result = lowering.future(result);
        }
        types.push(result);
        let sig = Sig {
            types: Args::of_types(types),
            is_unsafe: data.is_unsafe || foreign.is_some() && !data.is_safe,
            variadic: *variadic,
            abi,
        };
        self.sigs.insert(item, sig);
        sig
    }

    pub fn trait_ref(&mut self, item: ItemId) -> Option<(ItemId, Args)> {
        if let Some(found) = self.trait_refs.get(&item) {
            return *found;
        }
        let signature = self.signature(item);
        let SignatureKind::Impl(Some(path), _) = &signature.kind else {
            return None;
        };
        let self_ty = self.type_of(item);
        let made = self
            .lowering(item, &signature.tree, Elide::Fresh)
            .trait_ref(path, self_ty);
        self.trait_refs.insert(item, made);
        made
    }

    pub fn predicates(&mut self, item: ItemId) -> Rc<[Predicate]> {
        if let Some(found) = self.predicates.get(&item) {
            return found.clone();
        }
        let signature = self.signature(item);
        let generics = &signature.generics;
        let is_trait = self.is_trait(item);
        let mut found = Vec::new();
        let args = self.identity(item);
        if is_trait {
            found.push(Predicate::Trait(item, args));
        }
        for index in generics.first as usize..args.len() {
            if let Arg::Ty(ty) = args[index]
                && !(is_trait && index == 0)
            {
                self.sized_default(
                    ty,
                    generics.clauses.iter().filter_map(|clause| match clause {
                        hir::Clause::Type { ty, bounds, .. }
                            if is_param(&signature.tree, *ty, index as u32) =>
                        {
                            Some(&bounds[..])
                        }
                        _ => None,
                    }),
                    true,
                    &mut found,
                );
            }
        }
        for (param, arg) in generics.params.iter().zip(&args[generics.first as usize..]) {
            if let (GenericKind::Const { ty, .. }, Arg::Const(value)) = (&param.kind, arg) {
                let ty = self
                    .lowering(item, &signature.tree, Elide::Is(Region::Static, 0))
                    .ty(*ty);
                found.push(Predicate::ConstType(*value, ty));
            }
        }
        for clause in &generics.clauses {
            let mut lowering = self.lowering(item, &signature.tree, Elide::Fresh);
            match clause {
                hir::Clause::Lifetime(lifetime, bounds) => {
                    let left = lowering.region(*lifetime);
                    for bound in bounds {
                        let right = lowering.region(*bound);
                        found.push(Predicate::RegionOutlives(left, right));
                    }
                }
                hir::Clause::Type {
                    lifetimes,
                    ty,
                    bounds,
                } => {
                    lowering.bind(*lifetimes);
                    let ty = lowering.ty(*ty);
                    for bound in bounds {
                        lowering.bound(ty, bound, &mut found);
                    }
                }
            }
        }
        if is_trait {
            let supers = self.super_predicates(item);
            found.extend(supers.iter().copied());
        }
        let mut seen = Set::default();
        found.retain(|predicate| seen.insert(*predicate));
        let found: Rc<[Predicate]> = found.into();
        self.predicates.insert(item, found.clone());
        found
    }

    fn sized_default<'b>(
        &mut self,
        ty: Ty,
        bounds: impl Iterator<Item = &'b [hir::Bound]>,
        sized: bool,
        found: &mut Vec<Predicate>,
    ) {
        let list = ["sized", "meta_sized", "pointee_sized"].map(|name| self.lang(name));
        let mut relaxed = !sized;
        for bound in bounds.flatten() {
            let hir::Bound::Trait(bound) = bound else {
                continue;
            };
            let Target::Def(res) = bound.path.target else {
                continue;
            };
            let id = self.res_item(res);
            if id.is_some() && list.contains(&id) {
                if bound.polarity == Polarity::Positive {
                    return;
                }
                relaxed = true;
            }
        }
        if let Some(id) = if relaxed { list[1] } else { list[0] } {
            found.push(Predicate::Trait(id, Args::new(vec![Arg::Ty(ty)])));
        }
    }

    pub fn super_predicates(&mut self, item: ItemId) -> Rc<[Predicate]> {
        if let Some(found) = self.supers.get(&item) {
            return found.clone();
        }
        let signature = self.signature(item);
        let SignatureKind::Trait(bounds) = &signature.kind else {
            return Rc::new([]);
        };
        let self_ty = self.identity(item)[0].ty();
        let mut found = Vec::new();
        let on_self = self_clauses(&signature);
        let is_marker = ["sized", "meta_sized", "pointee_sized"]
            .into_iter()
            .any(|name| self.lang(name) == Some(item));
        if !is_marker && !self.is_auto(item) {
            self.sized_default(self_ty, [&bounds[..]].into_iter(), false, &mut found);
        }
        let mut lowering = self.lowering(item, &signature.tree, Elide::Fresh);
        for bound in bounds {
            lowering.bound(self_ty, bound, &mut found);
        }
        for bound in on_self.into_iter().flatten() {
            lowering.bind(0);
            lowering.bound(self_ty, bound, &mut found);
            lowering.frames.pop();
        }
        let found: Rc<[Predicate]> = found.into();
        self.supers.insert(item, found.clone());
        found
    }

    pub fn item_bounds(&mut self, item: ItemId) -> Rc<[Predicate]> {
        if let Some(found) = self.item_bounds.get(&item) {
            return found.clone();
        }
        let signature = self.signature(item);
        let SignatureKind::Alias(bounds, _) = &signature.kind else {
            return Rc::new([]);
        };
        let args = self.identity(item);
        let ty = Ty::new(TyKind::Projection(item, args));
        let mut found = Vec::new();
        self.sized_default(ty, [&bounds[..]].into_iter(), true, &mut found);
        let mut lowering = self.lowering(item, &signature.tree, Elide::Fresh);
        for bound in bounds {
            lowering.bound(ty, bound, &mut found);
        }
        let found: Rc<[Predicate]> = found.into();
        self.item_bounds.insert(item, found.clone());
        found
    }

    pub fn member(&self, item: ItemId, name: Symbol, types: bool) -> Option<ItemId> {
        let members = &self.session.items[item as usize].members;
        members.iter().copied().find(|member| {
            self.name(*member) == name
                && matches!(self.kind(*member), ItemKind::TypeAlias { .. }) == types
        })
    }

    fn trait_bounds<'b>(
        &self,
        bounds: impl IntoIterator<Item = &'b hir::Bound>,
    ) -> Vec<(ItemId, &'b hir::TraitBound)> {
        bounds
            .into_iter()
            .filter_map(|bound| match bound {
                hir::Bound::Trait(bound) if bound.polarity == Polarity::Positive => {
                    let Target::Def(res) = bound.path.target else {
                        return None;
                    };
                    Some((self.res_item(res)?, bound))
                }
                _ => None,
            })
            .collect()
    }

    pub fn declares(&mut self, item: ItemId, name: Symbol, types: bool) -> bool {
        self.declares_inside(item, name, types, &mut Vec::new())
    }

    fn declares_inside(
        &mut self,
        item: ItemId,
        name: Symbol,
        types: bool,
        seen: &mut Vec<ItemId>,
    ) -> bool {
        if seen.contains(&item) {
            return false;
        }
        seen.push(item);
        if self.member(item, name, types).is_some() {
            return true;
        }
        let signature = self.signature(item);
        let SignatureKind::Trait(bounds) = &signature.kind else {
            return false;
        };
        let on_self = self_clauses(&signature);
        self.trait_bounds(bounds.iter().chain(on_self.into_iter().flatten()))
            .into_iter()
            .any(|(id, _)| self.declares_inside(id, name, types, seen))
    }

    pub fn climb(
        &mut self,
        item: ItemId,
        args: Args,
        name: Symbol,
        types: bool,
    ) -> Option<(ItemId, Args)> {
        if let Some(member) = self.member(item, name, types) {
            return Some((member, args));
        }
        let signature = self.signature(item);
        let SignatureKind::Trait(bounds) = &signature.kind else {
            return None;
        };
        let self_ty = self.identity(item)[0].ty();
        let own = bounds.iter().map(|bound| (bound, false));
        let on_self = self_clauses(&signature);
        let on_self = on_self.into_iter().flatten().map(|bound| (bound, true));
        for (bound, inside) in own.chain(on_self) {
            let Some(&(id, bound)) = self.trait_bounds([bound]).first() else {
                continue;
            };
            if !self.declares(id, name, types) {
                continue;
            }
            let mut lowering = self.lowering(item, &signature.tree, Elide::Fresh);
            if inside {
                lowering.bind(0);
            }
            lowering.bind(bound.lifetimes);
            let (id, found) = lowering.trait_ref(&bound.path, self_ty)?;
            return self.climb(id, subst(found, &args), name, types);
        }
        None
    }

    pub fn param_member(
        &mut self,
        owner: ItemId,
        index: u32,
        name: Symbol,
        types: bool,
    ) -> Option<(ItemId, Args)> {
        let mut next = Some(owner);
        while let Some(item) = next {
            next = self.parent(item);
            if index == 0 && self.is_trait(item) && self.declares(item, name, types) {
                let args = self.identity(item);
                return self.climb(item, args, name, types);
            }
            let signature = self.signature(item);
            for clause in &signature.generics.clauses {
                let hir::Clause::Type {
                    lifetimes,
                    ty,
                    bounds,
                } = clause
                else {
                    continue;
                };
                if !is_param(&signature.tree, *ty, index) {
                    continue;
                }
                for (id, bound) in self.trait_bounds(bounds) {
                    if !self.declares(id, name, types) {
                        continue;
                    }
                    let self_ty = self.identity(item)[index as usize].ty();
                    let mut lowering = self.lowering(item, &signature.tree, Elide::Fresh);
                    lowering.bind(*lifetimes);
                    lowering.bind(bound.lifetimes);
                    let (id, args) = lowering.trait_ref(&bound.path, self_ty)?;
                    return self.climb(id, args, name, types);
                }
            }
        }
        None
    }

    pub fn path_text(&self, item: ItemId) -> String {
        let text = |symbol| self.session.interner.text(symbol);
        let mut path = vec![text(self.name(item))];
        if let Some(parent) = self.parent(item)
            && self.is_trait(parent)
        {
            path.push(text(self.name(parent)));
        }
        let mut module = Some(self.session.items[item as usize].module);
        while let Some(id) = module {
            let data = &self.session.modules[id as usize];
            if !data.is_block {
                path.push(text(data.name));
            }
            module = data.parent;
        }
        path.reverse();
        path.join("::")
    }
}

fn is_param(tree: &Tree, ty: hir::TypeId, index: u32) -> bool {
    matches!(
        &tree.types[ty as usize].kind,
        TypeKind::Path(path)
            if path.target == Target::Param(index) && path.resolved == path.segments.len()
    )
}

fn self_clauses(signature: &Signature) -> Vec<&[hir::Bound]> {
    let clauses = signature.generics.clauses.iter();
    clauses
        .filter_map(|clause| match clause {
            hir::Clause::Type { ty, bounds, .. } if is_param(&signature.tree, *ty, 0) => {
                Some(&bounds[..])
            }
            _ => None,
        })
        .collect()
}

pub fn int_named(name: Symbol) -> Option<Int> {
    Some(match name {
        word::I8 => Int::I8,
        word::I16 => Int::I16,
        word::I32 => Int::I32,
        word::I64 => Int::I64,
        word::I128 => Int::I128,
        word::ISIZE => Int::Isize,
        word::U8 => Int::U8,
        word::U16 => Int::U16,
        word::U32 => Int::U32,
        word::U64 => Int::U64,
        word::U128 => Int::U128,
        word::USIZE => Int::Usize,
        _ => return None,
    })
}

pub fn float_named(name: Symbol) -> Option<Float> {
    Some(match name {
        word::F16 => Float::F16,
        word::F32 => Float::F32,
        word::F64 => Float::F64,
        word::F128 => Float::F128,
        _ => return None,
    })
}

pub fn primitive(name: Symbol) -> Ty {
    if let Some(int) = int_named(name) {
        return Ty::int(int);
    }
    if let Some(float) = float_named(name) {
        return Ty::new(TyKind::Float(float));
    }
    match name {
        word::BOOL => Ty::BOOL(),
        word::CHAR => Ty::CHAR(),
        word::STR => Ty::STR(),
        _ => Ty::ERROR(),
    }
}

impl Lowering<'_, '_, '_> {
    fn level(&self) -> u32 {
        self.counts.len() as u32 - 1
    }

    fn bind(&mut self, lifetimes: u32) {
        let level = self.level();
        let count = &mut self.counts[level as usize];
        self.frames.push((level, *count));
        *count += lifetimes;
    }

    fn shifted(&self, region: Region, level: u32) -> Region {
        match region {
            Region::Bound(depth, index) => Region::Bound(depth + self.level() - level, index),
            _ => region,
        }
    }

    fn only(&self, from: usize) -> Option<Region> {
        let level = self.level();
        let mut found = self.seen[from..].iter().filter(|seen| seen.1 <= level);
        let first = *found.next()?;
        found
            .all(|seen| *seen == first)
            .then(|| self.shifted(first.0, first.1))
    }

    fn note(&mut self, region: Region) {
        if self.in_body {
            return;
        }
        self.seen.push(match region {
            Region::Bound(depth, index) => (Region::Bound(0, index), self.level() - depth),
            _ => (region, 0),
        });
    }

    fn elided(&mut self) -> Region {
        let region = self.elided_region();
        self.note(region);
        region
    }

    fn elided_region(&mut self) -> Region {
        match self.elide {
            Elide::Fresh => {
                self.fresh += 1;
                Region::Anon(self.fresh - 1)
            }
            Elide::Bound => {
                let level = self.level() as usize;
                self.counts[level] += 1;
                Region::Bound(0, self.counts[level] - 1)
            }
            Elide::Is(region, level) => self.shifted(region, level),
            Elide::Erased => Region::Erased,
        }
    }

    pub fn region(&mut self, lifetime: Lifetime) -> Region {
        let region = match lifetime {
            Lifetime::Bound(depth, index) => {
                let (level, offset) = self.frames[self.frames.len() - 1 - depth as usize];
                Region::Bound(self.level() - level, offset + index)
            }
            Lifetime::Infer | Lifetime::ObjectDefault => return self.elided(),
            _ if self.in_body => Region::Erased,
            Lifetime::Param(index) => Region::Param(index),
            Lifetime::Static => Region::Static,
        };
        self.note(region);
        region
    }

    fn problem(&mut self, span: hir::Span, message: &str) {
        self.types.session.problem(span.at, message);
    }

    fn future(&mut self, output: Ty) -> Ty {
        let owner = self.owner;
        let args = self.types.identity(owner);
        let id = match self.types.opaque_ids.get(&(owner, ASYNC_OUTPUT)) {
            Some(id) => *id,
            None => {
                let id = self.types.opaques.len() as OpaqueId;
                let itself = Args::of_types([Ty::new(TyKind::Opaque(id, args))]);
                let mut bounds = Vec::new();
                for name in ["sized", "future_trait"] {
                    let found = self.types.lang(name);
                    bounds.extend(found.map(|found| Predicate::Trait(found, itself)));
                }
                if let Some(assoc) = self.types.lang("future_output") {
                    bounds.push(Predicate::Projection(assoc, itself, Arg::Ty(output)));
                }
                self.types.opaques.push(OpaqueData {
                    owner,
                    ty: ASYNC_OUTPUT,
                    bounds: bounds.into(),
                });
                self.types.opaque_ids.insert((owner, ASYNC_OUTPUT), id);
                id
            }
        };
        Ty::new(TyKind::Opaque(id, args))
    }

    fn opaque(&mut self, ty: hir::TypeId, bounds: &[hir::Bound]) -> Ty {
        let owner = self.owner;
        let args = self.types.identity(owner);
        if let Some(id) = self.types.opaque_ids.get(&(owner, ty)) {
            return Ty::new(TyKind::Opaque(*id, args));
        }
        let id = self.types.opaques.len() as OpaqueId;
        self.types.opaque_ids.insert((owner, ty), id);
        self.types.opaques.push(OpaqueData {
            owner,
            ty,
            bounds: Rc::new([]),
        });
        let made = Ty::new(TyKind::Opaque(id, args));
        let mut found = Vec::new();
        self.types
            .sized_default(made, [bounds].into_iter(), true, &mut found);
        let level = self.level();
        if let Elide::Bound = self.elide {
            self.elide = Elide::Is(Region::Erased, level);
        }
        for bound in bounds {
            self.bound(made, bound, &mut found);
        }
        self.types.opaques[id as usize].bounds = found.into();
        made
    }

    pub fn ty(&mut self, id: hir::TypeId) -> Ty {
        let tree = self.tree;
        let ty = &tree.types[id as usize];
        match &ty.kind {
            TypeKind::Path(path) => {
                let loose = replace(&mut self.loose, false);
                let ty = self.path_ty(path);
                self.loose = loose;
                ty
            }
            TypeKind::Ref(lifetime, mutable, inner) => {
                let region = self.region(*lifetime);
                let level = self.level();
                let object = self.object.replace((region, level));
                let inner = self.ty(*inner);
                self.object = object;
                Ty::new(TyKind::Ref(region, inner, *mutable))
            }
            TypeKind::Ptr(mutable, inner) => Ty::pointer(self.ty(*inner), *mutable),
            TypeKind::Slice(inner) => Ty::new(TyKind::Slice(self.ty(*inner))),
            TypeKind::Array(inner, count) => {
                let inner = self.ty(*inner);
                let count = self.konst(*count, Ty::USIZE());
                Ty::new(TyKind::Array(inner, count))
            }
            TypeKind::Tuple(parts) => {
                let parts: Vec<_> = parts.iter().map(|part| self.ty(*part)).collect();
                Ty::tuple(parts)
            }
            TypeKind::Fn(data) => {
                self.counts.push(0);
                self.bind(data.lifetimes);
                let object = self.object.take();
                let types = self.fn_types(&data.params, data.output);
                self.object = object;
                self.frames.pop();
                self.counts.pop();
                Ty::new(TyKind::FnPtr(Sig {
                    types: Args::of_types(types),
                    is_unsafe: data.is_unsafe,
                    variadic: data.variadic,
                    abi: self.types.abi(data.abi),
                }))
            }
            TypeKind::Opaque(bounds) => self.opaque(id, bounds),
            TypeKind::Dyn(bounds, lifetime) => self.dynamic(bounds, *lifetime, ty.span),
            TypeKind::Pattern(inner, pat) => {
                let inner = self.ty(*inner);
                let mut list = Vec::new();
                self.ranges(inner, *pat, &mut list);
                Ty::new(TyKind::Pattern(
                    inner,
                    PatternRange::Ranges(Args::new(list)),
                ))
            }
            TypeKind::NotNull(inner) => {
                Ty::new(TyKind::Pattern(self.ty(*inner), PatternRange::NotNull))
            }
            TypeKind::UnsafeBinder(lifetimes, inner) => {
                self.counts.push(0);
                self.bind(*lifetimes);
                let inner = self.ty(*inner);
                self.frames.pop();
                self.counts.pop();
                Ty::new(TyKind::UnsafeBinder(inner))
            }
            TypeKind::Never => Ty::NEVER(),
            TypeKind::Infer => match &mut self.holes {
                Some(holes) => holes.ty(ty.span),
                None => {
                    self.problem(ty.span, "the type has to be written out here");
                    Ty::ERROR()
                }
            },
            TypeKind::Error => Ty::ERROR(),
        }
    }

    fn fn_types(&mut self, params: &[hir::TypeId], output: Option<hir::TypeId>) -> Vec<Ty> {
        let elide = replace(&mut self.elide, Elide::Bound);
        let seen = self.seen.len();
        let mut types: Vec<_> = params.iter().map(|ty| self.ty(*ty)).collect();
        let only = self.only(seen).unwrap_or(Region::Erased);
        self.elide = Elide::Is(only, self.level());
        types.push(match output {
            Some(output) => self.ty(output),
            None => Ty::UNIT(),
        });
        self.elide = elide;
        types
    }

    fn ranges(&mut self, ty: Ty, pat: hir::PatId, list: &mut Vec<Arg>) {
        let tree = self.tree;
        let bits = match ty.kind() {
            TyKind::Int(int) => (int.bits(), int.signed()),
            _ => (21, false),
        };
        let all = u128::MAX >> (128 - bits.0);
        let (lowest, highest) = match (ty.kind(), bits.1) {
            (TyKind::Char, _) => (0, 0x10ffff),
            (_, true) => (1 << (bits.0 - 1), all >> 1),
            _ => (0, all),
        };
        match &tree.pats[pat as usize].kind {
            hir::PatKind::Range(low, high, inclusive) => {
                let low = match low {
                    Some(low) => self.konst(*low, ty),
                    None => Const::scalar(ty, lowest),
                };
                let exclusive = high.is_some() && !inclusive;
                let high = match high {
                    Some(high) => self.konst(*high, ty),
                    None => Const::scalar(ty, highest),
                };
                let exclusive = Const::scalar(Ty::BOOL(), exclusive as u128);
                list.extend([low, high, exclusive].map(Arg::Const));
            }
            hir::PatKind::Or(parts) => {
                for part in parts {
                    self.ranges(ty, *part, list);
                }
            }
            _ => self.problem(
                tree.pats[pat as usize].span,
                "only ranges can restrict a type",
            ),
        }
    }

    fn dynamic(&mut self, bounds: &[hir::Bound], lifetime: Lifetime, span: hir::Span) -> Ty {
        let itself = Ty::new(TyKind::Param(DYN_SELF, word::SELF_TYPE));
        self.counts.push(0);
        let mut found = Vec::new();
        for bound in bounds {
            self.bound(itself, bound, &mut found);
        }
        self.counts.pop();
        let mut principal = None;
        let mut autos = Vec::new();
        let mut projections: Vec<(ItemId, Args, Arg)> = Vec::new();
        let mut outlives = Vec::new();
        let mut index = 0;
        let mut seen = Set::default();
        while let Some(predicate) = found.get(index).copied() {
            index += 1;
            if !seen.insert(predicate) {
                continue;
            }
            match predicate {
                Predicate::Trait(id, args) if args[0].ty() == itself => {
                    let is_first = index <= bounds.len() + projections.len();
                    let is_alias = matches!(self.types.kind(id), ItemKind::TraitAlias(..));
                    if self.types.is_auto(id) {
                        if is_first {
                            autos.push(id);
                        }
                    } else if principal.is_none() && !is_alias {
                        principal = Some((id, Args::new(args[1..].to_vec())));
                    }
                    let supers = self.types.super_predicates(id);
                    found.extend(supers.iter().map(|predicate| subst(*predicate, &args)));
                }
                Predicate::Projection(id, args, term) if args[0].ty() == itself => {
                    if !projections.iter().any(|known| known.0 == id) {
                        projections.push((id, Args::new(args[1..].to_vec()), term));
                    }
                }
                Predicate::TypeOutlives(ty, region) if ty == itself => outlives.push(region),
                _ => {}
            }
        }
        if principal.is_none() && autos.is_empty() {
            self.problem(span, "a dyn type needs a trait");
        }
        projections.sort_by_key(|projection| projection.0);
        autos.sort();
        autos.dedup();
        let region = match lifetime {
            Lifetime::ObjectDefault => {
                if self.in_body {
                    Region::Erased
                } else if let Some(region) = outlives.first() {
                    *region
                } else if let Some((region, level)) = self.object {
                    self.shifted(region, level)
                } else {
                    Region::Static
                }
            }
            _ => self.region(lifetime),
        };
        Ty::new(TyKind::Dyn(
            Dyn {
                principal,
                projections: projections.into(),
                autos: autos.into(),
            },
            region,
        ))
    }

    pub fn bound(&mut self, ty: Ty, bound: &hir::Bound, found: &mut Vec<Predicate>) {
        match bound {
            hir::Bound::Lifetime(lifetime) => {
                let region = self.region(*lifetime);
                found.push(Predicate::TypeOutlives(ty, region));
            }
            hir::Bound::Use(_) => {}
            hir::Bound::Trait(bound) => {
                if bound.polarity != Polarity::Positive {
                    return;
                }
                self.bind(bound.lifetimes);
                let seen = self.seen.len();
                if let Some((id, args)) = self.trait_ref(&bound.path, ty) {
                    if self.types.lang("pointee_sized") != Some(id) {
                        found.push(Predicate::Trait(id, args));
                    }
                    let last = &bound.path.segments[bound.path.resolved - 1];
                    if let Some(given) = &last.args {
                        let elide = self.elide;
                        if given.parenthesized && !self.in_body {
                            let only = self.only(seen).unwrap_or(Region::Erased);
                            self.elide = Elide::Is(only, self.level());
                        }
                        for constraint in &given.constraints {
                            self.constraint(id, args, constraint, bound.path.span, found);
                        }
                        self.elide = elide;
                    }
                }
                self.frames.pop();
            }
        }
    }

    fn constraint(
        &mut self,
        id: ItemId,
        args: Args,
        constraint: &hir::Constraint,
        span: hir::Span,
        found: &mut Vec<Predicate>,
    ) {
        let types = !matches!(constraint.kind, hir::ConstraintKind::Const(_));
        let Some((assoc, args)) = self.types.climb(id, args, constraint.name, types) else {
            let name = self.types.session.interner.text(constraint.name);
            let message = format!("this trait has nothing named {name}");
            return self.problem(span, &message);
        };
        let args = self.args(assoc, &args, constraint.args.as_deref(), false, span);
        match &constraint.kind {
            hir::ConstraintKind::Type(ty) => {
                let ty = self.ty(*ty);
                found.push(Predicate::Projection(assoc, args, Arg::Ty(ty)));
            }
            hir::ConstraintKind::Const(value) => {
                let ty = self.types.type_of(assoc);
                let value = self.konst(*value, subst(ty, &args));
                found.push(Predicate::Projection(assoc, args, Arg::Const(value)));
            }
            hir::ConstraintKind::Bounds(bounds) => {
                let ty = Ty::new(TyKind::Projection(assoc, args));
                for bound in bounds {
                    self.bound(ty, bound, found);
                }
            }
        }
    }

    pub fn trait_ref(&mut self, path: &hir::Path, self_ty: Ty) -> Option<(ItemId, Args)> {
        let Target::Def(res) = path.target else {
            return None;
        };
        let id = self.types.res_item(res);
        let Some(id) = id.filter(|id| self.types.is_trait(*id)) else {
            self.problem(path.span, "this isn't a trait");
            return None;
        };
        let given = path.segments[path.resolved - 1].args.as_deref();
        let start = [Arg::Ty(self_ty)];
        Some((id, self.args(id, &start, given, false, path.span)))
    }

    pub fn args(
        &mut self,
        item: ItemId,
        start: &[Arg],
        given: Option<&hir::Args>,
        infer: bool,
        span: hir::Span,
    ) -> Args {
        let params = self.types.params(item);
        let mut list = start.to_vec();
        if params.len() <= list.len() {
            return Args::new(list);
        }
        let empty = Vec::new();
        let written = given.map_or(&empty, |given| &given.args);
        let parenthesized = given.is_some_and(|given| given.parenthesized);
        let mut lifetimes = written.iter().filter_map(|arg| match arg {
            hir::Arg::Lifetime(lifetime) => Some(*lifetime),
            _ => None,
        });
        let mut others = written
            .iter()
            .filter(|arg| !matches!(arg, hir::Arg::Lifetime(_)))
            .peekable();
        let infer = infer && self.holes.is_some() && others.peek().is_none();
        for param in &params[list.len()..] {
            let made = match param.kind {
                ParamKind::Lifetime => Arg::Region(match lifetimes.next() {
                    Some(lifetime) => self.region(lifetime),
                    None => self.elided(),
                }),
                ParamKind::Type { default, synthetic } => {
                    let next = if synthetic { None } else { others.next() };
                    Arg::Ty(match (next, default) {
                        (Some(hir::Arg::Type(ty)), _) if parenthesized => self.call_inputs(*ty),
                        (Some(hir::Arg::Type(ty)), _) => {
                            let default = self.object_default(param.owner, list.len(), &list);
                            let object = replace(&mut self.object, default);
                            let ty = self.ty(*ty);
                            self.object = object;
                            ty
                        }
                        (Some(_), _) => {
                            self.problem(span, "a type is needed here, not a constant");
                            Ty::ERROR()
                        }
                        (None, default) if infer || synthetic => match &mut self.holes {
                            Some(holes) => holes.ty(span),
                            None => match default {
                                Some(default) => self.default_ty(param.owner, default, &list),
                                None => Ty::ERROR(),
                            },
                        },
                        (None, Some(default)) => self.default_ty(param.owner, default, &list),
                        (None, None) => {
                            self.problem(span, "a type argument is missing");
                            Ty::ERROR()
                        }
                    })
                }
                ParamKind::Const { ty, default } => {
                    let signature = self.types.signature(param.owner);
                    let ty = self
                        .types
                        .lowering(param.owner, &signature.tree, Elide::Erased)
                        .ty(ty);
                    let ty = subst(ty, &list);
                    Arg::Const(match (others.next(), default) {
                        (Some(hir::Arg::Const(value)), _) => self.konst(*value, ty),
                        (Some(hir::Arg::Type(id)), _)
                            if let TypeKind::Infer = self.tree.types[*id as usize].kind
                                && let Some(holes) = &mut self.holes =>
                        {
                            holes.konst(ty, span)
                        }
                        (Some(_), _) => {
                            self.problem(span, "a constant is needed here, not a type");
                            Const::new(ConstKind::Error)
                        }
                        (None, _) if infer && self.holes.is_some() => {
                            self.holes.as_mut().unwrap().konst(ty, span)
                        }
                        (None, Some(default)) => {
                            let mut lowering =
                                self.types
                                    .lowering(param.owner, &signature.tree, Elide::Erased);
                            lowering.params_seen = list.len();
                            subst(lowering.konst(default, ty), &list)
                        }
                        (None, None) => {
                            self.problem(span, "a constant argument is missing");
                            Const::new(ConstKind::Error)
                        }
                    })
                }
            };
            list.push(made);
        }
        if others.next().is_some() {
            self.problem(span, "there are more generic arguments than parameters");
        }
        Args::new(list)
    }

    fn call_inputs(&mut self, ty: hir::TypeId) -> Ty {
        let TypeKind::Tuple(params) = &self.tree.types[ty as usize].kind else {
            return self.ty(ty);
        };
        let elide = replace(&mut self.elide, Elide::Bound);
        let object = self.object.take();
        let types: Vec<_> = params.iter().map(|ty| self.ty(*ty)).collect();
        self.elide = elide;
        self.object = object;
        Ty::tuple(types)
    }

    fn default_ty(&mut self, owner: ItemId, default: hir::TypeId, list: &[Arg]) -> Ty {
        let signature = self.types.signature(owner);
        let mut lowering =
            self.types
                .lowering(owner, &signature.tree, Elide::Is(Region::Static, 0));
        lowering.params_seen = list.len();
        let ty = subst(lowering.ty(default), list);
        if self.in_body { erase(ty) } else { ty }
    }

    fn object_default(
        &mut self,
        item: ItemId,
        index: usize,
        list: &[Arg],
    ) -> Option<(Region, u32)> {
        if self.in_body {
            return None;
        }
        let signature = self.types.signature(item);
        let mut found = None;
        for clause in &signature.generics.clauses {
            if let hir::Clause::Type { ty, bounds, .. } = clause
                && is_param(&signature.tree, *ty, index as u32)
            {
                for bound in bounds {
                    match bound {
                        hir::Bound::Lifetime(Lifetime::Param(index)) => {
                            if let Some(Arg::Region(region)) = list.get(*index as usize) {
                                found = Some((*region, self.level()));
                            }
                        }
                        hir::Bound::Lifetime(Lifetime::Static) => found = Some((Region::Static, 0)),
                        _ => {}
                    }
                }
            }
        }
        found
    }

    pub fn konst(&mut self, id: hir::ExprId, ty: Ty) -> Const {
        use hir::ExprKind;
        let tree = self.tree;
        let mut inner = id;
        loop {
            match &tree.exprs[inner as usize].kind {
                ExprKind::Block(block)
                    if block.stmts.is_empty() && !block.is_unsafe && block.tail.is_some() =>
                {
                    inner = block.tail.unwrap();
                }
                _ => break,
            }
        }
        let expr = &tree.exprs[inner as usize];
        let negated = match &expr.kind {
            ExprKind::Unary(hir::Unary::Neg, value) => Some(&tree.exprs[*value as usize].kind),
            _ => None,
        };
        let size = match ty.kind() {
            TyKind::Int(int) => int.bits(),
            _ => 128,
        };
        match (&expr.kind, negated) {
            (ExprKind::Path(path), _) if let Target::Param(index) = path.target => {
                Const::new(ConstKind::Param(index, path.segments[0].name))
            }
            (ExprKind::Lit(hir::Lit::Int(value, _)), _) if ty.is_integral() => {
                Const::scalar(ty, value & (u128::MAX >> (128 - size)))
            }
            (_, Some(ExprKind::Lit(hir::Lit::Int(value, _)))) if ty.is_integral() => {
                Const::scalar(ty, value.wrapping_neg() & (u128::MAX >> (128 - size)))
            }
            (ExprKind::Lit(hir::Lit::Bool(value)), _) => Const::scalar(ty, *value as u128),
            (ExprKind::Lit(hir::Lit::Char(value)), _) => Const::scalar(ty, *value as u128),
            (ExprKind::Lit(hir::Lit::Byte(value)), _) => Const::scalar(ty, *value as u128),
            (ExprKind::Infer, _) => match &mut self.holes {
                Some(holes) => holes.konst(ty, expr.span),
                None => {
                    self.problem(expr.span, "the value has to be written out here");
                    Const::new(ConstKind::Error)
                }
            },
            _ => {
                let key = (self.owner, self.origin, id);
                let made = match self.types.anon_ids.get(&key) {
                    Some(made) => *made,
                    None => {
                        let made = self.types.anons.len() as AnonId;
                        self.types.anons.push(AnonData {
                            owner: self.owner,
                            origin: self.origin,
                            expr: id,
                            ty,
                        });
                        self.types.anon_ids.insert(key, made);
                        made
                    }
                };
                let args = self.types.identity(self.owner);
                let args = Args::new(args.iter().copied().take(self.params_seen).collect());
                Const::new(ConstKind::Unevaluated(ConstDef::Anon(made), args))
            }
        }
    }

    pub fn path_ty(&mut self, path: &hir::Path) -> Ty {
        let (ty, used) = self.path_base(path);
        let mut ty = ty;
        for index in used..path.segments.len() {
            ty = self.projection(path, index, ty);
        }
        ty
    }

    pub fn path_base(&mut self, path: &hir::Path) -> (Ty, usize) {
        let ty = match path.target {
            Target::Error | Target::Local(_) => return (Ty::ERROR(), path.segments.len()),
            Target::Param(index) => {
                Ty::new(TyKind::Param(index, path.segments[path.resolved - 1].name))
            }
            Target::SelfType(item) | Target::SelfCtor(item) => {
                let ty = self.types.type_of(item);
                if self.in_body { erase(ty) } else { ty }
            }
            Target::Qualified => self.ty(path.qself.unwrap()),
            Target::Def(Res::Primitive(name)) => primitive(name),
            Target::Def(res) => {
                let Some(item) = self.types.res_item(res) else {
                    self.problem(path.span, "this isn't a type");
                    return (Ty::ERROR(), path.segments.len());
                };
                let given = path.segments[path.resolved - 1].args.as_deref();
                match self.types.kind(item) {
                    ItemKind::Struct(..) | ItemKind::Union(..) | ItemKind::Enum(..) => {
                        let args = self.args(item, &[], given, self.loose, path.span);
                        Ty::new(TyKind::Adt(item, args))
                    }
                    ItemKind::TypeAlias { .. } if self.types.is_foreign(item) => {
                        Ty::new(TyKind::Foreign(item))
                    }
                    ItemKind::TypeAlias { .. } => {
                        let args = self.args(item, &[], given, self.loose, path.span);
                        let ty = self.types.type_of(item);
                        let ty = if self.in_body { erase(ty) } else { ty };
                        subst(ty, &args)
                    }
                    ItemKind::Trait(_) if let Some(qself) = path.qself => {
                        let self_ty = self.ty(qself);
                        let args = self.args(item, &[Arg::Ty(self_ty)], given, false, path.span);
                        let Some(segment) = path.segments.get(path.resolved) else {
                            return (Ty::ERROR(), path.segments.len());
                        };
                        let Some(assoc) = self.types.member(item, segment.name, true) else {
                            self.problem(path.span, "the trait has no type with this name");
                            return (Ty::ERROR(), path.segments.len());
                        };
                        let args =
                            self.args(assoc, &args, segment.args.as_deref(), self.loose, path.span);
                        let ty = Ty::new(TyKind::Projection(assoc, args));
                        return (ty, path.resolved + 1);
                    }
                    _ => {
                        self.problem(path.span, "this isn't a type");
                        return (Ty::ERROR(), path.segments.len());
                    }
                }
            }
        };
        (ty, path.resolved)
    }

    pub fn projection(&mut self, path: &hir::Path, index: usize, base: Ty) -> Ty {
        let segment = &path.segments[index];
        let mut target = path.target;
        if let Target::Qualified = target
            && let TypeKind::Path(inner) = &self.tree.types[path.qself.unwrap() as usize].kind
            && inner.resolved == inner.segments.len()
        {
            target = inner.target;
        }
        let found = match (target, base.kind()) {
            _ if index != path.resolved => None,
            (Target::SelfType(item), _) if let Some((id, args)) = self.types.trait_ref(item) => {
                self.types.climb(id, args, segment.name, true)
            }
            (_, TyKind::Param(param, _)) => {
                self.types
                    .param_member(self.owner, *param, segment.name, true)
            }
            _ => None,
        };
        let Some((assoc, args)) = found else {
            if !base.is_error() {
                let name = self.types.session.interner.text(segment.name);
                let message = format!("no type named {name} is known here");
                self.problem(path.span, &message);
            }
            return Ty::ERROR();
        };
        let args = if self.in_body { erase(args) } else { args };
        let args = self.args(assoc, &args, segment.args.as_deref(), self.loose, path.span);
        Ty::new(TyKind::Projection(assoc, args))
    }
}

impl Types<'_> {
    pub fn show(&self, ty: Ty, names: &[Param]) -> String {
        let mut out = String::new();
        self.write_ty(&mut out, ty, names);
        out
    }

    pub fn show_arg(&self, arg: Arg, names: &[Param]) -> String {
        let mut out = String::new();
        self.write_arg(&mut out, arg, names);
        out
    }

    pub fn show_args(&self, args: &[Arg], names: &[Param]) -> String {
        let mut out = String::new();
        self.write_args(&mut out, args, names);
        out
    }

    pub fn show_sig(&self, sig: &Sig, names: &[Param]) -> String {
        let mut out = String::new();
        self.write_sig(&mut out, sig, names);
        out
    }

    pub fn show_predicate(&self, predicate: Predicate, names: &[Param]) -> String {
        match predicate {
            Predicate::Trait(id, args) => format!(
                "{}: {}{}",
                self.show_arg(args[0], names),
                self.path_text(id),
                self.show_args(&args[1..], names)
            ),
            Predicate::Projection(id, args, term) => format!(
                "{}{} == {}",
                self.path_text(id),
                self.show_args(&args, names),
                self.show_arg(term, names)
            ),
            Predicate::TypeOutlives(ty, region) => format!(
                "{}: {}",
                self.show(ty, names),
                self.show_arg(Arg::Region(region), names)
            ),
            Predicate::RegionOutlives(left, right) => format!(
                "{}: {}",
                self.show_arg(Arg::Region(left), names),
                self.show_arg(Arg::Region(right), names)
            ),
            Predicate::ConstType(value, ty) => format!(
                "const {}: {}",
                self.show_arg(Arg::Const(value), names),
                self.show(ty, names)
            ),
        }
    }

    fn write_args(&self, out: &mut String, args: &[Arg], names: &[Param]) {
        for (index, arg) in args.iter().enumerate() {
            out.push(if index == 0 { '<' } else { ',' });
            self.write_arg(out, *arg, names);
        }
        if !args.is_empty() {
            out.push('>');
        }
    }

    fn write_arg(&self, out: &mut String, arg: Arg, names: &[Param]) {
        let text = |symbol| self.session.interner.text(symbol);
        match arg {
            Arg::Ty(ty) => self.write_ty(out, ty, names),
            Arg::Region(region) => match region {
                Region::Erased => *out += "'?",
                Region::Static => *out += "'static",
                Region::Param(index) => {
                    *out += names
                        .get(index as usize)
                        .map_or("'missing", |param| text(param.name))
                }
                Region::Anon(_) => *out += "'_",
                Region::Bound(depth, index) => *out += &format!("'^{depth}.{index}"),
                Region::Var(index) => *out += &format!("'?{index}"),
            },
            Arg::Const(value) => match value.kind() {
                ConstKind::Error => *out += "{error}",
                ConstKind::Value(_, Value::Scalar(bits)) => *out += &bits.to_string(),
                ConstKind::Value(..) => *out += "{value}",
                ConstKind::Param(_, name) => *out += text(*name),
                ConstKind::Infer(index) => *out += &format!("?c{index}"),
                ConstKind::Unevaluated(..) => *out += "{const}",
            },
        }
    }

    fn write_sig(&self, out: &mut String, sig: &Sig, names: &[Param]) {
        if sig.is_unsafe {
            *out += "unsafe ";
        }
        let unwind = |unwind: bool| if unwind { "-unwind" } else { "" };
        match sig.abi {
            Abi::Rust => {}
            Abi::RustCall => *out += "rust-call ",
            Abi::RustIntrinsic => *out += "rust-intrinsic ",
            Abi::RustCold => *out += "rust-cold ",
            Abi::C { unwind: on } => *out += &format!("C{} ", unwind(on)),
            Abi::System { unwind: on } => *out += &format!("system{} ", unwind(on)),
            Abi::Win64 { unwind: on } => *out += &format!("win64{} ", unwind(on)),
            Abi::Sysv64 { unwind: on } => *out += &format!("sysv64{} ", unwind(on)),
            Abi::Vectorcall { unwind: on } => *out += &format!("vectorcall{} ", unwind(on)),
            Abi::Efiapi => *out += "efiapi ",
            Abi::Unadjusted => *out += "unadjusted ",
            Abi::Custom => *out += "custom ",
            Abi::Other(name) => *out += &format!("{} ", self.session.interner.text(name)),
        }
        *out += "fn(";
        for ty in sig.inputs() {
            self.write_ty(out, ty, names);
            out.push(',');
        }
        if sig.variadic {
            *out += "...";
        }
        *out += ")->";
        self.write_ty(out, sig.output(), names);
    }

    fn write_ty(&self, out: &mut String, ty: Ty, names: &[Param]) {
        let text = |symbol| self.session.interner.text(symbol);
        match ty.kind() {
            TyKind::Error => *out += "{error}",
            TyKind::Bool => *out += "bool",
            TyKind::Char => *out += "char",
            TyKind::Str => *out += "str",
            TyKind::Never => *out += "!",
            TyKind::Int(int) => *out += &format!("{int:?}").to_lowercase(),
            TyKind::Float(float) => *out += &format!("{float:?}").to_lowercase(),
            TyKind::Adt(item, args) => {
                *out += &self.path_text(*item);
                self.write_args(out, args, names);
            }
            TyKind::Foreign(item) => *out += &self.path_text(*item),
            TyKind::Ref(region, inner, mutable) => {
                out.push('&');
                self.write_arg(out, Arg::Region(*region), names);
                *out += if *mutable { " mut " } else { " " };
                self.write_ty(out, *inner, names);
            }
            TyKind::Ptr(inner, mutable) => {
                *out += if *mutable { "*mut " } else { "*const " };
                self.write_ty(out, *inner, names);
            }
            TyKind::Slice(inner) => {
                out.push('[');
                self.write_ty(out, *inner, names);
                out.push(']');
            }
            TyKind::Array(inner, count) => {
                out.push('[');
                self.write_ty(out, *inner, names);
                out.push(';');
                self.write_arg(out, Arg::Const(*count), names);
                out.push(']');
            }
            TyKind::Tuple(parts) => {
                out.push('(');
                for part in parts.iter() {
                    self.write_arg(out, *part, names);
                    out.push(',');
                }
                out.push(')');
            }
            TyKind::FnDef(item, args) => {
                let (FnItem::Fn(id) | FnItem::Struct(id) | FnItem::Variant(id, _)) = item;
                *out += &format!("item {}", self.path_text(*id));
                if let FnItem::Variant(_, index) = item
                    && let ItemKind::Enum(_, variants) = self.kind(*id)
                {
                    *out += "::";
                    *out += text(variants[*index as usize].name.text);
                }
                self.write_args(out, args, names);
            }
            TyKind::FnPtr(sig) => self.write_sig(out, sig, names),
            TyKind::Dyn(data, region) => {
                *out += "dyn(";
                if let Some((id, args)) = &data.principal {
                    *out += &self.path_text(*id);
                    self.write_args(out, args, names);
                }
                let mut parts = Vec::new();
                for (id, args, term) in &data.projections {
                    let mut part = self.path_text(*id);
                    self.write_args(&mut part, args, names);
                    part += "=";
                    self.write_arg(&mut part, *term, names);
                    parts.push(part);
                }
                parts.extend(data.autos.iter().map(|id| self.path_text(*id)));
                parts.sort();
                for part in parts {
                    *out += "+";
                    *out += &part;
                }
                out.push(' ');
                self.write_arg(out, Arg::Region(*region), names);
                out.push(')');
            }
            TyKind::Closure(id, _) => *out += &format!("closure#{id}"),
            TyKind::Coroutine(id, _) => *out += &format!("coroutine#{id}"),
            TyKind::Param(_, name) => *out += text(*name),
            TyKind::Projection(item, args) => {
                *out += &format!("proj {}", self.path_text(*item));
                self.write_args(out, args, names);
            }
            TyKind::Opaque(..) => *out += "impl",
            TyKind::Pattern(inner, range) => {
                *out += "pat(";
                self.write_ty(out, *inner, names);
                match range {
                    PatternRange::NotNull => *out += " !null",
                    PatternRange::Ranges(list) => {
                        for &[low, high, exclusive] in list.as_chunks::<3>().0 {
                            out.push(' ');
                            self.write_arg(out, low, names);
                            *out += if exclusive.konst().as_bits() == Some(1) {
                                ".."
                            } else {
                                "..="
                            };
                            self.write_arg(out, high, names);
                        }
                    }
                }
                out.push(')');
            }
            TyKind::UnsafeBinder(inner) => {
                *out += "unsafe<>";
                self.write_ty(out, *inner, names);
            }
            TyKind::Infer(infer) => match infer {
                Infer::Ty(index) => *out += &format!("?t{index}"),
                Infer::Int(index) => *out += &format!("?i{index}"),
                Infer::Float(index) => *out += &format!("?f{index}"),
            },
        }
    }

    pub fn item_text(&mut self, item: ItemId) -> Vec<String> {
        let names = self.params(item);
        let mut out = Vec::new();
        let data = self.session.items[item as usize].item.clone();
        match data.kind {
            ItemKind::Struct(..) | ItemKind::Union(..) | ItemKind::Enum(..) => {
                for (index, list) in self.fields(item).iter().enumerate() {
                    for ty in list.iter() {
                        out.push(format!("field {index} {}", self.show(*ty, &names)));
                    }
                }
            }
            ItemKind::Fn(_) => {
                let sig = self.fn_sig(item);
                out.push(format!("sig {}", self.show_sig(&sig, &names)));
            }
            ItemKind::Impl(_) => match self.trait_ref(item) {
                Some((id, args)) => out.push(format!(
                    "impl {}{}",
                    self.path_text(id),
                    self.show_args(&args, &names)
                )),
                None => {
                    let ty = self.type_of(item);
                    out.push(format!("self {}", self.show(ty, &names)));
                }
            },
            ItemKind::Static { .. } | ItemKind::Const { .. } | ItemKind::TypeAlias { .. }
                if self.has_type(item) && !self.is_foreign_type(item) =>
            {
                let ty = self.type_of(item);
                out.push(format!("type {}", self.show(ty, &names)));
            }
            ItemKind::Trait(_) | ItemKind::TraitAlias(..) | ItemKind::TypeAlias { .. } => {}
            _ => return out,
        }
        if !self.is_foreign(item) {
            for predicate in self.predicates(item).iter() {
                out.push(format!("where {}", self.show_predicate(*predicate, &names)));
            }
        }
        if let ItemKind::TypeAlias { .. } = self.kind(item)
            && self
                .parent(item)
                .is_some_and(|parent| self.is_trait(parent))
        {
            for predicate in self.item_bounds(item).iter() {
                out.push(format!("bound {}", self.show_predicate(*predicate, &names)));
            }
        }
        out
    }

    fn is_foreign_type(&self, item: ItemId) -> bool {
        matches!(self.kind(item), ItemKind::TypeAlias { .. }) && self.is_foreign(item)
    }

    pub fn item_place(&self, item: ItemId) -> String {
        let data = &self.session.items[item as usize];
        let at = match data.item.kind {
            ItemKind::Impl(_) => self.item_start(item),
            _ => self.name_start(item),
        };
        match self.session.position(at) {
            Some((file, line, column)) => format!("{}:{line}:{column}", file.display()),
            None => "unknown".into(),
        }
    }

    fn name_start(&self, item: ItemId) -> u32 {
        let data = &self.session.items[item as usize];
        let tokens = &self.session.buffers[data.buffer as usize];
        tokens[(data.item.at as usize).min(tokens.len())..]
            .iter()
            .find(|token| token.name() == data.item.name)
            .map_or_else(|| self.item_start(item), |token| token.start)
    }
}
