use super::ast::ItemKind;
use super::build::{Made, build_item, build_signature};
use super::check::{Index, Typed, check_body, check_signature};
use super::collect::Origin;
use super::elaborate;
use super::hir::SignatureKind;
use super::layout::Layout;
use super::mir::{Body, End, Literal, Operand, RETURN, Source, Stmt, Value};
use super::resolve::{CrateId, ItemId, Problem};
use super::solve::{Found, Solver};
use super::ty::{
    Arg, Const, ConstDef, ConstKind, Flags, Fold, Folder, Map, Set, Ty, TyKind, strip, subst,
};
use std::mem::take;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq)]
pub enum Fault {
    TooBig,
    Unsized,
    Generic,
    Invalid(&'static str),
    Missing(&'static str),
}

pub struct Program<'s> {
    pub solver: Solver<'s>,
    pub index: Index,
    pub krate: CrateId,
    pub checked: Set<CrateId>,
    bodies: Map<Source, Rc<Body>>,
    ready: Map<Source, Rc<Body>>,
    built: Set<(ItemId, bool)>,
    pub layouts: Map<Ty, Result<Rc<Layout>, Fault>>,
    pub unsized_tails: Map<ItemId, bool>,
    pub tags: Map<ItemId, Rc<[u128]>>,
    values: Map<Const, Result<Const, Fault>>,
}

struct Values<'a, 's> {
    program: &'a mut Program<'s>,
}

impl Folder for Values<'_, '_> {
    fn ty(&mut self, ty: Ty) -> Ty {
        match ty.has(Flags::UNEVALUATED) {
            true => ty.fold_parts(self),
            false => ty,
        }
    }

    fn konst(&mut self, value: Const) -> Const {
        if !value.has(Flags::UNEVALUATED) {
            return value;
        }
        let value = value.fold_parts(self);
        self.program.value(value).unwrap_or(value)
    }
}

impl<'s> Program<'s> {
    pub fn new(mut solver: Solver<'s>, krate: CrateId) -> Program<'s> {
        solver.index();
        let index = Index::new(&mut solver);
        solver.enter(krate, true);
        Program {
            solver,
            index,
            krate,
            checked: Set::default(),
            bodies: Map::default(),
            ready: Map::default(),
            built: Set::default(),
            layouts: Map::default(),
            unsized_tails: Map::default(),
            tags: Map::default(),
            values: Map::default(),
        }
    }

    pub fn normal<T: Fold + PartialEq>(&mut self, value: T) -> T {
        let mut value = value;
        loop {
            let flags = value.all_flags();
            if !flags.has(Flags::PROJECTION)
                && !flags.has(Flags::OPAQUE)
                && !flags.has(Flags::UNEVALUATED)
            {
                return value;
            }
            let made = self.solver.normalize_closed(0, value);
            let missing = take(&mut self.solver.missing);
            if !missing.is_empty() {
                for id in missing {
                    let types = &self.solver.types;
                    let owner = types.opaques[id as usize].owner;
                    let owners = match types.kind(owner) {
                        ItemKind::TypeAlias { .. } => (0..types.session.items.len() as ItemId)
                            .filter(|&item| types.crate_of(item) == types.crate_of(owner))
                            .filter(|&item| types.has_attribute(item, "define_opaque"))
                            .collect(),
                        _ => vec![owner],
                    };
                    for owner in owners {
                        self.build(owner, true);
                    }
                    self.solver.hidden.entry(id).or_insert(Ty::ERROR());
                }
                continue;
            }
            let made = made.fold(&mut Values { program: self });
            if made == value {
                return value;
            }
            value = made;
        }
    }

    pub fn captures(&mut self, ty: Ty) -> Vec<Ty> {
        let TyKind::Closure(id, args) = ty.kind() else {
            return Vec::new();
        };
        let list = self.solver.closures[*id as usize].captures.clone();
        let list = list.unwrap_or_default();
        list.into_iter()
            .map(|ty| self.normal(subst(ty, args)))
            .collect()
    }

    pub fn explicit_tags(&mut self, item: ItemId) -> Vec<bool> {
        match &self.solver.types.signature(item).kind {
            SignatureKind::Enum(variants) => variants
                .iter()
                .map(|variant| variant.value.is_some())
                .collect(),
            _ => Vec::new(),
        }
    }

    pub fn tag_value(&mut self, item: ItemId, variant: u32) -> Result<u128, Fault> {
        self.simple(Source::Discriminant(item, variant))?
            .as_bits()
            .ok_or(Fault::Missing("constant evaluation"))
    }

    pub fn bits(&mut self, value: Const) -> Result<u128, Fault> {
        self.value(value)?.as_bits().ok_or(Fault::Generic)
    }

    fn value(&mut self, value: Const) -> Result<Const, Fault> {
        let ConstKind::Unevaluated(def, args) = value.kind() else {
            return Ok(value);
        };
        if args.has(Flags::PARAM) || args.has(Flags::INFER) {
            return Err(Fault::Generic);
        }
        if let Some(found) = self.values.get(&value) {
            return found.clone();
        }
        let source = match *def {
            ConstDef::Item(item) => match self.solver.find_member(item, *args) {
                Found::Item(item, _) => Source::Item(item),
                _ => return Err(Fault::Generic),
            },
            ConstDef::Anon(id) => Source::Anon(id),
        };
        let made = self.simple(source);
        self.values.insert(value, made.clone());
        made
    }

    fn simple(&mut self, source: Source) -> Result<Const, Fault> {
        let missing = Fault::Missing("constant evaluation");
        let body = self.body(source).ok_or(missing.clone())?;
        let block = &body.blocks[0];
        if let (End::Return, [(Stmt::Assign(place, Value::Use(Operand::Const(value))), _)]) =
            (&block.end, &block.stmts[..])
            && place.var == RETURN
            && place.parts.is_empty()
            && let Literal::Scalar(bits) = value.kind
        {
            return Ok(Const::scalar(value.ty, bits));
        }
        Err(missing)
    }

    fn owner(&self, source: Source) -> Option<(ItemId, bool)> {
        Some(match source {
            Source::Item(item) | Source::Inline(item, _) => (item, true),
            Source::Closure(id) => (self.solver.closures[id as usize].owner, true),
            Source::Anon(id) => {
                let data = self.solver.types.anons[id as usize];
                (data.owner, matches!(data.origin, Origin::Body))
            }
            Source::Default(item, _) | Source::Discriminant(item, _) => (item, false),
            Source::Drop(_) => return None,
        })
    }

    pub fn body(&mut self, source: Source) -> Option<Rc<Body>> {
        if let Some(found) = self.bodies.get(&source) {
            return Some(found.clone());
        }
        let (item, inner) = self.owner(source)?;
        self.build(item, inner);
        if let Source::Closure(_) = source
            && !self.bodies.contains_key(&source)
        {
            self.build(item, false);
        }
        self.bodies.get(&source).cloned()
    }

    pub fn ready(&mut self, source: Source) -> Option<Rc<Body>> {
        if let Some(found) = self.ready.get(&source) {
            return Some(found.clone());
        }
        let made = match source {
            Source::Drop(ty) => elaborate::glue(&mut self.solver, ty, Default::default()),
            _ => {
                let mut body = Body::clone(&*self.body(source)?);
                let (item, _) = self.owner(source)?;
                let env = self.solver.env(item);
                self.solver.enter_crate(self.solver.types.crate_of(item));
                elaborate::drops(&mut self.solver, env, &mut body);
                self.solver.enter(self.krate, true);
                body
            }
        };
        let made = Rc::new(made);
        self.ready.insert(source, made.clone());
        Some(made)
    }

    fn build(&mut self, item: ItemId, inner: bool) {
        if !self.built.insert((item, inner)) {
            return;
        }
        let krate = self.solver.types.crate_of(item);
        self.solver.enter_crate(krate);
        let made = if inner {
            let body = self.solver.types.session.body(item);
            self.solver.index();
            body.map(|body| {
                let typed = check_body(&mut self.solver, &mut self.index, item, &body);
                let checks = self.checked.contains(&krate);
                let made = build_item(&mut self.solver, &self.index, item, &body, &typed, checks);
                (typed, made)
            })
        } else {
            check_signature(&mut self.solver, &mut self.index, item).map(|typed| {
                let made = build_signature(&mut self.solver, &self.index, item, &typed);
                (typed, made)
            })
        };
        self.solver.enter(self.krate, true);
        if let Some((typed, made)) = made {
            self.keep(typed, made);
        }
    }

    fn keep(&mut self, typed: Typed, made: Made) {
        for (id, args, ty) in typed.opaques {
            let mut from = args.to_vec();
            for (index, arg) in args.iter().enumerate() {
                let at = match arg {
                    Arg::Ty(ty) => match ty.kind() {
                        TyKind::Param(at, _) => *at as usize,
                        _ => continue,
                    },
                    Arg::Const(value) => match value.kind() {
                        ConstKind::Param(at, _) => *at as usize,
                        _ => continue,
                    },
                    Arg::Region(_) => continue,
                };
                if at != index {
                    from.resize(from.len().max(at + 1), Arg::Ty(Ty::ERROR()));
                    let owner = self.solver.types.opaques[id as usize].owner;
                    from[at] = self.solver.types.identity(owner)[index];
                }
            }
            self.solver.hidden.insert(id, strip(subst(ty, &from)));
        }
        for (span, message) in made.problems {
            self.solver.types.session.problems.push(Problem {
                at: span.at,
                message,
            });
        }
        for body in made.bodies {
            self.bodies.insert(body.source, Rc::new(body));
        }
    }
}
