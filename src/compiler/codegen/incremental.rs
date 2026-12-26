use super::{
    Args, ItemId, Map, Module, NativeObject, Program, Result, Source, SymbolId, Unit, backend,
    diagnostics,
};
use crate::compiler::hir::{ExprKind, Target as HirTarget};
use crate::compiler::low::{Compiled, Referent, Target};
use crate::compiler::resolve::{BodyHash, Res, Session, input_hash};
use crate::compiler::ty::{
    Arg, Const, ConstKind, Flags, Float, Int, Region, Set, Ty, TyKind, Value,
};
use bincode::Options as _;
use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::path::PathBuf;

pub(super) struct Plan {
    pub path: PathBuf,
    pub key: u64,
    pub version: u64,
    pub limit: ItemId,
    pub bodies: HashMap<ItemId, BodyHash>,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Header {
    unit_hash: u64,
    bodies: HashMap<ItemId, BodyHash>,
    blocked: Set<ItemId>,
    indirect: Set<ItemId>,
    callers: Map<ItemId, Set<ItemId>>,
    inlined: Map<ItemId, Set<ItemId>>,
    owners: Map<ItemId, Set<ItemId>>,
    closures: Vec<((ItemId, u32), Vec<u32>, SymbolId)>,
    inputs: HashMap<PathBuf, Option<u64>>,
    count: usize,
    entry: Option<ItemId>,
    code: Vec<(SymbolId, Compiled)>,
    arguments: Vec<Argument>,
    bindings: Vec<(ItemId, Vec<u32>, SymbolId)>,
}

#[derive(serde::Serialize, serde::Deserialize)]
enum Argument {
    Erased,
    Static,
    Scalar(u32, u128),
    Bool,
    Char,
    Str,
    Never,
    Int(Int),
    Float(Float),
    Adt(ItemId, Vec<u32>),
    Closure((ItemId, u32), Vec<u32>),
    Tuple(Vec<u32>),
    Ref(u32, u32, bool),
    Ptr(u32, bool),
    Slice(u32),
    Array(u32, u32),
}

#[derive(Default)]
struct Arguments {
    ids: Map<Arg, u32>,
    closures: Map<u32, (ItemId, u32)>,
    values: Vec<Argument>,
}

impl Arguments {
    fn list(&mut self, args: Args, limit: ItemId) -> Option<Vec<u32>> {
        args.iter().map(|&arg| self.insert(arg, limit)).collect()
    }

    fn insert(&mut self, arg: Arg, limit: ItemId) -> Option<u32> {
        if let Some(&id) = self.ids.get(&arg) {
            return Some(id);
        }
        let value = match arg {
            Arg::Region(Region::Erased) => Argument::Erased,
            Arg::Region(Region::Static) => Argument::Static,
            Arg::Region(_) => return None,
            Arg::Const(c) => {
                let ConstKind::Value(ty, Value::Scalar(bits)) = *c.kind() else {
                    return None;
                };
                Argument::Scalar(self.insert(Arg::Ty(ty), limit)?, bits)
            }
            Arg::Ty(ty) => match *ty.kind() {
                TyKind::Bool => Argument::Bool,
                TyKind::Char => Argument::Char,
                TyKind::Str => Argument::Str,
                TyKind::Never => Argument::Never,
                TyKind::Int(i) => Argument::Int(i),
                TyKind::Float(f) => Argument::Float(f),
                TyKind::Adt(item, args) if item < limit => {
                    Argument::Adt(item, self.list(args, limit)?)
                }
                TyKind::Closure(id, args) => {
                    Argument::Closure(*self.closures.get(&id)?, self.list(args, limit)?)
                }
                TyKind::Tuple(args) => Argument::Tuple(self.list(args, limit)?),
                TyKind::Ref(region, ty, mutable) => Argument::Ref(
                    self.insert(Arg::Region(region), limit)?,
                    self.insert(Arg::Ty(ty), limit)?,
                    mutable,
                ),
                TyKind::Ptr(ty, mutable) => {
                    Argument::Ptr(self.insert(Arg::Ty(ty), limit)?, mutable)
                }
                TyKind::Slice(ty) => Argument::Slice(self.insert(Arg::Ty(ty), limit)?),
                TyKind::Array(ty, n) => Argument::Array(
                    self.insert(Arg::Ty(ty), limit)?,
                    self.insert(Arg::Const(n), limit)?,
                ),
                _ => return None,
            },
        };
        let id = self.values.len() as u32;
        self.values.push(value);
        self.ids.insert(arg, id);
        Some(id)
    }
}

fn args(ids: &[u32], values: &[Arg]) -> Args {
    if ids.is_empty() {
        Args::empty()
    } else {
        Args::new(ids.iter().map(|&id| values[id as usize]).collect())
    }
}

impl Header {
    fn record_calls(&mut self, session: &Session) {
        for (&caller, body) in &session.bodies {
            let Some(body) = body else { continue };
            let mut direct = Set::default();
            for expr in &body.tree.exprs {
                if let ExprKind::Call(id, _) = expr.kind {
                    direct.insert(id);
                }
            }
            for (index, expr) in body.tree.exprs.iter().enumerate() {
                if let ExprKind::Path(path) = &expr.kind
                    && let HirTarget::Def(Res::Item(item)) = path.target
                    && self
                        .bodies
                        .get(&item)
                        .is_some_and(|hash| hash.signature.is_some())
                {
                    if direct.contains(&(index as u32)) && self.bodies.contains_key(&caller) {
                        self.callers.entry(item).or_default().insert(caller);
                    } else {
                        self.indirect.insert(item);
                    }
                }
            }
        }
    }

    fn write(&self, plan: &Plan) -> Result<()> {
        let mut bytes = vec![0; 8];
        bincode::options()
            .serialize_into(&mut bytes, self)
            .map_err(|e| e.to_string())?;
        let check = input_hash(&bytes[8..]) ^ plan.key;
        bytes[..8].copy_from_slice(&check.to_le_bytes());
        fs::write(&plan.path, bytes).map_err(|e| e.to_string())
    }
}

impl Plan {
    fn write_unit(&self, module: &Module) -> Result<u64> {
        let mut bytes = Vec::new();
        bincode::options()
            .serialize_into(&mut bytes, &(&module.unit, &module.output))
            .map_err(|e| e.to_string())?;
        let hash = input_hash(&bytes);
        fs::write(self.path.with_extension("unit"), bytes).map_err(|e| e.to_string())?;
        Ok(hash)
    }

    pub fn resume<'a, 's>(
        &self,
        program: &'a mut Program<'s>,
        target: Target,
        release: bool,
    ) -> Result<Option<Module<'a, 's>>> {
        let Ok(bytes) = fs::read(&self.path) else {
            return Ok(None);
        };
        let Some((check, data)) = bytes.split_at_checked(8) else {
            return Ok(None);
        };
        if check != (input_hash(data) ^ self.key).to_le_bytes() {
            return Ok(None);
        }
        let Ok(mut header) = bincode::options().deserialize::<Header>(data) else {
            return Ok(None);
        };
        let mut changed = BTreeSet::new();
        for (&item, hash) in &self.bodies {
            let Some(old) = header.bodies.get(&item) else {
                return Ok(None);
            };
            if old != hash {
                changed.insert(item);
            }
            if old.signature != hash.signature {
                if header.indirect.contains(&item) {
                    return Ok(None);
                }
                if let Some(callers) = header.callers.get(&item) {
                    changed.extend(callers);
                }
            }
        }
        let mut pending: Vec<_> = changed.iter().copied().collect();
        while let Some(item) = pending.pop() {
            if let Some(callers) = header.inlined.remove(&item) {
                pending.extend(callers.into_iter().filter(|caller| changed.insert(*caller)));
            }
        }
        if changed.is_empty()
            || changed.iter().any(|item| header.blocked.contains(item))
            || header.bodies.len() != self.bodies.len()
            || !header.inputs.iter().all(|(path, expected)| match expected {
                None => !path.is_file(),
                Some(hash) => fs::read(path).is_ok_and(|bytes| input_hash(&bytes) == *hash),
            })
        {
            return Ok(None);
        }
        let Ok(bytes) = fs::read(self.path.with_extension("unit")) else {
            return Ok(None);
        };
        if input_hash(&bytes) != header.unit_hash {
            return Ok(None);
        }
        let Ok((unit, output)) = bincode::options().deserialize::<(Unit, NativeObject)>(&bytes)
        else {
            return Ok(None);
        };
        drop(bytes);
        let mut module = Module::new(program, target);
        module.entry = header.entry;
        module.output = output;
        module.unit = unit;
        let mut checked = changed.clone();
        for item in &changed {
            if let Some(owners) = header.owners.get(item) {
                checked.extend(owners);
            }
        }
        for &item in &checked {
            module.program.body(Source::Item(item));
            diagnostics(module.program.solver.types.session)?;
        }
        let mut closures = Map::default();
        let mut ordinals = Map::<ItemId, u32>::default();
        for (id, closure) in module.program.solver.closures.iter().enumerate() {
            if changed.contains(&closure.owner) {
                return Ok(None);
            }
            let index = ordinals.entry(closure.owner).or_default();
            closures.insert((closure.owner, *index), id as u32);
            *index += 1;
        }
        let mut values = Vec::<Arg>::with_capacity(header.arguments.len());
        for argument in &header.arguments {
            let value = match *argument {
                Argument::Erased => Arg::Region(Region::Erased),
                Argument::Static => Arg::Region(Region::Static),
                Argument::Scalar(i, bits) => {
                    Arg::Const(Const::scalar(values[i as usize].ty(), bits))
                }
                Argument::Bool => Arg::Ty(Ty::BOOL()),
                Argument::Char => Arg::Ty(Ty::CHAR()),
                Argument::Str => Arg::Ty(Ty::STR()),
                Argument::Never => Arg::Ty(Ty::NEVER()),
                Argument::Int(i) => Arg::Ty(Ty::int(i)),
                Argument::Float(f) => Arg::Ty(Ty::float(f)),
                Argument::Adt(item, ref ids) => {
                    Arg::Ty(Ty::new(TyKind::Adt(item, args(ids, &values))))
                }
                Argument::Closure(key, ref ids) => Arg::Ty(match closures.get(&key) {
                    Some(&id) => Ty::new(TyKind::Closure(id, args(ids, &values))),
                    None => Ty::ERROR(),
                }),
                Argument::Tuple(ref ids) => Arg::Ty(Ty::new(TyKind::Tuple(args(ids, &values)))),
                Argument::Ref(r, i, mutable) => {
                    let Arg::Region(region) = values[r as usize] else {
                        return Ok(None);
                    };
                    Arg::Ty(Ty::new(TyKind::Ref(
                        region,
                        values[i as usize].ty(),
                        mutable,
                    )))
                }
                Argument::Ptr(i, mutable) => Arg::Ty(Ty::pointer(values[i as usize].ty(), mutable)),
                Argument::Slice(i) => Arg::Ty(Ty::new(TyKind::Slice(values[i as usize].ty()))),
                Argument::Array(i, n) => Arg::Ty(Ty::new(TyKind::Array(
                    values[i as usize].ty(),
                    values[n as usize].konst(),
                ))),
            };
            values.push(value);
        }
        for &(key, ref ids, symbol) in &header.closures {
            if let Some(&id) = closures.get(&key) {
                let args = args(ids, &values);
                if !args.has(Flags::ERROR) {
                    module.symbols.insert((Source::Closure(id), args), symbol);
                }
            }
        }
        let mut instances = Vec::new();
        for &(item, ref ids, symbol) in &header.bindings {
            let args = args(ids, &values);
            if args.has(Flags::ERROR) {
                if changed.contains(&item) {
                    return Ok(None);
                }
                continue;
            }
            module.symbols.insert((Source::Item(item), args), symbol);
            if changed.contains(&item) {
                instances.push((symbol, item, args));
            }
        }
        instances.sort_unstable_by_key(|&(symbol, _, _)| symbol);
        let mut fresh = Vec::new();
        let existing = instances.len();
        let mut arguments = Arguments {
            values: std::mem::take(&mut header.arguments),
            ..Arguments::default()
        };
        while fresh.len() < instances.len() {
            let (symbol, item, args) = instances[fresh.len()];
            let source = Source::Item(item);
            let body = module.program.ready(source);
            diagnostics(module.program.solver.types.session)?;
            let Some(body) = body else { return Ok(None) };
            let name = module.program.solver.types.path_text(item);
            let signature = module.signature(item, args)?;
            let before = module.unit.symbol_count();
            let lowered = module.lower(&body, args, signature, &name, release)?;
            let function = if release {
                lowered.optimize(&module)
            } else {
                lowered.function
            };
            if module.unit.symbol_count() - before != module.pending.len()
                || module.program.used_type_id
            {
                return Ok(None);
            }
            for (callee, params) in module.pending.drain(..) {
                let Source::Item(id) = callee else {
                    return Ok(None);
                };
                if !self.bodies.contains_key(&id) || header.blocked.contains(&id) {
                    return Ok(None);
                }
                let Some(ids) = arguments.list(params, self.limit) else {
                    return Ok(None);
                };
                let target = module.symbols[&(callee, params)];
                instances.push((target, id, params));
                header.bindings.push((id, ids, target));
                checked.insert(id);
            }
            fresh.push((symbol, function, name));
        }
        header.arguments = arguments.values;
        if checked
            .iter()
            .any(|id| module.program.solver.types.session.body_items.contains(id))
            || module
                .program
                .solver
                .closures
                .iter()
                .any(|closure| changed.contains(&closure.owner))
        {
            return Ok(None);
        }
        if !fresh.is_empty() {
            let mut backend = backend::Backend::new(
                target,
                Some((self.path.with_extension("code"), self.version)),
            )?;
            for (id, function, name) in fresh {
                backend.submit(&mut module.unit, id, function, name, true)?;
            }
            let mut replacements: Map<_, _> = backend
                .finish(&mut module.unit, false)?
                .into_iter()
                .collect();
            for (id, code) in &mut header.code {
                if let Some(updated) = replacements.remove(id) {
                    *code = updated;
                }
            }
            for &(id, _, _) in &instances[existing..] {
                let Some(code) = replacements.remove(&id) else {
                    return Ok(None);
                };
                header.code.push((id, code));
                header.count += 1;
            }
            if !replacements.is_empty() {
                return Ok(None);
            }
        }
        if instances.len() > existing {
            header.unit_hash = self.write_unit(&module)?;
        }
        header.bodies.clone_from(&self.bodies);
        header.inputs.extend(
            module
                .program
                .solver
                .types
                .session
                .late_inputs
                .take()
                .unwrap(),
        );
        header.record_calls(module.program.solver.types.session);
        header.write(self)?;
        for (id, code) in header.code {
            module.unit.function(id, code, None);
        }
        module.program.solver.types.session.crates[module.program.krate as usize]
            .inputs
            .extend(header.inputs);
        if std::env::var_os("RUSHC_TIMINGS").is_some() {
            eprintln!(
                "   Bodies: {} checked, {} lowered, {} reused",
                checked.len(),
                instances.len(),
                header.count - instances.len()
            );
        }
        Ok(Some(module))
    }

    pub fn save(
        mut self,
        module: &mut Module,
        code: Vec<(SymbolId, Compiled)>,
        count: usize,
        inlined: Vec<(ItemId, Option<ItemId>)>,
    ) -> Result<Vec<(SymbolId, Compiled)>> {
        let inputs = module
            .program
            .solver
            .types
            .session
            .late_inputs
            .take()
            .unwrap();
        if code.is_empty() {
            return Ok(code);
        }
        let deferred: Set<_> = code.iter().map(|(symbol, _)| *symbol).collect();
        let mut referenced = Set::default();
        for (_, function) in &code {
            for piece in &function.pieces {
                for reference in &piece.references {
                    if let Referent::Symbol(id) = reference.to {
                        referenced.insert(id);
                    }
                }
            }
        }
        let mut arguments = Arguments::default();
        let mut bindings = Vec::new();
        let mut blocked = Set::default();
        let mut owners = Map::<ItemId, Set<ItemId>>::default();
        let mut closures = Vec::new();
        let mut ordinals = Map::<ItemId, u32>::default();
        for (id, closure) in module.program.solver.closures.iter().enumerate() {
            let owner = closure.owner;
            if !self.bodies.contains_key(&owner) {
                continue;
            }
            blocked.insert(owner);
            let index = ordinals.entry(owner).or_default();
            arguments.closures.insert(id as u32, (owner, *index));
            *index += 1;
        }
        blocked.extend(&module.program.solver.types.session.body_items);
        for (&(source, args), &symbol) in &module.symbols {
            if let Source::Closure(id) = source
                && referenced.contains(&symbol)
                && let Some(&key) = arguments.closures.get(&id)
                && let Some(ids) = arguments.list(args, self.limit)
            {
                closures.push((key, ids, symbol));
            }
            let Source::Item(item) = source else { continue };
            if item >= self.limit {
                continue;
            }
            let saved = deferred.contains(&symbol);
            if !saved && self.bodies.contains_key(&item) {
                blocked.insert(item);
            }
            if !saved && !args.is_empty() && !referenced.contains(&symbol) {
                continue;
            }
            let Some(ids) = arguments.list(args, self.limit) else {
                blocked.insert(item);
                continue;
            };
            if saved && args.has(Flags::CLOSURE) {
                for ty in args.types() {
                    ty.walk(&mut |ty| {
                        if let TyKind::Closure(id, _) = *ty.kind() {
                            owners
                                .entry(item)
                                .or_default()
                                .insert(arguments.closures[&id].0);
                        }
                    });
                }
            }
            bindings.push((item, ids, symbol));
        }
        let mut header = Header {
            unit_hash: self.write_unit(module)?,
            bodies: std::mem::take(&mut self.bodies),
            blocked,
            indirect: Set::default(),
            callers: Map::default(),
            inlined: Map::default(),
            owners,
            closures,
            arguments: arguments.values,
            inputs,
            count,
            entry: module.entry,
            code,
            bindings,
        };
        for (callee, caller) in inlined {
            if let Some(caller) = caller {
                header.inlined.entry(callee).or_default().insert(caller);
            } else {
                header.blocked.insert(callee);
            }
        }
        header.record_calls(module.program.solver.types.session);
        header.write(&self)?;
        Ok(header.code)
    }
}
