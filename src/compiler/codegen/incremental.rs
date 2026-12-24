use super::{
    Args, ItemId, Map, Module, NativeObject, Program, Result, Source, SymbolId, Unit, backend,
    diagnostics,
};
use crate::compiler::low::{Compiled, Referent, Target};
use crate::compiler::resolve::input_hash;
use crate::compiler::ty::{Arg, Const, ConstKind, Float, Int, Region, Set, Ty, TyKind, Value};
use bincode::Options as _;
use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::path::PathBuf;

pub(super) struct Plan {
    pub path: PathBuf,
    pub key: u64,
    pub version: u64,
    pub limit: ItemId,
    pub bodies: HashMap<ItemId, u64>,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Header {
    unit_hash: u64,
    bodies: HashMap<ItemId, u64>,
    blocked: Set<ItemId>,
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
    Tuple(Vec<u32>),
    Ref(u32, u32, bool),
    Ptr(u32, bool),
    Slice(u32),
    Array(u32, u32),
}

#[derive(Default)]
struct Arguments {
    ids: Map<Arg, u32>,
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
            if header.bodies.get(&item) != Some(hash) {
                if header.blocked.contains(&item) {
                    return Ok(None);
                }
                changed.insert(item);
            }
        }
        if changed.is_empty()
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
        for &item in &changed {
            module.program.body(Source::Item(item));
            diagnostics(module.program.solver.types.session)?;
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
        let mut instances = Vec::new();
        for &(item, ref ids, symbol) in &header.bindings {
            let args = args(ids, &values);
            module.symbols.insert((Source::Item(item), args), symbol);
            if changed.contains(&item) {
                instances.push((symbol, item, args));
            }
        }
        instances.sort_unstable_by_key(|&(symbol, _, _)| symbol);
        let mut fresh = Vec::new();
        for &(symbol, item, args) in &instances {
            let source = Source::Item(item);
            let body = module.program.ready(source);
            diagnostics(module.program.solver.types.session)?;
            let Some(body) = body else { return Ok(None) };
            let name = module.program.solver.types.path_text(item);
            let signature = module.signature(item, args)?;
            let before = module.unit.symbol_count();
            let function = module.lower(&body, args, signature, &name, release)?;
            if module.unit.symbol_count() != before
                || !module.pending.is_empty()
                || module.program.used_type_id
            {
                return Ok(None);
            }
            fresh.push((symbol, function, name));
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
            if !replacements.is_empty() {
                return Ok(None);
            }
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
                changed.len(),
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
        for (&(source, args), &symbol) in &module.symbols {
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
            bindings.push((item, ids, symbol));
        }
        let mut bytes = Vec::new();
        bincode::options()
            .serialize_into(&mut bytes, &(&module.unit, &module.output))
            .map_err(|e| e.to_string())?;
        let header = Header {
            unit_hash: input_hash(&bytes),
            bodies: std::mem::take(&mut self.bodies),
            blocked,
            arguments: arguments.values,
            inputs,
            count,
            entry: module.entry,
            code,
            bindings,
        };
        fs::write(self.path.with_extension("unit"), bytes).map_err(|e| e.to_string())?;
        header.write(&self)?;
        Ok(header.code)
    }
}
