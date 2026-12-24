use super::{
    Args, ItemId, Map, Module, NativeObject, Program, Result, Source, SymbolId, Unit, backend,
    diagnostics,
};
use crate::compiler::low::{Compiled, Target};
use crate::compiler::resolve::input_hash;
use bincode::Options as _;
use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;

pub(super) struct Plan {
    pub path: PathBuf,
    pub key: u64,
    pub version: u64,
    pub limit: ItemId,
    pub bodies: HashMap<ItemId, u64>,
    pub symbols: Map<ItemId, SymbolId>,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct Header {
    unit_hash: u64,
    bodies: HashMap<ItemId, u64>,
    symbols: Map<ItemId, SymbolId>,
    inputs: HashMap<PathBuf, Option<u64>>,
    count: usize,
    entry: Option<ItemId>,
    code: Vec<(SymbolId, Compiled)>,
    bindings: Map<ItemId, SymbolId>,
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
        let mut changed = Vec::new();
        for (&item, hash) in &self.bodies {
            if header.bodies.get(&item) != Some(hash) {
                let Some(&symbol) = header.symbols.get(&item) else {
                    return Ok(None);
                };
                changed.push((item, symbol));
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
        for (&item, &symbol) in &header.bindings {
            module
                .symbols
                .insert((Source::Item(item), Args::empty()), symbol);
        }
        changed.sort_unstable();
        let mut fresh = Vec::new();
        for &(item, symbol) in &changed {
            let source = Source::Item(item);
            let body = module.program.ready(source);
            diagnostics(module.program.solver.types.session)?;
            let Some(body) = body else { return Ok(None) };
            let name = module.program.solver.types.path_text(item);
            let signature = module.signature(item, Args::empty())?;
            let before = module.unit.symbol_count();
            let function = module.lower(&body, Args::empty(), signature, &name, release)?;
            if module.unit.symbol_count() != before
                || !module.pending.is_empty()
                || module.program.used_type_id
            {
                return Ok(None);
            }
            fresh.push((symbol, function, name));
        }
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
                "   Bodies: {} checked and lowered, {} reused",
                changed.len(),
                header.count - changed.len()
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
        let mut bindings = Map::default();
        for (&(source, args), &symbol) in &module.symbols {
            if let Source::Item(item) = source
                && item < self.limit
                && args.is_empty()
            {
                bindings.insert(item, symbol);
            }
        }
        let mut bytes = Vec::new();
        bincode::options()
            .serialize_into(&mut bytes, &(&module.unit, &module.output))
            .map_err(|e| e.to_string())?;
        let header = Header {
            unit_hash: input_hash(&bytes),
            bodies: std::mem::take(&mut self.bodies),
            symbols: std::mem::take(&mut self.symbols),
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
