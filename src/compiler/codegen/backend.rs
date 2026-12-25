use super::{Function, Map, Result, SymbolId, Unit};
use crate::compiler::low::{AsmOperand, Base, Callee, Compiled, Inst, Referent, Target};
use crate::compiler::object::Arch;
use crate::compiler::{arm64, resolve::input_hash, x64};
use std::collections::VecDeque;
use std::collections::hash_map::Entry;
use std::fs;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::PathBuf;
use std::sync::mpsc::{self, Receiver, Sender};
use std::thread;

struct Worker {
    jobs: Sender<Function>,
    results: Receiver<Result<Compiled>>,
    handle: thread::JoinHandle<()>,
}

struct Pending {
    symbol: SymbolId,
    symbols: Vec<SymbolId>,
    name: String,
    key: u64,
    worker: Option<usize>,
    defer: bool,
}

pub(super) struct Backend {
    workers: Vec<Worker>,
    pending: VecDeque<Pending>,
    cache: Option<(PathBuf, u64)>,
    old: Map<u64, Vec<u8>>,
    new: Map<u64, Vec<u8>>,
    built: usize,
    reused: usize,
    deferred: Vec<(SymbolId, Compiled)>,
}

impl Backend {
    pub fn new(target: Target, cache: Option<(PathBuf, u64)>) -> Result<Self> {
        let count =
            thread::available_parallelism().map_or(1, |n| n.get().saturating_sub(1).clamp(1, 3));
        let mut workers = Vec::new();
        for _ in 0..count {
            let (jobs, rx) = mpsc::channel::<Function>();
            let (tx, results) = mpsc::channel();
            let handle = thread::Builder::new()
                .stack_size(16 << 20)
                .spawn(move || {
                    let mut scratch = x64::emit::Scratch::default();
                    for function in rx {
                        let result = match target.arch {
                            Arch::X64 => x64::emit::compile(&function, &target, &mut scratch),
                            Arch::Arm64 => arm64::emit::compile(&function, &target),
                        };
                        if tx.send(result).is_err() {
                            break;
                        }
                    }
                })
                .map_err(|e| e.to_string())?;
            workers.push(Worker {
                jobs,
                results,
                handle,
            });
        }
        let old = cache
            .as_ref()
            .and_then(|(path, stamp)| {
                let data = fs::read(path).ok()?;
                let (header, bytes) = data.split_at_checked(8)?;
                if header != (input_hash(bytes) ^ stamp).to_le_bytes() {
                    return None;
                }
                bincode::deserialize(bytes).ok()
            })
            .unwrap_or_default();
        Ok(Self {
            workers,
            pending: VecDeque::new(),
            cache,
            old,
            new: Map::default(),
            built: 0,
            reused: 0,
            deferred: Vec::new(),
        })
    }

    pub fn submit(
        &mut self,
        unit: &mut Unit,
        symbol: SymbolId,
        mut function: Function,
        name: String,
        defer: bool,
    ) -> Result<()> {
        if self.pending.len() == 128 {
            self.collect(unit)?;
        }
        let mut hash = DefaultHasher::new();
        let mut symbols = Vec::new();
        if self.cache.is_some() {
            let mut local = Map::default();
            let mut remap = |id: &mut SymbolId| {
                *id = *local.entry(*id).or_insert_with(|| {
                    symbols.push(*id);
                    (symbols.len() - 1) as SymbolId
                });
            };
            for inst in &mut function.insts {
                let addr = match inst {
                    Inst::Import { symbol, .. }
                    | Inst::ThreadLocal { symbol, .. }
                    | Inst::Call {
                        callee: Callee::Symbol(symbol) | Callee::Import(symbol),
                        ..
                    } => {
                        remap(symbol);
                        continue;
                    }
                    Inst::Address { addr, .. }
                    | Inst::Load { addr, .. }
                    | Inst::Store { addr, .. }
                    | Inst::AtomicLoad { addr, .. }
                    | Inst::AtomicStore { addr, .. }
                    | Inst::AtomicUpdate { addr, .. }
                    | Inst::Exchange { addr, .. }
                    | Inst::ExchangeWide { addr, .. }
                    | Inst::FillMemory { to: addr, .. } => addr,
                    Inst::CopyMemory { to, from, .. } => {
                        if let Base::Symbol(id) = &mut from.base {
                            remap(id);
                        }
                        to
                    }
                    _ => continue,
                };
                if let Base::Symbol(id) = &mut addr.base {
                    remap(id);
                }
            }
            for asm in &mut function.asms {
                for operand in &mut asm.operands {
                    if let AsmOperand::Symbol(id) = operand {
                        remap(id);
                    }
                }
            }
            function.hash(&mut hash);
        }
        let key = hash.finish();
        let cached = self.cache.is_some()
            && match self.new.entry(key) {
                Entry::Occupied(_) => true,
                Entry::Vacant(slot) => {
                    let previous = self.old.remove(&key);
                    let found = previous.is_some();
                    slot.insert(previous.unwrap_or_default());
                    found
                }
            };
        let worker = if cached {
            self.reused += 1;
            None
        } else {
            let i = self.built % self.workers.len();
            self.workers[i]
                .jobs
                .send(function)
                .map_err(|_| "code generation worker stopped")?;
            self.built += 1;
            Some(i)
        };
        self.pending.push_back(Pending {
            symbol,
            symbols,
            name,
            key,
            worker,
            defer,
        });
        Ok(())
    }

    fn collect(&mut self, unit: &mut Unit) -> Result<()> {
        let Pending {
            symbol,
            symbols,
            name,
            key,
            worker,
            defer,
        } = self.pending.pop_front().unwrap();
        let mut code = if let Some(i) = worker {
            let code = self.workers[i]
                .results
                .recv()
                .map_err(|_| "code generation worker stopped")?
                .map_err(|e| format!("{name}: {e}"))?;
            if self.cache.is_some() {
                self.new
                    .insert(key, bincode::serialize(&code).map_err(|e| e.to_string())?);
            }
            code
        } else {
            bincode::deserialize(&self.new[&key]).map_err(|e| e.to_string())?
        };
        if self.cache.is_some() {
            for piece in &mut code.pieces {
                for reference in &mut piece.references {
                    if let Referent::Symbol(id) = &mut reference.to {
                        *id = symbols[*id as usize];
                    }
                }
            }
        }
        if defer {
            self.deferred.push((symbol, code));
        } else {
            unit.function(symbol, code, None);
        }
        Ok(())
    }

    pub fn finish(mut self, unit: &mut Unit, save: bool) -> Result<Vec<(SymbolId, Compiled)>> {
        while !self.pending.is_empty() {
            self.collect(unit)?;
        }
        for worker in self.workers {
            drop(worker.jobs);
            worker
                .handle
                .join()
                .map_err(|_| "code generation worker stopped")?;
        }
        if let Some((path, stamp)) = self.cache {
            if std::env::var_os("RUSHC_TIMINGS").is_some() {
                eprintln!(
                    "   Functions: {} compiled, {} reused",
                    self.built, self.reused
                );
            }
            if !save {
                return Ok(self.deferred);
            }
            let mut bytes = vec![0; 8];
            bincode::serialize_into(&mut bytes, &self.new).map_err(|e| e.to_string())?;
            let check = input_hash(&bytes[8..]) ^ stamp;
            bytes[..8].copy_from_slice(&check.to_le_bytes());
            fs::write(path, bytes).map_err(|e| e.to_string())?;
        }
        Ok(self.deferred)
    }
}
