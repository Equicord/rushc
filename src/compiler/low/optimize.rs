use super::*;
use crate::compiler::ty::Map;

impl Value {
    fn rebase(&mut self, base: Reg) {
        if let Value::Reg(r) = self {
            *r += base;
        }
    }
}

impl Inst {
    fn rebase(mut self, base: Reg) -> Option<Self> {
        match &mut self {
            Inst::Copy { out, value } => {
                *out += base;
                value.rebase(base);
            }
            Inst::Unary { out, value, .. } | Inst::Convert { out, value, .. } => {
                *out += base;
                *value += base;
            }
            Inst::Binary {
                out, left, right, ..
            }
            | Inst::Compare {
                out, left, right, ..
            } => {
                *out += base;
                left.rebase(base);
                right.rebase(base);
            }
            Inst::Load {
                out,
                addr,
                volatile: false,
            }
            | Inst::Address { out, addr }
                if addr.index.is_none() =>
            {
                let Base::Reg(r) = &mut addr.base else {
                    return None;
                };
                *out += base;
                *r += base;
            }
            _ => return None,
        }
        Some(self)
    }
}

impl Function {
    pub fn can_inline(&self) -> bool {
        let sig = &self.signatures[self.signature as usize];
        self.insts.len() <= 10
            && self.blocks.len() <= 6
            && self.regs.len() <= 24
            && self.features.0 == 0
            && sig.convention == Convention::Rust
            && sig.results.len() == 1
            && sig.params.iter().all(|p| p.pass == Pass::Direct)
            && self
                .blocks
                .iter()
                .enumerate()
                .all(|(i, b)| match b.terminator {
                    Terminator::Jump(n) => n as usize == i + 1,
                    Terminator::Return(_) => i + 1 == self.blocks.len(),
                    _ => false,
                })
            && self.insts.iter().all(|inst| inst.rebase(0).is_some())
    }

    pub fn inline_leaves(&mut self, leaves: &Map<SymbolId, Function>) {
        let callee = |inst: &Inst| {
            let Inst::Call {
                callee: Callee::Symbol(id),
                signature,
                args,
                results,
                unwind: None,
            } = *inst
            else {
                return None;
            };
            let f = leaves.get(&id)?;
            if self.signatures[signature as usize] != f.signatures[f.signature as usize] {
                return None;
            }
            let [Value::Reg(out)] = self.values[results.range()] else {
                return None;
            };
            Some((f, args, out))
        };
        if !self.insts.iter().any(|i| callee(i).is_some()) {
            return;
        }
        let original = std::mem::take(&mut self.insts);
        self.insts.reserve(original.len());
        for block in &mut self.blocks {
            let start = self.insts.len() as u32;
            for inst in &original[block.range()] {
                let Some((f, args, out)) = callee(inst) else {
                    self.insts.push(*inst);
                    continue;
                };
                let base = self.regs.len() as Reg;
                self.regs.extend_from_slice(&f.regs);
                for (&param, &value) in f.params.iter().zip(&self.values[args.range()]) {
                    self.insts.push(Inst::Copy {
                        out: base + param,
                        value,
                    });
                }
                self.insts
                    .extend(f.insts.iter().map(|op| op.rebase(base).unwrap()));
                let Terminator::Return(list) = f.blocks.last().unwrap().terminator else {
                    unreachable!()
                };
                let mut value = f.values[list.start as usize];
                value.rebase(base);
                self.insts.push(Inst::Copy { out, value });
            }
            block.insts = start..self.insts.len() as u32;
        }
    }

    pub fn promote_slots(&mut self) {
        if self.slots.is_empty() {
            return;
        }
        let mut slots: Vec<_> = self
            .slots
            .iter()
            .map(|slot| match slot.size {
                1 => Some(Type::I8),
                2 => Some(Type::I16),
                4 => Some(Type::I32),
                8 | 16 => Some(Type::I64),
                _ => None,
            })
            .collect();
        let mut access = |addr: Addr, size| {
            if let Base::Slot(id) = addr.base
                && let Some(ty) = slots[id as usize]
                && (addr.index.is_some()
                    || size != ty.bytes()
                    || !(addr.offset == 0
                        || addr.offset == 8 && self.slots[id as usize].size == 16))
            {
                slots[id as usize] = None;
            }
        };
        for inst in &self.insts {
            match *inst {
                Inst::Load {
                    addr,
                    out,
                    volatile: false,
                } if self.regs[out as usize].is_int() => {
                    access(addr, self.regs[out as usize].bytes());
                }
                Inst::Store {
                    addr,
                    ty,
                    volatile: false,
                    ..
                } if ty.is_int() => access(addr, ty.bytes()),
                Inst::CopyMemory { from, to, size, .. } => {
                    access(from, size);
                    access(to, size);
                }
                Inst::FillMemory { to, size, .. } => access(to, size),
                Inst::Address { addr, .. }
                | Inst::Load { addr, .. }
                | Inst::Store { addr, .. }
                | Inst::AtomicLoad { addr, .. }
                | Inst::AtomicStore { addr, .. }
                | Inst::AtomicUpdate { addr, .. }
                | Inst::Exchange { addr, .. }
                | Inst::ExchangeWide { addr, .. } => access(addr, 0),
                _ => {}
            }
        }
        let regs: Vec<_> = slots
            .into_iter()
            .zip(&mut self.slots)
            .map(|(ty, slot)| {
                let ty = ty?;
                let reg = self.regs.len() as Reg;
                self.regs.push(ty);
                if slot.size == 16 {
                    self.regs.push(ty);
                }
                *slot = Slot { size: 0, align: 1 };
                Some(reg)
            })
            .collect();
        let reg = |addr: Addr| match addr.base {
            Base::Slot(id) => regs[id as usize].map(|r| r + u32::from(addr.offset == 8)),
            _ => None,
        };
        for inst in &mut self.insts {
            *inst = match *inst {
                Inst::Load { out, addr, .. } if let Some(r) = reg(addr) => Inst::Copy {
                    out,
                    value: Value::Reg(r),
                },
                Inst::Store { addr, value, .. } if let Some(out) = reg(addr) => {
                    Inst::Copy { out, value }
                }
                Inst::FillMemory { to, byte, size, .. } if let Some(out) = reg(to) => {
                    let bits = u64::from_le_bytes([byte; 8]) >> (64 - size * 8);
                    Inst::Copy {
                        out,
                        value: Value::Bits(bits),
                    }
                }
                Inst::CopyMemory { from, to, .. } => match (reg(from), reg(to)) {
                    (Some(r), Some(out)) => Inst::Copy {
                        out,
                        value: Value::Reg(r),
                    },
                    (None, Some(out)) => Inst::Load {
                        out,
                        addr: from,
                        volatile: false,
                    },
                    (Some(r), None) => Inst::Store {
                        ty: self.regs[r as usize],
                        addr: to,
                        value: Value::Reg(r),
                        volatile: false,
                    },
                    _ => continue,
                },
                _ => continue,
            };
        }
    }
}
