use super::*;
use crate::compiler::ty::Map;

pub struct Leaf {
    signature: Signature,
    ops: Vec<(Inst, Type)>,
    result: Value,
    second: Option<Value>,
}

impl Value {
    fn remap(&mut self, regs: &[Option<Reg>]) -> Option<()> {
        if let Value::Reg(r) = self {
            *r = regs[*r as usize]?;
        }
        Some(())
    }
}

impl Inst {
    fn remap(&mut self, regs: &[Option<Reg>], dest: Reg) -> Option<Reg> {
        let out = match self {
            Inst::Copy { out, value } => {
                value.remap(regs)?;
                out
            }
            Inst::Unary { out, value, .. } | Inst::Convert { out, value, .. } => {
                *value = regs[*value as usize]?;
                out
            }
            Inst::Binary {
                out, left, right, ..
            }
            | Inst::Compare {
                out, left, right, ..
            } => {
                left.remap(regs)?;
                right.remap(regs)?;
                out
            }
            Inst::Select { out, test, yes, no } => {
                *test = regs[*test as usize]?;
                yes.remap(regs)?;
                no.remap(regs)?;
                out
            }
            Inst::Load {
                out,
                addr,
                volatile: false,
            }
            | Inst::Address { out, addr } => {
                match &mut addr.base {
                    Base::Reg(r) => *r = regs[*r as usize]?,
                    Base::Slot(_) => return None,
                    Base::Symbol(_) => {}
                }
                if let Some((r, _)) = &mut addr.index {
                    *r = regs[*r as usize]?;
                }
                out
            }
            _ => return None,
        };
        Some(std::mem::replace(out, dest))
    }
}

impl Function {
    pub fn leaf(&self) -> Option<Leaf> {
        let sig = &self.signatures[self.signature as usize];
        if self.insts.len() > 32
            || self.blocks.len() > 12
            || self.regs.len() > 64
            || self.features.0 != 0
            || sig.convention != Convention::Rust
            || !(1..=2).contains(&sig.results.len())
            || sig.params.iter().any(|p| p.pass != Pass::Direct)
        {
            return None;
        }
        let mut regs = [None; 64];
        for (i, &r) in self.params.iter().enumerate() {
            regs[r as usize] = Some(i as Reg);
        }
        let mut ops = Vec::new();
        let mut at = 0;
        let mut branch = None;
        let mut first = None;
        loop {
            let block = &self.blocks[at];
            for mut op in self.insts[block.range()].iter().copied() {
                if branch.is_some()
                    && !matches!(
                        op,
                        Inst::Copy { .. }
                            | Inst::Address { .. }
                            | Inst::Select { .. }
                            | Inst::Binary {
                                op: Binary::Add
                                    | Binary::Sub
                                    | Binary::Mul
                                    | Binary::And
                                    | Binary::Or
                                    | Binary::Xor,
                                ..
                            }
                    )
                {
                    return None;
                }
                let dest = (self.params.len() + ops.len()) as Reg;
                let out = op.remap(&regs, dest)? as usize;
                regs[out] = Some(match op {
                    Inst::Copy {
                        value: Value::Reg(r),
                        ..
                    }
                    | Inst::Address {
                        addr:
                            Addr {
                                base: Base::Reg(r),
                                offset: 0,
                                index: None,
                            },
                        ..
                    } => r,
                    _ => {
                        if ops.len() == 10 {
                            return None;
                        }
                        ops.push((op, self.regs[out]));
                        dest
                    }
                });
            }
            let next = match block.terminator {
                Terminator::Jump(n) => n,
                Terminator::Test { value, yes, no } => {
                    let test = regs[value as usize]?;
                    if let Some(i) = (test as usize).checked_sub(self.params.len())
                        && let Inst::Copy {
                            value: Value::Bits(bit),
                            ..
                        } = ops[i].0
                    {
                        if bit == 0 { no } else { yes }
                    } else if branch.is_none() && sig.results.len() == 1 && no as usize > at {
                        branch = Some((test, no, regs));
                        yes
                    } else {
                        return None;
                    }
                }
                Terminator::Return(list) => {
                    let results = &self.values[list.range()];
                    let mut result = results[0];
                    result.remap(&regs)?;
                    let mut second = results.get(1).copied();
                    if let Some(value) = &mut second {
                        value.remap(&regs)?;
                    }
                    if let Some((test, no, saved)) = branch {
                        let Some(yes) = first else {
                            first = Some(result);
                            regs = saved;
                            at = no as usize;
                            continue;
                        };
                        let out = (self.params.len() + ops.len()) as Reg;
                        ops.push((
                            Inst::Select {
                                out,
                                test,
                                yes,
                                no: result,
                            },
                            sig.results[0].ty,
                        ));
                        result = Value::Reg(out);
                    }
                    return Some(Leaf {
                        signature: sig.clone(),
                        ops,
                        result,
                        second,
                    });
                }
                _ => return None,
            };
            if next as usize <= at {
                return None;
            }
            at = next as usize;
        }
    }

    pub fn inline_leaves(&mut self, leaves: &Map<SymbolId, Leaf>) {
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
            if self.signatures[signature as usize] != f.signature {
                return None;
            }
            match self.values[results.range()] {
                [Value::Reg(out)] => Some((f, args, out, None)),
                [Value::Reg(out), Value::Reg(other)] => Some((f, args, out, Some(other))),
                _ => None,
            }
        };
        if !self.insts.iter().any(|i| callee(i).is_some()) {
            return;
        }
        let original = std::mem::take(&mut self.insts);
        self.insts.reserve(original.len());
        let mut regs = Vec::new();
        for block in &mut self.blocks {
            let start = self.insts.len() as u32;
            for inst in &original[block.range()] {
                let Some((f, args, out, other)) = callee(inst) else {
                    self.insts.push(*inst);
                    continue;
                };
                regs.clear();
                for (&value, param) in self.values[args.range()].iter().zip(&f.signature.params) {
                    let r = match value {
                        Value::Reg(r) => r,
                        Value::Bits(_) => {
                            let out = self.regs.len() as Reg;
                            self.regs.push(param.ty);
                            self.insts.push(Inst::Copy { out, value });
                            out
                        }
                    };
                    regs.push(Some(r));
                }
                for &(mut op, ty) in &f.ops {
                    let dest = self.regs.len() as Reg;
                    op.remap(&regs, dest).unwrap();
                    regs.push(Some(dest));
                    self.regs.push(ty);
                    self.insts.push(op);
                }
                let mut value = f.result;
                value.remap(&regs).unwrap();
                if let Some((mut second, other)) = f.second.zip(other) {
                    second.remap(&regs).unwrap();
                    if second == Value::Reg(out) {
                        let temp = self.regs.len() as Reg;
                        self.regs.push(self.regs[out as usize]);
                        self.insts.push(Inst::Copy {
                            out: temp,
                            value: second,
                        });
                        second = Value::Reg(temp);
                    }
                    self.insts.push(Inst::Copy { out, value });
                    self.insts.push(Inst::Copy {
                        out: other,
                        value: second,
                    });
                    continue;
                }
                self.insts.push(Inst::Copy { out, value });
            }
            block.insts = start..self.insts.len() as u32;
        }
    }

    pub fn fold_stack_addresses(&mut self) {
        if self.slots.is_empty() {
            return;
        }
        let mut uses = vec![0; self.regs.len()];
        let mut count = |r: Reg| uses[r as usize] += 1;
        for inst in &self.insts {
            self.uses(inst, &mut count);
        }
        for block in &self.blocks {
            self.end_uses(&block.terminator, &mut count);
        }
        let mut defined = vec![None; self.regs.len()];
        let mut remove = vec![false; self.insts.len()];
        for block in &self.blocks {
            for i in block.range() {
                let mut inst = self.insts[i];
                if let Inst::Load { addr, .. } | Inst::Store { addr, .. } = &mut inst
                    && let Base::Reg(r) = addr.base
                    && uses[r as usize] == 1
                    && let Some(at) = defined[r as usize]
                    && block.range().contains(&at)
                    && let Inst::Address {
                        addr:
                            Addr {
                                base: Base::Slot(slot),
                                index: None,
                                offset,
                            },
                        ..
                    } = self.insts[at]
                    && let Some(offset) = offset.checked_add(addr.offset)
                {
                    addr.base = Base::Slot(slot);
                    addr.offset = offset;
                    remove[at] = true;
                    self.insts[i] = inst;
                }
                self.defs(&inst, |r| defined[r as usize] = Some(i));
            }
        }
        if !remove.contains(&true) {
            return;
        }
        let original = std::mem::take(&mut self.insts);
        self.insts.reserve(original.len());
        for block in &mut self.blocks {
            let start = self.insts.len() as u32;
            self.insts
                .extend(block.range().filter(|&i| !remove[i]).map(|i| original[i]));
            block.insts = start..self.insts.len() as u32;
        }
        self.promote_slots();
    }

    pub fn promote_slots(&mut self) {
        if self.slots.is_empty() {
            return;
        }
        let mut widths = vec![0; self.slots.len()];
        let mut access = |addr: Addr, size| {
            let Base::Slot(id) = addr.base else { return };
            let width = &mut widths[id as usize];
            let bytes = self.slots[id as usize].size;
            if matches!(size, 1 | 2 | 4 | 8)
                && (*width == 0 || *width == size)
                && addr.index.is_none()
                && (bytes == size && addr.offset == 0
                    || bytes == 2 * size && (addr.offset == 0 || addr.offset == size as i32))
            {
                *width = size;
            } else {
                *width = u32::MAX;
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
        let regs: Vec<_> = widths
            .into_iter()
            .zip(&mut self.slots)
            .map(|(width, slot)| {
                let ty = match width {
                    1 => Type::I8,
                    2 => Type::I16,
                    4 => Type::I32,
                    8 => Type::I64,
                    _ => return None,
                };
                let reg = self.regs.len() as Reg;
                self.regs.push(ty);
                if slot.size == 2 * width {
                    self.regs.push(ty);
                }
                *slot = Slot { size: 0, align: 1 };
                Some(reg)
            })
            .collect();
        let reg = |addr: Addr| match addr.base {
            Base::Slot(id) => regs[id as usize].map(|r| r + u32::from(addr.offset != 0)),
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
