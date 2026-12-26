use super::*;
use crate::compiler::ty::Map;

pub struct Leaf {
    signature: Signature,
    body: Body,
}

enum Body {
    Simple(Simple),
    Branches(Box<Function>),
}

struct Simple {
    ops: Vec<(Inst, Type)>,
    result: Option<Value>,
    second: Option<Value>,
    stores: Vec<Inst>,
    store_if: Option<(Reg, bool)>,
}

impl Value {
    fn remap(&mut self, regs: &[Option<Reg>]) -> Option<()> {
        if let Value::Reg(r) = self {
            *r = regs[*r as usize]?;
        }
        Some(())
    }
}

impl Addr {
    fn remap(&mut self, regs: &[Option<Reg>]) -> Option<()> {
        match &mut self.base {
            Base::Reg(r) => *r = regs[*r as usize]?,
            Base::Slot(_) => return None,
            Base::Symbol(_) => {}
        }
        if let Some((r, _)) = &mut self.index {
            *r = regs[*r as usize]?;
        }
        Some(())
    }
}

impl Inst {
    fn remap_store(&mut self, regs: &[Option<Reg>]) -> Option<()> {
        match self {
            Inst::Store { addr, value, .. } => {
                addr.remap(regs)?;
                value.remap(regs)
            }
            Inst::CopyMemory { to, from, .. } => {
                to.remap(regs)?;
                from.remap(regs)
            }
            _ => None,
        }
    }

    fn remap(&mut self, regs: &[Option<Reg>], dest: Option<Reg>) -> Option<Reg> {
        let out = match self {
            Inst::Copy { out, value } => {
                value.remap(regs)?;
                out
            }
            Inst::Unary { out, value, .. }
            | Inst::Convert { out, value, .. }
            | Inst::Splat { out, value, .. }
            | Inst::Bitmask { out, value, .. } => {
                *value = regs[*value as usize]?;
                out
            }
            Inst::VectorCompare {
                out, left, right, ..
            }
            | Inst::VectorBinary {
                out, left, right, ..
            } => {
                *left = regs[*left as usize]?;
                *right = regs[*right as usize]?;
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
                addr.remap(regs)?;
                out
            }
            _ => return None,
        };
        let dest = dest.or_else(|| regs[*out as usize])?;
        Some(std::mem::replace(out, dest))
    }
}

impl Function {
    pub fn merge_blocks(&mut self) {
        if self.blocks.len() < 2 || !self.pads.is_empty() || !self.asms.is_empty() {
            return;
        }
        let mut incoming = vec![0u32; self.blocks.len()];
        for id in 0..self.blocks.len() {
            self.successors(id as BlockId, |to| incoming[to as usize] += 1);
        }
        for id in (0..self.blocks.len()).rev() {
            let Terminator::Jump(to) = self.blocks[id].terminator else {
                continue;
            };
            let to = to as usize;
            if to <= id || incoming[to] != 1 {
                continue;
            }
            let (before, after) = self.blocks.split_at_mut(to);
            let prev = &mut before[id];
            let next = &mut after[0];
            if prev.insts.end == next.insts.start {
                prev.insts.end = next.insts.end;
                prev.terminator = next.terminator;
                next.insts.start = next.insts.end;
                next.terminator = Terminator::Unreachable;
            }
        }
    }

    pub fn leaf(&self) -> Option<Leaf> {
        let sig = &self.signatures[self.signature as usize];
        let indirect = sig
            .params
            .first()
            .is_some_and(|p| p.pass == Pass::ResultAddress);
        if self.insts.len() > 48
            || self.blocks.len() > 32
            || self.regs.len() > 64
            || self.features.0 != 0
            || sig.convention != Convention::Rust
            || indirect && !sig.results.is_empty()
            || sig.results.len() > 2
            || sig.params[usize::from(indirect)..]
                .iter()
                .any(|p| p.pass != Pass::Direct)
        {
            return None;
        }
        let body = if let Some(simple) = self.simple_leaf(sig, indirect) {
            Body::Simple(simple)
        } else {
            if indirect
                || sig.results.len() != 1
                || !self.pads.is_empty()
                || !self.insts.iter().any(|i| matches!(i, Inst::Load { .. }))
            {
                return None;
            }
            let mut tests = 0;
            for block in &self.blocks {
                match block.terminator {
                    Terminator::Test { .. } => tests += 1,
                    Terminator::Jump(_)
                    | Terminator::Return(_)
                    | Terminator::Unreachable
                    | Terminator::Trap => {}
                    _ => return None,
                }
            }
            if !(1..=2).contains(&tests) {
                return None;
            }
            let regs = std::array::from_fn::<_, 64, _>(|i| Some(i as Reg));
            for mut op in self.insts.iter().copied() {
                op.remap(&regs, None)?;
            }
            Body::Branches(Box::new(self.clone()))
        };
        Some(Leaf {
            signature: sig.clone(),
            body,
        })
    }

    fn simple_leaf(&self, sig: &Signature, indirect: bool) -> Option<Simple> {
        let mut regs = [None; 64];
        for (i, &r) in self.params.iter().enumerate() {
            regs[r as usize] = Some(i as Reg);
        }
        let mut ops = Vec::new();
        let mut stores = Vec::new();
        let mut store_if = None;
        let mut at = 0;
        let mut branch = None;
        let mut first = None;
        let mut visited = 0u32;
        loop {
            if visited & (1 << at) != 0 {
                return None;
            }
            visited |= 1 << at;
            let block = &self.blocks[at];
            for mut op in self.insts[block.range()].iter().copied() {
                if matches!(
                    op,
                    Inst::CopyMemory { size: 0, .. } | Inst::FillMemory { size: 0, .. }
                ) {
                    continue;
                }
                let dest = match op {
                    Inst::Store {
                        addr,
                        volatile: false,
                        ..
                    } if !self.params.is_empty() => Some(addr),
                    Inst::CopyMemory { to, .. } if indirect => Some(to),
                    _ => None,
                };
                if let Some(Addr {
                    base: Base::Reg(r),
                    index: None,
                    ..
                }) = dest
                    && regs[r as usize] == Some(0)
                    && stores.len() < 2
                {
                    let guard = branch
                        .as_ref()
                        .map(|&(test, _, _, _)| (test, first.is_none()));
                    if !stores.is_empty() && store_if != guard {
                        return None;
                    }
                    store_if = guard;
                    op.remap_store(&regs)?;
                    stores.push(op);
                    continue;
                }
                if let Inst::Copy {
                    out,
                    value: Value::Reg(r),
                } = op
                {
                    regs[out as usize] = regs[r as usize];
                    continue;
                }
                if !stores.is_empty() && store_if.is_none() {
                    return None;
                }
                let dest = (self.params.len() + ops.len()) as Reg;
                let out = op.remap(&regs, Some(dest))? as usize;
                if let Inst::Copy { value: Value::Bits(bits), .. } = op
                    && let Some(index) = ops.iter().position(|&(prior, ty)| {
                        ty == self.regs[out]
                            && matches!(prior, Inst::Copy { value: Value::Bits(n), .. } if n == bits)
                    })
                {
                    regs[out] = Some((self.params.len() + index) as Reg);
                    continue;
                }
                if branch.is_some()
                    && stores.is_empty()
                    && let Inst::Load { addr, .. } = op
                {
                    let index = ops.iter().position(|&(prior, ty)| {
                        ty == self.regs[out]
                            && matches!(prior, Inst::Load { addr: old, .. } if old == addr)
                    })?;
                    regs[out] = Some((self.params.len() + index) as Reg);
                    continue;
                }
                if branch.is_some()
                    && !matches!(
                        op,
                        Inst::Copy { .. }
                            | Inst::Address { .. }
                            | Inst::Convert {
                                op: Convert::Truncate | Convert::ZeroExtend | Convert::SignExtend,
                                ..
                            }
                            | Inst::Compare {
                                ty: Type::I8 | Type::I16 | Type::I32 | Type::I64,
                                ..
                            }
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
                regs[out] = Some(match op {
                    Inst::Address {
                        addr:
                            Addr {
                                base: Base::Reg(r),
                                offset: 0,
                                index: None,
                            },
                        ..
                    } => r,
                    _ => {
                        if ops.len() == 12 {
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
                    } else if branch.is_none() && !sig.results.is_empty() {
                        branch = Some((test, no, regs, visited));
                        yes
                    } else {
                        return None;
                    }
                }
                Terminator::Return(list) => {
                    let results = &self.values[list.range()];
                    let mut result = results.first().copied();
                    if let Some(value) = &mut result {
                        value.remap(&regs)?;
                    }
                    let mut second = results.get(1).copied().and_then(|mut value| {
                        value.remap(&regs)?;
                        Some(value)
                    });
                    if let Some((test, no, saved, seen)) = branch {
                        let Some((yes, other)) = first else {
                            first = Some((result?, second));
                            regs = saved;
                            visited = seen;
                            at = no as usize;
                            continue;
                        };
                        if other.is_some() && second.is_some() && other != second {
                            return None;
                        }
                        second = second.or(other);
                        if result != Some(yes) {
                            let out = (self.params.len() + ops.len()) as Reg;
                            ops.push((
                                Inst::Select {
                                    out,
                                    test,
                                    yes,
                                    no: result?,
                                },
                                sig.results[0].ty,
                            ));
                            result = Some(Value::Reg(out));
                        }
                    }
                    if sig.results.len() == 2 && second.is_none() {
                        return None;
                    }
                    return Some(Simple {
                        ops,
                        result,
                        second,
                        stores,
                        store_if,
                    });
                }
                _ => return None,
            };
            at = next as usize;
        }
    }

    pub fn inline_leaves(
        &mut self,
        leaves: &Map<SymbolId, Leaf>,
        mut record: impl FnMut(SymbolId),
    ) {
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
                [] => Some((id, f, args, None, None)),
                [Value::Reg(out)] => Some((id, f, args, Some(out), None)),
                [Value::Reg(out), Value::Reg(other)] => Some((id, f, args, Some(out), Some(other))),
                _ => None,
            }
        };
        if !self.insts.iter().any(|i| callee(i).is_some()) {
            return;
        }
        let original = std::mem::take(&mut self.insts);
        self.insts.reserve(original.len());
        let mut regs = Vec::new();
        for mut id in 0..self.blocks.len() {
            let mut start = self.insts.len() as u32;
            for inst in &original[self.blocks[id].range()] {
                let Some((symbol, f, args, out, other)) = callee(inst) else {
                    self.insts.push(*inst);
                    continue;
                };
                record(symbol);
                regs.clear();
                let simple = match &f.body {
                    Body::Simple(simple) => simple,
                    Body::Branches(body) => {
                        let base = self.blocks.len() as BlockId;
                        let resume = base + body.blocks.len() as BlockId;
                        for &ty in &body.regs {
                            regs.push(Some(self.regs.len() as Reg));
                            self.regs.push(ty);
                        }
                        for (&r, &value) in body.params.iter().zip(&self.values[args.range()]) {
                            self.insts.push(Inst::Copy {
                                out: regs[r as usize].unwrap(),
                                value,
                            });
                        }
                        let block = &mut self.blocks[id];
                        block.insts = start..self.insts.len() as u32;
                        let tail = block.clone();
                        block.terminator = Terminator::Jump(base);
                        for part in &body.blocks {
                            start = self.insts.len() as u32;
                            for mut op in body.insts[part.range()].iter().copied() {
                                op.remap(&regs, None).unwrap();
                                self.insts.push(op);
                            }
                            let terminator = match part.terminator {
                                Terminator::Jump(to) => Terminator::Jump(base + to),
                                Terminator::Test { value, yes, no } => Terminator::Test {
                                    value: regs[value as usize].unwrap(),
                                    yes: base + yes,
                                    no: base + no,
                                },
                                Terminator::Return(list) => {
                                    let mut value = body.values[list.start as usize];
                                    value.remap(&regs).unwrap();
                                    self.insts.push(Inst::Copy {
                                        out: out.unwrap(),
                                        value,
                                    });
                                    Terminator::Jump(resume)
                                }
                                end => end,
                            };
                            self.blocks.push(Block {
                                insts: start..self.insts.len() as u32,
                                terminator,
                                pad: tail.pad,
                                cold: tail.cold || part.cold,
                            });
                        }
                        self.blocks.push(tail);
                        start = self.insts.len() as u32;
                        id = resume as usize;
                        continue;
                    }
                };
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
                for &(mut op, ty) in &simple.ops {
                    let dest = self.regs.len() as Reg;
                    op.remap(&regs, Some(dest)).unwrap();
                    regs.push(Some(dest));
                    self.regs.push(ty);
                    self.insts.push(op);
                }
                let before = self.insts.len() as u32;
                for mut store in simple.stores.iter().copied() {
                    store.remap_store(&regs).unwrap();
                    self.insts.push(store);
                }
                if let Some((test, on_true)) = simple.store_if {
                    let write = self.blocks.len() as BlockId;
                    let resume = write + 1;
                    let block = &mut self.blocks[id];
                    block.insts = start..before;
                    let tail = block.clone();
                    block.terminator = Terminator::Test {
                        value: regs[test as usize].unwrap(),
                        yes: if on_true { write } else { resume },
                        no: if on_true { resume } else { write },
                    };
                    start = self.insts.len() as u32;
                    self.blocks.push(Block {
                        insts: before..start,
                        terminator: Terminator::Jump(resume),
                        ..tail.clone()
                    });
                    self.blocks.push(tail);
                    id = resume as usize;
                }
                let Some((mut value, out)) = simple.result.zip(out) else {
                    continue;
                };
                value.remap(&regs).unwrap();
                if let Some((mut second, other)) = simple.second.zip(other) {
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
            self.blocks[id].insts = start..self.insts.len() as u32;
        }
    }

    pub fn forward_arguments(&mut self, args: &[Reg], param_insts: usize) {
        if args.is_empty()
            || self.slots.is_empty()
            || self.signatures[self.signature as usize].convention != Convention::Rust
        {
            return;
        }
        let uses = self.slot_uses();
        let mut remove = vec![false; self.insts.len()];
        let mut by_value = vec![false; self.regs.len()];
        for &r in args {
            by_value[r as usize] = true;
        }
        let mut incoming = vec![0u32; self.blocks.len()];
        for id in 0..self.blocks.len() {
            self.successors(id as BlockId, |to| incoming[to as usize] += 1);
        }
        let mut start = 0;
        for (id, block) in self.blocks.iter().enumerate() {
            if id == 0
                || incoming[id] != 1
                || self.blocks[id - 1].terminator != Terminator::Jump(id as BlockId)
                || self.blocks[id - 1].insts.end != block.insts.start
                || block.pad.is_some()
            {
                start = block.range().start;
            }
            for i in block.range() {
                let Inst::Address { out, mut addr } = self.insts[i] else {
                    continue;
                };
                if !by_value[out as usize] {
                    continue;
                }
                let Some(call) = (i + 1..block.range().end).find(|&j| {
                    matches!(self.insts[j], Inst::Call { args, .. }
                        if self.values[args.range()].contains(&Value::Reg(out)))
                }) else {
                    continue;
                };
                let start = start.max(i.saturating_sub(16));
                for at in (start..i).rev() {
                    let Base::Slot(s) = addr.base else { break };
                    let slot = self.slots[s as usize];
                    if uses[s as usize] != 2 || addr.offset != 0 || addr.index.is_some() {
                        break;
                    }
                    let Inst::CopyMemory { from, to, size, .. } = self.insts[at] else {
                        continue;
                    };
                    if to != addr || size != slot.size {
                        continue;
                    }
                    let valid = match from.base {
                        Base::Slot(src) => {
                            self.slots[src as usize].align >= slot.align
                                && (from.offset as u32).is_multiple_of(slot.align)
                        }
                        Base::Reg(_) => at < param_insts,
                        _ => false,
                    };
                    if !valid
                        || from.index.is_some()
                        || !self.insts[at + 1..call].iter().all(|op| match op {
                            Inst::CopyMemory { to, .. }
                            | Inst::Store {
                                addr: to,
                                volatile: false,
                                ..
                            } => matches!(to.base, Base::Slot(_)) && to.base != from.base,
                            Inst::Copy { .. }
                            | Inst::Address { .. }
                            | Inst::Load {
                                volatile: false, ..
                            } => true,
                            _ => false,
                        })
                    {
                        break;
                    }
                    addr = from;
                    self.insts[i] = Inst::Address { out, addr };
                    remove[at] = true;
                }
            }
        }
        if remove.contains(&true) {
            self.remove_insts(&remove);
        }
    }

    fn slot_uses(&self) -> Vec<u32> {
        let mut uses = vec![0u32; self.slots.len()];
        for inst in &self.insts {
            match *inst {
                Inst::CopyMemory { from, to, .. } => {
                    for addr in [from, to] {
                        if let Base::Slot(s) = addr.base {
                            uses[s as usize] += 1;
                        }
                    }
                }
                Inst::Address { addr, .. }
                | Inst::Load { addr, .. }
                | Inst::Store { addr, .. }
                | Inst::AtomicLoad { addr, .. }
                | Inst::AtomicStore { addr, .. }
                | Inst::AtomicUpdate { addr, .. }
                | Inst::Exchange { addr, .. }
                | Inst::ExchangeWide { addr, .. }
                | Inst::FillMemory { to: addr, .. } => {
                    if let Base::Slot(s) = addr.base {
                        uses[s as usize] += 1;
                    }
                }
                _ => {}
            }
        }
        uses
    }

    fn remove_insts(&mut self, remove: &[bool]) {
        let original = std::mem::take(&mut self.insts);
        self.insts.reserve(original.len());
        for block in &mut self.blocks {
            let start = self.insts.len() as u32;
            self.insts
                .extend(block.range().filter(|&i| !remove[i]).map(|i| original[i]));
            block.insts = start..self.insts.len() as u32;
        }
    }

    pub fn fold_stack_addresses(&mut self) {
        if self.slots.is_empty() {
            return;
        }
        let mut uses = vec![0; self.regs.len()];
        let mut defs = vec![0; self.regs.len()];
        for &r in &self.params {
            defs[r as usize] += 1;
        }
        let mut count = |r: Reg| uses[r as usize] += 1;
        let copies = self.slot_uses();
        for inst in &self.insts {
            self.uses(inst, &mut count);
            self.defs(inst, |r| defs[r as usize] += 1);
        }
        for block in &self.blocks {
            self.end_uses(&block.terminator, &mut count);
        }
        let mut defined = vec![None; self.regs.len()];
        let mut remove = vec![false; self.insts.len()];
        let param = |r: Reg| defs[r as usize] == 1 && self.params.contains(&r);
        let mut written = vec![None; self.slots.len()];
        for block in &self.blocks {
            for i in block.range() {
                let mut inst = self.insts[i];
                if let Inst::CopyMemory {
                    from,
                    to,
                    size,
                    align,
                } = &mut inst
                {
                    if let Base::Slot(s) = from.base
                        && copies[s as usize] == 2
                        && let Some(at) = written[s as usize]
                        && block.range().contains(&at)
                        && i - at <= 12
                        && let Inst::CopyMemory {
                            from: src,
                            to: tmp,
                            size: bytes,
                            align: a,
                        } = self.insts[at]
                        && tmp == *from
                        && bytes == *size
                        && tmp.index.is_none()
                        && src.index.is_none()
                        && to.index.is_none()
                        && match (src.base, to.base) {
                            (Base::Slot(x), Base::Slot(y)) => x != y,
                            (Base::Reg(r), Base::Slot(_)) | (Base::Slot(_), Base::Reg(r)) => {
                                param(r)
                            }
                            _ => false,
                        }
                        && self.insts[at + 1..i].iter().all(|op| match op {
                            Inst::Copy { .. } | Inst::Address { .. } => true,
                            Inst::CopyMemory { to, .. } => {
                                matches!(to.base, Base::Slot(_)) && to.base != src.base
                            }
                            _ => false,
                        })
                    {
                        *from = src;
                        *align = (*align).min(a);
                        remove[at] = true;
                    }
                    if let Base::Slot(s) = to.base {
                        written[s as usize] = Some(i);
                    }
                    self.insts[i] = inst;
                }
                if let Inst::Load { addr, .. } | Inst::Store { addr, .. } = &mut inst
                    && let Base::Reg(r) = addr.base
                    && let Some(at) = defined[r as usize]
                    && (block.range().contains(&at) || defs[r as usize] == 1)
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
                    uses[r as usize] -= 1;
                    remove[at] = uses[r as usize] == 0;
                    self.insts[i] = inst;
                }
                self.defs(&inst, |r| defined[r as usize] = Some(i));
            }
        }
        if self.blocks.len() > 1 && self.pads.is_empty() {
            let mut reachable = vec![false; self.blocks.len()];
            let mut pending = vec![0];
            reachable[0] = true;
            while let Some(id) = pending.pop() {
                self.successors(id, |next| {
                    if !reachable[next as usize] {
                        reachable[next as usize] = true;
                        pending.push(next);
                    }
                });
            }
            for (block, live) in self.blocks.iter_mut().zip(reachable) {
                if !live {
                    remove[block.range()].fill(true);
                    block.terminator = Terminator::Unreachable;
                }
            }
        }
        if !remove.contains(&true) {
            return;
        }
        self.remove_insts(&remove);
        self.promote_slots();
    }

    pub fn promote_slots(&mut self) {
        if self.slots.is_empty() {
            return;
        }
        let mut widths = vec![[0; 2]; self.slots.len()];
        let vectors = self.regs.contains(&Type::V128);
        let half = if vectors { 16 } else { 8 };
        let mut split = false;
        let mut access = |addr: Addr, size: u32| {
            let Base::Slot(id) = addr.base else { return };
            let fields = &mut widths[id as usize];
            let bytes = self.slots[id as usize].size;
            let field = usize::from(addr.offset != 0);
            let fits = if field == 0 {
                size.checked_mul(2) == Some(bytes) || bytes == size && fields[1] == 0
            } else {
                addr.offset == (bytes / 2) as i32 && size <= bytes / 2 && fields[0] < bytes
            };
            if (matches!(size, 1 | 2 | 4 | 8) || vectors && size == 16)
                && (fields[field] == 0 || fields[field] == size)
                && addr.index.is_none()
                && fits
            {
                fields[field] = size;
            } else {
                *fields = [u32::MAX; 2];
            }
        };
        for inst in &self.insts {
            match *inst {
                Inst::Load {
                    addr,
                    out,
                    volatile: false,
                } if self.regs[out as usize].is_int() || self.regs[out as usize] == Type::V128 => {
                    access(addr, self.regs[out as usize].bytes());
                }
                Inst::Store {
                    addr,
                    ty,
                    volatile: false,
                    ..
                } if ty.is_int() || ty == Type::V128 => access(addr, ty.bytes()),
                Inst::CopyMemory { from, to, size, .. } if size == 2 * half => {
                    for addr in [from, to] {
                        let whole = matches!(addr.base, Base::Slot(s) if self.slots[s as usize].size == size)
                            && addr.offset == 0
                            && from.offset.checked_add(half as i32).is_some()
                            && to.offset.checked_add(half as i32).is_some();
                        split |= whole;
                        access(addr, if whole { half } else { 0 });
                        if whole {
                            access(
                                Addr {
                                    offset: half as i32,
                                    ..addr
                                },
                                half,
                            );
                        }
                    }
                }
                Inst::CopyMemory { from, to, size, .. } => {
                    access(from, size);
                    access(to, size);
                }
                Inst::FillMemory { to, size, .. } => access(to, if size <= 8 { size } else { 0 }),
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
            .map(|(fields, slot)| {
                if fields[0] == u32::MAX {
                    return [None; 2];
                }
                *slot = Slot { size: 0, align: 1 };
                fields.map(|width| {
                    let reg = self.regs.len() as Reg;
                    self.regs.push(match width {
                        0 => return None,
                        1 => Type::I8,
                        2 => Type::I16,
                        4 => Type::I32,
                        8 => Type::I64,
                        16 => Type::V128,
                        _ => unreachable!(),
                    });
                    Some(reg)
                })
            })
            .collect();
        let reg = |addr: Addr| match addr.base {
            Base::Slot(id) => regs[id as usize][usize::from(addr.offset != 0)],
            _ => None,
        };
        if split {
            let original = std::mem::take(&mut self.insts);
            self.insts.reserve(original.len());
            for block in &mut self.blocks {
                let start = self.insts.len() as u32;
                for &inst in &original[block.range()] {
                    if let Inst::CopyMemory {
                        mut from,
                        mut to,
                        size,
                        align,
                    } = inst
                        && size == 2 * half
                        && (reg(from).is_some() || reg(to).is_some())
                    {
                        self.insts.push(Inst::CopyMemory {
                            from,
                            to,
                            size: half,
                            align,
                        });
                        from.offset += half as i32;
                        to.offset += half as i32;
                        self.insts.push(Inst::CopyMemory {
                            from,
                            to,
                            size: half,
                            align: align.min(half as u8),
                        });
                    } else {
                        self.insts.push(inst);
                    }
                }
                block.insts = start..self.insts.len() as u32;
            }
        }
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
