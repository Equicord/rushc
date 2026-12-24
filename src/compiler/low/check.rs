use super::*;

impl Function {
    pub fn check(&self) -> Result<(), String> {
        let signature = self
            .signatures
            .get(self.signature as usize)
            .ok_or("the signature does not exist")?;
        if !signature
            .params
            .iter()
            .map(|it| &it.ty)
            .eq(self.params.iter().map(|&it| &self.regs[it as usize]))
        {
            return Err("the parameters do not match the signature".to_string());
        }
        if self.blocks.is_empty() || self.blocks[0].pad.is_some() {
            return Err("the first block must exist and be outside of pads".to_string());
        }
        if let Some(slot) = self.slots.iter().find(|it| !it.align.is_power_of_two()) {
            return Err(format!("{slot:?} has a bad alignment"));
        }
        for (id, pad) in self.pads.iter().enumerate() {
            let entry = self.blocks.get(pad.entry as usize);
            if entry.is_none_or(|it| it.pad != Some(id as PadId)) {
                return Err(format!("the entry of pad{id} is not in the pad"));
            }
            if pad.outer.is_some_and(|it| it >= id as PadId) {
                return Err(format!("the outer pad of pad{id} must come before it"));
            }
        }
        for (id, block) in self.blocks.iter().enumerate() {
            if block.range().end > self.insts.len() || block.insts.start > block.insts.end {
                return Err(format!("b{id} has no valid instruction range"));
            }
            for at in block.range() {
                let last = at + 1 == block.range().end;
                self.check_inst(&self.insts[at], last)
                    .map_err(|error| format!("b{id}: {:?}: {error}", self.insts[at]))?;
            }
            self.check_end(block)
                .map_err(|error| format!("b{id}: {:?}: {error}", block.terminator))?;
            let mut result = Ok(());
            self.successors(id as BlockId, |to| {
                let target = self.blocks.get(to as usize);
                let entry = block
                    .pad
                    .is_none_or(|pad| to != self.pads[pad as usize].entry);
                if to == 0
                    || target.is_none_or(|it| it.pad != block.pad)
                        && !matches!(block.terminator, Terminator::Resume)
                {
                    result = Err(format!("b{id} cannot jump to b{to}"));
                } else if !entry {
                    result = Err(format!("b{id} jumps to the entry of its own pad"));
                }
            });
            result?;
        }
        Ok(())
    }

    fn check_end(&self, block: &Block) -> Result<(), String> {
        let mut result = Ok(());
        self.end_uses(&block.terminator, |reg| {
            if reg as usize >= self.regs.len() {
                result = Err(format!("r{reg} does not exist"));
            }
        });
        result?;
        match block.terminator {
            Terminator::Test { value, .. } => self.is(value, Type::I8),
            Terminator::Branch {
                ty,
                cond,
                left,
                right,
                ..
            } => self.condition(ty, cond, left, right),
            Terminator::Switch { value, .. } if !self.regs[value as usize].is_int() => {
                Err("the value must be an integer".to_string())
            }
            Terminator::Return(list) => {
                let signature = &self.signatures[self.signature as usize];
                if block.pad.is_some() {
                    return Err("a pad cannot return".to_string());
                }
                self.match_types(&signature.results, list)
            }
            Terminator::Resume => match block.pad {
                Some(pad) if self.pads[pad as usize].kind == PadKind::Cleanup => Ok(()),
                _ => Err("only cleanup pads can resume".to_string()),
            },
            _ => Ok(()),
        }
    }

    fn is(&self, reg: Reg, ty: Type) -> Result<(), String> {
        let found = self.regs[reg as usize];
        if found == ty {
            return Ok(());
        }
        Err(format!("r{reg} is {found:?}, not {ty:?}"))
    }

    fn all(&self, values: &[Value], ty: Type) -> Result<(), String> {
        for value in values {
            match value {
                Value::Reg(reg) => self.is(*reg, ty)?,
                Value::Bits(_) if ty.bytes() > 8 => {
                    return Err(format!("{ty:?} cannot be a constant"));
                }
                Value::Bits(_) => {}
            }
        }
        Ok(())
    }

    fn match_types(&self, params: &[Param], list: List) -> Result<(), String> {
        if params.len() != list.len as usize {
            return Err(format!("{} values for {}", list.len, params.len()));
        }
        for (param, value) in params.iter().zip(&self.values[list.range()]) {
            self.all(&[*value], param.ty)?;
        }
        Ok(())
    }

    fn condition(&self, ty: Type, cond: Cond, left: Value, right: Value) -> Result<(), String> {
        let float = matches!(ty, Type::F16 | Type::F32 | Type::F64);
        if float != (cond as u8 >= Cond::FloatEq as u8) || !float && !ty.is_int() {
            return Err(format!("{cond:?} does not compare {ty:?}"));
        }
        self.all(&[left, right], ty)
    }

    fn binary(&self, op: Binary, float: bool) -> Result<(), String> {
        if (op as u8 >= Binary::FloatAdd as u8) == float {
            return Ok(());
        }
        Err(format!("{op:?} does not take these operands"))
    }

    fn check_inst(&self, inst: &Inst, last: bool) -> Result<(), String> {
        let mut result = Ok(());
        let mut known = |reg: Reg| {
            if reg as usize >= self.regs.len() {
                result = Err(format!("r{reg} does not exist"));
            }
        };
        self.uses(inst, &mut known);
        self.defs(inst, &mut known);
        result?;
        let ty = |reg: Reg| self.regs[reg as usize];
        let float = |ty: Type| matches!(ty, Type::F16 | Type::F32 | Type::F64);
        let addresses = |addr: &Addr| {
            if let Base::Slot(slot) = addr.base
                && slot as usize >= self.slots.len()
            {
                return Err(format!("slot{slot} does not exist"));
            }
            if addr
                .index
                .is_some_and(|(_, scale)| !matches!(scale, 1 | 2 | 4 | 8))
            {
                return Err("the scale must be 1, 2, 4 or 8".to_string());
            }
            let mut result = Ok(());
            addr.regs(|reg| {
                if ty(reg) != Type::I64 {
                    result = Err(format!("r{reg} is not an address"));
                }
            });
            result
        };
        let lanes = |lane: Lane, regs: &[Reg]| {
            let first = ty(regs[0]);
            if first.is_int() || float(first) || lane.bytes() > first.bytes() {
                return Err(format!("r{} has no lanes of {lane:?}", regs[0]));
            }
            regs.iter().try_for_each(|&reg| self.is(reg, first))
        };
        let scalar = |lane: Lane, reg: Reg| {
            let types = [
                Type::I8,
                Type::I16,
                Type::I32,
                Type::I64,
                Type::F16,
                Type::F32,
                Type::F64,
            ];
            self.is(reg, types[lane as usize])
        };
        match *inst {
            Inst::Copy { out, value } => self.all(&[value], ty(out)),
            Inst::Address { out, ref addr } => {
                addresses(addr)?;
                self.is(out, Type::I64)
            }
            Inst::Import { out, .. } | Inst::ThreadLocal { out, .. } => self.is(out, Type::I64),
            Inst::Load { ref addr, .. } => addresses(addr),
            Inst::Store {
                ty,
                ref addr,
                value,
                ..
            } => {
                addresses(addr)?;
                self.all(&[value], ty)
            }
            Inst::CopyMemory {
                ref to, ref from, ..
            } => {
                addresses(to)?;
                addresses(from)
            }
            Inst::FillMemory { ref to, .. } => addresses(to),
            Inst::Unary { op, out, value } => {
                let whole = op as u8 <= Unary::TrailingZeros as u8;
                if whole != ty(out).is_int() || !whole && !float(ty(out)) {
                    return Err(format!("{op:?} does not take {:?}", ty(out)));
                }
                self.is(value, ty(out))
            }
            Inst::Binary {
                op,
                out,
                left,
                right,
            } => {
                self.binary(op, float(ty(out)))?;
                if !float(ty(out)) && !ty(out).is_int() {
                    return Err(format!("{op:?} does not take {:?}", ty(out)));
                }
                self.all(&[left, right], ty(out))
            }
            Inst::MulAdd { out, a, b, c } => {
                if !float(ty(out)) {
                    return Err("the operands must be floats".to_string());
                }
                [a, b, c].iter().try_for_each(|&it| self.is(it, ty(out)))
            }
            Inst::Overflow {
                out,
                flag,
                left,
                right,
                ..
            } => {
                self.is(flag, Type::I8)?;
                if !ty(out).is_int() {
                    return Err("the operands must be integers".to_string());
                }
                self.all(&[left, right], ty(out))
            }
            Inst::AddWide {
                out,
                left,
                right,
                carry: first,
                overflow: second,
            }
            | Inst::SubWide {
                out,
                left,
                right,
                borrow: first,
                overflow: second,
            } => {
                for flag in first.into_iter().chain(second) {
                    self.is(flag, Type::I8)?;
                }
                self.all(&out.map(Value::Reg), Type::I64)?;
                self.all(&left, Type::I64)?;
                self.all(&right, Type::I64)
            }
            Inst::MulWide {
                out, left, right, ..
            } => {
                self.all(&out.map(Value::Reg), Type::I64)?;
                self.all(&[left, right], Type::I64)
            }
            Inst::Funnel {
                out,
                high,
                low,
                amount,
                ..
            } => self.all(&[Value::Reg(out), high, low, amount], Type::I64),
            Inst::Compare {
                out,
                ty,
                cond,
                left,
                right,
            } => {
                self.is(out, Type::I8)?;
                self.condition(ty, cond, left, right)
            }
            Inst::Convert { op, out, value } => {
                let (to, from) = (ty(out), ty(value));
                let fits = match op {
                    Convert::Truncate => to.is_int() && from.is_int() && to.bytes() <= from.bytes(),
                    Convert::ZeroExtend | Convert::SignExtend => {
                        to.is_int() && from.is_int() && to.bytes() >= from.bytes()
                    }
                    Convert::FloatToFloat => float(to) && float(from),
                    Convert::SignedToFloat | Convert::UnsignedToFloat => float(to) && from.is_int(),
                    Convert::FloatToSigned
                    | Convert::FloatToUnsigned
                    | Convert::FloatToSignedUnchecked
                    | Convert::FloatToUnsignedUnchecked => to.is_int() && float(from),
                    Convert::Bits => to.bytes() == from.bytes(),
                };
                if fits {
                    return Ok(());
                }
                Err(format!("{op:?} does not go from {from:?} to {to:?}"))
            }
            Inst::Select { out, test, yes, no } => {
                self.is(test, Type::I8)?;
                self.all(&[yes, no], ty(out))
            }
            Inst::AtomicLoad { out, ref addr, .. } => {
                addresses(addr)?;
                if ty(out).is_int() {
                    return Ok(());
                }
                Err("only integers are atomic".to_string())
            }
            Inst::AtomicStore {
                ty,
                ref addr,
                value,
                ..
            } => {
                addresses(addr)?;
                if !ty.is_int() {
                    return Err("only integers are atomic".to_string());
                }
                self.all(&[value], ty)
            }
            Inst::AtomicUpdate {
                out,
                ref addr,
                value,
                ..
            } => {
                addresses(addr)?;
                if !ty(out).is_int() {
                    return Err("only integers are atomic".to_string());
                }
                self.all(&[value], ty(out))
            }
            Inst::Exchange {
                out,
                done,
                ref addr,
                expected,
                new,
                ..
            } => {
                addresses(addr)?;
                self.is(done, Type::I8)?;
                if !ty(out).is_int() {
                    return Err("only integers are atomic".to_string());
                }
                self.all(&[expected, new], ty(out))
            }
            Inst::ExchangeWide {
                out,
                done,
                ref addr,
                expected,
                new,
                ..
            } => {
                addresses(addr)?;
                self.is(done, Type::I8)?;
                let mut all = out.iter().chain(&expected).chain(&new);
                all.try_for_each(|&reg| self.is(reg, Type::I64))
            }
            Inst::Call {
                callee,
                signature,
                args,
                results: list,
                unwind,
            } => {
                if let Callee::Reg(reg) = callee {
                    self.is(reg, Type::I64)?;
                }
                if unwind.is_some_and(|pad| pad as usize >= self.pads.len()) {
                    return Err("the pad does not exist".to_string());
                }
                let signature = self
                    .signatures
                    .get(signature as usize)
                    .ok_or("the signature does not exist")?;
                self.match_types(&signature.params, args)?;
                let mut results = self.values[list.range()].iter();
                if results.any(|it| matches!(it, Value::Bits(_))) {
                    return Err("a result must be a register".to_string());
                }
                self.match_types(&signature.results, list)
            }
            Inst::Catch {
                out,
                body,
                data,
                handler,
            } => {
                self.is(out, Type::I32)?;
                [body, data, handler]
                    .iter()
                    .try_for_each(|&it| self.is(it, Type::I64))
            }
            Inst::Asm(id) => {
                let asm = &self.asms[id as usize];
                let labels = asm
                    .operands
                    .iter()
                    .any(|it| matches!(it, AsmOperand::Label(_)));
                if !last && (labels || asm.options.no_return) {
                    return Err("this must be the last instruction of its block".to_string());
                }
                Ok(())
            }
            Inst::Splat { lane, out, value } => {
                lanes(lane, &[out])?;
                scalar(lane, value)
            }
            Inst::Extract {
                lane,
                out,
                vector,
                index,
            } => {
                lanes(lane, &[vector])?;
                if index as u32 * lane.bytes() >= ty(vector).bytes() {
                    return Err("the lane does not exist".to_string());
                }
                scalar(lane, out)
            }
            Inst::Insert {
                lane,
                out,
                vector,
                value,
                index,
            } => {
                lanes(lane, &[out, vector])?;
                if index as u32 * lane.bytes() >= ty(vector).bytes() {
                    return Err("the lane does not exist".to_string());
                }
                scalar(lane, value)
            }
            Inst::VectorUnary {
                lane, out, value, ..
            } => lanes(lane, &[out, value]),
            Inst::VectorBinary {
                op,
                lane,
                out,
                left,
                right,
            } => {
                self.binary(op, lane as u8 >= Lane::F16 as u8)?;
                lanes(lane, &[out, left, right])
            }
            Inst::VectorSaturating {
                lane,
                out,
                left,
                right,
                ..
            }
            | Inst::VectorCompare {
                lane,
                out,
                left,
                right,
                ..
            } => lanes(lane, &[out, left, right]),
            Inst::VectorMulAdd { lane, out, a, b, c } => lanes(lane, &[out, a, b, c]),
            Inst::VectorSelect {
                lane,
                out,
                mask,
                yes,
                no,
            } => lanes(lane, &[out, mask, yes, no]),
            Inst::VectorConvert {
                from,
                to,
                out,
                value,
                ..
            } => {
                lanes(to, &[out])?;
                lanes(from, &[value])
            }
            Inst::Shuffle {
                lane,
                out,
                left,
                right,
                indices,
            } => {
                lanes(lane, &[out])?;
                lanes(lane, &[left, right])?;
                let count = 2 * ty(left).bytes() / lane.bytes();
                let mut indices = self.bytes[indices.range()].iter();
                if indices.len() as u32 != ty(out).bytes() / lane.bytes() {
                    return Err("there must be one index for each lane".to_string());
                }
                if indices.any(|&it| it != 0xff && it as u32 >= count) {
                    return Err("an index has no lane".to_string());
                }
                Ok(())
            }
            Inst::Bitmask { lane, out, value } => {
                lanes(lane, &[value])?;
                if ty(out).is_int() && ty(out).bytes() * 8 >= ty(value).bytes() / lane.bytes() {
                    return Ok(());
                }
                Err(format!("the mask does not fit into r{out}"))
            }
            Inst::Reduce {
                lane, out, value, ..
            } => {
                lanes(lane, &[value])?;
                scalar(lane, out)
            }
            Inst::Position(_) | Inst::Fence { .. } | Inst::Breakpoint | Inst::Machine { .. } => {
                Ok(())
            }
        }
    }
}
