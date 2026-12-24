use super::*;

pub type Bits = [u64; 8];

pub const BLOB: usize = 0x1000;
pub const EXTERNALS: usize = 2;
const FUNCTIONS: u64 = 1 << 40;

#[derive(Debug, Default)]
pub struct Program {
    pub functions: Vec<Function>,
    pub data: Vec<Vec<u8>>,
    pub threads: Vec<bool>,
}

impl Program {
    pub fn imported(&self, symbol: SymbolId) -> Option<SymbolId> {
        let own = self.functions.len() + self.data.len() + EXTERNALS;
        symbol.checked_sub(own as SymbolId)
    }
}

pub struct Machine<'a> {
    program: &'a Program,
    pub memory: Vec<u8>,
    data: Vec<u64>,
    thrown: u64,
    pub steps: u64,
}

pub fn mask(ty: Type) -> u64 {
    u64::MAX >> (64 - ty.bytes().min(8) * 8)
}

pub fn signed(value: u64, ty: Type) -> i64 {
    let unused = 64 - ty.bytes() * 8;
    (value << unused) as i64 >> unused
}

pub fn half_to_double(bits: u16) -> f64 {
    let fraction = (bits & 0x3ff) as f64;
    let value = match bits >> 10 & 31 {
        0 => fraction * 2f64.powi(-24),
        31 if fraction == 0.0 => f64::INFINITY,
        31 => f64::NAN,
        exponent => (1024.0 + fraction) * 2f64.powi(exponent as i32 - 25),
    };
    if bits >> 15 == 1 { -value } else { value }
}

pub fn double_to_half(value: f64) -> u16 {
    let sign = ((value.to_bits() >> 63) as u16) << 15;
    let size = value.abs();
    if value.is_nan() {
        return 0x7e00;
    }
    if size >= 65520.0 {
        return sign | 0x7c00;
    }
    let exponent = ((size.to_bits() >> 52) as i32 - 1023).max(-14);
    let count = (size / 2f64.powi(exponent - 10)).round_ties_even() as u16;
    sign | ((((exponent + 14) as u16) << 10) + count)
}

pub fn float(bits: u64, ty: Type) -> f64 {
    match ty {
        Type::F16 => half_to_double(bits as u16),
        Type::F32 => f32::from_bits(bits as u32) as f64,
        _ => f64::from_bits(bits),
    }
}

pub fn from_float(value: f64, ty: Type) -> u64 {
    match ty {
        _ if value.is_nan() => match ty {
            Type::F16 => 0x7e00,
            Type::F32 => 0x7fc0_0000,
            _ => 0x7ff8 << 48,
        },
        Type::F16 => double_to_half(value) as u64,
        Type::F32 => (value as f32).to_bits() as u64,
        _ => value.to_bits(),
    }
}

pub fn unary(op: Unary, ty: Type, value: u64) -> u64 {
    let bits = ty.bytes() * 8;
    let value = value & mask(ty);
    let result = match op {
        Unary::Neg => value.wrapping_neg(),
        Unary::Not => !value,
        Unary::SwapBytes => value.swap_bytes() >> (64 - bits),
        Unary::ReverseBits => value.reverse_bits() >> (64 - bits),
        Unary::CountOnes => value.count_ones() as u64,
        Unary::LeadingZeros => (value.leading_zeros() - (64 - bits)) as u64,
        Unary::TrailingZeros => value.trailing_zeros().min(bits) as u64,
        Unary::FloatNeg => value ^ 1 << (bits - 1),
        Unary::FloatAbs => value & !(1 << (bits - 1)),
        _ => {
            let value = float(value, ty);
            let result = match op {
                Unary::Sqrt => value.sqrt(),
                Unary::Floor => value.floor(),
                Unary::Ceil => value.ceil(),
                Unary::Truncate => value.trunc(),
                _ => value.round_ties_even(),
            };
            from_float(result, ty)
        }
    };
    result & mask(ty)
}

pub fn binary(op: Binary, ty: Type, left: u64, right: u64) -> u64 {
    let bits = ty.bytes() * 8;
    let [left, right] = [left, right].map(|it| it & mask(ty));
    let amount = (right % bits as u64) as u32;
    let result = match op {
        Binary::Add => left.wrapping_add(right),
        Binary::Sub => left.wrapping_sub(right),
        Binary::Mul => left.wrapping_mul(right),
        Binary::DivSigned => (signed(left, ty) / signed(right, ty)) as u64,
        Binary::DivUnsigned => left / right,
        Binary::RemSigned => (signed(left, ty) % signed(right, ty)) as u64,
        Binary::RemUnsigned => left % right,
        Binary::And => left & right,
        Binary::Or => left | right,
        Binary::Xor => left ^ right,
        Binary::Shl => left << amount,
        Binary::ShrSigned => (signed(left, ty) >> amount) as u64,
        Binary::ShrUnsigned => left >> amount,
        Binary::RotateLeft if amount > 0 => left << amount | left >> (bits - amount),
        Binary::RotateRight if amount > 0 => left >> amount | left << (bits - amount),
        Binary::RotateLeft | Binary::RotateRight => left,
        Binary::MulHighSigned => {
            ((signed(left, ty) as i128 * signed(right, ty) as i128) >> bits) as u64
        }
        Binary::MulHighUnsigned => ((left as u128 * right as u128) >> bits) as u64,
        Binary::CopySign => {
            let sign = 1 << (bits - 1);
            left & !sign | right & sign
        }
        _ => {
            let [left, right] = [left, right].map(|it| float(it, ty));
            let result = match op {
                Binary::FloatAdd => left + right,
                Binary::FloatSub => left - right,
                Binary::FloatMul => left * right,
                Binary::FloatDiv => left / right,
                Binary::FloatMin if right.is_nan() || left < right => left,
                Binary::FloatMax if right.is_nan() || left > right => left,
                _ if left.is_nan() || left != right => right,
                _ => return u64::MAX,
            };
            from_float(result, ty)
        }
    };
    result & mask(ty)
}

pub fn overflow(op: Overflow, ty: Type, left: u64, right: u64) -> (u64, bool) {
    let sign = matches!(
        op,
        Overflow::AddSigned | Overflow::SubSigned | Overflow::MulSigned
    );
    let [left, right] = [left, right].map(|it| {
        if sign {
            signed(it, ty) as i128
        } else {
            (it & mask(ty)) as i128
        }
    });
    let result = match op {
        Overflow::AddSigned | Overflow::AddUnsigned => left + right,
        Overflow::SubSigned | Overflow::SubUnsigned => left - right,
        Overflow::MulSigned => left * right,
        Overflow::MulUnsigned => {
            let wide = left as u128 * right as u128;
            return (wide as u64 & mask(ty), wide > mask(ty) as u128);
        }
    };
    let kept = result as u64 & mask(ty);
    let back = if sign {
        signed(kept, ty) as i128
    } else {
        kept as i128
    };
    (kept, back != result)
}

pub fn compare(cond: Cond, ty: Type, left: u64, right: u64) -> bool {
    if cond as u8 >= Cond::FloatEq as u8 {
        let [left, right] = [left, right].map(|it| float(it, ty));
        return match cond {
            Cond::FloatEq => left == right,
            Cond::FloatNe => left != right,
            Cond::FloatLt => left < right,
            Cond::FloatLe => left <= right,
            Cond::FloatGt => left > right,
            _ => left >= right,
        };
    }
    let unsigned = [left, right].map(|it| it & mask(ty));
    let signs = [left, right].map(|it| signed(it, ty));
    match cond {
        Cond::Eq => unsigned[0] == unsigned[1],
        Cond::Ne => unsigned[0] != unsigned[1],
        Cond::LtSigned => signs[0] < signs[1],
        Cond::LeSigned => signs[0] <= signs[1],
        Cond::GtSigned => signs[0] > signs[1],
        Cond::GeSigned => signs[0] >= signs[1],
        Cond::LtUnsigned => unsigned[0] < unsigned[1],
        Cond::LeUnsigned => unsigned[0] <= unsigned[1],
        Cond::GtUnsigned => unsigned[0] > unsigned[1],
        _ => unsigned[0] >= unsigned[1],
    }
}

pub fn convert(op: Convert, from: Type, to: Type, value: u64) -> u64 {
    let value = value & mask(from);
    let result = match op {
        Convert::Truncate | Convert::ZeroExtend | Convert::Bits => value,
        Convert::SignExtend => signed(value, from) as u64,
        Convert::FloatToFloat => from_float(float(value, from), to),
        Convert::SignedToFloat if to == Type::F32 => (signed(value, from) as f32).to_bits() as u64,
        Convert::UnsignedToFloat if to == Type::F32 => (value as f32).to_bits() as u64,
        Convert::SignedToFloat => from_float(signed(value, from) as f64, to),
        Convert::UnsignedToFloat => from_float(value as f64, to),
        Convert::FloatToSigned | Convert::FloatToSignedUnchecked => {
            let most = (mask(to) >> 1) as i128;
            (float(value, from) as i128).clamp(-most - 1, most) as u64
        }
        Convert::FloatToUnsigned | Convert::FloatToUnsignedUnchecked => {
            (float(value, from) as i128).clamp(0, mask(to) as i128) as u64
        }
    };
    result & mask(to)
}

pub fn update(op: AtomicOp, ty: Type, old: u64, value: u64) -> u64 {
    let less = signed(value, ty) < signed(old, ty);
    let below = value & mask(ty) < old & mask(ty);
    let result = match op {
        AtomicOp::Swap => value,
        AtomicOp::Add => old.wrapping_add(value),
        AtomicOp::Sub => old.wrapping_sub(value),
        AtomicOp::And => old & value,
        AtomicOp::Nand => !(old & value),
        AtomicOp::Or => old | value,
        AtomicOp::Xor => old ^ value,
        AtomicOp::MaxSigned if less => old,
        AtomicOp::MinSigned if !less => old,
        AtomicOp::MaxUnsigned if below => old,
        AtomicOp::MinUnsigned if !below => old,
        _ => value,
    };
    result & mask(ty)
}

impl<'a> Machine<'a> {
    pub fn new(program: &'a Program, blob: &[u8]) -> Machine<'a> {
        let mut machine = Machine {
            program,
            memory: vec![0; BLOB],
            data: Vec::new(),
            thrown: 0,
            steps: 0,
        };
        machine.memory.extend_from_slice(blob);
        for data in &program.data {
            let at = machine.reserve(data.len(), 64);
            machine.memory[at as usize..][..data.len()].copy_from_slice(data);
            machine.data.push(at);
        }
        machine
    }

    fn reserve(&mut self, size: usize, align: usize) -> u64 {
        let at = self.memory.len().next_multiple_of(align);
        self.memory.resize(at + size, 0xa5);
        at as u64
    }

    fn read(&self, at: u64, size: u32) -> Bits {
        let mut bits = [0; 8];
        let bytes = &self.memory[at as usize..][..size as usize];
        for (part, bytes) in bits.iter_mut().zip(bytes.chunks(8)) {
            let mut whole = [0; 8];
            whole[..bytes.len()].copy_from_slice(bytes);
            *part = u64::from_le_bytes(whole);
        }
        bits
    }

    fn write(&mut self, at: u64, size: u32, bits: Bits) {
        let bytes: Vec<u8> = bits.iter().flat_map(|it| it.to_le_bytes()).collect();
        self.memory[at as usize..][..size as usize].copy_from_slice(&bytes[..size as usize]);
    }

    fn symbol(&self, symbol: SymbolId) -> u64 {
        let symbol = self.program.imported(symbol).unwrap_or(symbol);
        match (symbol as usize).checked_sub(self.program.functions.len()) {
            Some(data) if data < self.data.len() => self.data[data],
            _ => FUNCTIONS + symbol as u64,
        }
    }

    pub fn call(&mut self, id: usize, args: &[Bits]) -> Option<Vec<Bits>> {
        let Some(function) = self.program.functions.get(id) else {
            self.thrown = args[0][0];
            return (!self.thrown.is_multiple_of(3)).then(Vec::new);
        };
        let start = self.memory.len();
        let mut regs = vec![[0u64; 8]; function.regs.len()];
        let signature = &function.signatures[function.signature as usize];
        for ((&reg, param), &arg) in function.params.iter().zip(&signature.params).zip(args) {
            regs[reg as usize] = arg;
            if let Pass::OnStack { size, align } = param.pass {
                let to = self.reserve(size as usize, align as usize);
                let from = arg[0] as usize;
                self.memory
                    .copy_within(from..from + size as usize, to as usize);
                regs[reg as usize][0] = to;
            }
        }
        let slots: Vec<u64> = function
            .slots
            .iter()
            .map(|it| self.reserve(it.size as usize, it.align as usize))
            .collect();
        let mut block = 0;
        let results = 'blocks: loop {
            let current = &function.blocks[block as usize];
            for inst in &function.insts[current.range()] {
                if !self.step(function, inst, &mut regs, &slots) {
                    regs.fill([0x5a5a_5a5a_5a5a_5a5a; 8]);
                    let Some(pad) = function.unwind(inst) else {
                        break 'blocks None;
                    };
                    block = function.pads[pad as usize].entry;
                    continue 'blocks;
                }
            }
            let value = |value: Value| match value {
                Value::Reg(reg) => regs[reg as usize],
                Value::Bits(bits) => [bits, 0, 0, 0, 0, 0, 0, 0],
            };
            block = match current.terminator {
                Terminator::Jump(to) => to,
                Terminator::Test { value, yes, no } => {
                    if regs[value as usize][0] & 0xff != 0 {
                        yes
                    } else {
                        no
                    }
                }
                Terminator::Branch {
                    ty,
                    cond,
                    left,
                    right,
                    yes,
                    no,
                } => {
                    if compare(cond, ty, value(left)[0], value(right)[0]) {
                        yes
                    } else {
                        no
                    }
                }
                Terminator::Switch {
                    value,
                    cases,
                    otherwise,
                } => {
                    let mask = mask(function.regs[value as usize]);
                    let value = regs[value as usize][0] & mask;
                    let case = function.cases[cases.range()]
                        .iter()
                        .find(|it| it.0 & mask == value);
                    case.map_or(otherwise, |it| it.1)
                }
                Terminator::Return(list) => {
                    let values = function.values[list.range()].iter();
                    break Some(values.map(|it| value(*it)).collect());
                }
                Terminator::Resume => {
                    let pad = current.pad.map(|it| &function.pads[it as usize]);
                    let Some(outer) = pad.and_then(|it| it.outer) else {
                        break None;
                    };
                    function.pads[outer as usize].entry
                }
                ref other => panic!("reached {other:?} in block {block}"),
            };
        };
        self.memory.truncate(start);
        results
    }

    fn step(&mut self, function: &Function, inst: &Inst, regs: &mut [Bits], slots: &[u64]) -> bool {
        self.steps += 1;
        let ty = |reg: Reg| function.regs[reg as usize];
        let one = |bits: u64| [bits, 0, 0, 0, 0, 0, 0, 0];
        let all = |value: Value| match value {
            Value::Reg(reg) => regs[reg as usize],
            Value::Bits(bits) => one(bits),
        };
        let get = |value: Value| all(value)[0];
        let reg = |reg: Reg| regs[reg as usize][0];
        let locate = |machine: &Machine, addr: &Addr| {
            let base = match addr.base {
                Base::Reg(base) => reg(base),
                Base::Slot(slot) => slots[slot as usize],
                Base::Symbol(symbol) => machine.symbol(symbol),
            };
            let index = addr
                .index
                .map_or(0, |(index, scale)| reg(index).wrapping_mul(scale as u64));
            base.wrapping_add(index)
                .wrapping_add(addr.offset as i64 as u64)
        };
        let wide = |pair: [Value; 2]| get(pair[0]) as u128 | (get(pair[1]) as u128) << 64;
        match *inst {
            Inst::Position(_) | Inst::Fence { .. } => {}
            Inst::Copy { out, value } => regs[out as usize] = all(value),
            Inst::Address { out, ref addr } => regs[out as usize] = one(locate(self, addr)),
            Inst::Import { out, symbol } | Inst::ThreadLocal { out, symbol, .. } => {
                regs[out as usize] = one(self.symbol(symbol));
            }
            Inst::Load { out, ref addr, .. } | Inst::AtomicLoad { out, ref addr, .. } => {
                regs[out as usize] = self.read(locate(self, addr), ty(out).bytes());
            }
            Inst::Store {
                ty,
                ref addr,
                value,
                ..
            }
            | Inst::AtomicStore {
                ty,
                ref addr,
                value,
                ..
            } => self.write(locate(self, addr), ty.bytes(), all(value)),
            Inst::CopyMemory {
                ref to,
                ref from,
                size,
                ..
            } => {
                let [to, from] = [to, from].map(|it| locate(self, it) as usize);
                self.memory.copy_within(from..from + size as usize, to);
            }
            Inst::FillMemory {
                ref to, byte, size, ..
            } => {
                let to = locate(self, to) as usize;
                self.memory[to..to + size as usize].fill(byte);
            }
            Inst::Unary { op, out, value } => {
                regs[out as usize] = one(unary(op, ty(out), reg(value)));
            }
            Inst::Binary {
                op,
                out,
                left,
                right,
            } => {
                let [left, right] = [left, right].map(get);
                let mut result = binary(op, ty(out), left, right);
                if result == u64::MAX && op as u8 >= Binary::FloatAdd as u8 {
                    result = if float(left, ty(out)) == 0.0 { 0 } else { left };
                }
                regs[out as usize] = one(result);
            }
            Inst::MulAdd { out, a, b, c } => {
                let [a, b, c] = [a, b, c].map(reg);
                regs[out as usize] = one(match ty(out) {
                    Type::F32 => {
                        let [a, b, c] = [a, b, c].map(|it| f32::from_bits(it as u32));
                        from_float(a.mul_add(b, c) as f64, Type::F32)
                    }
                    ty => {
                        let [a, b, c] = [a, b, c].map(|it| float(it, ty));
                        from_float(a.mul_add(b, c), ty)
                    }
                });
            }
            Inst::Overflow {
                op,
                out,
                flag,
                left,
                right,
            } => {
                let (result, over) = overflow(op, ty(out), get(left), get(right));
                regs[out as usize] = one(result);
                regs[flag as usize] = one(over as u64);
            }
            Inst::AddWide {
                out,
                left,
                right,
                carry,
                overflow,
            } => {
                let [left, right] = [left, right].map(wide);
                let (result, carried) = left.overflowing_add(right);
                let over = (left as i128).overflowing_add(right as i128).1;
                regs[out[0] as usize] = one(result as u64);
                regs[out[1] as usize] = one((result >> 64) as u64);
                for (flag, value) in [(carry, carried), (overflow, over)] {
                    if let Some(flag) = flag {
                        regs[flag as usize] = one(value as u64);
                    }
                }
            }
            Inst::SubWide {
                out,
                left,
                right,
                borrow,
                overflow,
            } => {
                let [left, right] = [left, right].map(wide);
                let (result, borrowed) = left.overflowing_sub(right);
                let over = (left as i128).overflowing_sub(right as i128).1;
                regs[out[0] as usize] = one(result as u64);
                regs[out[1] as usize] = one((result >> 64) as u64);
                for (flag, value) in [(borrow, borrowed), (overflow, over)] {
                    if let Some(flag) = flag {
                        regs[flag as usize] = one(value as u64);
                    }
                }
            }
            Inst::MulWide {
                out,
                left,
                right,
                signed,
            } => {
                let [left, right] = [left, right].map(get);
                let result = if signed {
                    (left as i64 as i128 * right as i64 as i128) as u128
                } else {
                    left as u128 * right as u128
                };
                regs[out[0] as usize] = one(result as u64);
                regs[out[1] as usize] = one((result >> 64) as u64);
            }
            Inst::Funnel {
                out,
                high,
                low,
                amount,
                left,
            } => {
                let value = wide([low, high]);
                let amount = get(amount) & 63;
                regs[out as usize] = one(if left {
                    (value << amount >> 64) as u64
                } else {
                    (value >> amount) as u64
                });
            }
            Inst::Compare {
                out,
                ty,
                cond,
                left,
                right,
            } => regs[out as usize] = one(compare(cond, ty, get(left), get(right)) as u64),
            Inst::Convert { op, out, value } => {
                regs[out as usize] = one(convert(op, ty(value), ty(out), reg(value)));
            }
            Inst::Select { out, test, yes, no } => {
                regs[out as usize] = all(if reg(test) & 0xff != 0 { yes } else { no });
            }
            Inst::AtomicUpdate {
                op,
                out,
                ref addr,
                value,
                ..
            } => {
                let at = locate(self, addr);
                let value = get(value);
                let old = self.read(at, ty(out).bytes());
                self.write(at, ty(out).bytes(), one(update(op, ty(out), old[0], value)));
                regs[out as usize] = old;
            }
            Inst::Exchange {
                out,
                done,
                ref addr,
                expected,
                new,
                ..
            } => {
                let at = locate(self, addr);
                let old = self.read(at, ty(out).bytes());
                let same = old[0] == get(expected) & mask(ty(out));
                if same {
                    self.write(at, ty(out).bytes(), one(get(new)));
                }
                regs[out as usize] = old;
                regs[done as usize] = one(same as u64);
            }
            Inst::ExchangeWide {
                out,
                done,
                ref addr,
                expected,
                new,
                ..
            } => {
                let at = locate(self, addr);
                let old = self.read(at, 16);
                let same = [old[0], old[1]] == expected.map(reg);
                if same {
                    let [low, high] = new.map(reg);
                    self.write(at, 16, [low, high, 0, 0, 0, 0, 0, 0]);
                }
                regs[out[0] as usize] = one(old[0]);
                regs[out[1] as usize] = one(old[1]);
                regs[done as usize] = one(same as u64);
            }
            Inst::Call {
                callee,
                args,
                results,
                ..
            } => {
                let id = match callee {
                    Callee::Symbol(symbol) => symbol as u64,
                    Callee::Reg(callee) => reg(callee) - FUNCTIONS,
                    Callee::Import(symbol) => self.program.imported(symbol).unwrap() as u64,
                };
                let args: Vec<Bits> = function.values[args.range()]
                    .iter()
                    .map(|it| all(*it))
                    .collect();
                let Some(values) = self.call(id as usize, &args) else {
                    return false;
                };
                for (out, value) in function.values[results.range()].iter().zip(values) {
                    if let Value::Reg(out) = *out {
                        regs[out as usize] = value;
                    }
                }
            }
            Inst::Catch {
                out, body, data, ..
            } => {
                let data = reg(data);
                let done = self.call((reg(body) - FUNCTIONS) as usize, &[one(data)]);
                if done.is_none() {
                    self.write(data, 8, one(self.thrown));
                }
                regs[out as usize] = one(done.is_none() as u64);
            }
            Inst::Extract { lane, .. }
            | Inst::Splat { lane, .. }
            | Inst::Insert { lane, .. }
            | Inst::VectorUnary { lane, .. }
            | Inst::VectorBinary { lane, .. }
            | Inst::VectorConvert { from: lane, .. }
            | Inst::VectorMulAdd { lane, .. }
            | Inst::VectorShift { lane, .. }
            | Inst::VectorSaturating { lane, .. }
            | Inst::VectorCompare { lane, .. }
            | Inst::VectorSelect { lane, .. }
            | Inst::Shuffle { lane, .. }
            | Inst::Reduce { lane, .. }
            | Inst::Bitmask { lane, .. } => {
                let mut out = 0;
                function.defs(inst, |r| out = r);
                let t = lane.ty();
                let width = lane.bytes() * 8;
                let sign = 1 << (width - 1);
                let read = |r: Reg, i: u32| {
                    let bit = i * width;
                    regs[r as usize][bit as usize / 64] >> (bit % 64) & mask(t)
                };
                let mut result = [0; 8];
                let dest = match *inst {
                    Inst::VectorConvert { to, .. } => to.ty(),
                    _ => t,
                };
                for i in 0..ty(out).bytes() / dest.bytes() {
                    let part = match *inst {
                        Inst::VectorConvert { op, value, .. } => {
                            convert(op, t, dest, read(value, i))
                        }
                        Inst::VectorMulAdd { a, b, c, .. } => {
                            let [a, b, c] = [a, b, c].map(|r| float(read(r, i), t));
                            if t == Type::F32 {
                                (a as f32).mul_add(b as f32, c as f32).to_bits() as u64
                            } else {
                                a.mul_add(b, c).to_bits()
                            }
                        }
                        Inst::Extract { vector, index, .. } => read(vector, index as u32),
                        Inst::Splat { value, .. } => reg(value),
                        Inst::Insert {
                            vector,
                            index,
                            value,
                            ..
                        } => {
                            if i == index as u32 {
                                reg(value)
                            } else {
                                read(vector, i)
                            }
                        }
                        Inst::VectorUnary { op, value, .. } => unary(op, t, read(value, i)),
                        Inst::VectorBinary {
                            op, left, right, ..
                        } => binary(op, t, read(left, i), read(right, i)),
                        Inst::VectorShift {
                            op, value, amount, ..
                        } => binary(op, t, read(value, i), get(amount)),
                        Inst::VectorSaturating {
                            op, left, right, ..
                        } => {
                            let (a, b) = (read(left, i), read(right, i));
                            match (overflow(op, t, a, b), op) {
                                ((v, false), _) => v,
                                (_, Overflow::SubUnsigned) => 0,
                                (_, Overflow::AddUnsigned | Overflow::MulUnsigned) => mask(t),
                                (_, Overflow::MulSigned) if (a ^ b) & sign != 0 => sign,
                                (_, Overflow::AddSigned | Overflow::SubSigned) if a & sign != 0 => {
                                    sign
                                }
                                _ => sign - 1,
                            }
                        }
                        Inst::VectorCompare {
                            cond, left, right, ..
                        } => {
                            if compare(cond, t, read(left, i), read(right, i)) {
                                mask(t)
                            } else {
                                0
                            }
                        }
                        Inst::VectorSelect { mask, yes, no, .. } => {
                            read(if read(mask, i) != 0 { yes } else { no }, i)
                        }
                        Inst::Shuffle {
                            left,
                            right,
                            indices,
                            ..
                        } => {
                            let index = function.bytes[(indices.start + i) as usize] as u32;
                            let count = ty(left).bytes() / lane.bytes();
                            read(if index < count { left } else { right }, index % count)
                        }
                        Inst::Bitmask { value, .. } => {
                            result[0] = (0..ty(value).bytes() / lane.bytes())
                                .fold(0, |bits, j| bits | (read(value, j) >> (width - 1)) << j);
                            break;
                        }
                        Inst::Reduce { op, value, .. } => (1..ty(value).bytes() / lane.bytes())
                            .fold(read(value, 0), |a, j| {
                                let b = read(value, j);
                                match op {
                                    Reduce::Add => a.wrapping_add(b),
                                    Reduce::Mul => a.wrapping_mul(b),
                                    Reduce::Or => a | b,
                                    Reduce::Xor => a ^ b,
                                    Reduce::And => a & b,
                                    Reduce::MinUnsigned => a.min(b),
                                    Reduce::MaxUnsigned => a.max(b),
                                    Reduce::MinSigned => signed(a, t).min(signed(b, t)) as u64,
                                    Reduce::MaxSigned => signed(a, t).max(signed(b, t)) as u64,
                                    _ => unreachable!(),
                                }
                            }),
                        _ => unreachable!(),
                    };
                    let bit = dest.bytes() * 8 * i;
                    result[bit as usize / 64] |= (part & mask(dest)) << (bit % 64);
                }
                regs[out as usize] = result;
            }
            _ => panic!("{inst:?} cannot be interpreted"),
        }
        true
    }
}
