use super::Cond as Test;
use super::call::From;
use super::emit::*;
use super::encode::*;
use super::features::*;
use super::integer::mask;
use crate::compiler::low::*;
use crate::compiler::regalloc::Place;

pub const fn simd(prefix: u8, map: u8, opcode: u8) -> Simd {
    Simd {
        prefix,
        map,
        opcode,
        wide: Wide::No,
        evex: false,
        mask: 0,
        zero: false,
    }
}

pub const AND: Simd = simd(0, 1, 0x54);
pub const AND_NOT: Simd = simd(0, 1, 0x55);
pub const OR: Simd = simd(0, 1, 0x56);
pub const XOR: Simd = simd(0, 1, 0x57);
const TO_VECTOR: u8 = 0x6e;
const FROM_VECTOR: u8 = 0x7e;

fn scalar(ty: Type, opcode: u8) -> Simd {
    simd(if ty == Type::F32 { 2 } else { 3 }, 1, opcode)
}

fn whole(ty: Type) -> Type {
    if ty == Type::F16 { Type::F32 } else { ty }
}

impl Emitter<'_> {
    pub fn simd(&mut self, op: Simd, ty: Type, reg: u8, rm: Rm, tail: u8) {
        let reg = reg & 31;
        let rm = match rm {
            Rm::Reg(number) => Rm::Reg(number & 31),
            spot => spot,
        };
        if self.avx {
            let length = ty.bytes().max(16) as u8;
            return self.s.asm.vex(op, length, reg, None, rm, tail);
        }
        self.legacy(op, reg, rm, tail);
    }

    pub fn simd3(&mut self, op: Simd, ty: Type, to: u8, left: u8, rm: Rm, tail: u8) {
        let masked = match rm {
            Rm::Reg(number) => Rm::Reg(number & 31),
            spot => spot,
        };
        if self.avx {
            let length = ty.bytes().max(16) as u8;
            let first = Some(left & 31);
            return self.s.asm.vex(op, length, to & 31, first, masked, tail);
        }
        if rm == Rm::Reg(to) && left != to {
            self.fail(format!("{op:?} overwrites its operand"));
        }
        self.move_vector(ty, to, left);
        self.legacy(op, to & 31, masked, tail);
    }

    pub fn legacy(&mut self, op: Simd, reg: u8, rm: Rm, tail: u8) {
        let prefix = [0, 0x66, 0xf3, 0xf2][op.prefix as usize];
        let map = [0, 0x0f00, 0x0f_3800, 0x0f_3a00][op.map as usize];
        let rex = if op.wide == Wide::Always { 0x48 } else { 0 };
        self.s
            .asm
            .raw(prefix, rex, map | op.opcode as u32, reg, rm, tail);
    }

    pub fn move_vector(&mut self, ty: Type, to: u8, from: u8) {
        if to != from {
            self.simd(simd(0, 1, 0x28), ty, to, Rm::Reg(from), 0);
        }
    }

    pub fn swap_vectors(&mut self, ty: Type, a: u8, b: u8) {
        for (to, by) in [(a, b), (b, a), (a, b)] {
            self.join(XOR, ty, to, to, by);
        }
    }

    pub fn load_vector(&mut self, ty: Type, to: u8, from: Rm) {
        let spot = match from {
            Rm::Reg(from) => return self.move_vector(ty, to, from),
            Rm::Mem(spot) => spot,
        };
        let op = match ty {
            Type::F16 => {
                self.load_small(2, RAX, Rm::Mem(spot));
                return self.move_between(to, RAX);
            }
            Type::F32 => simd(2, 1, 0x10),
            Type::F64 | Type::V64 => simd(3, 1, 0x10),
            _ => simd(0, 1, 0x10),
        };
        self.simd(op, ty, to, from, 0);
    }

    pub fn store_vector(&mut self, ty: Type, from: u8, to: Spot) {
        let op = match ty {
            Type::F16 => {
                self.move_between(RAX, from);
                return self.store_small(2, RAX, to);
            }
            Type::F32 => simd(2, 1, 0x11),
            Type::F64 | Type::V64 => simd(3, 1, 0x11),
            _ => simd(0, 1, 0x11),
        };
        self.simd(op, ty, from, Rm::Mem(to), 0);
    }

    pub fn save_vector(&mut self, ty: Type, from: u8, to: Spot) {
        self.store_vector(whole(ty), from, to);
    }

    pub fn restore_vector(&mut self, ty: Type, to: u8, from: Spot) {
        self.load_vector(whole(ty), to, Rm::Mem(from));
    }

    pub fn move_between(&mut self, to: u8, from: u8) {
        let (opcode, vector, register) = if from >= VECTOR {
            (FROM_VECTOR, from, to)
        } else {
            (TO_VECTOR, to, from)
        };
        self.exchange_class(opcode, 8, vector, Rm::Reg(register));
    }

    fn exchange_class(&mut self, opcode: u8, size: u8, vector: u8, rm: Rm) {
        let op = Simd {
            wide: if size == 8 { Wide::Always } else { Wide::No },
            ..simd(1, 1, opcode)
        };
        if self.avx {
            self.s.asm.vex(op, 16, vector & 31, None, rm, 0);
        } else {
            self.legacy(op, vector & 31, rm, 0);
        }
    }

    pub fn enter_vector(&mut self, size: u8, to: u8, from: Rm) {
        self.exchange_class(TO_VECTOR, size, to, from);
    }

    pub fn leave_vector(&mut self, size: u8, to: u8, from: u8) {
        self.exchange_class(FROM_VECTOR, size, from, Rm::Reg(to));
    }

    pub fn vector_bits(&mut self, ty: Type, to: u8, bits: u64) {
        let size = ty.bytes().min(8);
        let bits = bits & (u64::MAX >> (64 - size * 8));
        if bits == 0 {
            return self.simd3(XOR, Type::V128, to, to, Rm::Reg(to), 0);
        }
        let from = Rm::Mem(self.literal(&bits.to_le_bytes()[..size.max(4) as usize]));
        let op = if size == 8 {
            simd(2, 1, 0x7e)
        } else {
            simd(2, 1, 0x10)
        };
        self.simd(op, Type::V128, to, from, 0);
    }

    pub fn vector(&mut self, value: Value, ty: Type, scratch: u8) -> u8 {
        if let Value::Reg(reg) = value
            && !self.is_folded(value)
            && let Place::Reg(register) = self.place(reg)
        {
            return register;
        }
        self.fetch_vector(scratch, value, ty);
        scratch
    }

    pub fn fetch_vector(&mut self, to: u8, value: Value, ty: Type) {
        match value {
            Value::Bits(bits) => self.vector_bits(ty, to, bits),
            Value::Reg(reg) => {
                let from = self.operand(reg);
                self.load_vector(whole(ty), to, from);
            }
        }
    }

    pub fn vector_operand(&mut self, value: Value, ty: Type) -> Rm {
        match value {
            Value::Reg(reg) => self.operand(reg),
            Value::Bits(bits) => {
                Rm::Mem(self.literal(&bits.to_le_bytes()[..ty.bytes().min(8) as usize]))
            }
        }
    }

    pub fn settle_vector(&mut self, out: Reg, from: u8) {
        let ty = self.function.regs[out as usize];
        match self.place(out) {
            Place::Reg(register) => self.move_vector(ty, register, from),
            Place::Spill(spill) => {
                let to = self.spill(spill);
                self.save_vector(ty, from, to);
            }
            Place::None => {}
        }
    }

    pub fn pattern(&mut self, ty: Type, lane: Type, bits: u64) -> Rm {
        let mut bytes = [0; 16];
        let size = lane.bytes() as usize;
        for part in bytes.chunks_exact_mut(size) {
            part.copy_from_slice(&bits.to_le_bytes()[..size]);
        }
        self.repeated(ty, bytes)
    }

    pub fn float_unary(&mut self, op: Unary, out: Reg, value: Reg) {
        let ty = self.function.regs[out as usize];
        let to = self.target(out, self.first);
        let sign = 1 << (ty.bytes() * 8 - 1);
        match op {
            Unary::FloatNeg | Unary::FloatAbs => {
                let from = self.vector(Value::Reg(value), ty, to);
                let (op, bits) = match op {
                    Unary::FloatNeg => (XOR, sign),
                    _ => (AND, sign - 1),
                };
                let by = self.pattern(Type::V128, ty, bits);
                self.simd3(op, Type::V128, to, from, by, 0);
            }
            _ => {
                let wide = whole(ty);
                let mut from = self.operand(value);
                if ty == Type::F16 {
                    self.half_to_single(self.first, value);
                    from = Rm::Reg(self.first);
                }
                let to = if ty == Type::F16 { self.first } else { to };
                let round = match op {
                    Unary::Floor => 9,
                    Unary::Ceil => 10,
                    Unary::Truncate => 11,
                    _ => 8,
                };
                if op == Unary::Sqrt {
                    self.scalar_unary(scalar(wide, 0x51), to, from, 0);
                } else if self.features.has(SSE4_1) {
                    let opcode = if wide == Type::F32 { 0x0a } else { 0x0b };
                    self.scalar_unary(simd(1, 3, opcode), to, from, 1);
                    self.s.asm.bytes.push(round);
                } else {
                    let helpers = match op {
                        Unary::Floor => [Helper::FloorSingle, Helper::Floor],
                        Unary::Ceil => [Helper::CeilSingle, Helper::Ceil],
                        Unary::Truncate => [Helper::TruncateSingle, Helper::Truncate],
                        _ => [Helper::RoundEvenSingle, Helper::RoundEven],
                    };
                    let from = match from {
                        Rm::Reg(register) => From::Reg(register),
                        Rm::Mem(spot) => From::Mem(spot),
                    };
                    self.call_helper(helpers[(wide == Type::F64) as usize], &[from], wide);
                    if ty == Type::F16 {
                        self.move_vector(wide, self.first, VECTOR);
                    } else {
                        return self.settle_vector(out, VECTOR);
                    }
                }
                if ty == Type::F16 {
                    return self.single_to_half(out);
                }
            }
        }
        self.settle_vector(out, to);
    }

    fn scalar_unary(&mut self, op: Simd, to: u8, from: Rm, tail: u8) {
        if !self.avx {
            return self.simd(op, Type::F64, to, from, tail);
        }
        let first = if let Rm::Reg(register) = from {
            register
        } else {
            to
        };
        self.simd3(op, Type::F64, to, first, from, tail);
    }

    pub fn float_binary(&mut self, op: Binary, out: Reg, left: Value, right: Value) {
        let ty = self.function.regs[out as usize];
        if op == Binary::CopySign {
            let sign = 1 << (ty.bytes() * 8 - 1);
            self.fetch_vector(self.first, left, ty);
            self.fetch_vector(self.second, right, ty);
            let bits = self.pattern(Type::V128, ty, sign - 1);
            self.simd3(AND, Type::V128, self.first, self.first, bits, 0);
            let bits = self.pattern(Type::V128, ty, sign);
            self.simd3(AND, Type::V128, self.second, self.second, bits, 0);
            let sign = Rm::Reg(self.second);
            self.simd3(OR, Type::V128, self.first, self.first, sign, 0);
            return self.settle_vector(out, self.first);
        }
        let opcode = match op {
            Binary::FloatAdd => 0x58,
            Binary::FloatSub => 0x5c,
            Binary::FloatMul => 0x59,
            Binary::FloatDiv => 0x5e,
            Binary::FloatMin => 0x5d,
            Binary::FloatMax => 0x5f,
            _ => return self.fail(format!("{op:?} of floats")),
        };
        let choice = matches!(op, Binary::FloatMin | Binary::FloatMax);
        if ty == Type::F16 {
            self.half_operand(self.first, left);
            self.half_operand(self.second, right);
            let [first, second] = [self.first, self.second];
            if choice {
                self.lesser(opcode, Type::F32, second, first);
            } else {
                let op = scalar(Type::F32, opcode);
                self.simd3(op, Type::F32, first, first, Rm::Reg(second), 0);
            }
            return self.single_to_half(out);
        }
        if choice {
            let left = self.vector(left, ty, self.second);
            self.fetch_vector(self.first, right, ty);
            let op = scalar(ty, opcode);
            self.simd3(op, ty, self.first, self.first, Rm::Reg(left), 0);
            let skip = self.s.asm.label();
            self.unordered(ty, left, Rm::Reg(left));
            self.jump_if(Test::NotParity, skip);
            self.fetch_vector(self.first, right, ty);
            self.s.asm.bind(skip);
            return self.settle_vector(out, self.first);
        }
        let (mut left, mut right) = (left, right);
        let commutes = matches!(op, Binary::FloatAdd | Binary::FloatMul);
        if commutes && (matches!(left, Value::Bits(_)) || self.is_folded(left)) {
            (left, right) = (right, left);
        }
        let mut to = self.target(out, self.first);
        let mut by = self.vector_operand(right, ty);
        if by == Rm::Reg(to) && !self.avx {
            if commutes && let Value::Reg(_) = left {
                (left, right) = (right, left);
                by = self.vector_operand(right, ty);
            } else {
                to = self.first;
            }
        }
        let scratch = if by == Rm::Reg(to) { self.first } else { to };
        let from = self.vector(left, ty, scratch);
        self.simd3(scalar(ty, opcode), ty, to, from, by, 0);
        self.settle_vector(out, to);
    }

    fn lesser(&mut self, opcode: u8, ty: Type, left: u8, right: u8) {
        let skip = self.s.asm.label();
        let done = self.s.asm.label();
        self.unordered(ty, left, Rm::Reg(left));
        self.jump_if(Test::Parity, done);
        self.unordered(ty, right, Rm::Reg(right));
        self.jump_if(Test::NotParity, skip);
        self.move_vector(ty, right, left);
        self.s.asm.branch(0xeb, done);
        self.s.asm.bind(skip);
        self.simd3(scalar(ty, opcode), ty, right, right, Rm::Reg(left), 0);
        self.s.asm.bind(done);
    }

    fn unordered(&mut self, ty: Type, left: u8, right: Rm) {
        let prefix = (ty != Type::F32) as u8;
        self.simd(simd(prefix, 1, 0x2e), Type::F64, left, right, 0);
    }

    pub fn float_compare(&mut self, ty: Type, cond: Cond, left: Value, right: Value) -> Flags {
        let (left, right) = match cond {
            Cond::FloatLt | Cond::FloatLe => (right, left),
            _ => (left, right),
        };
        if ty == Type::F16 {
            self.half_operand(self.first, left);
            self.half_operand(self.second, right);
            self.unordered(Type::F32, self.first, Rm::Reg(self.second));
        } else {
            let left = self.vector(left, ty, self.first);
            let right = self.vector_operand(right, ty);
            self.unordered(ty, left, right);
        }
        match cond {
            Cond::FloatEq => Flags::Both(Test::NotParity, Test::Equal),
            Cond::FloatNe => Flags::Either(Test::Parity, Test::NotEqual),
            Cond::FloatLt | Cond::FloatGt => Flags::One(Test::Above),
            Cond::FloatLe | Cond::FloatGe => Flags::One(Test::AboveEqual),
            _ => {
                self.fail(format!("{cond:?} of floats"));
                Flags::One(Test::Equal)
            }
        }
    }

    pub fn mul_add(&mut self, out: Reg, a: Reg, b: Reg, c: Reg) {
        let ty = self.function.regs[out as usize];
        if ty == Type::F16 {
            let [first, second] = [self.first, self.second];
            for (to, value) in [(first, a), (second, b)] {
                self.half_to_single(to, value);
                self.scalar_unary(scalar(Type::F32, 0x5a), to, Rm::Reg(to), 0);
            }
            let ty = Type::F64;
            self.simd3(scalar(ty, 0x59), ty, first, first, Rm::Reg(second), 0);
            self.half_to_single(second, c);
            self.scalar_unary(scalar(Type::F32, 0x5a), second, Rm::Reg(second), 0);
            self.simd3(scalar(ty, 0x58), ty, first, first, Rm::Reg(second), 0);
            return self.double_to_half(out, first);
        }
        if !self.features.has(FMA) {
            let args = [a, b, c].map(|it| self.origin(Value::Reg(it)));
            let helper = if ty == Type::F32 {
                Helper::MulAddSingle
            } else {
                Helper::MulAdd
            };
            self.call_helper(helper, &args, ty);
            return self.settle_vector(out, VECTOR);
        }
        let mut to = self.target(out, self.first);
        if [a, b].iter().any(|&it| self.place(it) == Place::Reg(to)) {
            to = self.first;
        }
        self.fetch_vector(to, Value::Reg(c), ty);
        let left = self.vector(Value::Reg(a), ty, self.second);
        let by = self.operand(b);
        let op = Simd {
            wide: if ty == Type::F64 {
                Wide::Always
            } else {
                Wide::No
            },
            ..simd(1, 2, 0xb9)
        };
        self.simd3(op, ty, to, left, by, 0);
        self.settle_vector(out, to);
    }

    pub fn float_convert(&mut self, op: Convert, out: Reg, value: Reg) {
        let function = self.function;
        let [ty, from] = [out, value].map(|it| function.regs[it as usize]);
        match op {
            Convert::Bits => self.convert_bits(out, value, ty, from),
            Convert::FloatToFloat => match (from, ty) {
                (Type::F16, Type::F16) => self.copy(out, Value::Reg(value)),
                (Type::F16, _) => {
                    self.half_to_single(self.first, value);
                    if ty == Type::F64 {
                        let single = Rm::Reg(self.first);
                        self.scalar_unary(scalar(Type::F32, 0x5a), self.first, single, 0);
                    }
                    self.settle_vector(out, self.first);
                }
                (Type::F64, Type::F16) => {
                    let from = self.vector(Value::Reg(value), from, self.first);
                    self.double_to_half(out, from);
                }
                (_, Type::F16) => {
                    self.fetch_vector(self.first, Value::Reg(value), from);
                    self.single_to_half(out);
                }
                _ if from == ty => self.copy(out, Value::Reg(value)),
                _ => {
                    let to = self.target(out, self.first);
                    let operand = self.operand(value);
                    self.scalar_unary(scalar(from, 0x5a), to, operand, 0);
                    self.settle_vector(out, to);
                }
            },
            Convert::SignedToFloat | Convert::UnsignedToFloat => {
                let sign = op == Convert::SignedToFloat;
                let mut to = self.target(out, self.first);
                if ty == Type::F16 {
                    to = self.first;
                }
                self.widen_operand(value, from, sign);
                self.int_to_float(whole(ty), to, !sign && from == Type::I64);
                if ty == Type::F16 {
                    return self.single_to_half(out);
                }
                self.settle_vector(out, to);
            }
            _ => self.float_to_int(op, out, value, ty, from),
        }
    }

    fn widen_operand(&mut self, value: Reg, ty: Type, signed: bool) {
        let from = self.operand(value);
        self.widen(RAX, from, ty, signed);
    }

    fn int_to_float(&mut self, ty: Type, to: u8, unsigned: bool) {
        let op = Simd {
            wide: Wide::Always,
            ..scalar(ty, 0x2a)
        };
        self.vector_bits(ty, to, 0);
        if !unsigned {
            return self.simd3(op, ty, to, to, Rm::Reg(RAX), 0);
        }
        let [high, done] = [(); 2].map(|_| self.s.asm.label());
        self.s.asm.sized(8, 0x85, RAX, Rm::Reg(RAX), 0);
        self.jump_if(Test::Sign, high);
        self.simd3(op, ty, to, to, Rm::Reg(RAX), 0);
        self.s.asm.branch(0xeb, done);
        self.s.asm.bind(high);
        self.s.asm.sized(4, 0x8b, R11, Rm::Reg(RAX), 0);
        self.shift_bits(8, 5, RAX, 1);
        self.arithmetic_bits(4, 4, Rm::Reg(R11), 1);
        self.s.asm.sized(8, 0x0b, RAX, Rm::Reg(R11), 0);
        self.simd3(op, ty, to, to, Rm::Reg(RAX), 0);
        self.simd3(scalar(ty, 0x58), ty, to, to, Rm::Reg(to), 0);
        self.s.asm.bind(done);
    }

    fn float_to_int(&mut self, op: Convert, out: Reg, value: Reg, ty: Type, from: Type) {
        let mut source = self.second;
        let mut float = from;
        if from == Type::F16 {
            self.half_to_single(source, value);
            float = Type::F32;
        } else {
            source = self.vector(Value::Reg(value), from, source);
        }
        let bits = |value: f64| {
            if float == Type::F32 {
                (value as f32).to_bits() as u64
            } else {
                value.to_bits()
            }
        };
        let to_int = |wide: bool| Simd {
            wide: if wide { Wide::Always } else { Wide::No },
            ..scalar(float, 0x2c)
        };
        let first = self.first;
        let width = ty.bytes() * 8;
        match op {
            Convert::FloatToSignedUnchecked => {
                self.simd(to_int(width == 64), float, RAX, Rm::Reg(source), 0);
            }
            Convert::FloatToUnsignedUnchecked if width < 64 => {
                self.simd(to_int(true), float, RAX, Rm::Reg(source), 0);
            }
            Convert::FloatToSigned => {
                let limit = (1u64 << (width - 1)) as f64;
                let most = mask(ty) >> 1;
                if width < 32 {
                    let low = self.vector_operand(Value::Bits(bits(-limit)), float);
                    let high = self.vector_operand(Value::Bits(bits(limit - 1.0)), float);
                    self.simd3(scalar(float, 0x5f), float, first, source, low, 0);
                    self.simd3(scalar(float, 0x5d), float, first, first, high, 0);
                    self.simd(to_int(false), float, RAX, Rm::Reg(first), 0);
                } else {
                    let size = (width / 8) as u8;
                    self.simd(to_int(width == 64), float, RAX, Rm::Reg(source), 0);
                    self.move_bits(R11, most);
                    let high = self.vector_operand(Value::Bits(bits(limit)), float);
                    self.unordered(float, source, high);
                    self.s
                        .asm
                        .sized(size, 0x0f40 | Test::AboveEqual as u32, RAX, Rm::Reg(R11), 0);
                }
                self.move_bits(R11, 0);
                self.unordered(float, source, Rm::Reg(source));
                self.s
                    .asm
                    .sized(8, 0x0f40 | Test::Parity as u32, RAX, Rm::Reg(R11), 0);
            }
            _ => {
                let zero = self.pattern(Type::V128, float, 0);
                self.simd3(scalar(float, 0x5f), float, first, source, zero, 0);
                if width < 32 {
                    let high = bits(mask(ty) as f64);
                    let high = self.vector_operand(Value::Bits(high), float);
                    self.simd3(scalar(float, 0x5d), float, first, first, high, 0);
                    self.simd(to_int(false), float, RAX, Rm::Reg(first), 0);
                } else if width == 32 {
                    self.simd(to_int(true), float, RAX, Rm::Reg(first), 0);
                    self.move_bits(R11, u32::MAX as u64);
                    let high = self.vector_operand(Value::Bits(bits(4294967296.0)), float);
                    self.unordered(float, first, high);
                    self.s
                        .asm
                        .sized(4, 0x0f40 | Test::AboveEqual as u32, RAX, Rm::Reg(R11), 0);
                } else {
                    let half = bits(9223372036854775808.0);
                    let half = self.vector_operand(Value::Bits(half), float);
                    let most = bits(18446744073709551616.0);
                    let most = self.vector_operand(Value::Bits(most), float);
                    let [small, done] = [(); 2].map(|_| self.s.asm.label());
                    self.unordered(float, first, half);
                    self.jump_if(Test::Below, small);
                    self.move_bits(RAX, u64::MAX);
                    self.unordered(float, first, most);
                    self.jump_if(Test::AboveEqual, done);
                    self.simd3(scalar(float, 0x5c), float, first, first, half, 0);
                    self.simd(to_int(true), float, RAX, Rm::Reg(first), 0);
                    self.s.asm.sized(8, 0x0fba, 7, Rm::Reg(RAX), 1);
                    self.s.asm.bytes.push(63);
                    self.s.asm.branch(0xeb, done);
                    self.s.asm.bind(small);
                    self.simd(to_int(true), float, RAX, Rm::Reg(first), 0);
                    self.s.asm.bind(done);
                }
            }
        }
        self.settle(out, RAX);
    }

    fn convert_bits(&mut self, out: Reg, value: Reg, ty: Type, from: Type) {
        let size = ty.bytes().max(4) as u8;
        match (ty.is_int(), from.is_int()) {
            (false, true) => {
                let to = self.target(out, self.first);
                let from = self.operand(value);
                self.enter_vector(size, to, from);
                self.settle_vector(out, to);
            }
            (true, false) => match self.place(value) {
                Place::Reg(register) => {
                    let to = self.target(out, RAX);
                    self.leave_vector(size, to, register);
                    self.settle(out, to);
                }
                _ => {
                    let to = self.target(out, RAX);
                    let from = self.operand(value);
                    self.load_small(size, to, from);
                    self.settle(out, to);
                }
            },
            _ => self.copy(out, Value::Reg(value)),
        }
    }

    fn half_operand(&mut self, to: u8, value: Value) {
        match value {
            Value::Reg(reg) => self.half_to_single(to, reg),
            Value::Bits(bits) => {
                self.move_bits(RAX, bits & 0xffff);
                self.half_bits_to_single(to);
            }
        }
    }

    pub fn half_to_single(&mut self, to: u8, value: Reg) {
        let from = self.vector(Value::Reg(value), Type::F16, to);
        if self.features.has(F16C) {
            return self.simd(simd(1, 2, 0x13), Type::V128, to, Rm::Reg(from), 0);
        }
        self.leave_vector(4, RAX, from);
        self.half_bits_to_single(to);
    }

    fn half_bits_to_single(&mut self, to: u8) {
        self.s.asm.sized(4, 0x8b, R11, Rm::Reg(RAX), 0);
        self.arithmetic_bits(4, 4, Rm::Reg(RAX), 0x7fff);
        self.arithmetic_bits(4, 4, Rm::Reg(R11), 0x8000);
        self.shift_bits(4, 4, RAX, 13);
        self.shift_bits(4, 4, R11, 16);
        self.enter_vector(4, to, Rm::Reg(RAX));
        let scale = self.vector_operand(Value::Bits(0x7780_0000), Type::F32);
        self.simd3(scalar(Type::F32, 0x59), Type::F32, to, to, scale, 0);
        self.leave_vector(4, RAX, to);
        let finite = self.s.asm.label();
        self.arithmetic_bits(4, 7, Rm::Reg(RAX), 0x4780_0000);
        self.jump_if(Test::Below, finite);
        self.arithmetic_bits(4, 1, Rm::Reg(RAX), 0x7f80_0000);
        self.s.asm.bind(finite);
        self.s.asm.sized(4, 0x0b, RAX, Rm::Reg(R11), 0);
        self.enter_vector(4, to, Rm::Reg(RAX));
    }

    fn single_to_half(&mut self, out: Reg) {
        if self.features.has(F16C) {
            let to = self.target(out, self.second);
            self.simd(simd(1, 3, 0x1d), Type::V128, self.first, Rm::Reg(to), 1);
            self.s.asm.bytes.push(0);
            return self.settle_vector(out, to);
        }
        self.leave_vector(4, RAX, self.first);
        self.s.asm.sized(4, 0x8b, R11, Rm::Reg(RAX), 0);
        self.arithmetic_bits(4, 4, Rm::Reg(RAX), i32::MAX);
        self.single_bits_to_half(out);
    }

    fn single_bits_to_half(&mut self, out: Reg) {
        let [big, small, done] = [(); 3].map(|_| self.s.asm.label());
        self.arithmetic_bits(4, 7, Rm::Reg(RAX), 0x477f_f000);
        self.jump_if(Test::AboveEqual, big);
        self.arithmetic_bits(4, 7, Rm::Reg(RAX), 0x3880_0000);
        self.jump_if(Test::Below, small);
        self.s.asm.sized(4, 0x0fba, 4, Rm::Reg(RAX), 1);
        self.s.asm.bytes.push(13);
        self.arithmetic_bits(4, 2, Rm::Reg(RAX), 0xc800_0fff_u32 as i32);
        self.shift_bits(4, 5, RAX, 13);
        self.s.asm.branch(0xeb, done);
        self.s.asm.bind(small);
        self.enter_vector(4, self.first, Rm::Reg(RAX));
        let half = self.vector_operand(Value::Bits(0x3f00_0000), Type::F32);
        let add = scalar(Type::F32, 0x58);
        self.simd3(add, Type::F32, self.first, self.first, half, 0);
        self.leave_vector(4, RAX, self.first);
        self.arithmetic_bits(4, 5, Rm::Reg(RAX), 0x3f00_0000);
        self.s.asm.branch(0xeb, done);
        self.s.asm.bind(big);
        self.arithmetic_bits(4, 7, Rm::Reg(RAX), 0x7f80_0000);
        self.set_bits(RAX, 0x7c00);
        self.jump_if(Test::BelowEqual, done);
        self.set_bits(RAX, 0x7e00);
        self.s.asm.bind(done);
        self.shift_bits(4, 5, R11, 16);
        self.arithmetic_bits(4, 4, Rm::Reg(R11), 0x8000);
        self.s.asm.sized(4, 0x0b, RAX, Rm::Reg(R11), 0);
        self.enter_vector(4, self.first, Rm::Reg(RAX));
        self.settle_vector(out, self.first);
    }

    fn double_to_half(&mut self, out: Reg, from: u8) {
        let [first, second] = [self.first, self.second];
        self.leave_vector(8, R11, from);
        let magnitude = self.pattern(Type::V128, Type::F64, u64::MAX >> 1);
        self.simd3(AND, Type::V128, second, from, magnitude, 0);
        self.scalar_unary(scalar(Type::F64, 0x5a), first, Rm::Reg(second), 0);
        self.leave_vector(4, RAX, first);
        self.scalar_unary(scalar(Type::F32, 0x5a), first, Rm::Reg(first), 0);
        let [below, done] = [(); 2].map(|_| self.s.asm.label());
        self.unordered(Type::F64, first, Rm::Reg(second));
        self.jump_if(Test::Equal, done);
        self.jump_if(Test::Below, below);
        self.arithmetic_bits(4, 5, Rm::Reg(RAX), 1);
        self.s.asm.bind(below);
        self.arithmetic_bits(4, 1, Rm::Reg(RAX), 1);
        self.s.asm.bind(done);
        self.shift_bits(8, 5, R11, 32);
        self.single_bits_to_half(out);
    }

    pub fn choose_vector(&mut self, out: Reg, flags: Flags, yes: Value, no: Value, ty: Type) {
        let [take, skip] = [(); 2].map(|_| self.s.asm.label());
        let last = match flags {
            Flags::One(test) => test,
            Flags::Both(first, second) => {
                self.jump_if(first.inverse(), skip);
                second
            }
            Flags::Either(first, second) => {
                self.jump_if(first, take);
                second
            }
        };
        let done = self.s.asm.label();
        self.jump_if(last.inverse(), skip);
        self.s.asm.bind(take);
        let to = self.target(out, self.first);
        self.fetch_vector(to, yes, ty);
        if !matches!(no, Value::Reg(no) if self.place(no) == Place::Reg(to)) {
            self.s.asm.branch(0xeb, done);
            self.s.asm.bind(skip);
            self.fetch_vector(to, no, ty);
            self.s.asm.bind(done);
            return self.settle_vector(out, to);
        }
        self.s.asm.bind(skip);
        self.settle_vector(out, to);
    }
}
