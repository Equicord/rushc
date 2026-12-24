use super::Cond as Test;
use super::emit::*;
use super::encode::*;
use super::features::*;
use crate::compiler::low::*;
use crate::compiler::regalloc::{FLAGS, NONE, Place};

pub fn power_of_two(op: Binary, ty: Type, right: Value) -> Option<u32> {
    let width = ty.bytes() * 8;
    let signed = matches!(op, Binary::DivSigned | Binary::RemSigned);
    match right {
        Value::Bits(bits) => {
            let bits = bits & (u64::MAX >> (64 - width));
            let shift = bits.trailing_zeros();
            (bits.is_power_of_two() && !(signed && shift == width - 1)).then_some(shift)
        }
        Value::Reg(_) => None,
    }
}

pub fn signed(bits: u64, ty: Type) -> i64 {
    let unused = 64 - ty.bytes() * 8;
    (bits << unused) as i64 >> unused
}

pub fn word(ty: Type) -> u8 {
    if ty == Type::I64 { 8 } else { 4 }
}

impl Emitter<'_> {
    pub fn operand(&mut self, reg: Reg) -> Rm {
        match self.s.selection.producer[reg as usize] {
            NONE => match self.place(reg) {
                Place::Reg(register) => Rm::Reg(register),
                Place::Spill(spill) => Rm::Mem(self.spill(spill)),
                Place::None => Rm::Reg(RAX),
            },
            at => {
                let function = self.function;
                if let Inst::Load { ref addr, .. } = function.insts[at as usize] {
                    Rm::Mem(self.spot(addr, R11))
                } else {
                    self.fail(format!("r{reg} is folded but not a load"));
                    Rm::Reg(RAX)
                }
            }
        }
    }

    pub fn is_folded(&self, value: Value) -> bool {
        matches!(value, Value::Reg(reg) if self.s.selection.producer[reg as usize] != NONE)
    }

    pub fn target(&self, out: Reg, scratch: u8) -> u8 {
        match self.place(out) {
            Place::Reg(register) => register,
            _ => scratch,
        }
    }

    pub fn settle(&mut self, out: Reg, from: u8) {
        let size = word(self.function.regs[out as usize]);
        match self.place(out) {
            Place::Reg(register) if register != from => {
                self.s.asm.sized(size, 0x8b, register, Rm::Reg(from), 0);
            }
            Place::Spill(spill) => {
                let to = self.spill(spill);
                self.s.asm.sized(size, 0x89, from, Rm::Mem(to), 0);
            }
            _ => {}
        }
    }

    pub fn fetch(&mut self, to: u8, value: Value, ty: Type) {
        match value {
            Value::Bits(bits) => self.move_bits(to, signed(bits, ty) as u64 & mask(ty)),
            Value::Reg(reg) => {
                let folded = self.is_folded(value);
                let from = self.operand(reg);
                if from != Rm::Reg(to) {
                    let size = if folded { ty.bytes() as u8 } else { word(ty) };
                    self.load_small(size, to, from);
                }
            }
        }
    }

    pub fn int(&mut self, value: Value, ty: Type, scratch: u8) -> u8 {
        if let Value::Reg(reg) = value
            && !self.is_folded(value)
            && let Place::Reg(register) = self.place(reg)
        {
            return register;
        }
        self.fetch(scratch, value, ty);
        scratch
    }

    pub fn widen(&mut self, to: u8, from: Rm, ty: Type, signed: bool) {
        let asm = &mut self.s.asm;
        match (ty, signed) {
            (Type::I8, false) => asm.sized(1, 0x0fb6, to, from, 0),
            (Type::I8, true) => asm.sized(8, 0x0fbe, to, from, 0),
            (Type::I16, false) => asm.sized(4, 0x0fb7, to, from, 0),
            (Type::I16, true) => asm.sized(8, 0x0fbf, to, from, 0),
            (Type::I32, false) => asm.sized(4, 0x8b, to, from, 0),
            (Type::I32, true) => asm.sized(8, 0x63, to, from, 0),
            _ if from == Rm::Reg(to) => {}
            _ => asm.sized(8, 0x8b, to, from, 0),
        }
    }

    pub fn extend_into(&mut self, to: u8, value: Value, ty: Type, sign: bool) {
        match value {
            Value::Bits(bits) if sign => self.move_bits(to, signed(bits, ty) as u64),
            Value::Bits(bits) => self.move_bits(to, bits & mask(ty)),
            Value::Reg(reg) => {
                let from = self.operand(reg);
                self.widen(to, from, ty, sign);
            }
        }
    }

    pub fn load_small(&mut self, size: u8, to: u8, from: Rm) {
        match size {
            1 => self.s.asm.sized(1, 0x0fb6, to, from, 0),
            2 => self.s.asm.sized(4, 0x0fb7, to, from, 0),
            _ => self.s.asm.sized(size, 0x8b, to, from, 0),
        }
    }

    pub fn store_small(&mut self, size: u8, from: u8, to: Spot) {
        let opcode = if size == 1 { 0x88 } else { 0x89 };
        self.s.asm.sized(size, opcode, from, Rm::Mem(to), 0);
    }

    pub fn move_bits(&mut self, to: u8, bits: u64) {
        if bits == 0 {
            self.s.asm.sized(4, 0x31, to, Rm::Reg(to), 0);
        } else {
            self.set_bits(to, bits);
        }
    }

    pub fn set_bits(&mut self, to: u8, bits: u64) {
        let asm = &mut self.s.asm;
        if bits <= u32::MAX as u64 {
            if to >= 8 {
                asm.bytes.push(0x41);
            }
            asm.bytes.push(0xb8 | to & 7);
            asm.bytes.extend_from_slice(&(bits as u32).to_le_bytes());
        } else if bits as i32 as i64 == bits as i64 {
            asm.sized(8, 0xc7, 0, Rm::Reg(to), 4);
            asm.bytes.extend_from_slice(&(bits as u32).to_le_bytes());
        } else {
            asm.bytes
                .extend_from_slice(&[0x48 | to >> 3, 0xb8 | to & 7]);
            asm.bytes.extend_from_slice(&bits.to_le_bytes());
        }
    }

    pub fn arithmetic_bits(&mut self, size: u8, digit: u8, to: Rm, bits: i32) {
        let asm = &mut self.s.asm;
        if size == 1 {
            asm.sized(1, 0x80, digit, to, 1);
            asm.bytes.push(bits as u8);
        } else if bits as i8 as i32 == bits {
            asm.sized(size, 0x83, digit, to, 1);
            asm.bytes.push(bits as u8);
        } else {
            let bytes = size.min(4);
            asm.sized(size, 0x81, digit, to, bytes);
            asm.bytes
                .extend_from_slice(&bits.to_le_bytes()[..bytes as usize]);
        }
    }

    pub fn arithmetic(&mut self, size: u8, digit: u8, to: u8, bits: u64) {
        let fits = size < 8 || bits as i32 as i64 == bits as i64;
        if fits {
            self.arithmetic_bits(size, digit, Rm::Reg(to), bits as i32);
        } else {
            let from = self.literal(&bits.to_le_bytes());
            self.s
                .asm
                .sized(size, digit as u32 * 8 + 3, to, Rm::Mem(from), 0);
        }
    }

    pub fn shift_bits(&mut self, size: u8, digit: u8, to: u8, amount: u32) {
        let small = (size != 1) as u32;
        if amount == 1 {
            self.s.asm.sized(size, 0xd0 | small, digit, Rm::Reg(to), 0);
        } else if amount != 0 {
            self.s.asm.sized(size, 0xc0 | small, digit, Rm::Reg(to), 1);
            self.s.asm.bytes.push(amount as u8);
        }
    }

    pub fn copy(&mut self, out: Reg, value: Value) {
        let ty = self.function.regs[out as usize];
        if !ty.is_int() {
            let from = self.vector(value, ty, self.target(out, self.first));
            return self.settle_vector(out, from);
        }
        match (self.place(out), value) {
            (Place::None, _) => {}
            (Place::Reg(to), _) => self.fetch(to, value, ty),
            (Place::Spill(spill), Value::Bits(bits)) => {
                let to = self.spill(spill);
                self.store_bits(ty, to, bits);
            }
            _ => {
                let from = self.int(value, ty, RAX);
                self.settle(out, from);
            }
        }
    }

    pub fn unary(&mut self, op: Unary, out: Reg, value: Reg) {
        let ty = self.function.regs[value as usize];
        if !ty.is_int() {
            return self.float_unary(op, out, value);
        }
        let size = word(ty);
        let width = ty.bytes() * 8;
        let from = Value::Reg(value);
        let to = self.target(out, RAX);
        match op {
            Unary::Neg | Unary::Not => {
                self.fetch(to, from, ty);
                let digit = if op == Unary::Neg { 3 } else { 2 };
                self.s.asm.sized(size, 0xf7, digit, Rm::Reg(to), 0);
            }
            Unary::SwapBytes => {
                self.fetch(to, from, ty);
                match ty {
                    Type::I8 => {}
                    Type::I16 => self.shift_bits(2, 0, to, 8),
                    _ => self.swap_bytes(size, to),
                }
            }
            Unary::ReverseBits => {
                self.fetch(RAX, from, ty);
                self.swap_bytes(size, RAX);
                for (shift, bits) in [
                    (4, 0x0f0f_0f0f_0f0f_0f0f),
                    (2, 0x3333_3333_3333_3333),
                    (1, 0x5555_5555_5555_5555u64),
                ] {
                    let bits = if size == 8 { bits } else { bits as u32 as u64 };
                    self.s.asm.sized(size, 0x8b, R11, Rm::Reg(RAX), 0);
                    self.shift_bits(size, 5, R11, shift);
                    self.arithmetic(size, 4, R11, bits);
                    self.arithmetic(size, 4, RAX, bits);
                    self.shift_bits(size, 4, RAX, shift);
                    self.s.asm.sized(size, 0x0b, RAX, Rm::Reg(R11), 0);
                }
                self.shift_bits(4, 5, RAX, 32 - width.min(32));
                return self.settle(out, RAX);
            }
            Unary::CountOnes if self.features.has(POPCNT) => {
                let from = self.whole_int(from, ty);
                self.s.asm.raw(0xf3, rex(size), 0x0fb8, to, from, 0);
            }
            Unary::CountOnes => {
                self.extend_into(RAX, from, ty, false);
                let ones = 0x0101_0101_0101_0101 >> (64 - size as u32 * 8);
                self.s.asm.sized(size, 0x8b, R11, Rm::Reg(RAX), 0);
                self.shift_bits(size, 5, R11, 1);
                self.arithmetic(size, 4, R11, ones * 0x55);
                self.s.asm.sized(size, 0x2b, RAX, Rm::Reg(R11), 0);
                self.s.asm.sized(size, 0x8b, R11, Rm::Reg(RAX), 0);
                self.shift_bits(size, 5, R11, 2);
                self.arithmetic(size, 4, R11, ones * 0x33);
                self.arithmetic(size, 4, RAX, ones * 0x33);
                self.s.asm.sized(size, 0x03, RAX, Rm::Reg(R11), 0);
                self.s.asm.sized(size, 0x8b, R11, Rm::Reg(RAX), 0);
                self.shift_bits(size, 5, R11, 4);
                self.s.asm.sized(size, 0x03, RAX, Rm::Reg(R11), 0);
                self.arithmetic(size, 4, RAX, ones * 0x0f);
                if size == 8 {
                    let ones = Rm::Mem(self.literal(&ones.to_le_bytes()));
                    self.s.asm.sized(8, 0x0faf, RAX, ones, 0);
                } else {
                    self.s.asm.sized(4, 0x69, RAX, Rm::Reg(RAX), 4);
                    self.s
                        .asm
                        .bytes
                        .extend_from_slice(&(ones as u32).to_le_bytes());
                }
                self.shift_bits(size, 5, RAX, size as u32 * 8 - 8);
                return self.settle(out, RAX);
            }
            Unary::LeadingZeros if self.features.has(LZCNT) => {
                let from = self.whole_int(from, ty);
                self.s.asm.raw(0xf3, rex(size), 0x0fbd, to, from, 0);
                if width < 32 {
                    self.arithmetic_bits(4, 5, Rm::Reg(to), 32 - width as i32);
                }
            }
            Unary::LeadingZeros if size == 4 => {
                self.extend_into(RAX, from, ty, false);
                let twice = Spot {
                    index: RAX,
                    ..Spot::at(RAX, 1)
                };
                self.s.asm.sized(8, 0x8d, RAX, Rm::Mem(twice), 0);
                self.s.asm.sized(8, 0x0fbd, R11, Rm::Reg(RAX), 0);
                self.move_bits(RAX, width as u64);
                self.s.asm.sized(4, 0x2b, RAX, Rm::Reg(R11), 0);
                return self.settle(out, RAX);
            }
            Unary::LeadingZeros => {
                let from = self.operand(value);
                self.s.asm.sized(8, 0x0fbd, R11, from, 0);
                self.set_bits(RAX, 127);
                self.s.asm.sized(4, 0x0f45, RAX, Rm::Reg(R11), 0);
                self.arithmetic_bits(4, 6, Rm::Reg(RAX), 63);
                return self.settle(out, RAX);
            }
            Unary::TrailingZeros if size == 4 => {
                self.fetch(RAX, from, ty);
                self.s.asm.sized(8, 0x0fba, 5, Rm::Reg(RAX), 1);
                self.s.asm.bytes.push(width as u8);
                self.s.asm.sized(8, 0x0fbc, to, Rm::Reg(RAX), 0);
            }
            Unary::TrailingZeros if self.features.has(BMI1) => {
                let from = self.operand(value);
                self.s.asm.raw(0xf3, 0x48, 0x0fbc, to, from, 0);
            }
            Unary::TrailingZeros => {
                let from = self.operand(value);
                self.s.asm.sized(8, 0x0fbc, R11, from, 0);
                self.set_bits(RAX, 64);
                self.s.asm.sized(4, 0x0f45, RAX, Rm::Reg(R11), 0);
                return self.settle(out, RAX);
            }
            _ => self.fail(format!("{op:?} of an integer")),
        }
        self.settle(out, to);
    }

    fn whole_int(&mut self, value: Value, ty: Type) -> Rm {
        match value {
            Value::Reg(reg) if ty.bytes() >= 4 => self.operand(reg),
            _ => {
                self.extend_into(RAX, value, ty, false);
                Rm::Reg(RAX)
            }
        }
    }

    fn swap_bytes(&mut self, size: u8, to: u8) {
        let rex = (if size == 8 { 0x48 } else { 0 }) | if to >= 8 { 0x41 } else { 0 };
        if rex != 0 {
            self.s.asm.bytes.push(rex);
        }
        self.s.asm.bytes.extend_from_slice(&[0x0f, 0xc8 | to & 7]);
    }

    pub fn binary(&mut self, op: Binary, out: Reg, left: Value, right: Value) {
        let ty = self.function.regs[out as usize];
        if !ty.is_int() {
            return self.float_binary(op, out, left, right);
        }
        match op {
            Binary::Add | Binary::Sub | Binary::Mul | Binary::And | Binary::Or | Binary::Xor => {
                self.simple(op, out, left, right, ty);
            }
            Binary::Shl
            | Binary::ShrSigned
            | Binary::ShrUnsigned
            | Binary::RotateLeft
            | Binary::RotateRight => self.shift(op, out, left, right, ty),
            Binary::DivSigned | Binary::DivUnsigned | Binary::RemSigned | Binary::RemUnsigned => {
                self.divide(op, out, left, right, ty)
            }
            Binary::MulHighSigned | Binary::MulHighUnsigned => {
                let sign = op == Binary::MulHighSigned;
                if ty.bytes() < 4 {
                    self.extend_into(RAX, left, ty, sign);
                    self.extend_into(R11, right, ty, sign);
                    self.s.asm.sized(4, 0x0faf, RAX, Rm::Reg(R11), 0);
                    self.shift_bits(4, 5, RAX, ty.bytes() * 8);
                    return self.settle(out, RAX);
                }
                self.multiply_wide(left, right, ty, sign);
                self.settle(out, RDX);
            }
            _ => self.fail(format!("{op:?} of integers")),
        }
    }

    fn multiply_wide(&mut self, left: Value, right: Value, ty: Type, sign: bool) {
        self.fetch(RAX, left, ty);
        let right = match right {
            Value::Reg(reg) => self.operand(reg),
            Value::Bits(_) => {
                self.fetch(R11, right, ty);
                Rm::Reg(R11)
            }
        };
        let digit = if sign { 5 } else { 4 };
        self.s.asm.sized(word(ty), 0xf7, digit, right, 0);
    }

    fn simple(&mut self, op: Binary, out: Reg, left: Value, right: Value, ty: Type) {
        let size = word(ty);
        let commutes = op != Binary::Sub;
        let (mut left, mut right, mut op) = (left, right, op);
        if commutes && (matches!(left, Value::Bits(_)) || self.is_folded(left)) {
            (left, right) = (right, left);
        }
        if let (Binary::Sub, Value::Bits(bits)) = (op, right) {
            op = Binary::Add;
            right = Value::Bits(bits.wrapping_neg());
        }
        let digit = match op {
            Binary::Add => 0,
            Binary::Or => 1,
            Binary::And => 4,
            Binary::Sub => 5,
            _ => 6,
        };
        if let (Place::Spill(spill), Value::Reg(reg)) = (self.place(out), left)
            && self.place(reg) == Place::Spill(spill)
            && !self.is_folded(left)
            && !self.is_folded(right)
            && op != Binary::Mul
        {
            let to = Rm::Mem(self.spill(spill));
            match right {
                Value::Bits(bits) => {
                    let bits = signed(bits, ty);
                    if bits as i32 as i64 == bits {
                        return self.arithmetic_bits(size, digit, to, bits as i32);
                    }
                }
                Value::Reg(reg) => {
                    if let Place::Reg(from) = self.place(reg) {
                        let opcode = digit as u32 * 8 + 1;
                        return self.s.asm.sized(size, opcode, from, to, 0);
                    }
                }
            }
        }
        let mut to = self.target(out, RAX);
        match right {
            Value::Bits(bits) => {
                let bits = signed(bits, ty);
                let small = bits as i32 as i64 == bits;
                let narrow = match bits {
                    0xff => Some(Type::I8),
                    0xffff => Some(Type::I16),
                    0xffff_ffff => Some(Type::I32),
                    _ => None,
                };
                if op == Binary::Mul {
                    self.multiply_bits(to, left, bits, ty);
                } else if let (Binary::And, Some(narrow), Value::Reg(reg)) = (op, narrow, left) {
                    let from = self.operand(reg);
                    self.widen(to, from, narrow, false);
                } else if op == Binary::Add
                    && small
                    && let Value::Reg(reg) = left
                    && let Place::Reg(from) = self.place(reg)
                    && from != to
                    && !self.is_folded(left)
                {
                    let sum = Rm::Mem(Spot::at(from, bits as i32));
                    self.s.asm.sized(size, 0x8d, to, sum, 0);
                } else {
                    self.fetch(to, left, ty);
                    if bits != 0 || op == Binary::And {
                        self.arithmetic(size, digit, to, bits as u64);
                    }
                }
            }
            Value::Reg(reg) => {
                if let (Binary::Sub, Value::Bits(0)) = (op, left) {
                    self.fetch(to, right, ty);
                    self.s.asm.sized(size, 0xf7, 3, Rm::Reg(to), 0);
                    return self.settle(out, to);
                }
                let mut other = self.operand(reg);
                if other.uses(to) {
                    match left {
                        Value::Reg(reg) if commutes && other == Rm::Reg(to) => {
                            left = right;
                            other = self.operand(reg);
                        }
                        _ => to = RAX,
                    }
                }
                if let (Binary::Add, Value::Reg(reg), Rm::Reg(index)) = (op, left, other)
                    && let Place::Reg(base) = self.place(reg)
                    && base != to
                {
                    let sum = Spot {
                        index,
                        ..Spot::at(base, 0)
                    };
                    self.s.asm.sized(size, 0x8d, to, Rm::Mem(sum), 0);
                } else {
                    self.fetch(to, left, ty);
                    let opcode = if op == Binary::Mul {
                        0x0faf
                    } else {
                        digit as u32 * 8 + 3
                    };
                    self.s.asm.sized(size, opcode, to, other, 0);
                }
            }
        }
        self.settle(out, to);
    }

    fn multiply_bits(&mut self, to: u8, left: Value, bits: i64, ty: Type) {
        let size = word(ty);
        match bits {
            0 => self.move_bits(to, 0),
            3 | 5 | 9 => {
                let from = self.int(left, ty, RAX);
                let product = Spot {
                    index: from,
                    scale: bits as u8 - 1,
                    ..Spot::at(from, 0)
                };
                self.s.asm.sized(size, 0x8d, to, Rm::Mem(product), 0);
            }
            _ if (bits as u64 & mask(ty)).is_power_of_two() => {
                self.fetch(to, left, ty);
                self.shift_bits(size, 4, to, bits.trailing_zeros());
            }
            _ if bits as i32 as i64 == bits => {
                let from = match left {
                    Value::Reg(reg) => self.operand(reg),
                    Value::Bits(_) => {
                        self.fetch(to, left, ty);
                        Rm::Reg(to)
                    }
                };
                if bits as i8 as i64 == bits {
                    self.s.asm.sized(size, 0x6b, to, from, 1);
                    self.s.asm.bytes.push(bits as u8);
                } else {
                    self.s.asm.sized(size, 0x69, to, from, 4);
                    self.s
                        .asm
                        .bytes
                        .extend_from_slice(&(bits as i32).to_le_bytes());
                }
            }
            _ => {
                self.fetch(to, left, ty);
                let factor = Rm::Mem(self.literal(&bits.to_le_bytes()));
                self.s.asm.sized(8, 0x0faf, to, factor, 0);
            }
        }
    }

    fn shift(&mut self, op: Binary, out: Reg, left: Value, right: Value, ty: Type) {
        let width = ty.bytes() * 8;
        let (digit, rotate) = match op {
            Binary::RotateLeft => (0, true),
            Binary::RotateRight => (1, true),
            Binary::Shl => (4, false),
            Binary::ShrUnsigned => (5, false),
            _ => (7, false),
        };
        let size = if rotate { ty.bytes() as u8 } else { word(ty) };
        let widened = width < 32 && digit >= 5;
        let mut to = self.target(out, RAX);
        let amount = match right {
            Value::Bits(bits) => {
                if widened {
                    self.extend_into(to, left, ty, digit == 7);
                } else {
                    self.fetch(to, left, ty);
                }
                self.shift_bits(size, digit, to, bits as u32 & (width - 1));
                return self.settle(out, to);
            }
            Value::Reg(reg) => reg,
        };
        if self.features.has(BMI2) && width >= 32 && !rotate {
            let amount = self.int(right, ty, R11);
            let from = match left {
                Value::Reg(reg) => self.operand(reg),
                Value::Bits(_) => {
                    self.fetch(RAX, left, ty);
                    Rm::Reg(RAX)
                }
            };
            let shift = Simd {
                prefix: match digit {
                    4 => 1,
                    7 => 2,
                    _ => 3,
                },
                mask: 0,
                zero: false,
                map: 2,
                opcode: 0xf7,
                wide: if size == 8 { Wide::Always } else { Wide::No },
                evex: false,
            };
            self.s.asm.vex(shift, 16, to, Some(amount), from, 0);
            return self.settle(out, to);
        }
        if to == RCX || self.place(amount) == Place::Reg(to) {
            to = RAX;
        }
        if widened {
            self.extend_into(to, left, ty, digit == 7);
        } else {
            self.fetch(to, left, ty);
        }
        self.fetch(RCX, right, Type::I32);
        if width < 32 && !rotate {
            self.arithmetic_bits(4, 4, Rm::Reg(RCX), width as i32 - 1);
        }
        let opcode = if size == 1 { 0xd2 } else { 0xd3 };
        self.s.asm.sized(size, opcode, digit, Rm::Reg(to), 0);
        self.settle(out, to);
    }

    fn divide(&mut self, op: Binary, out: Reg, left: Value, right: Value, ty: Type) {
        let size = word(ty);
        let sign = matches!(op, Binary::DivSigned | Binary::RemSigned);
        let remainder = matches!(op, Binary::RemSigned | Binary::RemUnsigned);
        if let Some(shift) = power_of_two(op, ty, right) {
            self.extend_into(RAX, left, ty, sign);
            let low = (1u64 << shift) - 1;
            if !sign && remainder {
                self.arithmetic(size, 4, RAX, low);
            } else if !sign {
                self.shift_bits(size, 5, RAX, shift);
            } else if shift == 0 {
                if remainder {
                    self.move_bits(RAX, 0);
                }
            } else {
                let width = size as u32 * 8;
                self.s.asm.sized(size, 0x8b, R11, Rm::Reg(RAX), 0);
                self.shift_bits(size, 7, R11, width - 1);
                self.shift_bits(size, 5, R11, width - shift);
                self.s.asm.sized(size, 0x03, R11, Rm::Reg(RAX), 0);
                if remainder {
                    self.arithmetic(size, 4, R11, !low);
                    self.s.asm.sized(size, 0x2b, RAX, Rm::Reg(R11), 0);
                } else {
                    self.shift_bits(size, 7, R11, shift);
                    return self.settle(out, R11);
                }
            }
            return self.settle(out, RAX);
        }
        let by = match right {
            Value::Reg(reg) if ty.bytes() >= 4 && self.place(reg) != Place::Reg(RDX) => {
                self.operand(reg)
            }
            _ => {
                self.extend_into(R11, right, ty, sign);
                Rm::Reg(R11)
            }
        };
        self.extend_into(RAX, left, ty, sign);
        if !sign {
            self.move_bits(RDX, 0);
        } else {
            if size == 8 {
                self.s.asm.bytes.push(0x48);
            }
            self.s.asm.bytes.push(0x99);
        }
        self.s
            .asm
            .sized(size, 0xf7, if sign { 7 } else { 6 }, by, 0);
        self.settle(out, if remainder { RDX } else { RAX });
    }

    pub fn overflow(&mut self, op: Overflow, out: Reg, flag: Reg, left: Value, right: Value) {
        let ty = self.function.regs[out as usize];
        let size = ty.bytes() as u8;
        let mut to = self.target(out, RAX);
        let flags = match op {
            Overflow::MulUnsigned if size >= 4 => {
                self.multiply_wide(left, right, ty, false);
                to = RAX;
                Test::Overflow
            }
            Overflow::MulUnsigned | Overflow::MulSigned if size < 4 => {
                let sign = op == Overflow::MulSigned;
                self.extend_into(RAX, left, ty, sign);
                self.extend_into(R11, right, ty, sign);
                self.s.asm.sized(4, 0x0faf, RAX, Rm::Reg(R11), 0);
                to = RAX;
                if sign {
                    self.widen(R11, Rm::Reg(RAX), ty, true);
                    self.s.asm.sized(4, 0x3b, R11, Rm::Reg(RAX), 0);
                    Test::NotEqual
                } else {
                    self.arithmetic_bits(4, 7, Rm::Reg(RAX), mask(ty) as i32);
                    Test::Above
                }
            }
            _ => {
                let (opcode, flags) = match op {
                    Overflow::AddSigned => (0x03, Test::Overflow),
                    Overflow::AddUnsigned => (0x03, Test::Below),
                    Overflow::SubSigned => (0x2b, Test::Overflow),
                    Overflow::SubUnsigned => (0x2b, Test::Below),
                    _ => (0x0faf, Test::Overflow),
                };
                let opcode = if size == 1 { opcode - 1 } else { opcode };
                let by = match right {
                    Value::Reg(reg) => {
                        let by = self.operand(reg);
                        if by.uses(to) {
                            to = RAX;
                        }
                        Some(by)
                    }
                    Value::Bits(_) => None,
                };
                self.fetch(to, left, ty);
                match (by, right) {
                    (Some(by), _) => self.s.asm.sized(size, opcode, to, by, 0),
                    (None, Value::Bits(bits)) if opcode != 0x0faf => {
                        let digit = if opcode < 0x10 { 0 } else { 5 };
                        self.arithmetic(size, digit, to, signed(bits, ty) as u64);
                    }
                    _ => {
                        self.fetch(R11, right, ty);
                        self.s.asm.sized(size, opcode, to, Rm::Reg(R11), 0);
                    }
                }
                flags
            }
        };
        self.settle(out, to);
        if self.s.selection.producer[flag as usize] == FLAGS {
            self.flags = Flags::One(flags);
        } else {
            self.materialize(flag, Flags::One(flags));
        }
    }

    pub fn wide(
        &mut self,
        digits: [u8; 2],
        out: [Reg; 2],
        left: [Value; 2],
        right: [Value; 2],
        flags: [Option<Reg>; 2],
    ) {
        let mut low = self.target(out[0], RAX);
        for value in [left[1], right[0], right[1]] {
            if let Value::Reg(reg) = value
                && self.place(reg) == Place::Reg(low)
            {
                low = RAX;
            }
        }
        let mut high = self.target(out[1], R11);
        for value in [left[0], right[0], right[1]] {
            if let Value::Reg(reg) = value
                && self.place(reg) == Place::Reg(high)
            {
                high = R11;
            }
        }
        self.fetch(low, left[0], Type::I64);
        self.fetch(high, left[1], Type::I64);
        for (to, digit, value) in [(low, digits[0], right[0]), (high, digits[1], right[1])] {
            match value {
                Value::Bits(bits) => self.arithmetic(8, digit, to, bits),
                Value::Reg(reg) => {
                    let from = self.operand(reg);
                    self.s.asm.sized(8, digit as u32 * 8 + 3, to, from, 0);
                }
            }
        }
        self.settle(out[0], low);
        self.settle(out[1], high);
        for (flag, test) in flags.into_iter().zip([Test::Below, Test::Overflow]) {
            if let Some(flag) = flag {
                self.materialize(flag, Flags::One(test));
            }
        }
    }

    pub fn mul_wide(&mut self, out: [Reg; 2], left: Value, right: Value, signed: bool) {
        self.multiply_wide(left, right, Type::I64, signed);
        self.settle(out[1], RDX);
        self.settle(out[0], RAX);
    }

    pub fn funnel(&mut self, out: Reg, high: Value, low: Value, amount: Value, left: bool) {
        let (kept, other) = if left { (high, low) } else { (low, high) };
        self.fetch(RAX, kept, Type::I64);
        let mut from = self.int(other, Type::I64, R11);
        let opcode = if left { 0x0fa4 } else { 0x0fac };
        match amount {
            Value::Bits(bits) => {
                self.s.asm.sized(8, opcode, from, Rm::Reg(RAX), 1);
                self.s.asm.bytes.push(bits as u8 & 63);
            }
            Value::Reg(_) => {
                if from == RCX {
                    self.s.asm.sized(8, 0x8b, R11, Rm::Reg(RCX), 0);
                    from = R11;
                }
                self.fetch(RCX, amount, Type::I32);
                self.s.asm.sized(8, opcode + 1, from, Rm::Reg(RAX), 0);
            }
        }
        self.settle(out, RAX);
    }

    pub fn compare(&mut self, ty: Type, cond: Cond, left: Value, right: Value) -> Flags {
        if !ty.is_int() {
            return self.float_compare(ty, cond, left, right);
        }
        let (mut left, mut right, mut cond) = (left, right, cond);
        if matches!(left, Value::Bits(_)) {
            (left, right) = (right, left);
            cond = match cond {
                Cond::LtSigned => Cond::GtSigned,
                Cond::LeSigned => Cond::GeSigned,
                Cond::GtSigned => Cond::LtSigned,
                Cond::GeSigned => Cond::LeSigned,
                Cond::LtUnsigned => Cond::GtUnsigned,
                Cond::LeUnsigned => Cond::GeUnsigned,
                Cond::GtUnsigned => Cond::LtUnsigned,
                Cond::GeUnsigned => Cond::LeUnsigned,
                _ => cond,
            };
        }
        let size = ty.bytes() as u8;
        let opcode = if size == 1 { 0x38 } else { 0x39 };
        let first = match left {
            Value::Reg(reg) => self.operand(reg),
            Value::Bits(_) => {
                self.fetch(RAX, left, ty);
                Rm::Reg(RAX)
            }
        };
        match right {
            Value::Bits(bits) => {
                let bits = signed(bits, ty);
                match first {
                    Rm::Reg(reg) if bits == 0 => {
                        let opcode = if size == 1 { 0x84 } else { 0x85 };
                        self.s.asm.sized(size, opcode, reg, first, 0);
                    }
                    Rm::Reg(_) if ty == Type::I16 && bits as i8 as i64 != bits => {
                        let sign = matches!(
                            cond,
                            Cond::LtSigned | Cond::LeSigned | Cond::GtSigned | Cond::GeSigned
                        );
                        self.widen(RAX, first, ty, sign);
                        let bits = if sign { bits } else { bits & 0xffff };
                        self.arithmetic_bits(4, 7, Rm::Reg(RAX), bits as i32);
                    }
                    _ if bits as i32 as i64 == bits => {
                        self.arithmetic_bits(size, 7, first, bits as i32);
                    }
                    Rm::Reg(reg) => {
                        let bits = Rm::Mem(self.literal(&bits.to_le_bytes()));
                        self.s.asm.sized(size, opcode + 2, reg, bits, 0);
                    }
                    _ => {
                        self.fetch(RAX, right, ty);
                        self.s.asm.sized(size, opcode, RAX, first, 0);
                    }
                }
            }
            Value::Reg(reg) => match (first, self.is_folded(right), self.place(reg)) {
                (_, false, Place::Reg(second)) => {
                    self.s.asm.sized(size, opcode, second, first, 0);
                }
                (Rm::Reg(first), _, _) => {
                    let second = self.operand(reg);
                    self.s.asm.sized(size, opcode + 2, first, second, 0);
                }
                (_, false, _) => {
                    self.fetch(RAX, right, ty);
                    self.s.asm.sized(size, opcode, RAX, first, 0);
                }
                _ => {
                    self.fetch(RAX, left, ty);
                    let second = self.operand(reg);
                    self.s.asm.sized(size, opcode + 2, RAX, second, 0);
                }
            },
        }
        Flags::One(match cond {
            Cond::Eq => Test::Equal,
            Cond::Ne => Test::NotEqual,
            Cond::LtSigned => Test::Less,
            Cond::LeSigned => Test::LessEqual,
            Cond::GtSigned => Test::Greater,
            Cond::GeSigned => Test::GreaterEqual,
            Cond::LtUnsigned => Test::Below,
            Cond::LeUnsigned => Test::BelowEqual,
            Cond::GtUnsigned => Test::Above,
            _ => Test::AboveEqual,
        })
    }

    pub fn materialize(&mut self, out: Reg, flags: Flags) {
        if self.place(out) == Place::None {
            return;
        }
        let to = self.target(out, RAX);
        let set = |test: Test| 0x0f90 | test as u32;
        match flags {
            Flags::One(test) => self.s.asm.sized(1, set(test), 0, Rm::Reg(to), 0),
            Flags::Both(first, second) | Flags::Either(first, second) => {
                self.s.asm.sized(1, set(first), 0, Rm::Reg(to), 0);
                self.s.asm.sized(1, set(second), 0, Rm::Reg(R11), 0);
                let opcode = if matches!(flags, Flags::Both(..)) {
                    0x20
                } else {
                    0x08
                };
                self.s.asm.sized(1, opcode, R11, Rm::Reg(to), 0);
            }
        }
        self.settle(out, to);
    }

    pub fn test(&mut self, value: Reg) -> Flags {
        let function = self.function;
        match self.s.selection.producer[value as usize] {
            NONE => match self.operand(value) {
                Rm::Reg(reg) => self.s.asm.sized(1, 0x84, reg, Rm::Reg(reg), 0),
                spot => self.arithmetic_bits(1, 7, spot, 0),
            },
            FLAGS => return self.flags,
            at => {
                if let Inst::Compare {
                    ty,
                    cond,
                    left,
                    right,
                    ..
                } = function.insts[at as usize]
                {
                    return self.compare(ty, cond, left, right);
                }
                self.fail(format!("r{value} is folded but not a comparison"));
            }
        }
        Flags::One(Test::NotEqual)
    }

    pub fn convert(&mut self, op: Convert, out: Reg, value: Reg) {
        let function = self.function;
        let [ty, from] = [out, value].map(|it| function.regs[it as usize]);
        if !ty.is_int() || !from.is_int() {
            return self.float_convert(op, out, value);
        }
        let to = self.target(out, RAX);
        match op {
            Convert::ZeroExtend | Convert::SignExtend => {
                let signed = op == Convert::SignExtend;
                let operand = self.operand(value);
                self.widen(to, operand, from, signed);
                self.settle(out, to);
            }
            _ => {
                let from = self.int(Value::Reg(value), ty, to);
                self.settle(out, from);
            }
        }
    }

    pub fn choose(&mut self, out: Reg, test: Reg, yes: Value, no: Value) {
        let ty = self.function.regs[out as usize];
        let flags = self.test(test);
        if !ty.is_int() {
            return self.choose_vector(out, flags, yes, no, ty);
        }
        let size = word(ty);
        let mut to = self.target(out, RAX);
        let in_target = |value: Value, to: u8, it: &Self| matches!(value, Value::Reg(reg) if it.place(reg) == Place::Reg(to));
        let from_yes = match flags {
            Flags::Both(..) => true,
            Flags::Either(..) => false,
            Flags::One(_) => {
                in_target(yes, to, self)
                    || matches!(no, Value::Reg(_)) && matches!(yes, Value::Bits(_))
            }
        };
        let (start, other) = if from_yes { (yes, no) } else { (no, yes) };
        if in_target(other, to, self) {
            to = RAX;
        }
        match start {
            Value::Bits(bits) => self.set_bits(to, bits & mask(ty)),
            Value::Reg(_) => self.fetch(to, start, ty),
        }
        let other = match other {
            Value::Bits(bits) => {
                self.set_bits(R11, bits & mask(ty));
                Rm::Reg(R11)
            }
            Value::Reg(reg) => self.operand(reg),
        };
        let tests = match flags {
            Flags::One(test) => [Some(test), None],
            Flags::Both(first, second) | Flags::Either(first, second) => {
                [Some(first), Some(second)]
            }
        };
        for test in tests.into_iter().flatten() {
            let test = if from_yes { test.inverse() } else { test };
            self.s.asm.sized(size, 0x0f40 | test as u32, to, other, 0);
        }
        self.settle(out, to);
    }
}

pub fn mask(ty: Type) -> u64 {
    u64::MAX >> (64 - ty.bytes() * 8)
}

fn rex(size: u8) -> u8 {
    if size == 8 { 0x48 } else { 0 }
}
