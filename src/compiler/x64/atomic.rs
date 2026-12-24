use super::Cond as Test;
use super::emit::*;
use super::encode::*;
use super::features::*;
use super::integer::{mask, signed, word};
use crate::compiler::low::*;
use crate::compiler::regalloc::{FLAGS, Place};

impl Emitter<'_> {
    pub fn atomic_store(&mut self, ty: Type, addr: &Addr, value: Value, order: Order) {
        if order != Order::SeqCst {
            return self.store(ty, addr, value);
        }
        if !ty.is_int() {
            self.store(ty, addr, value);
            return self.fence();
        }
        self.fetch(RAX, value, ty);
        let to = Rm::Mem(self.spot(addr, R11));
        let size = ty.bytes() as u8;
        self.s.asm.sized(size, wider(0x86, size), RAX, to, 0);
    }

    pub fn fence(&mut self) {
        self.s.asm.bytes.extend_from_slice(&[0x0f, 0xae, 0xf0]);
    }

    pub fn atomic_update(&mut self, op: AtomicOp, out: Reg, addr: &Addr, value: Value) {
        let ty = self.function.regs[out as usize];
        let size = ty.bytes() as u8;
        let to = Rm::Mem(self.spot(addr, R11));
        let digit = match op {
            AtomicOp::Add => 0,
            AtomicOp::Or => 1,
            AtomicOp::And => 4,
            AtomicOp::Sub => 5,
            AtomicOp::Xor => 6,
            _ => 7,
        };
        if digit != 7 && self.s.uses[out as usize] == 0 {
            if let Value::Bits(bits) = value {
                let bits = signed(bits, ty);
                if bits as i32 as i64 == bits {
                    self.s.asm.bytes.push(0xf0);
                    return self.arithmetic_bits(size, digit, to, bits as i32);
                }
            }
            let from = self.int(value, ty, RAX);
            self.s.asm.bytes.push(0xf0);
            let opcode = wider(digit as u32 * 8, size);
            return self.s.asm.sized(size, opcode, from, to, 0);
        }
        if let AtomicOp::Swap | AtomicOp::Add | AtomicOp::Sub = op {
            match value {
                Value::Bits(bits) if op == AtomicOp::Sub => {
                    self.move_bits(RAX, bits.wrapping_neg() & mask(ty));
                }
                _ => self.fetch(RAX, value, ty),
            }
            if op == AtomicOp::Sub && matches!(value, Value::Reg(_)) {
                self.s.asm.sized(word(ty), 0xf7, 3, Rm::Reg(RAX), 0);
            }
            if op == AtomicOp::Swap {
                self.s.asm.sized(size, wider(0x86, size), RAX, to, 0);
            } else {
                self.s.asm.bytes.push(0xf0);
                self.s.asm.sized(size, wider(0x0fc0, size), RAX, to, 0);
            }
            return self.settle(out, RAX);
        }

        let from = self.int(value, ty, RDX);
        self.load_small(size, RAX, to);
        let again = self.s.asm.label();
        self.s.asm.bind(again);
        self.s.asm.sized(8, 0x8b, RCX, Rm::Reg(RAX), 0);
        let from = Rm::Reg(from);
        match op {
            AtomicOp::And | AtomicOp::Or | AtomicOp::Xor => {
                let opcode = digit as u32 * 8 + 3;
                self.s.asm.sized(word(ty), opcode, RCX, from, 0);
            }
            AtomicOp::Nand => {
                self.s.asm.sized(word(ty), 0x23, RCX, from, 0);
                self.s.asm.sized(word(ty), 0xf7, 2, Rm::Reg(RCX), 0);
            }
            _ => {
                let replace = match op {
                    AtomicOp::MaxSigned => 0x0f4c,
                    AtomicOp::MinSigned => 0x0f4f,
                    AtomicOp::MaxUnsigned => 0x0f42,
                    _ => 0x0f47,
                };
                self.s.asm.sized(size, wider(0x3a, size), RAX, from, 0);
                self.s.asm.sized(word(ty), replace, RCX, from, 0);
            }
        }
        self.s.asm.bytes.push(0xf0);
        self.s.asm.sized(size, wider(0x0fb0, size), RCX, to, 0);
        self.s.asm.branch(0x75, again);
        self.settle(out, RAX);
    }

    pub fn exchange(&mut self, out: Reg, done: Reg, addr: &Addr, expected: Value, new: Value) {
        let ty = self.function.regs[out as usize];
        let size = ty.bytes() as u8;
        let from = self.int(new, ty, RCX);
        let to = Rm::Mem(self.spot(addr, R11));
        self.fetch(RAX, expected, ty);
        self.s.asm.bytes.push(0xf0);
        self.s.asm.sized(size, wider(0x0fb0, size), from, to, 0);
        self.settle(out, RAX);
        self.finish_exchange(done);
    }

    pub fn exchange_wide(
        &mut self,
        out: [Reg; 2],
        done: Reg,
        addr: &Addr,
        expected: [Reg; 2],
        new: [Reg; 2],
    ) {
        if !self.features.has(CMPXCHG16B) {
            return self.fail("a 16 byte atomic needs the target feature cmpxchg16b".to_string());
        }
        let to = Rm::Mem(self.spot(addr, R11));
        for (to, from) in [
            (RAX, expected[0]),
            (RDX, expected[1]),
            (RBX, new[0]),
            (RCX, new[1]),
        ] {
            self.fetch(to, Value::Reg(from), Type::I64);
        }
        self.s.asm.bytes.push(0xf0);
        self.s.asm.sized(8, 0x0fc7, 1, to, 0);
        self.settle(out[0], RAX);
        self.settle(out[1], RDX);
        self.finish_exchange(done);
    }

    fn finish_exchange(&mut self, done: Reg) {
        let flags = Flags::One(Test::Equal);
        if self.s.selection.producer[done as usize] == FLAGS {
            self.flags = flags;
        } else if self.place(done) != Place::None {
            self.materialize(done, flags);
        }
    }
}

fn wider(opcode: u32, size: u8) -> u32 {
    opcode | (size != 1) as u32
}
