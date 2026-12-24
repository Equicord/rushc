use super::call::{Abi, From, MOST_INLINE, Move};
use super::emit::*;
use super::encode::*;
use crate::compiler::low::*;
use crate::compiler::object::{Os, RelocKind, SymbolId};
use crate::compiler::regalloc::Place;

impl Emitter<'_> {
    pub fn spot(&mut self, addr: &Addr, scratch: u8) -> Spot {
        let function = self.function;
        let scale = addr.index.map_or(1, |it| it.1);
        let index = addr.index.map(|it| self.place(it.0));
        let mut offset = addr.offset as i64;
        let base = match addr.base {
            Base::Reg(reg) => match self.place(reg) {
                Place::Reg(register) => Ok(Spot::at(register, 0)),
                Place::Spill(spill) => Err(self.spill(spill)),
                Place::None => Ok(Spot::at(RSP, 0)),
            },
            Base::Slot(slot) => {
                offset += self.slot(slot) as i64;
                match self.frame.aligned {
                    Some(aligned) if function.slots[slot as usize].align > 16 => {
                        Err(self.local(aligned.cell))
                    }
                    _ => {
                        offset -= self.frame.bias as i64;
                        Ok(Spot::at(self.frame.base, 0))
                    }
                }
            }
            Base::Symbol(symbol) => {
                let kind = super::RelocKind::Relative32;
                Ok(Spot::symbol(symbol, kind, 0))
            }
        };
        let Ok(offset) = i32::try_from(offset) else {
            self.fail(format!("the address offset {offset} does not fit"));
            return Spot::at(RSP, 0);
        };
        let whole = |spot: Spot| spot.plus(offset as u32);
        match (base, index) {
            (Ok(base), None | Some(Place::None)) => whole(base),
            (Err(cell), None | Some(Place::None)) => {
                self.load_small(8, scratch, Rm::Mem(cell));
                Spot::at(scratch, offset)
            }
            (Ok(base), Some(index)) if base.base == RIP => {
                self.lea(scratch, whole(base));
                match index {
                    Place::Spill(spill) => {
                        let index = Rm::Mem(self.spill(spill));
                        for _ in 0..scale {
                            self.s.asm.sized(8, 0x03, scratch, index, 0);
                        }
                        Spot::at(scratch, 0)
                    }
                    Place::Reg(index) => Spot {
                        index,
                        scale,
                        ..Spot::at(scratch, 0)
                    },
                    Place::None => Spot::at(scratch, 0),
                }
            }
            (Ok(base), Some(Place::Reg(index))) => Spot {
                index,
                scale,
                ..whole(base)
            },
            (Ok(base), Some(Place::Spill(spill))) => {
                let from = Rm::Mem(self.spill(spill));
                self.load_small(8, scratch, from);
                Spot {
                    index: scratch,
                    scale,
                    ..whole(base)
                }
            }
            (Err(cell), Some(Place::Reg(index))) => {
                self.load_small(8, scratch, Rm::Mem(cell));
                Spot {
                    index,
                    scale,
                    ..Spot::at(scratch, offset)
                }
            }
            (Err(cell), Some(Place::Spill(spill))) => {
                let from = Rm::Mem(self.spill(spill));
                self.load_small(8, scratch, from);
                self.shift_bits(8, 4, scratch, scale.trailing_zeros());
                self.s.asm.sized(8, 0x03, scratch, Rm::Mem(cell), 0);
                Spot::at(scratch, offset)
            }
        }
    }

    pub fn lea(&mut self, to: u8, from: Spot) {
        if from.index == ABSENT && from.disp == 0 && from.to.is_none() {
            if from.base != to {
                self.s.asm.sized(8, 0x8b, to, Rm::Reg(from.base), 0);
            }
        } else {
            self.s.asm.sized(8, 0x8d, to, Rm::Mem(from), 0);
        }
    }

    pub fn load(&mut self, out: Reg, addr: &Addr) {
        let ty = self.function.regs[out as usize];
        let from = Rm::Mem(self.spot(addr, R11));
        if ty.is_int() {
            let to = self.target(out, RAX);
            self.load_small(ty.bytes() as u8, to, from);
            self.settle(out, to);
        } else {
            let to = self.target(out, self.first);
            self.load_vector(ty, to, from);
            self.settle_vector(out, to);
        }
    }

    pub fn store(&mut self, ty: Type, addr: &Addr, value: Value) {
        let to = self.spot(addr, R11);
        if let Value::Bits(bits) = value {
            self.store_bits(ty, to, bits);
        } else if ty.is_int() {
            let from = self.int(value, ty, RAX);
            self.store_small(ty.bytes() as u8, from, to);
        } else {
            let from = self.vector(value, ty, self.first);
            self.store_vector(ty, from, to);
        }
    }

    pub fn store_bits(&mut self, ty: Type, to: Spot, bits: u64) {
        let size = ty.bytes();
        if size > 8 {
            self.vector_bits(ty, self.first, bits);
            return self.store_vector(ty, self.first, to);
        }
        let bits = bits & (u64::MAX >> (64 - size * 8));
        if size == 8 && bits as i32 as i64 != bits as i64 {
            self.move_bits(RAX, bits);
            return self.store_small(8, RAX, to);
        }
        let bytes = size.min(4) as u8;
        let opcode = if size == 1 { 0xc6 } else { 0xc7 };
        self.s.asm.sized(size as u8, opcode, 0, Rm::Mem(to), bytes);
        self.s
            .asm
            .bytes
            .extend_from_slice(&bits.to_le_bytes()[..bytes as usize]);
    }

    pub fn copy_memory(&mut self, to: &Addr, from: &Addr, size: u32) {
        if size > MOST_INLINE {
            let to = self.spot(to, RAX);
            self.lea(RAX, to);
            let from = self.spot(from, R11);
            self.lea(R11, from);
            let args = [From::Reg(RAX), From::Reg(R11), From::Bits(size as u64)];
            return self.call_helper(Helper::CopyMemory, &args, Type::I64);
        }
        if size < 4 {
            for (at, step) in chunks(size) {
                let from = self.spot(from, R11).plus(at);
                self.load_small(step as u8, RAX, Rm::Mem(from));
                let to = self.spot(to, R11).plus(at);
                self.store_small(step as u8, RAX, to);
            }
            return;
        }
        let from = self.spot(from, R11);
        let to = self.spot(to, RAX);
        for (at, step) in chunks(size) {
            let ty = match step {
                4 => Type::F32,
                8 => Type::F64,
                _ => Type::V128,
            };
            self.load_vector(ty, self.first, Rm::Mem(from.plus(at)));
            self.store_vector(ty, self.first, to.plus(at));
        }
    }

    pub fn fill_memory(&mut self, to: &Addr, byte: u8, size: u32) {
        if size > MOST_INLINE {
            let to = self.spot(to, RAX);
            self.lea(RAX, to);
            let args = [
                From::Reg(RAX),
                From::Bits(byte as u64),
                From::Bits(size as u64),
            ];
            return self.call_helper(Helper::FillMemory, &args, Type::I64);
        }
        let to = self.spot(to, R11);
        let pattern = byte as u64 * 0x0101_0101_0101_0101;
        if size >= 16 {
            if byte == 0 {
                self.vector_bits(Type::V128, self.first, 0);
            } else {
                let from = self.literal(&[byte; 16]);
                self.load_vector(Type::V128, self.first, Rm::Mem(from));
            }
        }
        for (at, step) in chunks(size) {
            let to = to.plus(at);
            match step {
                1 => self.store_bits(Type::I8, to, pattern),
                2 => self.store_bits(Type::I16, to, pattern),
                4 => self.store_bits(Type::I32, to, pattern),
                8 => self.store_bits(Type::I64, to, pattern),
                _ => self.store_vector(Type::V128, self.first, to),
            }
        }
    }

    pub fn thread_local(&mut self, out: Reg, symbol: SymbolId, import: bool) {
        let thread = |to: u8, segment: u8, offset: u8| {
            let rex = 0x48 | to >> 3 << 2;
            [segment, rex, 0x8b, (to & 7) << 3 | 4, 0x25, offset, 0, 0, 0]
        };
        let to = self.target(out, RAX);
        match self.os {
            Os::Windows => {
                if import {
                    self.fail("Windows cannot import thread locals".to_string());
                }
                let index = Spot::symbol(self.helper(Helper::TlsIndex), RelocKind::Relative32, 0);
                self.s.asm.sized(4, 0x8b, R11, Rm::Mem(index), 0);
                self.s.asm.bytes.extend_from_slice(&thread(RAX, 0x65, 0x58));
                let block = Spot {
                    index: R11,
                    scale: 8,
                    ..Spot::at(RAX, 0)
                };
                self.s.asm.sized(8, 0x8b, RAX, Rm::Mem(block), 0);
                let own = Spot {
                    to: Some((symbol, RelocKind::SectionOffset32)),
                    ..Spot::at(RAX, 0)
                };
                self.lea(to, own);
                self.settle(out, to);
            }
            Os::MacOs => {
                let descriptor = Spot::symbol(symbol, RelocKind::ThreadGot32, 0);
                self.s.asm.sized(8, 0x8b, RDI, Rm::Mem(descriptor), 0);
                self.s.asm.sized(4, 0xff, 2, Rm::Mem(Spot::at(RDI, 0)), 0);
                self.settle(out, RAX);
            }
            Os::Linux if self.target.shared => {
                self.s.asm.bytes.push(0x66);
                self.lea(RDI, Spot::symbol(symbol, RelocKind::ThreadGeneral32, 0));
                self.s.asm.bytes.extend_from_slice(&[0x66, 0x66, 0x48]);
                let helper = self.helper(Helper::TlsAddress);
                self.s.asm.call(helper);
                self.settle(out, RAX);
            }
            Os::Linux => {
                self.s.asm.bytes.extend_from_slice(&thread(to, 0x64, 0));
                if import {
                    let offset = Spot::symbol(symbol, RelocKind::ThreadGot32, 0);
                    self.s.asm.sized(8, 0x03, to, Rm::Mem(offset), 0);
                } else {
                    let own = Spot {
                        to: Some((symbol, RelocKind::ThreadOffset32)),
                        ..Spot::at(to, 0)
                    };
                    self.lea(to, own);
                }
                self.settle(out, to);
            }
        }
    }

    pub fn call_helper(&mut self, helper: Helper, args: &[From], ty: Type) {
        self.s.moves.clear();
        let registers = Abi::of(Convention::C, self.os).param_registers(self.os).0;
        for (at, &from) in args.iter().enumerate() {
            let to = if ty.is_int() {
                registers[at]
            } else {
                VECTOR + at as u8
            };
            self.s.moves.push(Move {
                from,
                to: Rm::Reg(to),
                ty,
                extend: Extend::None,
            });
        }
        self.shuffle();
        let helper = self.helper(helper);
        self.s.asm.call(helper);
    }
}

fn chunks(size: u32) -> impl Iterator<Item = (u32, u32)> {
    let mut at = 0;
    std::iter::from_fn(move || {
        let left = size - at;
        if left == 0 {
            return None;
        }
        let mut step = left.next_power_of_two().clamp(4, 16);
        while step > size {
            step /= 2;
        }
        let start = at.min(size - step);
        at = start + step;
        Some((start, step))
    })
}
