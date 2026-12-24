use super::*;

pub const RIP: u8 = 16;
pub const ABSENT: u8 = 0xff;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spot {
    pub base: u8,
    pub index: u8,
    pub scale: u8,
    pub disp: i32,
    pub to: Option<(SymbolId, RelocKind)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rm {
    Reg(u8),
    Mem(Spot),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Simd {
    pub prefix: u8,
    pub map: u8,
    pub opcode: u8,
    pub wide: Wide,
    pub evex: bool,
    pub mask: u8,
    pub zero: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wide {
    No,
    Evex,
    Always,
}

impl Spot {
    pub fn at(base: u8, disp: i32) -> Spot {
        Spot {
            base,
            index: ABSENT,
            scale: 1,
            disp,
            to: None,
        }
    }

    pub fn symbol(symbol: SymbolId, kind: RelocKind, disp: i32) -> Spot {
        Spot {
            to: Some((symbol, kind)),
            ..Spot::at(RIP, disp)
        }
    }

    pub fn plus(self, more: u32) -> Spot {
        Spot {
            disp: self.disp.wrapping_add(more as i32),
            ..self
        }
    }

    pub fn uses(&self, reg: u8) -> bool {
        self.base == reg || self.index == reg
    }

    pub fn mem(&self, bytes: u8) -> Mem {
        let reg = |number: u8| ALL_REGS[number as usize];
        Mem {
            base: Some(if self.base == RIP {
                Base::Rip
            } else {
                Base::Reg(reg(self.base))
            }),
            index: (self.index != ABSENT).then(|| Index::Reg(reg(self.index))),
            scale: self.scale,
            disp: self.disp as i64,
            address: self.to.map(|(symbol, kind)| Address {
                target: Target::Symbol(symbol),
                addend: 0,
                kind,
            }),
            bytes,
            ..Mem::EMPTY
        }
    }
}

impl Rm {
    pub fn uses(&self, reg: u8) -> bool {
        match self {
            Rm::Reg(own) => *own == reg,
            Rm::Mem(spot) => spot.uses(reg),
        }
    }
}

pub const ALL_REGS: [Reg; 16] = [
    Reg::Rax,
    Reg::Rcx,
    Reg::Rdx,
    Reg::Rbx,
    Reg::Rsp,
    Reg::Rbp,
    Reg::Rsi,
    Reg::Rdi,
    Reg::R8,
    Reg::R9,
    Reg::R10,
    Reg::R11,
    Reg::R12,
    Reg::R13,
    Reg::R14,
    Reg::R15,
];

impl Assembler {
    pub fn branch(&mut self, opcode: u8, label: Label) {
        self.patches.push(Patch {
            at: self.bytes.len() as u32,
            added: 0,
            what: What::Jump {
                opcode,
                label,
                addend: 0,
            },
        });
        self.bytes.extend_from_slice(&[opcode, 0]);
    }

    pub fn call(&mut self, symbol: SymbolId) {
        self.bytes.push(0xe8);
        self.relocs.push(Reloc {
            at: self.bytes.len() as u64,
            kind: RelocKind::Call32,
            symbol,
            addend: -4,
        });
        self.bytes.extend_from_slice(&[0; 4]);
    }

    pub fn sized(&mut self, size: u8, opcode: u32, reg: u8, rm: Rm, tail: u8) {
        let mut rex = if size == 8 { 0x48 } else { 0 };
        if size == 1 && ((4..8).contains(&reg) || matches!(rm, Rm::Reg(4..8))) {
            rex = 0x40;
        }
        let prefix = if size == 2 { 0x66 } else { 0 };
        self.raw(prefix, rex, opcode, reg, rm, tail);
    }

    pub fn raw(&mut self, prefix: u8, rex: u8, opcode: u32, reg: u8, rm: Rm, tail: u8) {
        let (base, index) = match rm {
            Rm::Reg(number) => (number, 0),
            Rm::Mem(spot) => (
                if spot.base == RIP { 0 } else { spot.base },
                if spot.index == ABSENT { 0 } else { spot.index },
            ),
        };
        let mut head = [0u8; 8];
        let mut len = 0;
        let mut put = |byte: u8| {
            head[len] = byte;
            len += 1;
        };
        if prefix != 0 {
            put(prefix);
        }
        let rex = rex | (reg >> 3 & 1) << 2 | (index >> 3 & 1) << 1 | base >> 3 & 1;
        if rex != 0 {
            put(rex | 0x40);
        }
        if opcode > 0xffff {
            put((opcode >> 16) as u8);
        }
        if opcode > 0xff {
            put((opcode >> 8) as u8);
        }
        put(opcode as u8);
        self.bytes.extend_from_slice(&head[..len]);
        self.tail(reg, rm, tail, true);
    }

    pub fn vex(&mut self, op: Simd, length: u8, reg: u8, first: Option<u8>, rm: Rm, tail: u8) {
        let (base, index) = match rm {
            Rm::Reg(number) => (number, number >> 1 & 8),
            Rm::Mem(spot) => (
                if spot.base == RIP { 0 } else { spot.base },
                if spot.index == ABSENT { 0 } else { spot.index },
            ),
        };
        let other = first.unwrap_or(0);
        let top = |number: u8, bit: u8| (!number >> 3 & 1) << bit;
        let level = length >> 5;
        let highest = reg
            .max(other)
            .max(if let Rm::Reg(it) = rm { it } else { 0 });
        if length == 64 || op.evex || op.mask != 0 || highest >= 16 {
            let wide = ((op.wide != Wide::No) as u8) << 7;
            self.bytes.extend_from_slice(&[
                0x62,
                top(reg, 7) | top(index, 6) | top(base, 5) | (!reg >> 4 & 1) << 4 | op.map,
                wide | (!other & 15) << 3 | 4 | op.prefix,
                (op.zero as u8) << 7 | level << 5 | (!other >> 4 & 1) << 3 | op.mask,
                op.opcode,
            ]);
            return self.tail(reg, rm, tail, false);
        }
        let end = (!other & 15) << 3 | (level & 1) << 2 | op.prefix;
        let wide = op.wide == Wide::Always;
        if op.map == 1 && !wide && index & 8 == 0 && base & 8 == 0 {
            self.bytes
                .extend_from_slice(&[0xc5, top(reg, 7) | end, op.opcode]);
        } else {
            let start = top(reg, 7) | top(index, 6) | top(base, 5) | op.map;
            self.bytes
                .extend_from_slice(&[0xc4, start, (wide as u8) << 7 | end, op.opcode]);
        }
        self.tail(reg, rm, tail, true);
    }

    fn tail(&mut self, reg: u8, rm: Rm, tail: u8, short: bool) {
        let field = (reg & 7) << 3;
        let spot = match rm {
            Rm::Reg(number) => return self.bytes.push(0xc0 | field | number & 7),
            Rm::Mem(spot) => spot,
        };
        if spot.base == RIP {
            self.bytes.push(field | 5);
        } else {
            let base = spot.base & 7;
            let mode = match spot.to {
                Some(_) => 0x80,
                None if spot.disp == 0 && base != 5 => 0,
                None if short && spot.disp as i8 as i32 == spot.disp => 0x40,
                None => 0x80,
            };
            if spot.index != ABSENT {
                let scale = (spot.scale.trailing_zeros() as u8) << 6;
                self.bytes
                    .extend_from_slice(&[mode | field | 4, scale | (spot.index & 7) << 3 | base]);
            } else if base == 4 {
                self.bytes.extend_from_slice(&[mode | field | 4, 0x24]);
            } else {
                self.bytes.push(mode | field | base);
            }
            if mode == 0x40 {
                self.bytes.push(spot.disp as u8);
            }
            if mode != 0x80 {
                return;
            }
        }
        if let Some((symbol, kind)) = spot.to {
            let after = if relative(kind) { 4 + tail as i64 } else { 0 };
            self.relocs.push(Reloc {
                at: self.bytes.len() as u64,
                kind,
                symbol,
                addend: spot.disp as i64 - after,
            });
            self.bytes.extend_from_slice(&[0; 4]);
        } else {
            self.bytes.extend_from_slice(&spot.disp.to_le_bytes());
        }
    }
}
