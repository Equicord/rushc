use super::*;

const VECTORS: [Type; 4] = [Type::V64, Type::V128, Type::V256, Type::V512];

#[test]
fn scalar_fallback_matches_vectors() {
    use super::interpret::{BLOB, Machine, Program};
    use super::random::{BLOB_SIZE, Options, Random, program};

    for seed in 1..=128 {
        let mut random = Random(seed);
        let mut input = program(
            &mut random,
            Options {
                os: Os::Linux,
                size: 1,
                vector_bytes: 64,
                floats: true,
                unwinding: false,
                merge: false,
            },
        );
        let blob: Vec<_> = (0..BLOB_SIZE).map(|_| random.next() as u8).collect();
        let run = |program: &Program| {
            let mut machine = Machine::new(program, &blob);
            machine
                .call(0, &[[BLOB as u64, 0, 0, 0, 0, 0, 0, 0]])
                .unwrap();
            machine.memory[BLOB..][..blob.len()].to_vec()
        };
        let expected = run(&input);
        if let Some(split) = input.functions[0].split(&|_, _| false) {
            split.check().unwrap();
            input.functions[0] = split;
            let actual = run(&input);
            if let Some(at) = actual.iter().zip(&expected).position(|(a, b)| a != b) {
                panic!(
                    "seed {seed}, byte {at}: got {}, expected {}",
                    actual[at], expected[at]
                );
            }
        }
    }
}

pub fn vector_of(bytes: u32) -> Type {
    VECTORS[bytes.max(8).trailing_zeros() as usize - 3]
}

pub fn aligned_run(sources: &[u8]) -> Option<u8> {
    let Some(at) = sources.iter().position(|&it| it != 0xff) else {
        return Some(0xff);
    };
    let base = sources[at].checked_sub(at as u8)?;
    let fits = base.is_multiple_of(sources.len() as u8)
        && (base..)
            .zip(sources)
            .all(|(wanted, &it)| it == 0xff || it == wanted);
    fits.then_some(base)
}

struct Splitter {
    to: Function,
    homes: [Option<SlotId>; 4],
}

impl Function {
    pub fn lanes(&self, inst: &Inst) -> Option<u32> {
        let count = |lane: Lane, reg: Reg| self.regs[reg as usize].bytes() / lane.bytes();
        Some(match *inst {
            Inst::VectorUnary { lane, out, .. }
            | Inst::VectorBinary { lane, out, .. }
            | Inst::VectorShift { lane, out, .. }
            | Inst::VectorMulAdd { lane, out, .. }
            | Inst::VectorSaturating { lane, out, .. }
            | Inst::VectorCompare { lane, out, .. }
            | Inst::Shuffle { lane, out, .. } => count(lane, out),
            Inst::Reduce { lane, value, .. } => count(lane, value),
            Inst::VectorConvert {
                from,
                to,
                out,
                value,
                ..
            } => count(from, value).min(count(to, out)),
            _ => return None,
        })
    }

    pub fn sources(&self, lane: Lane, left: Reg, indices: List) -> ([u8; 64], usize) {
        let size = lane.bytes() as usize;
        let count = self.regs[left as usize].bytes() as usize / size;
        let mut sources = [0xff; 64];
        let indices = &self.bytes[indices.range()];
        for (part, &index) in sources.chunks_exact_mut(size).zip(indices) {
            if index != 0xff {
                let index = index as usize;
                let start = index / count * 64 + index % count * size;
                for (at, byte) in part.iter_mut().enumerate() {
                    *byte = (start + at) as u8;
                }
            }
        }
        (sources, indices.len() * size)
    }

    pub fn split(&self, native: &dyn Fn(&Inst, u32) -> bool) -> Option<Function> {
        let count = |inst: &Inst| self.lanes(inst).filter(|&lanes| !native(inst, lanes));
        if self.insts.iter().all(|it| count(it).is_none()) {
            return None;
        }
        let mut splitter = Splitter {
            to: Function {
                insts: Vec::with_capacity(self.insts.len() * 2),
                ..self.clone()
            },
            homes: [None; 4],
        };
        for (at, block) in self.blocks.iter().enumerate() {
            let start = splitter.to.insts.len() as u32;
            for inst in &self.insts[block.range()] {
                match count(inst) {
                    Some(lanes) => splitter.split(inst, lanes, native),
                    None => splitter.to.insts.push(*inst),
                }
            }
            splitter.to.blocks[at].insts = start..splitter.to.insts.len() as u32;
        }
        Some(splitter.to)
    }
}

impl Splitter {
    fn reg(&mut self, ty: Type) -> Reg {
        self.to.regs.push(ty);
        self.to.regs.len() as Reg - 1
    }

    fn home(&mut self, at: usize, offset: u32) -> Addr {
        let slots = &mut self.to.slots;
        let slot = *self.homes[at].get_or_insert_with(|| {
            slots.push(Slot {
                size: 64,
                align: 16,
            });
            slots.len() as SlotId - 1
        });
        Addr {
            base: Base::Slot(slot),
            index: None,
            offset: offset as i32,
        }
    }

    fn load(&mut self, ty: Type, at: usize, offset: u32) -> Reg {
        let out = self.reg(ty);
        let addr = self.home(at, offset);
        self.to.insts.push(Inst::Load {
            out,
            addr,
            volatile: false,
        });
        out
    }

    fn store(&mut self, value: Reg, at: usize, offset: u32) {
        let addr = self.home(at, offset);
        self.to.insts.push(Inst::Store {
            ty: self.to.regs[value as usize],
            addr,
            value: Value::Reg(value),
            volatile: false,
        });
    }

    fn split(&mut self, inst: &Inst, lanes: u32, native: &dyn Fn(&Inst, u32) -> bool) {
        let mut inputs = [0; 3];
        let mut count = 0;
        let regs = &self.to.regs;
        self.to.uses(inst, |reg| {
            if !regs[reg as usize].is_int() {
                inputs[count] = reg;
                count += 1;
            }
        });
        for (at, &reg) in inputs[..count].iter().enumerate() {
            self.store(reg, at, 0);
        }
        let mut whole = 0;
        self.to.defs(inst, |reg| whole = reg);
        let (from, to) = match *inst {
            Inst::Shuffle {
                lane,
                left,
                indices,
                ..
            } => {
                let (sources, bytes) = self.to.sources(lane, left, indices);
                let sources = &sources[..bytes];
                let size = [8, 4, 2, 1].into_iter().find(|&size| {
                    let mut parts = sources.chunks(size);
                    parts.all(|it| aligned_run(it).is_some())
                });
                let size = size.unwrap_or(1);
                let ty =
                    [Type::I8, Type::I16, Type::I32, Type::I64][size.trailing_zeros() as usize];
                for (at, part) in sources.chunks(size).enumerate() {
                    if let Some(from) = aligned_run(part).filter(|&it| it != 0xff) {
                        let value = self.load(ty, from as usize / 64, from as u32 % 64);
                        self.store(value, 3, (at * size) as u32);
                    }
                }
                let addr = self.home(3, 0);
                return self.to.insts.push(Inst::Load {
                    out: whole,
                    addr,
                    volatile: false,
                });
            }
            Inst::Reduce { op, lane, .. } => {
                let mut total = self.load(lane.ty(), 0, 0);
                for at in 1..lanes {
                    let next = self.load(lane.ty(), 0, at * lane.bytes());
                    let out = if at + 1 == lanes {
                        whole
                    } else {
                        self.reg(lane.ty())
                    };
                    self.join(op, lane, out, total, next);
                    total = out;
                }
                if lanes == 1 {
                    self.to.insts.push(Inst::Copy {
                        out: whole,
                        value: Value::Reg(total),
                    });
                }
                return;
            }
            Inst::VectorConvert { from, to, .. } => (from, to),
            Inst::VectorUnary { lane, .. }
            | Inst::VectorBinary { lane, .. }
            | Inst::VectorShift { lane, .. }
            | Inst::VectorMulAdd { lane, .. }
            | Inst::VectorSaturating { lane, .. }
            | Inst::VectorCompare { lane, .. } => (lane, lane),
            _ => return self.to.insts.push(*inst),
        };
        let least = 8 / from.bytes().max(to.bytes());
        let mut step = lanes / 2;
        while step >= least && !native(inst, step) {
            step /= 2;
        }
        if step < least {
            step = 1;
        }
        for at in (0..lanes).step_by(step as usize) {
            let mut parts = [0; 3];
            let ty = |lane: Lane| match step {
                1 => lane.ty(),
                _ => vector_of(step * lane.bytes()),
            };
            for (input, part) in parts[..count].iter_mut().enumerate() {
                *part = self.load(ty(from), input, at * from.bytes());
            }
            let out = if step == 1 {
                self.scalar(inst, parts)
            } else {
                let out = self.reg(ty(to));
                self.to.insts.push(narrowed(inst, out, parts));
                out
            };
            self.store(out, 3, at * to.bytes());
        }
        let addr = self.home(3, 0);
        self.to.insts.push(Inst::Load {
            out: whole,
            addr,
            volatile: false,
        });
    }

    fn join(&mut self, op: Reduce, lane: Lane, out: Reg, left: Reg, right: Reg) {
        let float = !lane.is_int();
        let op = match op {
            Reduce::Add if float => Binary::FloatAdd,
            Reduce::Add => Binary::Add,
            Reduce::Mul if float => Binary::FloatMul,
            Reduce::Mul => Binary::Mul,
            Reduce::And => Binary::And,
            Reduce::Or => Binary::Or,
            Reduce::Xor => Binary::Xor,
            Reduce::FloatMin => Binary::FloatMin,
            Reduce::FloatMax => Binary::FloatMax,
            Reduce::MinSigned | Reduce::MaxSigned | Reduce::MinUnsigned | Reduce::MaxUnsigned => {
                let test = self.reg(Type::I8);
                let [left, right] = [left, right].map(Value::Reg);
                self.to.insts.push(Inst::Compare {
                    out: test,
                    ty: lane.ty(),
                    cond: match op {
                        Reduce::MinSigned => Cond::LtSigned,
                        Reduce::MaxSigned => Cond::GtSigned,
                        Reduce::MinUnsigned => Cond::LtUnsigned,
                        _ => Cond::GtUnsigned,
                    },
                    left,
                    right,
                });
                return self.to.insts.push(Inst::Select {
                    out,
                    test,
                    yes: left,
                    no: right,
                });
            }
        };
        self.binary(op, out, Value::Reg(left), Value::Reg(right));
    }

    fn binary(&mut self, op: Binary, out: Reg, left: Value, right: Value) {
        self.to.insts.push(Inst::Binary {
            op,
            out,
            left,
            right,
        });
    }

    fn scalar(&mut self, inst: &Inst, [a, b, c]: [Reg; 3]) -> Reg {
        let ty = match *inst {
            Inst::VectorConvert { to, .. } => to.ty(),
            _ => self.to.regs[a as usize],
        };
        let out = self.reg(ty);
        let [left, right] = [a, b].map(Value::Reg);
        match *inst {
            Inst::VectorUnary { op, .. } => self.to.insts.push(Inst::Unary { op, out, value: a }),
            Inst::VectorBinary { op, .. } => self.binary(op, out, left, right),
            Inst::VectorShift { op, amount, .. } => self.binary(op, out, left, amount),
            Inst::VectorMulAdd { .. } => self.to.insts.push(Inst::MulAdd { out, a, b, c }),
            Inst::VectorSaturating { op, .. } => self.saturate(op, out, left, right),
            Inst::VectorCompare { cond, .. } => {
                let test = self.reg(Type::I8);
                self.to.insts.push(Inst::Compare {
                    out: test,
                    ty,
                    cond,
                    left,
                    right,
                });
                let int = [Type::I8, Type::I16, Type::I32, Type::I64]
                    [ty.bytes().trailing_zeros() as usize];
                let mut wide = test;
                if int != Type::I8 {
                    wide = self.reg(int);
                    self.to.insts.push(Inst::Convert {
                        op: Convert::ZeroExtend,
                        out: wide,
                        value: test,
                    });
                }
                let out = self.reg(int);
                self.to.insts.push(Inst::Unary {
                    op: Unary::Neg,
                    out,
                    value: wide,
                });
                return out;
            }
            Inst::VectorConvert { op, from, to, .. } => self.to.insts.push(if from == to {
                Inst::Copy { out, value: left }
            } else {
                Inst::Convert { op, out, value: a }
            }),
            _ => {}
        }
        out
    }

    fn saturate(&mut self, op: Overflow, out: Reg, left: Value, right: Value) {
        let ty = self.to.regs[out as usize];
        let [raw, flag] = [ty, Type::I8].map(|it| self.reg(it));
        self.to.insts.push(Inst::Overflow {
            op,
            out: raw,
            flag,
            left,
            right,
        });
        let sign = 1u64 << (ty.bytes() * 8 - 1);
        let limit = match op {
            Overflow::AddUnsigned | Overflow::MulUnsigned => Value::Bits(sign | (sign - 1)),
            Overflow::SubUnsigned => Value::Bits(0),
            _ => {
                let mut from = Value::Reg(raw);
                let mut flip = sign;
                if op == Overflow::MulSigned {
                    let signs = self.reg(ty);
                    self.binary(Binary::Xor, signs, left, right);
                    from = Value::Reg(signs);
                    flip -= 1;
                }
                let [spread, limit] = [ty; 2].map(|it| self.reg(it));
                let amount = Value::Bits(ty.bytes() as u64 * 8 - 1);
                self.binary(Binary::ShrSigned, spread, from, amount);
                self.binary(Binary::Xor, limit, Value::Reg(spread), Value::Bits(flip));
                Value::Reg(limit)
            }
        };
        self.to.insts.push(Inst::Select {
            out,
            test: flag,
            yes: limit,
            no: Value::Reg(raw),
        });
    }
}

fn narrowed(inst: &Inst, to: Reg, [first, second, third]: [Reg; 3]) -> Inst {
    let mut inst = *inst;
    match &mut inst {
        Inst::VectorUnary { out, value, .. }
        | Inst::VectorShift { out, value, .. }
        | Inst::VectorConvert { out, value, .. } => (*out, *value) = (to, first),
        Inst::VectorBinary {
            out, left, right, ..
        }
        | Inst::VectorSaturating {
            out, left, right, ..
        }
        | Inst::VectorCompare {
            out, left, right, ..
        } => (*out, *left, *right) = (to, first, second),
        Inst::VectorMulAdd { out, a, b, c, .. } => {
            (*out, *a, *b, *c) = (to, first, second, third);
        }
        _ => {}
    }
    inst
}
