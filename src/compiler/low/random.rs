use super::interpret::{EXTERNALS, Program, mask};
use super::*;

pub const BLOB_SIZE: u32 = 4096;
const VARIABLES: u32 = 2048;

const INTS: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];
const FLOATS: [Type; 3] = [Type::F16, Type::F32, Type::F64];
const ALL: [Type; 9] = [
    Type::I8,
    Type::I16,
    Type::I32,
    Type::I64,
    Type::F32,
    Type::F64,
    Type::F16,
    Type::V64,
    Type::V128,
];

pub struct Random(pub u64);

#[derive(Clone, Copy, Debug)]
pub struct Options {
    pub os: Os,
    pub size: u32,
    pub vector_bytes: u32,
    pub floats: bool,
    pub unwinding: bool,
    pub merge: bool,
}

#[derive(Clone, Copy)]
struct Region {
    base: Base,
    size: u32,
}

struct Draft {
    insts: Vec<Inst>,
    end: Terminator,
    pad: Option<PadId>,
    cold: bool,
}

struct Builder<'a> {
    random: &'a mut Random,
    options: Options,
    function: Function,
    drafts: Vec<Draft>,
    at: usize,
    variables: Vec<Reg>,
    regions: Vec<Region>,
    callees: &'a [Signature],
    quiet: &'a [bool],
    first_callee: usize,
    threads: &'a [bool],
    in_loop: bool,
    pad: Option<PadId>,
}

impl Random {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut value = self.0;
        value = (value ^ value >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ value >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        value ^ value >> 31
    }

    pub fn below(&mut self, limit: u32) -> u32 {
        (self.next() % limit as u64) as u32
    }

    pub fn chance(&mut self, percent: u32) -> bool {
        self.below(100) < percent
    }

    pub fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len() as u32) as usize]
    }

    fn bits(&mut self, ty: Type) -> u64 {
        let bits = ty.bytes() * 8;
        let value = match self.below(8) {
            0 => 0,
            1 => 1,
            2 => u64::MAX,
            3 => 1 << self.below(bits.min(64)),
            4 => (1u64 << self.below(bits.min(64))).wrapping_sub(1),
            5 => self.below(256) as u64,
            6 => (self.below(256) as u64).wrapping_neg(),
            _ => self.next(),
        };
        if ty.is_int() || self.chance(20) {
            return value & mask(ty);
        }
        let value = match self.below(6) {
            0 => self.below(100) as f64,
            1 => -(self.below(100_000) as f64) / 16.0,
            2 => self.next() as f64,
            3 => self.next() as i64 as f64,
            4 => 0.0,
            _ => 1.5,
        };
        interpret::from_float(value, ty)
    }

    fn types(&mut self, options: Options) -> Type {
        if options.floats {
            self.pick(&ALL)
        } else {
            self.pick(&INTS)
        }
    }

    fn signature(&mut self, options: Options, first: bool) -> Signature {
        let pointer = Param {
            ty: Type::I64,
            pass: Pass::Direct,
            extend: Extend::None,
        };
        let mut signature = Signature {
            convention: Convention::C,
            params: vec![pointer],
            results: Vec::new(),
            fixed: None,
        };
        if first {
            return signature;
        }
        signature.convention = self.pick(&[
            Convention::Rust,
            Convention::Rust,
            Convention::C,
            Convention::Win64,
            Convention::Sysv64,
            Convention::Vectorcall,
        ]);
        let most = if self.chance(30) { 20 } else { 6 };
        let mut count = self.below(most);
        while count > 0 {
            count -= 1;
            let ty = self.types(options);
            let extend = if matches!(ty, Type::I8 | Type::I16) {
                self.pick(&[Extend::None, Extend::Zero, Extend::Sign])
            } else {
                Extend::None
            };
            let mut param = Param {
                ty,
                pass: Pass::Direct,
                extend,
            };
            match self.below(12) {
                0 => {
                    param = Param {
                        pass: Pass::OnStack {
                            size: 1 + self.below(200),
                            align: self.pick(&[1, 4, 8, 16]),
                        },
                        ..pointer
                    };
                }
                1 if ty.bytes() <= 8 => {
                    let even = self.chance(30);
                    param.pass = Pass::Group { count: 2, even };
                    signature.params.push(param);
                    param.pass = Pass::Grouped;
                }
                _ => {}
            }
            signature.params.push(param);
        }
        if self.chance(20) && signature.convention != Convention::Rust {
            signature.params[0].pass = Pass::ResultAddress;
        } else {
            let mut used = [0; 2];
            for _ in 0..self.below(5) {
                let ty = self.types(options);
                let count = &mut used[ty.is_int() as usize];
                *count += 1;
                if *count <= 4 {
                    signature.results.push(Param { ty, ..pointer });
                }
            }
        }
        if signature.convention == Convention::C && self.chance(15) {
            signature.fixed = Some(1);
        }
        signature
    }
}

pub fn program(random: &mut Random, options: Options) -> Program {
    let least = 1 + options.unwinding as usize;
    let count = least + random.below(4) as usize;
    let signatures: Vec<Signature> = (0..count)
        .map(|at| random.signature(options, at < least))
        .collect();
    let quiet: Vec<bool> = (0..count)
        .map(|at| !options.unwinding || at == 0 || at > 1 && random.chance(30))
        .collect();
    let mut program = Program::default();
    for _ in 0..random.below(3) {
        let size = 16 + random.below(300);
        let data = (0..size).map(|_| random.next() as u8).collect();
        program.data.push(data);
        program.threads.push(random.chance(40));
    }
    for at in 0..count {
        let mut builder = Builder {
            options,
            function: Function {
                signature: 0,
                features: Features::default(),
                params: Vec::new(),
                regs: Vec::new(),
                slots: Vec::new(),
                blocks: Vec::new(),
                pads: Vec::new(),
                insts: Vec::new(),
                values: Vec::new(),
                cases: Vec::new(),
                bytes: Vec::new(),
                signatures: signatures[at..].to_vec(),
                asms: Vec::new(),
                frame: FrameUse::Normal,
            },
            drafts: Vec::new(),
            at: 0,
            variables: Vec::new(),
            regions: Vec::new(),
            callees: &signatures[at + 1..],
            quiet: &quiet[at..],
            first_callee: at + 1,
            threads: &program.threads,
            in_loop: false,
            pad: None,
            random,
        };
        for (data, bytes) in program.data.iter().enumerate() {
            builder.regions.push(Region {
                base: Base::Symbol((count + data) as SymbolId),
                size: bytes.len() as u32,
            });
        }
        if options.unwinding {
            builder.function.signatures.push(signatures[0].clone());
        }
        let function = builder.build(&signatures[at], at == 0);
        program.functions.push(function);
    }
    program
}

impl Builder<'_> {
    fn build(mut self, signature: &Signature, first: bool) -> Function {
        self.block();
        let mut blob = 0;
        for (at, param) in signature.params.iter().enumerate() {
            let reg = self.reg(param.ty);
            self.function.params.push(reg);
            match param.pass {
                _ if at == 0 => blob = reg,
                Pass::OnStack { size, .. } => self.regions.push(Region {
                    base: Base::Reg(reg),
                    size,
                }),
                _ => self.variables.push(reg),
            }
        }
        self.regions.push(Region {
            base: Base::Reg(blob),
            size: VARIABLES,
        });
        let home = Addr {
            base: Base::Slot(0),
            index: None,
            offset: 0,
        };
        if self.options.unwinding {
            self.function.slots.push(Slot { size: 8, align: 8 });
            self.push(Inst::Store {
                ty: Type::I64,
                addr: home,
                value: Value::Reg(blob),
                volatile: false,
            });
        }
        for _ in 0..self.random.below(5) {
            let size = if self.random.chance(5) {
                self.random.below(40_000) + 1
            } else {
                self.random.below(200) + 1
            };
            let align = if self.random.chance(10) {
                self.random.pick(&[32, 64, 256])
            } else {
                self.random.pick(&[1, 2, 4, 8, 16])
            };
            let slot = self.function.slots.len() as SlotId;
            self.function.slots.push(Slot { size, align });
            let to = Addr {
                base: Base::Slot(slot),
                index: None,
                offset: 0,
            };
            let byte = self.random.next() as u8;
            self.push(Inst::FillMemory {
                to,
                byte,
                size,
                align: 1,
            });
            self.regions.push(Region {
                base: Base::Slot(slot),
                size,
            });
        }
        self.fresh(blob);
        if self.options.vector_bytes == 0 {
            let count = 1 + self.random.below(self.options.size);
            for _ in 0..count {
                self.statement(0);
            }
        } else if first {
            for at in 0..16 {
                self.vector(blob, at);
            }
        }
        if first {
            let mut offset = VARIABLES as i32;
            for at in 0..self.variables.len() {
                let reg = self.variables[at];
                self.push(Inst::Store {
                    ty: self.function.regs[reg as usize],
                    addr: Addr {
                        base: Base::Reg(blob),
                        index: None,
                        offset,
                    },
                    value: Value::Reg(reg),
                    volatile: false,
                });
                offset += 16;
            }
            for at in 0..self.regions.len() {
                let Region {
                    base: base @ Base::Symbol(_),
                    size,
                } = self.regions[at]
                else {
                    continue;
                };
                let base = self.reach(base);
                let [to, from] =
                    [(Base::Reg(blob), offset), (base, 0)].map(|(base, offset)| Addr {
                        base,
                        index: None,
                        offset,
                    });
                self.push(Inst::CopyMemory {
                    to,
                    from,
                    size,
                    align: 1,
                });
                offset += size as i32;
            }
        }
        let values: Vec<Value> = signature
            .results
            .iter()
            .map(|it| self.value(it.ty, 1))
            .collect();
        let list = self.list(&values);
        self.drafts[self.at].end = Terminator::Return(list);
        for id in 0..self.function.pads.len() {
            self.pad = Some(id as PadId);
            self.at = self.block() as usize;
            self.function.pads[id].entry = self.at as BlockId;
            let blob = self.reg(Type::I64);
            self.push(Inst::Load {
                out: blob,
                addr: home,
                volatile: false,
            });
            self.regions.retain(|it| !matches!(it.base, Base::Reg(_)));
            self.regions.push(Region {
                base: Base::Reg(blob),
                size: VARIABLES,
            });
            self.variables.clear();
            self.fresh(blob);
            for _ in 0..1 + self.random.below(6) {
                self.statement(0);
            }
            self.drafts[self.at].end = Terminator::Resume;
        }
        for draft in self.drafts {
            let start = self.function.insts.len() as u32;
            self.function.insts.extend(draft.insts);
            self.function.blocks.push(Block {
                insts: start..self.function.insts.len() as u32,
                terminator: draft.end,
                pad: draft.pad,
                cold: draft.cold,
            });
        }
        self.function
    }

    fn fresh(&mut self, blob: Reg) {
        let most = if self.random.chance(30) { 40 } else { 8 };
        for _ in 0..2 + self.random.below(most) {
            let ty = self.random.types(self.options);
            let out = self.reg(ty);
            if ty.bytes() <= 8 && self.random.chance(40) {
                let value = Value::Bits(self.random.bits(ty));
                self.push(Inst::Copy { out, value });
            } else {
                let offset = self.random.below(VARIABLES - 16) as i32;
                self.push(Inst::Load {
                    out,
                    addr: Addr {
                        base: Base::Reg(blob),
                        index: None,
                        offset,
                    },
                    volatile: false,
                });
            }
            self.variables.push(out);
        }
    }

    fn block(&mut self) -> BlockId {
        let cold = !self.drafts.is_empty() && self.random.chance(10);
        self.drafts.push(Draft {
            insts: Vec::new(),
            end: Terminator::Unreachable,
            pad: self.pad,
            cold,
        });
        self.drafts.len() as BlockId - 1
    }

    fn reg(&mut self, ty: Type) -> Reg {
        self.function.regs.push(ty);
        self.function.regs.len() as Reg - 1
    }

    fn push(&mut self, inst: Inst) {
        self.drafts[self.at].insts.push(inst);
    }

    fn list(&mut self, values: &[Value]) -> List {
        let start = self.function.values.len() as u32;
        self.function.values.extend_from_slice(values);
        List {
            start,
            len: values.len() as u32,
        }
    }

    fn variable(&mut self, ty: Type) -> Option<Reg> {
        let start = self.random.below(self.variables.len() as u32) as usize;
        let (after, before) = self.variables.split_at(start);
        let mut order = before.iter().chain(after);
        order
            .find(|&&it| self.function.regs[it as usize] == ty)
            .copied()
    }

    fn value(&mut self, ty: Type, depth: u32) -> Value {
        if ty.bytes() <= 8 && self.random.chance(25) {
            return Value::Bits(self.random.bits(ty));
        }
        Value::Reg(self.operand(ty, depth))
    }

    fn operand(&mut self, ty: Type, depth: u32) -> Reg {
        if self.random.chance(40 + depth * 20)
            && let Some(known) = self.variable(ty)
        {
            return known;
        }
        let out = self.reg(ty);
        self.compute(out, depth + 1);
        out
    }

    fn reach(&mut self, base: Base) -> Base {
        let Base::Symbol(symbol) = base else {
            return base;
        };
        let functions = (self.first_callee + self.callees.len()) as SymbolId;
        let own = functions + self.threads.len() as SymbolId;
        if self.threads[(symbol - functions) as usize] {
            let out = self.reg(Type::I64);
            let import = self.options.os != Os::Windows && self.random.chance(30);
            self.push(Inst::ThreadLocal {
                out,
                symbol,
                import,
            });
            Base::Reg(out)
        } else if self.random.chance(20) {
            let out = self.reg(Type::I64);
            let symbol = own + EXTERNALS as SymbolId + symbol;
            self.push(Inst::Import { out, symbol });
            Base::Reg(out)
        } else {
            base
        }
    }

    fn address(&mut self, bytes: u32, depth: u32) -> Addr {
        let at = loop {
            let at = self.random.below(self.regions.len() as u32) as usize;
            if self.regions[at].size >= bytes {
                break at;
            }
        };
        let Region { base, size } = self.regions[at];
        let mut base = self.reach(base);
        let mut left = size - bytes;
        let mut index = None;
        if depth < 4 && left > 0 && self.random.chance(35) {
            let scale = self.random.pick(&[1, 2, 4, 8]);
            let most = (left / scale as u32 + 1).next_power_of_two() / 2;
            if most > 1 {
                let most = 1 << (1 + self.random.below(most.trailing_zeros()));
                let value = self.value(Type::I64, depth + 1);
                let out = self.reg(Type::I64);
                self.push(Inst::Binary {
                    op: Binary::And,
                    out,
                    left: value,
                    right: Value::Bits(most as u64 - 1),
                });
                index = Some((out, scale));
                left -= (most - 1) * scale as u32;
            }
        }
        let mut offset = self.random.below(left + 1) as i32;
        if self.random.chance(20) {
            let out = self.reg(Type::I64);
            let before = self.random.below(100) as i32;
            self.push(Inst::Address {
                out,
                addr: Addr {
                    base,
                    index: index.take(),
                    offset: offset - before,
                },
            });
            base = Base::Reg(out);
            offset = before;
        }
        Addr {
            base,
            index,
            offset,
        }
    }

    fn compute(&mut self, out: Reg, depth: u32) {
        let ty = self.function.regs[out as usize];
        if depth > 3 || self.random.chance(25) || ty.bytes() == 16 {
            if depth > 3 && ty.bytes() <= 8 {
                let value = Value::Bits(self.random.bits(ty));
                return self.push(Inst::Copy { out, value });
            }
            if self.random.chance(20) {
                let test = self.operand_test(depth);
                let [yes, no] =
                    [(); 2].map(|_| self.variable(ty).map_or(Value::Bits(0), Value::Reg));
                if ty.bytes() <= 8 || matches!([yes, no], [Value::Reg(_), Value::Reg(_)]) {
                    return self.push(Inst::Select { out, test, yes, no });
                }
            }
            let addr = self.address(ty.bytes(), depth);
            let volatile = self.random.chance(10);
            return self.push(Inst::Load {
                out,
                addr,
                volatile,
            });
        }
        if ty.is_int() {
            self.compute_int(out, ty, depth);
        } else if ty == Type::V64 {
            let from = self.random.pick(&[Type::I64, Type::F64]);
            let value = self.operand(from, depth);
            self.push(Inst::Convert {
                op: Convert::Bits,
                out,
                value,
            });
        } else {
            self.compute_float(out, ty, depth);
        }
    }

    fn operand_test(&mut self, depth: u32) -> Reg {
        let ty = if self.options.floats && self.random.chance(30) {
            self.random.pick(&FLOATS)
        } else {
            self.random.pick(&INTS)
        };
        let cond = self.condition(ty);
        let [left, right] = [(); 2].map(|_| self.value(ty, depth + 1));
        let out = self.reg(Type::I8);
        self.push(Inst::Compare {
            out,
            ty,
            cond,
            left,
            right,
        });
        out
    }

    fn condition(&mut self, ty: Type) -> Cond {
        self.random.pick(if ty.is_int() {
            &[
                Cond::Eq,
                Cond::Ne,
                Cond::LtSigned,
                Cond::LeSigned,
                Cond::GtSigned,
                Cond::GeSigned,
                Cond::LtUnsigned,
                Cond::LeUnsigned,
                Cond::GtUnsigned,
                Cond::GeUnsigned,
            ]
        } else {
            &[
                Cond::FloatEq,
                Cond::FloatNe,
                Cond::FloatLt,
                Cond::FloatLe,
                Cond::FloatGt,
                Cond::FloatGe,
            ]
        })
    }

    fn compute_int(&mut self, out: Reg, ty: Type, depth: u32) {
        match self.random.below(12) {
            0 | 1 => {
                let op = self.random.pick(&[
                    Unary::Neg,
                    Unary::Not,
                    Unary::SwapBytes,
                    Unary::ReverseBits,
                    Unary::CountOnes,
                    Unary::LeadingZeros,
                    Unary::TrailingZeros,
                ]);
                let value = self.operand(ty, depth);
                self.push(Inst::Unary { op, out, value });
            }
            2 => {
                let op = self.random.pick(&[
                    Binary::DivSigned,
                    Binary::DivUnsigned,
                    Binary::RemSigned,
                    Binary::RemUnsigned,
                ]);
                let left = self.value(ty, depth);
                let right = if self.random.chance(50) {
                    let bits = self.random.bits(ty);
                    Value::Bits(if bits == 0 || bits == mask(ty) {
                        3
                    } else {
                        bits
                    })
                } else {
                    let value = self.value(ty, depth);
                    let [half, whole] = [(); 2].map(|_| self.reg(ty));
                    self.push(Inst::Binary {
                        op: Binary::And,
                        out: half,
                        left: value,
                        right: Value::Bits(mask(ty) >> 1),
                    });
                    self.push(Inst::Binary {
                        op: Binary::Or,
                        out: whole,
                        left: Value::Reg(half),
                        right: Value::Bits(1),
                    });
                    Value::Reg(whole)
                };
                self.push(Inst::Binary {
                    op,
                    out,
                    left,
                    right,
                });
            }
            3 => {
                let from = self.random.pick(&INTS);
                let value = self.operand(from, depth);
                let op = match from.bytes().cmp(&ty.bytes()) {
                    std::cmp::Ordering::Less => self
                        .random
                        .pick(&[Convert::ZeroExtend, Convert::SignExtend]),
                    std::cmp::Ordering::Equal => Convert::Bits,
                    std::cmp::Ordering::Greater => Convert::Truncate,
                };
                self.push(Inst::Convert { op, out, value });
            }
            4 if self.options.floats => {
                let from = self.random.pick(&FLOATS);
                let mut op = self
                    .random
                    .pick(&[Convert::FloatToSigned, Convert::FloatToUnsigned]);
                let mut value = self.operand(from, depth);
                if self.random.chance(20) {
                    let small = self.operand(Type::I8, depth);
                    let positive = self.reg(Type::I8);
                    self.push(Inst::Binary {
                        op: Binary::And,
                        out: positive,
                        left: Value::Reg(small),
                        right: Value::Bits(0x7f),
                    });
                    value = self.reg(from);
                    self.push(Inst::Convert {
                        op: Convert::SignedToFloat,
                        out: value,
                        value: positive,
                    });
                    op = self.random.pick(&[
                        Convert::FloatToSignedUnchecked,
                        Convert::FloatToUnsignedUnchecked,
                    ]);
                }
                self.push(Inst::Convert { op, out, value });
            }
            5 if ty != Type::I8 && self.options.floats => {
                let from = match ty {
                    Type::I16 => Type::F16,
                    Type::I32 => Type::F32,
                    _ => self.random.pick(&[Type::F64, Type::V64]),
                };
                let value = self.operand(from, depth);
                self.push(Inst::Convert {
                    op: Convert::Bits,
                    out,
                    value,
                });
            }
            6 if ty == Type::I64 => {
                let [high, low, amount] = [(); 3].map(|_| self.value(ty, depth));
                let left = self.random.chance(50);
                self.push(Inst::Funnel {
                    out,
                    high,
                    low,
                    amount,
                    left,
                });
            }
            7 if ty == Type::I8 => {
                let test = self.operand_test(depth);
                self.push(Inst::Copy {
                    out,
                    value: Value::Reg(test),
                });
            }
            _ => {
                let op = self.random.pick(&[
                    Binary::Add,
                    Binary::Add,
                    Binary::Sub,
                    Binary::Sub,
                    Binary::Mul,
                    Binary::And,
                    Binary::Or,
                    Binary::Xor,
                    Binary::Shl,
                    Binary::ShrSigned,
                    Binary::ShrUnsigned,
                    Binary::RotateLeft,
                    Binary::RotateRight,
                    Binary::MulHighSigned,
                    Binary::MulHighUnsigned,
                ]);
                let left = self.value(ty, depth);
                let right = self.value(ty, depth);
                self.push(Inst::Binary {
                    op,
                    out,
                    left,
                    right,
                });
            }
        }
    }

    fn compute_float(&mut self, out: Reg, ty: Type, depth: u32) {
        let raw = self.reg(ty);
        match self.random.below(10) {
            0 => {
                let op = self.random.pick(&[Unary::FloatNeg, Unary::FloatAbs]);
                let value = self.operand(ty, depth);
                return self.push(Inst::Unary { op, out, value });
            }
            1 => {
                let op = self.random.pick(&[
                    Unary::Sqrt,
                    Unary::Floor,
                    Unary::Ceil,
                    Unary::Truncate,
                    Unary::RoundEven,
                ]);
                let value = self.operand(ty, depth);
                self.push(Inst::Unary {
                    op,
                    out: raw,
                    value,
                });
            }
            2 => {
                let from = self.random.pick(&FLOATS);
                let value = self.operand(from, depth);
                self.push(Inst::Convert {
                    op: Convert::FloatToFloat,
                    out: raw,
                    value,
                });
            }
            3 => {
                let from = self.random.pick(&INTS);
                let value = self.operand(from, depth);
                let op = self
                    .random
                    .pick(&[Convert::SignedToFloat, Convert::UnsignedToFloat]);
                return self.push(Inst::Convert { op, out, value });
            }
            4 => {
                let [a, b, c] = [(); 3].map(|_| self.operand(ty, depth));
                self.push(Inst::MulAdd { out: raw, a, b, c });
            }
            5 => {
                let [left, right] = [(); 2].map(|_| self.value(ty, depth));
                return self.push(Inst::Binary {
                    op: Binary::CopySign,
                    out,
                    left,
                    right,
                });
            }
            6 => {
                let op = self.random.pick(&[Binary::FloatMin, Binary::FloatMax]);
                let [left, right] = [(); 2].map(|_| self.value(ty, depth));
                let least = self.reg(ty);
                self.push(Inst::Binary {
                    op,
                    out: least,
                    left,
                    right,
                });
                self.push(Inst::Binary {
                    op: Binary::FloatAdd,
                    out: raw,
                    left: Value::Reg(least),
                    right: Value::Bits(0),
                });
            }
            _ => {
                let op = self.random.pick(&[
                    Binary::FloatAdd,
                    Binary::FloatSub,
                    Binary::FloatMul,
                    Binary::FloatDiv,
                ]);
                let [left, right] = [(); 2].map(|_| self.value(ty, depth));
                self.push(Inst::Binary {
                    op,
                    out: raw,
                    left,
                    right,
                });
            }
        }
        let test = self.reg(Type::I8);
        self.push(Inst::Compare {
            out: test,
            ty,
            cond: Cond::FloatNe,
            left: Value::Reg(raw),
            right: Value::Reg(raw),
        });
        self.push(Inst::Select {
            out,
            test,
            yes: Value::Bits(interpret::from_float(f64::NAN, ty)),
            no: Value::Reg(raw),
        });
    }

    fn output(&mut self, ty: Type) -> Reg {
        match self.variable(ty) {
            Some(known) if self.random.chance(80) => known,
            _ => self.reg(ty),
        }
    }

    fn vector(&mut self, blob: Reg, at: i32) {
        let width = 8 << self.random.below(self.options.vector_bytes.ilog2() - 2);
        let ty = split::vector_of(width);
        let kind = self.random.below(24);
        let lanes = [
            Lane::I8,
            Lane::I16,
            Lane::I32,
            Lane::I64,
            Lane::F32,
            Lane::F64,
        ];
        let lane = match kind {
            16..=19 => self.random.pick(&lanes),
            20.. => self.random.pick(&lanes[4..]),
            _ => self.random.pick(&lanes[..4]),
        };
        let count = width / lane.bytes();
        let address = |offset| Addr {
            base: Base::Reg(blob),
            index: None,
            offset,
        };
        let [left, right] = [0, 512].map(|base| {
            let out = self.reg(ty);
            let addr = address(base + self.random.below(448) as i32);
            self.push(Inst::Load {
                out,
                addr,
                volatile: false,
            });
            if kind >= 20 {
                let value = out;
                let out = self.reg(ty);
                let from = if lane == Lane::F32 {
                    Lane::I32
                } else {
                    Lane::I64
                };
                self.push(Inst::VectorConvert {
                    op: Convert::SignedToFloat,
                    from,
                    to: lane,
                    out,
                    value,
                });
                out
            } else {
                out
            }
        });
        let index = self.random.below(count) as u8;
        let mut to = lane;
        if (16..20).contains(&kind) {
            loop {
                to = self.random.pick(&lanes);
                if (lane.is_int() || to.is_int())
                    && (8..=self.options.vector_bytes).contains(&(count * to.bytes()))
                {
                    break;
                }
            }
        }
        let result = match kind {
            0 | 1 => lane.ty(),
            2 => Type::I64,
            16..=19 => split::vector_of(count * to.bytes()),
            _ => ty,
        };
        let out = self.reg(result);
        let inst = match kind {
            16..=19 => {
                let signed = self.random.chance(50);
                let op = match (lane.is_int(), to.is_int()) {
                    (true, true) if lane.bytes() >= to.bytes() => Convert::Truncate,
                    (true, true) if signed => Convert::SignExtend,
                    (true, true) => Convert::ZeroExtend,
                    (false, true) if signed => Convert::FloatToSigned,
                    (false, true) => Convert::FloatToUnsigned,
                    _ if signed => Convert::SignedToFloat,
                    _ => Convert::UnsignedToFloat,
                };
                Inst::VectorConvert {
                    op,
                    from: lane,
                    to,
                    out,
                    value: left,
                }
            }
            20 => Inst::VectorUnary {
                op: self.random.pick(&[
                    Unary::FloatNeg,
                    Unary::FloatAbs,
                    Unary::Floor,
                    Unary::Ceil,
                    Unary::Truncate,
                    Unary::RoundEven,
                ]),
                lane,
                out,
                value: left,
            },
            21 => Inst::VectorCompare {
                cond: self.condition(lane.ty()),
                lane,
                out,
                left,
                right,
            },
            22 => Inst::VectorMulAdd {
                lane,
                out,
                a: left,
                b: right,
                c: left,
            },
            23 => Inst::VectorBinary {
                op: self.random.pick(&[
                    Binary::FloatAdd,
                    Binary::FloatSub,
                    Binary::FloatMul,
                    Binary::CopySign,
                ]),
                lane,
                out,
                left,
                right,
            },
            0 => Inst::Extract {
                lane,
                out,
                vector: left,
                index,
            },
            1 => {
                let op = self.random.pick(&[
                    Reduce::Add,
                    Reduce::Mul,
                    Reduce::And,
                    Reduce::Or,
                    Reduce::Xor,
                    Reduce::MinSigned,
                    Reduce::MaxSigned,
                    Reduce::MinUnsigned,
                    Reduce::MaxUnsigned,
                ]);
                Inst::Reduce {
                    op,
                    lane,
                    out,
                    value: left,
                }
            }
            2 => Inst::Bitmask {
                lane,
                out,
                value: left,
            },
            3 | 4 => {
                let value = self.reg(lane.ty());
                self.push(Inst::Extract {
                    lane,
                    out: value,
                    vector: right,
                    index,
                });
                if kind == 3 {
                    Inst::Splat { lane, out, value }
                } else {
                    Inst::Insert {
                        lane,
                        out,
                        vector: left,
                        value,
                        index,
                    }
                }
            }
            5 => {
                let indices = List {
                    start: self.function.bytes.len() as u32,
                    len: count,
                };
                for _ in 0..count {
                    self.function.bytes.push(self.random.below(count * 2) as u8);
                }
                Inst::Shuffle {
                    lane,
                    out,
                    left,
                    right,
                    indices,
                }
            }
            6 | 7 => {
                let cond = self.condition(lane.ty());
                let mask = if kind == 6 { out } else { self.reg(ty) };
                let cmp = Inst::VectorCompare {
                    cond,
                    lane,
                    out: mask,
                    left,
                    right,
                };
                if kind == 6 {
                    cmp
                } else {
                    self.push(cmp);
                    Inst::VectorSelect {
                        lane,
                        out,
                        mask,
                        yes: left,
                        no: right,
                    }
                }
            }
            8 | 9 => {
                let op = self.random.pick(&[
                    Unary::Neg,
                    Unary::Not,
                    Unary::SwapBytes,
                    Unary::ReverseBits,
                    Unary::CountOnes,
                    Unary::LeadingZeros,
                    Unary::TrailingZeros,
                ]);
                Inst::VectorUnary {
                    op,
                    lane,
                    out,
                    value: left,
                }
            }
            10 => {
                let op = self.random.pick(&[
                    Overflow::AddSigned,
                    Overflow::SubSigned,
                    Overflow::MulSigned,
                    Overflow::AddUnsigned,
                    Overflow::SubUnsigned,
                    Overflow::MulUnsigned,
                ]);
                Inst::VectorSaturating {
                    op,
                    lane,
                    out,
                    left,
                    right,
                }
            }
            11 | 12 => {
                let op = self.random.pick(&[
                    Binary::Shl,
                    Binary::ShrSigned,
                    Binary::ShrUnsigned,
                    Binary::RotateLeft,
                    Binary::RotateRight,
                ]);
                let amount = if kind == 11 {
                    Value::Bits(self.random.bits(lane.ty()))
                } else {
                    let shift = self.reg(lane.ty());
                    self.push(Inst::Extract {
                        lane,
                        out: shift,
                        vector: right,
                        index,
                    });
                    Value::Reg(shift)
                };
                Inst::VectorShift {
                    op,
                    lane,
                    out,
                    value: left,
                    amount,
                }
            }
            _ => {
                let op = self.random.pick(&[
                    Binary::Add,
                    Binary::Sub,
                    Binary::Mul,
                    Binary::MulHighSigned,
                    Binary::MulHighUnsigned,
                    Binary::And,
                    Binary::Or,
                    Binary::Xor,
                    Binary::Shl,
                    Binary::ShrSigned,
                    Binary::ShrUnsigned,
                    Binary::RotateLeft,
                    Binary::RotateRight,
                ]);
                Inst::VectorBinary {
                    op,
                    lane,
                    out,
                    left,
                    right,
                }
            }
        };
        self.push(inst);
        self.push(Inst::Store {
            ty: result,
            addr: address(1024 + at * 64),
            value: Value::Reg(out),
            volatile: false,
        });
    }

    fn statement(&mut self, depth: u32) {
        let kinds = if self.options.unwinding { 27 } else { 24 };
        match self.random.below(kinds) {
            0..9 => {
                let at = self.random.below(self.variables.len() as u32) as usize;
                let out = self.variables[at];
                self.compute(out, 0);
            }
            9..12 => {
                let ty = self.random.types(self.options);
                let value = self.value(ty, 0);
                let addr = self.address(ty.bytes(), 0);
                let volatile = self.random.chance(10);
                self.push(Inst::Store {
                    ty,
                    addr,
                    value,
                    volatile,
                });
            }
            12 => self.copy_or_fill(),
            13 | 14 => {
                let op = self.random.pick(&[
                    Overflow::AddSigned,
                    Overflow::AddUnsigned,
                    Overflow::SubSigned,
                    Overflow::SubUnsigned,
                    Overflow::MulSigned,
                    Overflow::MulUnsigned,
                ]);
                let ty = self.random.pick(&INTS);
                let [left, right] = [(); 2].map(|_| self.value(ty, 0));
                let out = self.output(ty);
                let flag = self.reg(Type::I8);
                self.push(Inst::Overflow {
                    op,
                    out,
                    flag,
                    left,
                    right,
                });
                if self.random.chance(70) && depth < 3 {
                    let [yes, no] = [self.block(), self.block()];
                    self.drafts[self.at].end = Terminator::Test {
                        value: flag,
                        yes,
                        no,
                    };
                    self.arms(&[yes, no], depth);
                } else if let Some(out) = self.variable(Type::I8) {
                    self.push(Inst::Copy {
                        out,
                        value: Value::Reg(flag),
                    });
                }
            }
            15 => self.wide(),
            16 | 17 if depth < 3 => {
                let [yes, no] = [self.block(), self.block()];
                let end = if self.random.chance(50) {
                    let value = self.operand_test(0);
                    Terminator::Test { value, yes, no }
                } else {
                    let ty = if self.options.floats && self.random.chance(30) {
                        self.random.pick(&FLOATS)
                    } else {
                        self.random.pick(&INTS)
                    };
                    let cond = self.condition(ty);
                    let [left, right] = [(); 2].map(|_| self.value(ty, 0));
                    Terminator::Branch {
                        ty,
                        cond,
                        left,
                        right,
                        yes,
                        no,
                    }
                };
                self.drafts[self.at].end = end;
                self.arms(&[yes, no], depth);
            }
            18 if depth < 3 => self.repeat(depth),
            19 if depth < 3 => {
                let ty = self.random.pick(&INTS);
                let value = self.operand(ty, 0);
                let small = self.reg(ty);
                let count = 1 + self.random.below(12);
                let start = self.random.bits(ty);
                self.push(Inst::Binary {
                    op: Binary::RemUnsigned,
                    out: small,
                    left: Value::Reg(value),
                    right: Value::Bits(count as u64 + 2),
                });
                let moved = self.reg(ty);
                self.push(Inst::Binary {
                    op: Binary::Add,
                    out: moved,
                    left: Value::Reg(small),
                    right: Value::Bits(start),
                });
                let blocks: Vec<BlockId> = (0..1 + self.random.below(5))
                    .map(|_| self.block())
                    .collect();
                let first = self.function.cases.len() as u32;
                let step = if self.random.chance(30) { 1000 } else { 1 };
                for case in 0..count as u64 {
                    let to = self.random.pick(&blocks);
                    let case = start.wrapping_add(case * step) & mask(ty);
                    let known = &self.function.cases[first as usize..];
                    if known.iter().all(|it| it.0 != case) {
                        self.function.cases.push((case, to));
                    }
                }
                self.drafts[self.at].end = Terminator::Switch {
                    value: moved,
                    cases: List {
                        start: first,
                        len: self.function.cases.len() as u32 - first,
                    },
                    otherwise: blocks[0],
                };
                self.arms(&blocks, depth);
            }
            20 | 21 if !self.callees.is_empty() && !self.in_loop => self.call(),
            22 => self.atomic(),
            23..27 if self.options.unwinding && !self.in_loop => self.throw_or_catch(),
            _ => {
                let value = self.random.below(1000);
                self.push(Inst::Position(value));
            }
        }
    }

    fn arms(&mut self, blocks: &[BlockId], depth: u32) {
        let after = self.block();
        for &block in blocks {
            self.at = block as usize;
            for _ in 0..self.random.below(4) {
                self.statement(depth + 1);
            }
            self.drafts[self.at].end = Terminator::Jump(after);
        }
        self.at = after as usize;
    }

    fn repeat(&mut self, depth: u32) {
        let ty = self.random.pick(&INTS);
        let count = self.reg(ty);
        self.push(Inst::Copy {
            out: count,
            value: Value::Bits(0),
        });
        let [body, after] = [self.block(), self.block()];
        self.drafts[self.at].end = Terminator::Jump(body);
        self.at = body as usize;
        let outer = std::mem::replace(&mut self.in_loop, true);
        for _ in 0..1 + self.random.below(5) {
            self.statement(depth + 1);
        }
        self.in_loop = outer;
        self.push(Inst::Binary {
            op: Binary::Add,
            out: count,
            left: Value::Reg(count),
            right: Value::Bits(1),
        });
        let most = 1 + self.random.below(5) as u64;
        self.drafts[self.at].end = Terminator::Branch {
            ty,
            cond: Cond::LtUnsigned,
            left: Value::Reg(count),
            right: Value::Bits(most),
            yes: body,
            no: after,
        };
        self.at = after as usize;
    }

    fn copy_or_fill(&mut self) {
        let mut size = self.random.below(300);
        let most = self.regions.iter().map(|it| it.size).max().unwrap_or(0);
        size = size.min(most);
        if self.random.chance(50) {
            let to = self.address(size, 0);
            let byte = if self.random.chance(50) {
                0
            } else {
                self.random.next() as u8
            };
            return self.push(Inst::FillMemory {
                to,
                byte,
                size,
                align: 1,
            });
        }
        let distinct: Vec<usize> = (0..self.regions.len())
            .filter(|&it| self.regions[it].size >= size)
            .collect();
        if distinct.len() < 2 {
            return;
        }
        let first = self.random.below(distinct.len() as u32) as usize;
        let second =
            (first + 1 + self.random.below(distinct.len() as u32 - 1) as usize) % distinct.len();
        let [to, from] = [first, second].map(|it| {
            let region = self.regions[distinct[it]];
            Addr {
                base: self.reach(region.base),
                index: None,
                offset: self.random.below(region.size - size + 1) as i32,
            }
        });
        self.push(Inst::CopyMemory {
            to,
            from,
            size,
            align: 1,
        });
    }

    fn wide(&mut self) {
        let mut pair = || [(); 2].map(|_| self.value(Type::I64, 1));
        let [left, right] = [pair(), pair()];
        let low = self.output(Type::I64);
        let high = self.reg(Type::I64);
        let out = [low, high];
        let mut flags = [None; 2];
        for flag in &mut flags {
            if self.random.chance(40) {
                *flag = Some(self.reg(Type::I8));
            }
        }
        let inst = match self.random.below(4) {
            0 => Inst::AddWide {
                out,
                left,
                right,
                carry: flags[0],
                overflow: flags[1],
            },
            1 => Inst::SubWide {
                out,
                left,
                right,
                borrow: flags[0],
                overflow: flags[1],
            },
            other => {
                flags = [None; 2];
                Inst::MulWide {
                    out,
                    left: left[0],
                    right: right[0],
                    signed: other == 2,
                }
            }
        };
        self.push(inst);
        for from in flags.into_iter().flatten().chain([high]) {
            let ty = self.function.regs[from as usize];
            if let Some(out) = self.variable(ty) {
                self.push(Inst::Copy {
                    out,
                    value: Value::Reg(from),
                });
            }
        }
    }

    fn call(&mut self) {
        let at = self.random.below(self.callees.len() as u32) as usize;
        if (self.quiet[0] || self.pad.is_some()) && !self.quiet[at + 1] {
            return;
        }
        let signature = &self.callees[at];
        let mut args = Vec::new();
        for (at, param) in signature.params.iter().enumerate() {
            args.push(match param.pass {
                Pass::OnStack { size, .. } => {
                    let addr = self.address(size, 1);
                    let out = self.reg(Type::I64);
                    self.push(Inst::Address { out, addr });
                    Value::Reg(out)
                }
                _ if at == 0 => {
                    let mut region = self.regions.len() - 1;
                    while self.regions[region].size < VARIABLES {
                        region -= 1;
                    }
                    let base = self.regions[region].base;
                    let out = self.reg(Type::I64);
                    self.push(Inst::Address {
                        out,
                        addr: Addr {
                            base,
                            index: None,
                            offset: 0,
                        },
                    });
                    Value::Reg(out)
                }
                _ => self.value(param.ty, 1),
            });
        }
        let results: Vec<Value> = signature
            .results
            .iter()
            .map(|it| Value::Reg(self.reg(it.ty)))
            .collect();
        let symbol = (self.first_callee + at) as SymbolId;
        let callee = if self.random.chance(10) {
            let own = self.first_callee + self.callees.len() + self.threads.len();
            Callee::Import((own + EXTERNALS) as SymbolId + symbol)
        } else if self.random.chance(30) {
            let out = self.reg(Type::I64);
            self.push(Inst::Address {
                out,
                addr: Addr {
                    base: Base::Symbol(symbol),
                    index: None,
                    offset: 0,
                },
            });
            Callee::Reg(out)
        } else {
            Callee::Symbol(symbol)
        };
        let [args, list] = [&args, &results].map(|it| self.list(it));
        let unwind = self.unwind();
        self.push(Inst::Call {
            callee,
            signature: at as SignatureId + 1,
            args,
            results: list,
            unwind,
        });
        for value in results {
            let Value::Reg(from) = value else { continue };
            let ty = self.function.regs[from as usize];
            if let Some(out) = self.variable(ty) {
                self.push(Inst::Copy { out, value });
            }
        }
    }

    fn unwind(&mut self) -> Option<PadId> {
        if !self.options.unwinding || self.pad.is_some() || self.random.chance(30) {
            return None;
        }
        let count = self.function.pads.len() as u32;
        let known = |it: &mut Self| (count > 0).then(|| it.random.below(count));
        if self.random.chance(40) {
            return known(self);
        }
        let outer = known(self).filter(|_| self.random.chance(60));
        self.function.pads.push(Pad {
            kind: PadKind::Cleanup,
            entry: 0,
            outer,
        });
        Some(count)
    }

    fn throw_or_catch(&mut self) {
        let own = self.first_callee + self.callees.len() + self.threads.len();
        let throw = own as SymbolId;
        if self.first_callee == 1 && self.pad.is_none() {
            let mut address = |base| {
                let out = self.reg(Type::I64);
                self.push(Inst::Address {
                    out,
                    addr: Addr {
                        base,
                        index: None,
                        offset: 0,
                    },
                });
                out
            };
            let body = address(Base::Symbol(1));
            let handler = address(Base::Symbol(throw + 1));
            let data = self.function.params[0];
            let out = self.reg(Type::I32);
            self.push(Inst::Catch {
                out,
                body,
                data,
                handler,
            });
            if let Some(to) = self.variable(Type::I32) {
                self.push(Inst::Copy {
                    out: to,
                    value: Value::Reg(out),
                });
            }
            return;
        }
        if self.quiet[0] || self.pad.is_some() {
            return;
        }
        let value = self.value(Type::I64, 1);
        let args = self.list(&[value]);
        let unwind = self.unwind();
        self.push(Inst::Call {
            callee: Callee::Symbol(throw),
            signature: self.callees.len() as SignatureId + 1,
            args,
            results: List::default(),
            unwind,
        });
    }

    fn atomic(&mut self) {
        let ty = self.random.pick(&INTS);
        let mut addr = self.address(32, 1);
        addr.index = None;
        addr.offset = (addr.offset + 15) & !15;
        let order = self.random.pick(&[
            Order::Relaxed,
            Order::Acquire,
            Order::Release,
            Order::SeqCst,
        ]);
        let kind = self.random.below(6);
        if kind == 5 {
            let slot = self.function.slots.len() as SlotId;
            self.function.slots.push(Slot {
                size: 32,
                align: 16,
            });
            let mut addr = Addr {
                base: Base::Slot(slot),
                index: None,
                offset: 0,
            };
            self.push(Inst::FillMemory {
                to: addr,
                byte: 0x5a,
                size: 32,
                align: 16,
            });
            addr.offset = 16;
            if self.random.chance(50) {
                let out = self.reg(Type::I64);
                self.push(Inst::Address { out, addr });
                addr = Addr {
                    base: Base::Reg(out),
                    index: None,
                    offset: 0,
                };
            }
            let word = |it: &mut Self| match it.value(Type::I64, 1) {
                Value::Reg(reg) => reg,
                value => {
                    let out = it.reg(Type::I64);
                    it.push(Inst::Copy { out, value });
                    out
                }
            };
            let new = [word(self), word(self)];
            let mut expected = [word(self), word(self)];
            if self.random.chance(50) {
                expected = [self.reg(Type::I64), self.reg(Type::I64)];
                for (at, out) in expected.into_iter().enumerate() {
                    let volatile = false;
                    let addr = Addr {
                        offset: addr.offset + at as i32 * 8,
                        ..addr
                    };
                    self.push(Inst::Load {
                        out,
                        addr,
                        volatile,
                    });
                }
            }
            let out = [self.reg(Type::I64), self.reg(Type::I64)];
            let done = self.reg(Type::I8);
            self.push(Inst::ExchangeWide {
                out,
                done,
                addr,
                expected,
                new,
                order,
            });
            for (ty, from) in [(Type::I64, out[0]), (Type::I64, out[1]), (Type::I8, done)] {
                if let Some(to) = self.variable(ty) {
                    self.push(Inst::Copy {
                        out: to,
                        value: Value::Reg(from),
                    });
                }
            }
            if let Some(out) = self.variable(Type::I64) {
                self.push(Inst::Load {
                    out,
                    addr,
                    volatile: false,
                });
            }
            let compiler_only = self.random.chance(50);
            return self.push(Inst::Fence {
                order: Order::SeqCst,
                compiler_only,
            });
        }
        let value = self.value(ty, 1);
        let out = self.reg(ty);
        match kind {
            0 => self.push(Inst::AtomicLoad {
                out,
                addr,
                order: Order::SeqCst,
            }),
            1 => {
                return self.push(Inst::AtomicStore {
                    ty,
                    addr,
                    value,
                    order,
                });
            }
            2 => {
                let expected = self.value(ty, 1);
                let done = self.reg(Type::I8);
                let weak = self.random.chance(50);
                self.push(Inst::Exchange {
                    out,
                    done,
                    addr,
                    expected,
                    new: value,
                    order,
                    failure: Order::Relaxed,
                    weak,
                });
                if let Some(to) = self.variable(Type::I8) {
                    self.push(Inst::Copy {
                        out: to,
                        value: Value::Reg(done),
                    });
                }
            }
            _ => {
                let op = self.random.pick(&[
                    AtomicOp::Swap,
                    AtomicOp::Add,
                    AtomicOp::Sub,
                    AtomicOp::And,
                    AtomicOp::Nand,
                    AtomicOp::Or,
                    AtomicOp::Xor,
                    AtomicOp::MaxSigned,
                    AtomicOp::MinSigned,
                    AtomicOp::MaxUnsigned,
                    AtomicOp::MinUnsigned,
                ]);
                self.push(Inst::AtomicUpdate {
                    op,
                    out,
                    addr,
                    value,
                    order,
                });
            }
        }
        if self.random.chance(60)
            && let Some(to) = self.variable(ty)
        {
            self.push(Inst::Copy {
                out: to,
                value: Value::Reg(out),
            });
        }
    }
}
