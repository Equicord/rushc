use super::emit::*;
use super::encode::*;
use super::features::*;
use super::integer::power_of_two;
use super::vector::{FOURTH, THIRD, needs_temporaries};
use crate::compiler::low::*;
use crate::compiler::object::Os;
use crate::compiler::regalloc::{Clobbers, Place, Rules};
use std::ops::Range;

pub const MOST_INLINE: u32 = 128;

const VECTORS: u64 = 0xffff << VECTOR;
const GENERAL: u64 = 0xffff & !(1 << RAX | 1 << RSP | 1 << R11);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Rust,
    Win64,
    Sysv,
    Vectorcall,
}

#[derive(Clone, Copy, Debug)]
pub struct Abi {
    kind: Kind,
    pub saved: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgPlace {
    Reg(u8),
    Twice(u8, u8),
    Stack(u32),
}

#[derive(Clone, Debug)]
pub struct Layout {
    pub abi: Abi,
    pub params: Range<usize>,
    pub results: Range<usize>,
    pub stack: u32,
    pub vectors: Option<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum From {
    Reg(u8),
    Mem(Spot),
    Bits(u64),
    Address(Spot),
}

#[derive(Clone, Copy, Debug)]
pub struct Move {
    pub from: From,
    pub to: Rm,
    pub ty: Type,
    pub extend: Extend,
}

impl Abi {
    pub fn of(convention: Convention, os: Os) -> Abi {
        let windows = os == Os::Windows;
        let kind = match convention {
            Convention::Rust => Kind::Rust,
            Convention::Win64 => Kind::Win64,
            Convention::Vectorcall => Kind::Vectorcall,
            Convention::C if windows => Kind::Win64,
            Convention::C | Convention::Sysv64 => Kind::Sysv,
        };
        let common = 1 << RBX | 1 << RBP | 0xf000;
        let saved = match kind {
            Kind::Sysv => common,
            Kind::Rust if !windows => common,
            _ => common | 1 << RSI | 1 << RDI | 0xffc0 << VECTOR,
        };
        Abi { kind, saved }
    }

    pub fn param_registers(self, os: Os) -> (&'static [u8], u8) {
        const WINDOWS: &[u8] = &[RCX, RDX, 8, 9];
        match self.kind {
            Kind::Sysv => (&[RDI, RSI, RDX, RCX, 8, 9], 8),
            Kind::Rust if os != Os::Windows => (&[RDI, RSI, RDX, RCX, 8, 9], 8),
            Kind::Rust | Kind::Win64 => (WINDOWS, 4),
            Kind::Vectorcall => (WINDOWS, 6),
        }
    }
}

impl Layout {
    pub fn new(
        signature: &Signature,
        os: Os,
        places: &mut Vec<ArgPlace>,
    ) -> Result<Layout, String> {
        let abi = Abi::of(signature.convention, os);
        let (ints, vectors) = abi.param_registers(os);
        let positional = matches!(abi.kind, Kind::Win64 | Kind::Vectorcall)
            || abi.kind == Kind::Rust && os == Os::Windows;
        let start = places.len();
        let mut stack = if positional { 32 } else { 0 };
        let mut used = [0usize; 2];
        let mut grouped = false;
        for (at, param) in signature.params.iter().enumerate() {
            let vector = !param.ty.is_int() as usize;
            let bytes = param.ty.bytes();
            if positional {
                used = [at; 2];
                stack = stack.max(at as u32 * 8);
            }
            let limit = [ints.len(), vectors as usize];
            let fits = match param.pass {
                Pass::OnStack { .. } => false,
                Pass::Grouped => grouped,
                Pass::Group { count, .. } => {
                    let mut wanted = used;
                    for param in signature.params[at..].iter().take(count as usize) {
                        wanted[!param.ty.is_int() as usize] += 1;
                    }
                    grouped = wanted[0] <= limit[0] && wanted[1] <= limit[1];
                    grouped
                }
                _ => used[vector] < limit[vector],
            };
            if fits {
                let number = used[vector];
                used[vector] += 1;
                places.push(if vector == 0 {
                    ArgPlace::Reg(ints[number])
                } else if positional && signature.fixed.is_some() && number < ints.len() {
                    ArgPlace::Twice(VECTOR + number as u8, ints[number])
                } else {
                    ArgPlace::Reg(VECTOR + number as u8)
                });
                continue;
            }
            let (size, align) = match param.pass {
                Pass::OnStack { size, align } => (size, align.max(8)),
                Pass::Group { even: true, .. } => (bytes, 16),
                _ => (bytes, bytes.max(8)),
            };
            let align = if abi.kind == Kind::Rust {
                align.min(16)
            } else {
                align
            };
            if align > 16 {
                return Err(format!(
                    "passing a value with an alignment of {align} on the stack is not supported"
                ));
            }
            stack = u32::next_multiple_of(stack, align);
            places.push(ArgPlace::Stack(stack));
            stack += size.next_multiple_of(8);
        }
        let middle = places.len();
        let mut next = [0; 2];
        for result in &signature.results {
            let vector = !result.ty.is_int() as usize;
            if next[vector] == 4 {
                return Err("a function returns too many values in registers".to_string());
            }
            places.push(ArgPlace::Reg(if vector == 0 {
                [RAX, RDX, RCX, 8][next[0]]
            } else {
                VECTOR + next[1] as u8
            }));
            next[vector] += 1;
        }
        Ok(Layout {
            abi,
            params: start..middle,
            results: middle..places.len(),
            stack: stack.next_multiple_of(8),
            vectors: (signature.fixed.is_some() && !positional).then_some(used[1] as u8),
        })
    }
}

pub fn calls_helper(function: &Function, inst: &Inst, target: &Target) -> bool {
    let features = target.features;
    match *inst {
        Inst::ThreadLocal { .. } => {
            target.shared && target.os == Os::Linux || target.os == Os::MacOs
        }
        Inst::CopyMemory { size, .. } | Inst::FillMemory { size, .. } => size > MOST_INLINE,
        Inst::Unary { op, .. } => {
            matches!(
                op,
                Unary::Floor | Unary::Ceil | Unary::Truncate | Unary::RoundEven
            ) && !features.has(SSE4_1)
        }
        Inst::MulAdd { out, .. } => !features.has(FMA) && function.regs[out as usize] != Type::F16,
        Inst::Catch { .. } => true,
        _ => false,
    }
}

pub struct X64Rules<'a> {
    pub target: Target,
    pub abi: Abi,
    pub layouts: &'a [Layout],
    pub places: &'a [ArgPlace],
    pub framed: bool,
}

impl X64Rules<'_> {
    fn hint(&self, range: &Range<usize>, values: &[Value], hints: &mut [u8]) {
        for (place, value) in self.places[range.clone()].iter().zip(values) {
            if let (ArgPlace::Reg(register) | ArgPlace::Twice(register, _), Value::Reg(reg)) =
                (*place, *value)
            {
                hints[reg as usize] = register;
            }
        }
    }
}

fn destroyed(abi: Abi) -> Clobbers {
    Clobbers {
        late: (GENERAL | VECTORS) & !abi.saved,
        early: 0,
        wide: VECTORS,
    }
}

impl Rules for X64Rules<'_> {
    fn inst(&self, function: &Function, inst: &Inst, hints: &mut [u8]) -> Clobbers {
        let late = |register: u8| Clobbers {
            late: 1 << register,
            ..Clobbers::default()
        };
        let mut hint = |value: Value, register: u8| {
            if let Value::Reg(reg) = value {
                hints[reg as usize] = register;
            }
        };
        match *inst {
            Inst::Call {
                signature,
                args,
                results,
                ..
            } => {
                let layout = &self.layouts[signature as usize];
                self.hint(&layout.results, &function.values[results.range()], hints);
                self.hint(&layout.params, &function.values[args.range()], hints);
                destroyed(layout.abi)
            }
            Inst::Binary { op, out, right, .. } => match op {
                Binary::DivSigned
                | Binary::DivUnsigned
                | Binary::RemSigned
                | Binary::RemUnsigned => {
                    if power_of_two(op, function.regs[out as usize], right).is_some() {
                        return Clobbers::default();
                    }
                    if matches!(op, Binary::RemSigned | Binary::RemUnsigned) {
                        hint(Value::Reg(out), RDX);
                    }
                    late(RDX)
                }
                Binary::MulHighSigned | Binary::MulHighUnsigned => {
                    hint(Value::Reg(out), RDX);
                    late(RDX)
                }
                Binary::Shl
                | Binary::ShrSigned
                | Binary::ShrUnsigned
                | Binary::RotateLeft
                | Binary::RotateRight
                    if matches!(right, Value::Reg(_)) =>
                {
                    let rotate = matches!(op, Binary::RotateLeft | Binary::RotateRight);
                    let wide = function.regs[out as usize].bytes() >= 4;
                    if self.target.features.has(BMI2) && wide && !rotate {
                        return Clobbers::default();
                    }
                    hint(right, RCX);
                    late(RCX)
                }
                _ => Clobbers::default(),
            },
            Inst::Funnel { amount, .. } if matches!(amount, Value::Reg(_)) => {
                hint(amount, RCX);
                late(RCX)
            }
            Inst::MulWide { out, .. } => {
                hint(Value::Reg(out[1]), RDX);
                late(RDX)
            }
            Inst::Overflow {
                op: Overflow::MulUnsigned,
                ..
            } => late(RDX),
            Inst::AtomicUpdate { .. } => Clobbers {
                early: 1 << RCX | 1 << RDX,
                ..Clobbers::default()
            },
            Inst::Exchange { .. } => Clobbers {
                early: 1 << RCX,
                ..Clobbers::default()
            },
            Inst::ExchangeWide { .. } => Clobbers {
                early: 1 << RCX | 1 << RDX | 1 << RBX,
                ..Clobbers::default()
            },
            Inst::Catch {
                out,
                body,
                data,
                handler,
            } => {
                let abi = Abi::of(Convention::C, self.target.os);
                hint(Value::Reg(out), RAX);
                for (reg, &register) in [body, data, handler]
                    .into_iter()
                    .zip(abi.param_registers(self.target.os).0)
                {
                    hint(Value::Reg(reg), register);
                }
                destroyed(abi)
            }
            _ if calls_helper(function, inst, &self.target) => {
                destroyed(Abi::of(Convention::C, self.target.os))
            }
            _ if needs_temporaries(function, inst, self.target.features) => Clobbers {
                early: 1 << THIRD | 1 << FOURTH,
                ..Clobbers::default()
            },
            _ => Clobbers::default(),
        }
    }

    fn end(&self, function: &Function, end: &Terminator, hints: &mut [u8]) {
        if let Terminator::Return(list) = *end {
            let layout = &self.layouts[function.signature as usize];
            self.hint(&layout.results, &function.values[list.range()], hints);
        }
    }

    fn entry(&self, function: &Function, hints: &mut [u8]) {
        let layout = &self.layouts[function.signature as usize];
        for (place, &reg) in self.places[layout.params.clone()]
            .iter()
            .zip(&function.params)
        {
            if let ArgPlace::Reg(register) | ArgPlace::Twice(register, _) = *place {
                hints[reg as usize] = register;
            }
        }
    }

    fn choices(&self, ty: Type) -> &[u8] {
        const V: u8 = VECTOR;
        match (ty.is_int(), self.target.os) {
            (true, _) if self.framed => &[RCX, RDX, 8, 9, 10, RBX, RSI, RDI, 14, 15, 12, 13],
            (true, Os::Windows) => &[RCX, RDX, 8, 9, 10, RBX, RSI, RDI, 14, 15, 12, 13, RBP],
            (true, _) => &[RCX, RSI, RDI, RDX, 8, 9, 10, RBX, 14, 15, 12, 13, RBP],
            (false, Os::Windows) => &[
                V,
                V + 1,
                V + 2,
                V + 3,
                V + 6,
                V + 7,
                V + 8,
                V + 9,
                V + 10,
                V + 11,
                V + 12,
                V + 13,
                V + 14,
                V + 15,
            ],
            (false, _) => &[
                V,
                V + 1,
                V + 2,
                V + 3,
                V + 4,
                V + 5,
                V + 6,
                V + 7,
                V + 8,
                V + 9,
                V + 10,
                V + 11,
                V + 12,
                V + 13,
            ],
        }
    }

    fn saved(&self) -> u64 {
        self.abi.saved
    }
}

impl Emitter<'_> {
    pub fn receive(&mut self) {
        let function = self.function;
        let layout = self.s.layouts[function.signature as usize].clone();
        let signature = &function.signatures[function.signature as usize];
        self.s.moves.clear();
        for (at, &reg) in function.params.iter().enumerate() {
            let param = &signature.params[at];
            let from = match (self.s.places[layout.params.start + at], param.pass) {
                (ArgPlace::Stack(offset), Pass::OnStack { .. }) => {
                    From::Address(self.incoming(offset))
                }
                (ArgPlace::Stack(offset), _) => From::Mem(self.incoming(offset)),
                (ArgPlace::Reg(register) | ArgPlace::Twice(register, _), _) => From::Reg(register),
            };
            self.deliver(from, reg, param.ty);
        }
        self.shuffle();
    }

    fn deliver(&mut self, from: From, reg: Reg, ty: Type) {
        let to = match self.place(reg) {
            Place::None => return,
            Place::Reg(register) => Rm::Reg(register),
            Place::Spill(spill) => Rm::Mem(self.spill(spill)),
        };
        self.s.moves.push(Move {
            from,
            to,
            ty,
            extend: Extend::None,
        });
    }

    pub fn origin(&self, value: Value) -> From {
        match value {
            Value::Bits(bits) => From::Bits(bits),
            Value::Reg(reg) => match self.place(reg) {
                Place::Reg(register) => From::Reg(register),
                Place::Spill(spill) => From::Mem(self.spill(spill)),
                Place::None => From::Bits(0),
            },
        }
    }

    pub fn call(&mut self, callee: Callee, signature: SignatureId, args: List) {
        let function = self.function;
        let layout = self.s.layouts[signature as usize].clone();
        let params = &function.signatures[signature as usize].params;
        self.s.moves.clear();
        let mut twice = [None; 4];
        for (at, &value) in function.values[args.range()].iter().enumerate() {
            let Param { ty, pass, extend } = params[at];
            let to = match (self.s.places[layout.params.start + at], pass) {
                (ArgPlace::Stack(offset), Pass::OnStack { size, .. }) => {
                    self.copy_argument(value, offset, size);
                    continue;
                }
                (ArgPlace::Stack(offset), _) => Rm::Mem(Spot::at(RSP, offset as i32)),
                (ArgPlace::Reg(register), _) => Rm::Reg(register),
                (ArgPlace::Twice(register, other), _) => {
                    twice[at & 3] = Some((register, other));
                    Rm::Reg(register)
                }
            };
            let from = self.origin(value);
            self.s.moves.push(Move {
                from,
                to,
                ty,
                extend,
            });
        }
        let target =
            match callee {
                Callee::Reg(reg) => match self.place(reg) {
                    Place::Spill(spill) => Rm::Mem(self.spill(spill)),
                    Place::Reg(register)
                        if self.s.moves.iter().any(|it| {
                            it.to == Rm::Reg(register) && it.from != From::Reg(register)
                        }) || twice.iter().flatten().any(|it| it.1 == register) =>
                    {
                        self.s.asm.sized(8, 0x8b, R11, Rm::Reg(register), 0);
                        Rm::Reg(R11)
                    }
                    Place::Reg(register) => Rm::Reg(register),
                    Place::None => Rm::Reg(R11),
                },
                Callee::Import(symbol) => self.import(symbol),
                Callee::Symbol(_) => Rm::Reg(R11),
            };
        self.shuffle();
        self.clear_upper(&function.signatures[signature as usize].params);
        for (register, other) in twice.into_iter().flatten() {
            self.move_between(other, register);
        }
        if let Some(count) = layout.vectors {
            self.move_bits(RAX, count as u64);
        }
        match callee {
            Callee::Symbol(symbol) => self.s.asm.call(symbol),
            _ => self.s.asm.sized(4, 0xff, 2, target, 0),
        }
    }

    pub fn collect(&mut self, signature: SignatureId, results: List) {
        let function = self.function;
        let layout = self.s.layouts[signature as usize].clone();
        self.s.moves.clear();
        let types = &function.signatures[signature as usize].results;
        for (at, value) in function.values[results.range()].iter().enumerate() {
            if let (Value::Reg(reg), ArgPlace::Reg(register)) =
                (*value, self.s.places[layout.results.start + at])
            {
                self.deliver(From::Reg(register), reg, types[at].ty);
            }
        }
        self.shuffle();
    }

    pub fn catch(&mut self, out: Reg, args: [Reg; 3]) {
        self.s.moves.clear();
        let registers = Abi::of(Convention::C, self.os).param_registers(self.os).0;
        for (reg, &register) in args.into_iter().zip(registers) {
            let from = self.origin(Value::Reg(reg));
            self.s.moves.push(Move {
                from,
                to: Rm::Reg(register),
                ty: Type::I64,
                extend: Extend::None,
            });
        }
        self.shuffle();
        self.clear_upper(&[]);
        let catch = self.helper(Helper::Catch);
        self.s.asm.call(catch);
        self.called(None);
        self.s.moves.clear();
        self.deliver(From::Reg(RAX), out, Type::I32);
        self.shuffle();
    }

    fn copy_argument(&mut self, value: Value, offset: u32, size: u32) {
        let from = self.int(value, Type::I64, R11);
        let [from, to] = [Spot::at(from, 0), Spot::at(RSP, offset as i32)];
        let blocks = size & !15;
        let vector = self.first;
        let mut done = 0;
        if blocks > MOST_INLINE {
            let again = self.s.asm.label();
            self.move_bits(RAX, blocks as u64);
            self.s.asm.bind(again);
            let [from, to] =
                [from, to].map(|spot| Spot { index: RAX, ..spot }.plus(16u32.wrapping_neg()));
            self.load_vector(Type::V128, vector, Rm::Mem(from));
            self.store_vector(Type::V128, vector, to);
            self.arithmetic_bits(4, 5, Rm::Reg(RAX), 16);
            self.jump_if(super::Cond::NotEqual, again);
            done = blocks;
        }
        while done < size {
            let left = size - done;
            let step = if left >= 16 { 16 } else { 1 << left.ilog2() };
            let [from, to] = [from.plus(done), to.plus(done)];
            if step == 16 {
                self.load_vector(Type::V128, vector, Rm::Mem(from));
                self.store_vector(Type::V128, vector, to);
            } else {
                self.load_small(step as u8, RAX, Rm::Mem(from));
                self.store_small(step as u8, RAX, to);
            }
            done += step;
        }
    }

    pub fn give(&mut self, list: List) {
        let function = self.function;
        let layout = self.s.layouts[function.signature as usize].clone();
        let signature = &function.signatures[function.signature as usize];
        self.s.moves.clear();
        for (at, &value) in function.values[list.range()].iter().enumerate() {
            let Param { ty, extend, .. } = signature.results[at];
            if let ArgPlace::Reg(register) = self.s.places[layout.results.start + at] {
                let from = self.origin(value);
                self.s.moves.push(Move {
                    from,
                    to: Rm::Reg(register),
                    ty,
                    extend,
                });
            }
        }
        if let Some(reg) = self.kept {
            let from = self.origin(Value::Reg(reg));
            self.s.moves.push(Move {
                from,
                to: Rm::Reg(RAX),
                ty: Type::I64,
                extend: Extend::None,
            });
        }
        self.shuffle();
        self.clear_upper(&signature.results);
        self.epilogue();
    }

    pub fn clear_upper(&mut self, given: &[Param]) {
        if self.wide && given.iter().all(|it| it.ty.bytes() <= 16) {
            self.s.asm.bytes.extend_from_slice(&[0xc5, 0xf8, 0x77]);
        }
    }

    pub fn shuffle(&mut self) {
        let mut moves = std::mem::take(&mut self.s.moves);
        for it in &moves {
            let Rm::Mem(to) = it.to else { continue };
            let size = if it.ty == Type::I64 || it.extend == Extend::Sign {
                8
            } else {
                it.ty.bytes().max(4) as u8
            };
            match it.from {
                From::Reg(register) if register >= VECTOR => {
                    self.save_vector(it.ty, register, to);
                }
                From::Reg(register) if it.extend == Extend::None || it.ty.bytes() >= 4 => {
                    self.store_small(size, register, to);
                }
                From::Reg(register) => {
                    self.widen(RAX, Rm::Reg(register), it.ty, it.extend == Extend::Sign);
                    self.store_small(size, RAX, to);
                }
                From::Bits(bits) => self.store_bits(it.ty, to, widened(bits, it.ty, it.extend)),
                From::Address(from) => {
                    self.lea(RAX, from);
                    self.store_small(8, RAX, to);
                }
                From::Mem(from) if it.extend != Extend::None && it.ty.bytes() < 4 => {
                    self.widen(RAX, Rm::Mem(from), it.ty, it.extend == Extend::Sign);
                    self.store_small(size, RAX, to);
                }
                From::Mem(from) => {
                    let mut at = 0;
                    while at < size {
                        let step = (size - at).min(8);
                        self.load_small(step, RAX, Rm::Mem(from.plus(at as u32)));
                        self.store_small(step, RAX, to.plus(at as u32));
                        at += step;
                    }
                }
            }
        }
        loop {
            let mut waiting = None;
            let mut progress = false;
            for at in 0..moves.len() {
                let (From::Reg(from), Rm::Reg(to)) = (moves[at].from, moves[at].to) else {
                    continue;
                };
                if from == to {
                    self.widen_in_place(&moves[at]);
                    moves[at].to = Rm::Mem(Spot::at(RSP, 0));
                    continue;
                }
                let blocked = moves.iter().enumerate().any(|(other, it)| {
                    other != at && it.from == From::Reg(to) && matches!(it.to, Rm::Reg(_))
                });
                if blocked {
                    waiting = Some((from, to));
                    continue;
                }
                let Move { ty, extend, .. } = moves[at];
                if to >= VECTOR {
                    self.move_vector(ty, to, from);
                } else if extend != Extend::None && ty.bytes() < 4 {
                    self.widen(to, Rm::Reg(from), ty, extend == Extend::Sign);
                } else {
                    let size = if ty == Type::I64 { 8 } else { 4 };
                    self.s.asm.sized(size, 0x8b, to, Rm::Reg(from), 0);
                }
                moves[at].to = Rm::Mem(Spot::at(RSP, 0));
                progress = true;
            }
            if progress {
                continue;
            }
            let Some((from, to)) = waiting else { break };
            if to >= VECTOR {
                let wide = moves.iter().map(|it| it.ty).max_by_key(|it| it.bytes());
                self.swap_vectors(wide.unwrap_or(Type::V128), from, to);
            } else {
                self.s.asm.sized(8, 0x87, from, Rm::Reg(to), 0);
            }
            for it in &mut moves {
                if !matches!(it.to, Rm::Reg(_)) {
                    continue;
                }
                if it.from == From::Reg(from) {
                    it.from = From::Reg(to);
                } else if it.from == From::Reg(to) {
                    it.from = From::Reg(from);
                }
            }
        }
        for it in &moves {
            let Rm::Reg(to) = it.to else { continue };
            match it.from {
                From::Reg(_) => {}
                From::Mem(from) if to >= VECTOR => {
                    self.restore_vector(it.ty, to, from);
                }
                From::Mem(from) if it.extend != Extend::None && it.ty.bytes() < 4 => {
                    self.widen(to, Rm::Mem(from), it.ty, it.extend == Extend::Sign);
                }
                From::Mem(from) => {
                    let size = if it.ty == Type::I64 { 8 } else { 4 };
                    self.load_small(size, to, Rm::Mem(from));
                }
                From::Bits(bits) if to >= VECTOR => self.vector_bits(it.ty, to, bits),
                From::Bits(bits) => self.move_bits(to, widened(bits, it.ty, it.extend)),
                From::Address(from) => self.lea(to, from),
            }
        }
        moves.clear();
        self.s.moves = moves;
    }

    fn widen_in_place(&mut self, it: &Move) {
        if let Rm::Reg(to) = it.to
            && it.extend != Extend::None
            && it.ty.bytes() < 4
        {
            self.widen(to, Rm::Reg(to), it.ty, it.extend == Extend::Sign);
        }
    }
}

fn widened(bits: u64, ty: Type, extend: Extend) -> u64 {
    let unused = 64 - ty.bytes().min(8) * 8;
    match extend {
        Extend::Sign => ((bits << unused) as i64 >> unused) as u64 & 0xffff_ffff,
        _ => bits << unused >> unused,
    }
}
