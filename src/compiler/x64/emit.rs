use super::call::{Abi, ArgPlace, Layout, Move, X64Rules};
use super::encode::*;
use super::features::{self, *};
use super::{Assembler, Cond, Label, Place as Bound};
use crate::compiler::low::{self, *};
use crate::compiler::object::{Os, RelocKind, SymbolId};
use crate::compiler::regalloc::{Allocator, FLAGS, NONE, Place, Selection};

pub const RAX: u8 = 0;
pub const RCX: u8 = 1;
pub const RDX: u8 = 2;
pub const RBX: u8 = 3;
pub const RSP: u8 = 4;
pub const RBP: u8 = 5;
pub const RSI: u8 = 6;
pub const RDI: u8 = 7;
pub const R11: u8 = 11;
pub const VECTOR: u8 = 32;

const PIECES: SymbolId = 0xffff_fe00;
const HELPERS: SymbolId = 0xffff_ff00;

#[derive(Debug, Default)]
pub struct Scratch {
    pub(super) asm: Assembler,
    pub(super) selection: Selection,
    pub(super) alloc: Allocator,
    pub(super) layouts: Vec<Layout>,
    pub(super) places: Vec<ArgPlace>,
    pub(super) moves: Vec<Move>,
    pub(super) labels: Vec<Label>,
    pub(super) uses: Vec<u8>,
    defs: Vec<u8>,
    defined_at: Vec<u32>,
    spills: Vec<i32>,
    slots: Vec<i32>,
    literals: Vec<u8>,
    tables: Vec<Table>,
    positions: Vec<(Label, u32)>,
}

#[derive(Clone, Copy, Debug)]
struct Table {
    label: Label,
    cases: low::List,
    otherwise: BlockId,
    least: u64,
    count: u32,
    mask: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flags {
    One(Cond),
    Both(Cond, Cond),
    Either(Cond, Cond),
}

#[derive(Debug, Default)]
pub struct Frame {
    pub pushes: Vec<u8>,
    pub vectors: Vec<(u8, i32)>,
    pub size: u32,
    pub base: u8,
    pub bias: i32,
    pub aligned: Option<Aligned>,
}

#[derive(Clone, Copy, Debug)]
pub struct Aligned {
    pub cell: i32,
    pub region: i32,
    pub align: u32,
}

pub struct Emitter<'a> {
    pub function: &'a Function,
    pub os: Os,
    pub features: Features,
    pub avx: bool,
    pub s: &'a mut Scratch,
    pub abi: Abi,
    pub frame: Frame,
    pub first: u8,
    pub second: u8,
    pub flags: Flags,
    pub next: BlockId,
    pub kept: Option<Reg>,
    pub literal_align: u32,
    pub error: Option<String>,
}

pub fn compile(
    function: &Function,
    target: &low::Target,
    scratch: &mut Scratch,
) -> Result<Compiled, String> {
    let signature = &function.signatures[function.signature as usize];
    let abi = Abi::of(signature.convention, target.os);
    let features = features::expand(Features(function.features.0 | target.features.0));
    let windows = target.os == Os::Windows;
    scratch.layouts.clear();
    scratch.places.clear();
    for signature in &function.signatures {
        let layout = Layout::new(signature, target.os, &mut scratch.places)?;
        scratch.layouts.push(layout);
    }
    scratch.literals.clear();
    scratch.tables.clear();
    scratch.positions.clear();
    scratch.alloc.arrange(function, windows);
    let kept = signature
        .params
        .iter()
        .position(|it| it.pass == Pass::ResultAddress && signature.convention != Convention::Rust)
        .map(|at| function.params[at]);
    let mut emitter = Emitter {
        function,
        os: target.os,
        features,
        avx: features.has(AVX),
        s: scratch,
        abi,
        frame: Frame::default(),
        first: VECTOR + if windows { 5 } else { 15 },
        second: VECTOR + if windows { 4 } else { 14 },
        flags: Flags::One(Cond::Overflow),
        next: 0,
        kept,
        literal_align: 1,
        error: None,
    };
    emitter.select();
    let Scratch {
        alloc,
        selection,
        layouts,
        places,
        ..
    } = &mut *emitter.s;
    let rules = X64Rules::new(target.os, abi, features, layouts, places);
    alloc.allocate(function, selection, &rules, kept);
    emitter.lay_out_frame();
    emitter.prologue();
    emitter.blocks();
    emitter.finish()
}

impl Emitter<'_> {
    fn select(&mut self) {
        let function = self.function;
        let Scratch {
            selection,
            alloc,
            uses,
            defs,
            defined_at,
            ..
        } = &mut *self.s;
        selection.reset(function);
        for counts in [&mut *uses, &mut *defs] {
            counts.clear();
            counts.resize(function.regs.len(), 0);
        }
        defined_at.clear();
        defined_at.resize(function.regs.len(), NONE);
        for &reg in &function.params {
            defs[reg as usize] += 1;
        }
        let mut count = |reg: Reg| {
            let uses = &mut uses[reg as usize];
            *uses = uses.saturating_add(1);
        };
        for &id in &alloc.order {
            let block = &function.blocks[id as usize];
            for inst in &function.insts[block.range()] {
                function.uses(inst, &mut count);
                function.defs(inst, |reg| {
                    let defs = &mut defs[reg as usize];
                    *defs = defs.saturating_add(1);
                });
            }
            function.end_uses(&block.terminator, &mut count);
        }

        for &id in &alloc.order {
            let block = &function.blocks[id as usize];
            let start = block.insts.start;
            let mut last_write = NONE;
            let unchanged = |reg: Reg, since: u32, defined_at: &[u32]| {
                let defined = defined_at[reg as usize];
                defined == NONE || defined <= since || !block.insts.contains(&defined)
            };
            let producer = |value: Value, defined_at: &[u32]| {
                let Value::Reg(reg) = value else { return None };
                let at = defined_at[reg as usize];
                let single = uses[reg as usize] == 1 && defs[reg as usize] == 1;
                (single && at != NONE && block.insts.contains(&at)).then_some((reg, at))
            };
            let load = |value: Value, wide: bool, last_write: u32, defined_at: &[u32]| {
                let (reg, at) = producer(value, defined_at)?;
                let Inst::Load {
                    ref addr,
                    volatile: false,
                    ..
                } = function.insts[at as usize]
                else {
                    return None;
                };
                let ty = function.regs[reg as usize];
                let mut fits = !wide || matches!(ty, Type::I32 | Type::I64 | Type::F32 | Type::F64);
                fits &= last_write == NONE || last_write < at;
                addr.regs(|reg| fits &= unchanged(reg, at, defined_at));
                fits.then_some((reg, at))
            };
            let compare = |test: Reg, last_write: u32, defined_at: &[u32], producers: &[u32]| {
                let (reg, at) = producer(Value::Reg(test), defined_at)?;
                let Inst::Compare { left, right, .. } = function.insts[at as usize] else {
                    return None;
                };
                let mut fits = true;
                for value in [left, right] {
                    let Value::Reg(reg) = value else { continue };
                    match producers[reg as usize] {
                        NONE => fits &= unchanged(reg, at, defined_at),
                        from => {
                            fits &= last_write == NONE || last_write < from;
                            function.uses(&function.insts[from as usize], |reg| {
                                fits &= unchanged(reg, from, defined_at);
                            });
                        }
                    }
                }
                fits.then_some((reg, at))
            };
            for index in start..block.insts.end {
                let inst = &function.insts[index as usize];
                let found = match *inst {
                    Inst::Binary {
                        op:
                            Binary::Add
                            | Binary::Mul
                            | Binary::And
                            | Binary::Or
                            | Binary::Xor
                            | Binary::FloatAdd
                            | Binary::FloatMul,
                        left,
                        right,
                        ..
                    } => load(right, true, last_write, defined_at)
                        .or_else(|| load(left, true, last_write, defined_at)),
                    Inst::Binary {
                        op: Binary::Sub | Binary::FloatSub | Binary::FloatDiv,
                        right,
                        ..
                    } => load(right, true, last_write, defined_at),
                    Inst::Compare {
                        ty, left, right, ..
                    } if ty != Type::F16 => load(right, false, last_write, defined_at)
                        .or_else(|| load(left, false, last_write, defined_at)),
                    Inst::Convert {
                        op: Convert::ZeroExtend | Convert::SignExtend,
                        value,
                        ..
                    } => load(Value::Reg(value), false, last_write, defined_at),
                    Inst::Select { test, .. } => {
                        compare(test, last_write, defined_at, &selection.producer)
                    }
                    _ => None,
                };
                if let Some((reg, at)) = found {
                    selection.producer[reg as usize] = at;
                    selection.skip[at as usize] = true;
                }
                if !inst.is_pure() && !matches!(inst, Inst::Position(_)) {
                    last_write = index;
                }
                function.defs(inst, |reg| defined_at[reg as usize] = index);
            }
            let found = match block.terminator {
                Terminator::Branch {
                    ty, left, right, ..
                } if ty != Type::F16 => load(right, false, last_write, defined_at)
                    .or_else(|| load(left, false, last_write, defined_at)),
                Terminator::Test { value, .. } => {
                    if let Some((reg, at)) = producer(Value::Reg(value), defined_at)
                        && let Inst::Overflow { flag, .. }
                        | Inst::Exchange { done: flag, .. }
                        | Inst::ExchangeWide { done: flag, .. } = function.insts[at as usize]
                        && flag == reg
                        && function.insts[at as usize + 1..block.range().end]
                            .iter()
                            .all(|it| matches!(it, Inst::Position(_)))
                    {
                        selection.producer[reg as usize] = FLAGS;
                    }
                    compare(value, last_write, defined_at, &selection.producer)
                }
                _ => None,
            };
            if let Some((reg, at)) = found {
                selection.producer[reg as usize] = at;
                selection.skip[at as usize] = true;
            }
        }
    }

    fn lay_out_frame(&mut self) {
        let function = self.function;
        let used = self.s.alloc.used & self.abi.saved;
        let mut calls = false;
        let mut outgoing = 0;
        for &id in &self.s.alloc.order {
            for at in function.blocks[id as usize].range() {
                let inst = &function.insts[at];
                let area = match *inst {
                    Inst::Call { signature, .. } => Some(self.s.layouts[signature as usize].stack),
                    Inst::Asm(id) => (!function.asms[id as usize].options.no_stack).then_some(0),
                    _ if self.s.selection.skip[at] => None,
                    _ => super::call::calls_helper(function, inst, self.features)
                        .then_some(if self.os == Os::Windows { 32 } else { 0 }),
                };
                if let Some(area) = area {
                    calls = true;
                    outgoing = outgoing.max(area);
                }
            }
        }
        self.frame.pushes = (0..16).filter(|it| used >> it & 1 != 0).collect();
        let scratches = 1 << self.first | 1 << self.second;
        let vectors = used | scratches & self.abi.saved;

        let mut at = outgoing as u64;
        self.s.spills.clear();
        for &size in &self.s.alloc.spills {
            at = at.next_multiple_of(size.min(16) as u64);
            self.s.spills.push(at as i32);
            at += size as u64;
        }
        let mut order: Vec<usize> = (0..function.slots.len()).collect();
        order.sort_by_key(|&it| function.slots[it].size);
        self.s.slots.clear();
        self.s.slots.resize(function.slots.len(), 0);
        let mut region = 0;
        let mut most = 16;
        for slot in order {
            let Slot { size, align } = function.slots[slot];
            let end = if align > 16 {
                most = most.max(align);
                &mut region
            } else {
                &mut at
            };
            *end = end.next_multiple_of(align as u64);
            self.s.slots[slot] = *end as i32;
            *end += size as u64;
        }
        for register in VECTOR..VECTOR + 16 {
            if vectors >> register & 1 != 0 {
                at = at.next_multiple_of(16);
                self.frame.vectors.push((register, at as i32));
                at += 16;
            }
        }
        if most > 16 {
            at = at.next_multiple_of(16);
            self.frame.aligned = Some(Aligned {
                cell: at as i32,
                region: at as i32 + 16,
                align: most,
            });
            at += region + most as u64;
        }
        if at > 0x7fff_0000 {
            self.fail("the stack frame of this function is larger than 2 GB".to_string());
            at = 0;
        }
        let pushed = self.frame.pushes.len() as u32 * 8 + 8;
        self.frame.base = RSP;
        if at != 0 || calls {
            self.frame.size = (at as u32 + pushed).next_multiple_of(16) - pushed;
        }
    }

    fn prologue(&mut self) {
        for at in 0..self.frame.pushes.len() {
            let register = self.frame.pushes[at];
            if register >= 8 {
                self.s.asm.bytes.push(0x41);
            }
            self.s.asm.bytes.push(0x50 | register & 7);
        }
        let size = self.frame.size;
        if size >= 4096 {
            self.probe(size);
        } else if size > 0 {
            self.add_sp(-(size as i32));
        }
        for at in 0..self.frame.vectors.len() {
            let (register, offset) = self.frame.vectors[at];
            let to = self.local(offset);
            self.store_vector(Type::V128, register, to);
        }
        if let Some(aligned) = self.frame.aligned {
            let start = self.local(aligned.region + aligned.align as i32 - 16);
            self.lea(R11, start);
            self.arithmetic_bits(8, 4, Rm::Reg(R11), -(aligned.align as i32));
            let cell = self.local(aligned.cell);
            self.s.asm.sized(8, 0x89, R11, Rm::Mem(cell), 0);
        }
        self.receive();
    }

    pub fn add_sp(&mut self, amount: i32) {
        if amount == 128 {
            self.arithmetic_bits(8, 5, Rm::Reg(RSP), -128);
        } else if amount < 0 && amount != -128 {
            self.arithmetic_bits(8, 5, Rm::Reg(RSP), -amount);
        } else {
            self.arithmetic_bits(8, 0, Rm::Reg(RSP), amount);
        }
    }

    fn probe(&mut self, size: u32) {
        if self.os == Os::Windows {
            self.move_bits(RAX, size as u64);
            let probe = self.helper(Helper::ProbeStack);
            self.s.asm.call(probe);
            self.s.asm.sized(8, 0x29, RAX, Rm::Reg(RSP), 0);
            return;
        }
        let top = Rm::Mem(Spot::at(RSP, 0));
        let pages = size / 4096;
        let again = self.s.asm.label();
        if pages > 8 {
            self.move_bits(R11, pages as u64);
            self.s.asm.bind(again);
        }
        for _ in 0..if pages > 8 { 1 } else { pages } {
            self.add_sp(-4096);
            self.s.asm.sized(8, 0xc7, 0, top, 4);
            self.s.asm.bytes.extend_from_slice(&[0; 4]);
        }
        if pages > 8 {
            self.arithmetic_bits(4, 5, Rm::Reg(R11), 1);
            self.jump_if(Cond::NotEqual, again);
        }
        if !size.is_multiple_of(4096) {
            self.add_sp(-((size % 4096) as i32));
        }
    }

    pub fn epilogue(&mut self) {
        for at in 0..self.frame.vectors.len() {
            let (register, offset) = self.frame.vectors[at];
            let from = self.local(offset);
            self.load_vector(Type::V128, register, Rm::Mem(from));
        }
        if self.frame.size > 0 {
            self.add_sp(self.frame.size as i32);
        }
        for at in (0..self.frame.pushes.len()).rev() {
            let register = self.frame.pushes[at];
            if register >= 8 {
                self.s.asm.bytes.push(0x41);
            }
            self.s.asm.bytes.push(0x58 | register & 7);
        }
        self.s.asm.bytes.push(0xc3);
    }

    fn blocks(&mut self) {
        let function = self.function;
        self.s.labels.clear();
        for _ in &function.blocks {
            let label = self.s.asm.label();
            self.s.labels.push(label);
        }
        for at in 0..self.s.alloc.order.len() {
            let id = self.s.alloc.order[at];
            self.next = self.s.alloc.order.get(at + 1).copied().unwrap_or(NONE);
            let block = &function.blocks[id as usize];
            self.s.asm.bind(self.s.labels[id as usize]);
            for index in block.range() {
                if !self.s.selection.skip[index] {
                    self.inst(&function.insts[index]);
                }
            }
            self.end(block);
        }
    }

    fn inst(&mut self, inst: &Inst) {
        match *inst {
            Inst::Position(value) => {
                let label = self.s.asm.label();
                self.s.asm.bind(label);
                self.s.positions.push((label, value));
            }
            Inst::Copy { out, value } => self.copy(out, value),
            Inst::Address { out, ref addr } => {
                let to = self.target(out, RAX);
                let from = self.spot(addr, R11);
                self.lea(to, from);
                self.settle(out, to);
            }
            Inst::Import { out, symbol } => {
                let to = self.target(out, RAX);
                let from = self.import(symbol);
                self.s.asm.sized(8, 0x8b, to, from, 0);
                self.settle(out, to);
            }
            Inst::Load { out, ref addr, .. } => self.load(out, addr),
            Inst::Store {
                ty,
                ref addr,
                value,
                ..
            } => self.store(ty, addr, value),
            Inst::CopyMemory {
                ref to,
                ref from,
                size,
                ..
            } => self.copy_memory(to, from, size),
            Inst::FillMemory {
                ref to, byte, size, ..
            } => self.fill_memory(to, byte, size),
            Inst::Unary { op, out, value } => self.unary(op, out, value),
            Inst::Binary {
                op,
                out,
                left,
                right,
            } => self.binary(op, out, left, right),
            Inst::Overflow {
                op,
                out,
                flag,
                left,
                right,
            } => self.overflow(op, out, flag, left, right),
            Inst::AddWide {
                out,
                left,
                right,
                carry,
                overflow,
            } => self.wide([0, 2], out, left, right, [carry, overflow]),
            Inst::SubWide {
                out,
                left,
                right,
                borrow,
                overflow,
            } => self.wide([5, 3], out, left, right, [borrow, overflow]),
            Inst::MulWide {
                out,
                left,
                right,
                signed,
            } => self.mul_wide(out, left, right, signed),
            Inst::Funnel {
                out,
                high,
                low,
                amount,
                left,
            } => self.funnel(out, high, low, amount, left),
            Inst::Compare {
                out,
                ty,
                cond,
                left,
                right,
            } => {
                let flags = self.compare(ty, cond, left, right);
                self.materialize(out, flags);
            }
            Inst::Convert { op, out, value } => self.convert(op, out, value),
            Inst::Select { out, test, yes, no } => self.choose(out, test, yes, no),
            Inst::Call {
                callee,
                signature,
                args,
                results,
                ..
            } => self.call(callee, signature, args, results),
            Inst::MulAdd { out, a, b, c } => self.mul_add(out, a, b, c),
            Inst::AtomicLoad { out, ref addr, .. } => self.load(out, addr),
            Inst::AtomicStore {
                ty,
                ref addr,
                value,
                order,
            } => self.atomic_store(ty, addr, value, order),
            Inst::AtomicUpdate {
                op,
                out,
                ref addr,
                value,
                ..
            } => self.atomic_update(op, out, addr, value),
            Inst::Exchange {
                out,
                done,
                ref addr,
                expected,
                new,
                ..
            } => self.exchange(out, done, addr, expected, new),
            Inst::ExchangeWide {
                out,
                done,
                ref addr,
                expected,
                new,
                ..
            } => self.exchange_wide(out, done, addr, expected, new),
            Inst::Fence {
                order: Order::SeqCst,
                compiler_only: false,
            } => self.fence(),
            Inst::Fence { .. } => {}
            Inst::Breakpoint => self.s.asm.bytes.push(0xcc),
            _ => self.fail(format!("{inst:?} is not supported")),
        }
    }

    fn end(&mut self, block: &Block) {
        match block.terminator {
            Terminator::Jump(to) => self.jump(to),
            Terminator::Test { value, yes, no } => {
                let flags = self.test(value);
                self.fork(flags, yes, no);
            }
            Terminator::Branch {
                ty,
                cond,
                left,
                right,
                yes,
                no,
            } => {
                let flags = self.compare(ty, cond, left, right);
                self.fork(flags, yes, no);
            }
            Terminator::Switch {
                value,
                cases,
                otherwise,
            } => self.switch(value, cases, otherwise),
            Terminator::Return(list) => self.give(list),
            Terminator::Unreachable => self.s.asm.bytes.push(0xcc),
            Terminator::Trap => self.s.asm.bytes.extend_from_slice(&[0x0f, 0x0b]),
            Terminator::Resume => self.fail("resume is not supported".to_string()),
        }
    }

    pub fn label_of(&self, block: BlockId) -> Label {
        self.s.labels[self.s.alloc.forward[block as usize] as usize]
    }

    pub fn jump(&mut self, to: BlockId) {
        if self.s.alloc.forward[to as usize] != self.next {
            let to = self.label_of(to);
            self.s.asm.branch(0xeb, to);
        }
    }

    pub fn jump_if(&mut self, cond: Cond, label: Label) {
        self.s.asm.branch(0x70 | cond as u8, label);
    }

    pub fn fork(&mut self, flags: Flags, yes: BlockId, no: BlockId) {
        let [to_yes, to_no] = [yes, no].map(|it| self.label_of(it));
        if to_yes == to_no {
            return self.jump(yes);
        }
        let last = match flags {
            Flags::One(cond) => cond,
            Flags::Both(first, second) => {
                self.jump_if(first.inverse(), to_no);
                second
            }
            Flags::Either(first, second) => {
                self.jump_if(first, to_yes);
                second
            }
        };
        if self.s.alloc.forward[yes as usize] == self.next {
            self.jump_if(last.inverse(), to_no);
        } else {
            self.jump_if(last, to_yes);
            self.jump(no);
        }
    }

    fn switch(&mut self, value: Reg, list: low::List, otherwise: BlockId) {
        let function = self.function;
        let ty = function.regs[value as usize];
        let mask = u64::MAX >> (64 - ty.bytes() * 8);
        let size = if ty == Type::I64 { 8 } else { 4 };
        let mut cases: Vec<(u64, BlockId)> = function.cases[list.range()]
            .iter()
            .map(|&(case, to)| (case & mask, to))
            .collect();
        cases.sort_by_key(|it| it.0);
        if cases.len() >= 5
            && let [(least, _), .., (most, _)] = cases[..]
            && (most - least) / 4 < cases.len() as u64
        {
            self.extend_into(RAX, Value::Reg(value), ty, false);
            if least != 0 {
                self.arithmetic(size, 5, RAX, least);
            }
            self.arithmetic(size, 7, RAX, most - least);
            let to = self.label_of(otherwise);
            self.jump_if(Cond::Above, to);
            let label = self.s.asm.label();
            self.s.tables.push(Table {
                label,
                cases: list,
                otherwise,
                least,
                count: (most - least) as u32 + 1,
                mask,
            });
            self.s.asm.bytes.extend_from_slice(&[0x4c, 0x8d, 0x1d]);
            let address = super::Address {
                target: super::Target::Label(label),
                addend: -4,
                kind: RelocKind::Relative32,
            };
            self.s.asm.address(address, 4);
            let entry = Spot {
                index: RAX,
                scale: 4,
                ..Spot::at(R11, 0)
            };
            self.s.asm.sized(8, 0x63, RAX, Rm::Mem(entry), 0);
            self.s.asm.sized(8, 0x01, R11, Rm::Reg(RAX), 0);
            self.s.asm.bytes.extend_from_slice(&[0xff, 0xe0]);
            return;
        }
        let register = if ty.bytes() < 4 {
            self.extend_into(RAX, Value::Reg(value), ty, false);
            RAX
        } else {
            self.int(Value::Reg(value), ty, RAX)
        };
        self.search(&cases, register, size, otherwise, false);
    }

    fn search(
        &mut self,
        cases: &[(u64, BlockId)],
        register: u8,
        size: u8,
        otherwise: BlockId,
        inner: bool,
    ) {
        if cases.len() > 4 {
            let (low, high) = cases.split_at(cases.len() / 2);
            let upper = self.s.asm.label();
            self.arithmetic(size, 7, register, high[0].0);
            self.jump_if(Cond::AboveEqual, upper);
            self.search(low, register, size, otherwise, true);
            self.s.asm.bind(upper);
            return self.search(high, register, size, otherwise, inner);
        }
        for &(case, to) in cases {
            self.arithmetic(size, 7, register, case);
            let to = self.label_of(to);
            self.jump_if(Cond::Equal, to);
        }
        if inner {
            let to = self.label_of(otherwise);
            self.s.asm.branch(0xeb, to);
        } else {
            self.jump(otherwise);
        }
    }

    fn finish(self) -> Result<Compiled, String> {
        let function = self.function;
        if !self.s.tables.is_empty() {
            self.s.asm.align(4, Some(0xcc), 3);
        }
        for at in 0..self.s.tables.len() {
            let table = self.s.tables[at];
            self.s.asm.bind(table.label);
            let mut blocks = vec![table.otherwise; table.count as usize];
            for &(case, to) in function.cases[table.cases.range()].iter().rev() {
                blocks[((case & table.mask) - table.least) as usize] = to;
            }
            for block in blocks {
                let to = self.label_of(block);
                self.s.asm.difference(to, table.label, 0, 4);
            }
        }
        if let Some(error) = self.error {
            self.s.asm = Assembler::default();
            return Err(error);
        }
        let code = match self.s.asm.finish() {
            Ok(code) => code,
            Err(error) => {
                self.s.asm = Assembler::default();
                return Err(error.message.to_string());
            }
        };
        let references = code.relocs.iter().map(|reloc| Reference {
            at: reloc.at as u32,
            kind: reloc.kind,
            to: match reloc.symbol {
                symbol if symbol >= HELPERS => {
                    Referent::Helper(Helper::ALL[(symbol - HELPERS) as usize])
                }
                symbol if symbol >= PIECES => Referent::Piece(symbol - PIECES),
                symbol => Referent::Symbol(symbol),
            },
            addend: reloc.addend,
        });
        let mut pieces = vec![Piece {
            kind: PieceKind::Code,
            align: 16,
            references: references.collect(),
            data: code.bytes,
        }];
        if !self.s.literals.is_empty() {
            pieces.push(Piece {
                kind: PieceKind::ReadOnly,
                align: self.literal_align,
                data: self.s.literals.clone(),
                references: Vec::new(),
            });
        }
        let positions = self.s.positions.iter().map(|&(label, value)| {
            let at = match code.labels[label.0 as usize] {
                Bound::At(at) => at,
                _ => 0,
            };
            (at, value)
        });
        Ok(Compiled {
            pieces,
            positions: positions.collect(),
        })
    }

    pub fn fail(&mut self, message: String) {
        self.error.get_or_insert(message);
    }

    pub fn helper(&self, helper: Helper) -> SymbolId {
        HELPERS + helper as u32
    }

    pub fn literal(&mut self, bytes: &[u8]) -> Spot {
        let literals = &mut self.s.literals;
        let size = bytes.len();
        self.literal_align = self.literal_align.max(size as u32);
        let known = literals.chunks_exact(size).position(|it| it == bytes);
        let at = known.map(|it| it * size).unwrap_or_else(|| {
            literals.resize(literals.len().next_multiple_of(size), 0);
            literals.extend_from_slice(bytes);
            literals.len() - size
        });
        Spot::symbol(PIECES + 1, RelocKind::Relative32, at as i32)
    }

    pub fn local(&self, offset: i32) -> Spot {
        Spot::at(self.frame.base, offset - self.frame.bias)
    }

    pub fn spill(&self, spill: u32) -> Spot {
        self.local(self.s.spills[spill as usize])
    }

    pub fn place(&self, reg: Reg) -> Place {
        self.s.alloc.place[reg as usize]
    }

    pub fn slot(&self, slot: SlotId) -> i32 {
        self.s.slots[slot as usize]
    }

    pub fn incoming(&self, offset: u32) -> Spot {
        let pushed = self.frame.pushes.len() as i32 * 8 + 8;
        self.local(self.frame.size as i32 + pushed + offset as i32)
    }

    pub fn import(&self, symbol: SymbolId) -> Rm {
        let kind = if self.os == Os::Windows {
            RelocKind::Relative32
        } else {
            RelocKind::GotLoad32
        };
        Rm::Mem(Spot::symbol(symbol, kind, 0))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::low::harness::compare;
    use crate::compiler::low::random::{Options, Random, program};
    use crate::compiler::object::Arch;
    use std::time::Instant;

    const LEVELS: [(&str, &[&str]); 3] = [
        ("base", &["cmpxchg16b"]),
        (
            "v3",
            &[
                "avx2",
                "bmi1",
                "bmi2",
                "f16c",
                "fma",
                "lzcnt",
                "movbe",
                "popcnt",
                "cmpxchg16b",
            ],
        ),
        (
            "v4",
            &[
                "avx512bw",
                "avx512dq",
                "avx512vl",
                "cmpxchg16b",
                "bmi1",
                "bmi2",
                "lzcnt",
                "popcnt",
            ],
        ),
    ];

    fn fuzz(os: Os, floats: bool) {
        for (level, names) in LEVELS {
            let mut enabled = Features::default();
            for name in names {
                enabled.0 |= features::lookup(name).unwrap().0;
            }
            let target = low::Target {
                arch: Arch::X64,
                os,
                features: enabled,
            };
            let options = Options {
                os,
                size: 40,
                floats,
            };
            let kind = if floats { "floats" } else { "ints" };
            let mut scratch = Scratch::default();
            compare(
                &format!("{os:?}-{kind}-{level}"),
                &target,
                options,
                1000,
                &mut |it| compile(it, &target, &mut scratch),
            );
        }
    }

    #[test]
    #[ignore]
    fn speed() {
        let target = low::Target {
            arch: Arch::X64,
            os: Os::Windows,
            features: CMPXCHG16B,
        };
        for (size, floats) in [(10, false), (100, false), (1000, false), (100, true)] {
            let mut random = Random(7);
            let options = Options {
                os: Os::Windows,
                size,
                floats,
            };
            let mut functions = Vec::new();
            let mut insts = 0;
            while insts < 400_000 {
                let program = program(&mut random, options);
                insts += program
                    .functions
                    .iter()
                    .map(|it| it.insts.len())
                    .sum::<usize>();
                functions.extend(program.functions);
            }
            let mut scratch = Scratch::default();
            let start = Instant::now();
            for _ in 0..5 {
                for function in &functions {
                    let compiled = compile(function, &target, &mut scratch).unwrap();
                    std::hint::black_box(compiled);
                }
            }
            let rate = insts as f64 * 5.0 / start.elapsed().as_secs_f64() / 1e6;
            let count = functions.len();
            println!("{count} functions, {insts} instructions: {rate:.2} million per second");
        }
    }

    #[test]
    #[ignore]
    fn windows_integers() {
        fuzz(Os::Windows, false);
    }

    #[test]
    #[ignore]
    fn windows_floats() {
        fuzz(Os::Windows, true);
    }

    #[test]
    #[ignore]
    fn linux_integers() {
        fuzz(Os::Linux, false);
    }

    #[test]
    #[ignore]
    fn linux_floats() {
        fuzz(Os::Linux, true);
    }
}
