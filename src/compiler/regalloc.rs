use super::low::*;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

pub const NONE: u32 = u32::MAX;
pub const FLAGS: u32 = u32::MAX - 1;

const MOST_SEGMENTS: u32 = 32;

#[derive(Debug, Default)]
pub struct Selection {
    pub producer: Vec<u32>,
    pub skip: Vec<bool>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Clobbers {
    pub late: u64,
    pub early: u64,
    pub wide: u64,
}

pub trait Rules {
    fn inst(&self, function: &Function, inst: &Inst, hints: &mut [u8]) -> Clobbers;
    fn end(&self, function: &Function, end: &Terminator, hints: &mut [u8]);
    fn entry(&self, function: &Function, hints: &mut [u8]);
    fn choices(&self, ty: Type) -> &[u8];
    fn saved(&self) -> u64;
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Place {
    #[default]
    None,
    Reg(u8),
    Spill(u32),
}

#[derive(Clone, Copy, Debug)]
struct Segment {
    start: u32,
    end: u32,
    next: u32,
}

#[derive(Clone, Copy, Debug)]
struct Busy {
    start: u32,
    end: u32,
    reg: Reg,
}

#[derive(Clone, Debug)]
struct Range {
    first: u32,
    segments: u32,
    forbidden: u64,
    cost: f32,
    length: u32,
    partner: u32,
    open: u32,
    live_at: u32,
    global: u32,
    home: u32,
}

const EMPTY: Range = Range {
    first: NONE,
    segments: 0,
    forbidden: 0,
    cost: 0.0,
    length: 0,
    partner: NONE,
    open: 0,
    live_at: 0,
    global: NONE,
    home: NONE,
};

#[derive(Debug, Default)]
pub struct Allocator {
    pub order: Vec<BlockId>,
    pub place: Vec<Place>,
    pub spills: Vec<u32>,
    pub used: u64,
    pub pads: Vec<bool>,
    pub forward: Vec<BlockId>,
    next: Vec<BlockId>,
    next_start: Vec<u32>,
    stack: Vec<(BlockId, u32)>,
    seen: Vec<bool>,
    ranges: Vec<Range>,
    hints: Vec<u8>,
    segments: Vec<Segment>,
    live: Vec<Reg>,
    bits: Vec<u64>,
    globals: Vec<Reg>,
    depth: Vec<i32>,
    position: Vec<u32>,
    starts: Vec<(u32, Reg)>,
    busy: Vec<Vec<Busy>>,
    base: Vec<usize>,
    free: [BinaryHeap<(Reverse<u32>, u32)>; 4],
}

impl Selection {
    pub fn reset(&mut self, function: &Function) {
        self.producer.clear();
        self.producer.resize(function.regs.len(), NONE);
        self.skip.clear();
        self.skip.resize(function.insts.len(), false);
    }

    pub fn uses(&self, function: &Function, inst: &Inst, visit: &mut dyn FnMut(Reg)) {
        function.uses(inst, |reg| self.follow(function, reg, visit));
    }

    pub fn end_uses(&self, function: &Function, end: &Terminator, visit: &mut dyn FnMut(Reg)) {
        function.end_uses(end, |reg| self.follow(function, reg, visit));
    }

    fn follow(&self, function: &Function, reg: Reg, visit: &mut dyn FnMut(Reg)) {
        match self.producer[reg as usize] {
            NONE => visit(reg),
            FLAGS => {}
            at => self.uses(function, &function.insts[at as usize], visit),
        }
    }
}

impl Allocator {
    pub fn arrange(&mut self, function: &Function, funclets: bool) {
        let count = function.blocks.len();
        self.forward.clear();
        for id in 0..count as BlockId {
            let mut to = id;
            for _ in 0..8 {
                let block = &function.blocks[to as usize];
                let mut insts = function.insts[block.range()].iter();
                match block.terminator {
                    Terminator::Jump(next) if insts.all(|it| matches!(it, Inst::Position(_))) => {
                        to = next;
                    }
                    _ => break,
                }
            }
            self.forward.push(to);
        }
        self.next.clear();
        self.next_start.clear();
        for id in 0..count as BlockId {
            self.next_start.push(self.next.len() as u32);
            function.successors(id, |to| self.next.push(self.forward[to as usize]));
        }
        self.next_start.push(self.next.len() as u32);
        self.seen.clear();
        self.seen.resize(count, false);
        self.pads.clear();
        self.pads.resize(function.pads.len(), false);
        self.order.clear();
        let mut roots = vec![0];
        while let Some(root) = roots.pop() {
            if std::mem::replace(&mut self.seen[root as usize], true) {
                continue;
            }
            self.stack.push((root, self.next_start[root as usize + 1]));
            while let Some((block, at)) = self.stack.last_mut() {
                if *at > self.next_start[*block as usize] {
                    *at -= 1;
                    let to = self.next[*at as usize];
                    if !std::mem::replace(&mut self.seen[to as usize], true) {
                        self.stack.push((to, self.next_start[to as usize + 1]));
                    }
                    continue;
                }
                let block = *block;
                self.stack.pop();
                self.order.push(block);
                if function.pads.is_empty() {
                    continue;
                }
                if !funclets || function.blocks[block as usize].pad.is_none() {
                    for inst in &function.insts[function.blocks[block as usize].range()] {
                        if let Some(pad) = function.unwind(inst) {
                            self.reach(function, pad, &mut roots);
                        }
                    }
                }
                if let Terminator::Resume = function.blocks[block as usize].terminator
                    && let Some(pad) = function.blocks[block as usize].pad
                    && let Some(outer) = function.pads[pad as usize].outer
                {
                    self.reach(function, outer, &mut roots);
                }
            }
        }
        self.order.reverse();
        self.order.sort_by_key(|&id| {
            let block = &function.blocks[id as usize];
            let group = match block.pad {
                None => 0,
                Some(pad) if funclets => pad + 1,
                Some(_) => 1,
            };
            let entry = block.pad.map_or(0, |pad| function.pads[pad as usize].entry);
            (group, id != entry, block.cold)
        });
    }

    fn reach(&mut self, function: &Function, pad: PadId, roots: &mut Vec<BlockId>) {
        if !std::mem::replace(&mut self.pads[pad as usize], true) {
            roots.push(function.pads[pad as usize].entry);
        }
    }

    pub fn allocate(
        &mut self,
        function: &Function,
        selection: &mut Selection,
        rules: &impl Rules,
        kept: Option<Reg>,
    ) {
        self.ranges.clear();
        self.ranges.resize(function.regs.len(), EMPTY);
        self.hints.clear();
        self.hints.resize(function.regs.len(), u8::MAX);
        self.segments.clear();
        self.used = 0;
        self.solve(function, selection, kept);
        self.build(function, selection, rules, kept);
        self.scan(function, rules);
        self.assign_spills(function);
    }

    fn solve(&mut self, function: &Function, selection: &Selection, kept: Option<Reg>) {
        let Allocator {
            ranges, globals, ..
        } = self;
        globals.clear();
        let mut seen = |reg: Reg, block: u32| {
            let range = &mut ranges[reg as usize];
            if range.home == NONE {
                range.home = block;
            } else if range.home != block && range.global == NONE {
                range.global = globals.len() as u32;
                globals.push(reg);
            }
        };
        for &reg in &function.params {
            seen(reg, 0);
        }
        for &id in &self.order {
            let block = &function.blocks[id as usize];
            for at in block.range() {
                if !selection.skip[at] {
                    let inst = &function.insts[at];
                    selection.uses(function, inst, &mut |reg| seen(reg, id));
                    function.defs(inst, |reg| seen(reg, id));
                }
            }
            selection.end_uses(function, &block.terminator, &mut |reg| seen(reg, id));
            if let (Terminator::Return(_), Some(reg)) = (&block.terminator, kept) {
                seen(reg, id);
            }
        }

        let words = self.globals.len().div_ceil(64);
        self.bits.clear();
        self.bits.resize(function.blocks.len() * words * 2, 0);
        if words == 0 {
            return;
        }
        for &id in &self.order {
            let block = &function.blocks[id as usize];
            let start = id as usize * words * 2;
            let (used, defined) = self.bits[start..start + words * 2].split_at_mut(words);
            let ranges = &self.ranges;
            let mut read = |reg: Reg, defined: &[u64]| {
                let global = ranges[reg as usize].global as usize;
                if global != NONE as usize && defined[global / 64] >> (global % 64) & 1 == 0 {
                    used[global / 64] |= 1 << (global % 64);
                }
            };
            for at in block.range() {
                if selection.skip[at] {
                    continue;
                }
                let inst = &function.insts[at];
                selection.uses(function, inst, &mut |reg| read(reg, defined));
                function.defs(inst, |reg| {
                    let global = ranges[reg as usize].global as usize;
                    if global != NONE as usize {
                        defined[global / 64] |= 1 << (global % 64);
                    }
                });
            }
            selection.end_uses(function, &block.terminator, &mut |reg| read(reg, defined));
            if let (Terminator::Return(_), Some(reg)) = (&block.terminator, kept) {
                read(reg, defined);
            }
        }
        loop {
            let mut changed = false;
            for &id in self.order.iter().rev() {
                let start = id as usize * words * 2;
                for at in self.next_start[id as usize]..self.next_start[id as usize + 1] {
                    let from = self.next[at as usize] as usize * words * 2;
                    for word in 0..words {
                        let new = self.bits[from + word] & !self.bits[start + words + word];
                        changed |= new & !self.bits[start + word] != 0;
                        self.bits[start + word] |= new;
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn build(
        &mut self,
        function: &Function,
        selection: &mut Selection,
        rules: &impl Rules,
        kept: Option<Reg>,
    ) {
        self.position.clear();
        self.position.resize(function.blocks.len(), 0);
        self.depth.clear();
        self.depth.resize(self.order.len() + 1, 0);
        for (at, &id) in self.order.iter().enumerate() {
            self.position[id as usize] = at as u32;
        }
        self.seen.fill(false);
        for (at, &id) in self.order.iter().enumerate().rev() {
            for next in self.next_start[id as usize]..self.next_start[id as usize + 1] {
                let to = self.next[next as usize] as usize;
                let header = self.position[to] as usize;
                if header <= at && !std::mem::replace(&mut self.seen[to], true) {
                    self.depth[header] += 1;
                    self.depth[at + 1] -= 1;
                }
            }
        }
        for at in 1..self.depth.len() {
            self.depth[at] += self.depth[at - 1];
        }

        let words = self.globals.len().div_ceil(64);
        let blocks = self.order.iter().map(|&id| &function.blocks[id as usize]);
        let mut index = 1 + blocks.map(|it| it.insts.len() as u32 + 1).sum::<u32>();
        for at in (0..self.order.len()).rev() {
            let id = self.order[at];
            let block = &function.blocks[id as usize];
            let weight = 10f32.powi(self.depth[at].min(6)) * if block.cold { 0.1 } else { 1.0 };
            for next in self.next_start[id as usize]..self.next_start[id as usize + 1] {
                let from = self.next[next as usize] as usize * words * 2;
                for word in 0..words {
                    let mut bits = self.bits[from + word];
                    while bits != 0 {
                        let global = word * 64 + bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        self.open(self.globals[global], index * 2, 0.0);
                    }
                }
            }
            index -= 1;
            rules.end(function, &block.terminator, &mut self.hints);
            selection.end_uses(function, &block.terminator, &mut |reg| {
                self.open(reg, index * 2 + 1, weight);
            });
            if let (Terminator::Return(_), Some(reg)) = (&block.terminator, kept) {
                self.open(reg, index * 2 + 1, weight);
            }
            for at in block.range().rev() {
                index -= 1;
                if selection.skip[at] {
                    continue;
                }
                let inst = &function.insts[at];
                if inst.is_pure() {
                    let mut needed = false;
                    function.defs(inst, |reg| {
                        needed |= self.ranges[reg as usize].open != 0
                            || selection.producer[reg as usize] != NONE;
                    });
                    if !needed {
                        selection.skip[at] = true;
                        continue;
                    }
                }
                function.defs(inst, |reg| {
                    if selection.producer[reg as usize] == NONE {
                        self.define(reg, index * 2 + 1, weight);
                    }
                });
                let clobbers = rules.inst(function, inst, &mut self.hints);
                self.used |= clobbers.late | clobbers.early;
                if clobbers != Clobbers::default() {
                    for &reg in &self.live {
                        let wide = function.regs[reg as usize].bytes() > 16;
                        self.ranges[reg as usize].forbidden |=
                            clobbers.late | clobbers.early | if wide { clobbers.wide } else { 0 };
                    }
                }
                if clobbers.early != 0 {
                    function.defs(inst, |reg| {
                        self.ranges[reg as usize].forbidden |= clobbers.early;
                    });
                }
                selection.uses(function, inst, &mut |reg| {
                    self.open(reg, index * 2 + 1, weight);
                    self.ranges[reg as usize].forbidden |= clobbers.early;
                });
                let pair = match *inst {
                    Inst::Copy {
                        out,
                        value: Value::Reg(value),
                    }
                    | Inst::Binary {
                        out,
                        left: Value::Reg(value),
                        ..
                    }
                    | Inst::Overflow {
                        out,
                        left: Value::Reg(value),
                        ..
                    }
                    | Inst::Select {
                        out,
                        no: Value::Reg(value),
                        ..
                    }
                    | Inst::AddWide {
                        out: [out, _],
                        left: [Value::Reg(value), _],
                        ..
                    }
                    | Inst::SubWide {
                        out: [out, _],
                        left: [Value::Reg(value), _],
                        ..
                    }
                    | Inst::Unary { out, value, .. }
                    | Inst::Convert { out, value, .. }
                    | Inst::MulAdd { out, c: value, .. }
                    | Inst::VectorUnary { out, value, .. }
                    | Inst::VectorBinary {
                        out, left: value, ..
                    }
                    | Inst::Insert {
                        out, vector: value, ..
                    } => Some((out, value)),
                    _ => None,
                };
                if let Some((out, value)) = pair {
                    self.ranges[out as usize].partner = value;
                    if self.ranges[value as usize].partner == NONE {
                        self.ranges[value as usize].partner = out;
                    }
                }
            }
            if at == 0 {
                rules.entry(function, &mut self.hints);
                for &reg in &function.params {
                    self.define(reg, 1, weight);
                }
                index = 0;
            }
            while let Some(&reg) = self.live.last() {
                self.close(reg, index * 2);
            }
        }
    }

    fn open(&mut self, reg: Reg, end: u32, weight: f32) {
        let range = &mut self.ranges[reg as usize];
        range.cost += weight;
        if range.open == 0 {
            range.open = end;
            range.live_at = self.live.len() as u32;
            self.live.push(reg);
        }
    }

    fn define(&mut self, reg: Reg, at: u32, weight: f32) {
        self.open(reg, at + 1, weight);
        self.close(reg, at);
    }

    fn close(&mut self, reg: Reg, start: u32) {
        let range = &mut self.ranges[reg as usize];
        let end = std::mem::take(&mut range.open);
        self.live.swap_remove(range.live_at as usize);
        if let Some(segment) = self.segments.get_mut(range.first as usize)
            && (segment.start <= end || range.segments == MOST_SEGMENTS)
        {
            range.length += segment.start - start;
            segment.start = start;
        } else {
            self.segments.push(Segment {
                start,
                end,
                next: range.first,
            });
            range.first = self.segments.len() as u32 - 1;
            range.segments += 1;
            range.length += end - start;
        }
        let moved = range.live_at;
        if let Some(&other) = self.live.get(moved as usize) {
            self.ranges[other as usize].live_at = moved;
        }
    }

    fn scan(&mut self, function: &Function, rules: &impl Rules) {
        self.busy.resize_with(64, Vec::new);
        self.busy.iter_mut().for_each(Vec::clear);
        self.base.clear();
        self.base.resize(64, 0);
        self.place.clear();
        self.place.resize(function.regs.len(), Place::None);
        self.starts.clear();
        for (reg, range) in self.ranges.iter().enumerate() {
            if range.first != NONE {
                let start = self.segments[range.first as usize].start;
                self.starts.push((start, reg as Reg));
            }
        }
        self.starts.sort_unstable();
        for at in 0..self.starts.len() {
            let (start, reg) = self.starts[at];
            let range = self.ranges[reg as usize].clone();
            let choices = rules.choices(function.regs[reg as usize]);
            let partner = match self.place.get(range.partner as usize) {
                Some(&Place::Reg(register)) => register,
                _ => u8::MAX,
            };
            let mut chosen = None;
            for register in [self.hints[reg as usize], partner] {
                if choices.contains(&register)
                    && range.forbidden >> register & 1 == 0
                    && self.is_free(register, start, range.first)
                {
                    chosen = Some(register);
                    break;
                }
            }
            if chosen.is_none() {
                chosen = choices.iter().copied().find(|&register| {
                    range.forbidden >> register & 1 == 0
                        && self.is_free(register, start, range.first)
                });
            }
            if let Some(register) = chosen {
                let fresh = rules.saved() & !self.used;
                if fresh >> register & 1 != 0 && range.cost <= 2.0 {
                    self.place[reg as usize] = Place::Spill(0);
                    continue;
                }
                self.occupy(register, reg);
                continue;
            }
            let own = range.cost / range.length as f32;
            let mut best = own;
            for &register in choices {
                if range.forbidden >> register & 1 == 0 {
                    let weight = self.rivals(register, range.first);
                    if weight < best {
                        best = weight;
                        chosen = Some(register);
                    }
                }
            }
            let Some(register) = chosen else {
                self.place[reg as usize] = Place::Spill(0);
                continue;
            };
            let mut segment = range.first;
            while let Some(&Segment { start, end, next }) = self.segments.get(segment as usize) {
                let list = &self.busy[register as usize][self.base[register as usize]..];
                match list.iter().find(|it| it.start < end && it.end > start) {
                    Some(&Busy { reg: rival, .. }) => {
                        self.place[rival as usize] = Place::Spill(0);
                        let base = self.base[register as usize];
                        let list = &mut self.busy[register as usize];
                        let mut keep = base;
                        for at in base..list.len() {
                            if list[at].reg != rival {
                                list[keep] = list[at];
                                keep += 1;
                            }
                        }
                        list.truncate(keep);
                    }
                    None => segment = next,
                }
            }
            self.occupy(register, reg);
        }
    }

    fn is_free(&mut self, register: u8, start: u32, mut segment: u32) -> bool {
        let list = &self.busy[register as usize];
        let base = &mut self.base[register as usize];
        while list.get(*base).is_some_and(|it| it.end <= start) {
            *base += 1;
        }
        let mut at = *base;
        while let (Some(own), Some(other)) = (self.segments.get(segment as usize), list.get(at)) {
            if other.end <= own.start {
                at += 1;
            } else if own.end <= other.start {
                segment = own.next;
            } else {
                return false;
            }
        }
        true
    }

    fn rivals(&self, register: u8, mut segment: u32) -> f32 {
        let list = &self.busy[register as usize];
        let mut at = self.base[register as usize];
        let mut weight = 0f32;
        while let (Some(own), Some(other)) = (self.segments.get(segment as usize), list.get(at)) {
            if other.end <= own.start {
                at += 1;
            } else if own.end <= other.start {
                segment = own.next;
            } else {
                let range = &self.ranges[other.reg as usize];
                weight = weight.max(range.cost / range.length as f32);
                at += 1;
            }
        }
        weight
    }

    fn occupy(&mut self, register: u8, reg: Reg) {
        self.place[reg as usize] = Place::Reg(register);
        self.used |= 1 << register;
        let list = &mut self.busy[register as usize];
        let mut segment = self.ranges[reg as usize].first;
        while let Some(&Segment { start, end, next }) = self.segments.get(segment as usize) {
            let mut at = list.len();
            while at > 0 && list[at - 1].start > start {
                at -= 1;
            }
            list.insert(at, Busy { start, end, reg });
            segment = next;
        }
    }

    fn assign_spills(&mut self, function: &Function) {
        self.spills.clear();
        self.free.iter_mut().for_each(BinaryHeap::clear);
        for &(start, reg) in &self.starts {
            let Place::Spill(place) = &mut self.place[reg as usize] else {
                continue;
            };
            let size = function.regs[reg as usize].bytes().max(8);
            let mut segment = self.ranges[reg as usize].first;
            let mut end = 0;
            while let Some(it) = self.segments.get(segment as usize) {
                end = it.end;
                segment = it.next;
            }
            let free = &mut self.free[size.trailing_zeros() as usize - 3];
            *place = match free.peek() {
                Some(&(Reverse(until), slot)) if until <= start => {
                    free.pop();
                    slot
                }
                _ => {
                    self.spills.push(size);
                    self.spills.len() as u32 - 1
                }
            };
            free.push((Reverse(end), *place));
        }
    }
}
