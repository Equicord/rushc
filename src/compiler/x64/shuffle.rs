use super::emit::*;
use super::encode::*;
use super::features::*;
use super::float::*;
use super::vector::*;
use crate::compiler::low::split::{aligned_run, vector_of};
use crate::compiler::low::*;

const ANY: u8 = 0xff;
const NOTHING: u8 = 0x80;

#[derive(Clone, Debug)]
pub struct Shape {
    sources: [u8; 64],
    regs: [Reg; 2],
    single: bool,
    input: usize,
    out: usize,
}

#[derive(Clone, Copy, Debug)]
pub enum Plan {
    Copy,
    Broadcast(usize),
    Parts([u8; 2], Step),
    InLane(Step),
    Halves(u8),
    Quads(u8),
    Permute(usize),
    Bytes,
    Crossing,
}

#[derive(Clone, Copy, Debug)]
pub enum Step {
    Keep,
    Dwords(u8),
    Unpack(Simd, [usize; 2]),
    Align(u8, [usize; 2]),
    Halves(u8, [usize; 2]),
    Blend(u8),
    Words(bool, u8),
    Gather(u8, u8),
    Bytes([u8; 16]),
}

impl Shape {
    pub fn new(function: &Function, lane: Lane, mut regs: [Reg; 2], indices: List) -> Shape {
        let (mut sources, out) = function.sources(lane, regs[0], indices);
        let used = |sources: &[u8; 64], right: bool| {
            sources.iter().any(|&it| it != ANY && (it >= 64) == right)
        };
        if regs[0] == regs[1] || !used(&sources, false) {
            for source in sources.iter_mut().filter(|it| **it != ANY) {
                *source %= 64;
            }
            regs[0] = regs[1];
        }
        Shape {
            sources,
            regs,
            single: !used(&sources, true),
            input: function.regs[regs[0] as usize].bytes() as usize,
            out,
        }
    }

    fn size(&self) -> usize {
        self.input.max(self.out).max(16)
    }
}

fn units<const N: usize>(sources: &[u8]) -> Option<[u8; N]> {
    let size = sources.len() / N;
    let mut units = [ANY; N];
    for (unit, part) in units.iter_mut().zip(sources.chunks_exact(size)) {
        *unit = match aligned_run(part)? {
            ANY => ANY,
            start => start / size as u8,
        };
    }
    Some(units)
}

fn selector(units: &[u8]) -> u8 {
    let parts = units.iter().enumerate();
    parts.fold(0, |all, (at, unit)| match *unit {
        ANY => all,
        unit => all | (unit & 3) << (at * 2),
    })
}

fn repeated(sources: &[u8]) -> Option<[u8; 16]> {
    let mut pattern = [ANY; 16];
    for (at, &source) in sources.iter().enumerate() {
        if source == ANY {
            continue;
        }
        let wanted = source % 16 + source / 64 * 16;
        let place = &mut pattern[at % 16];
        if source as usize % 64 / 16 != at / 16 || *place != ANY && *place != wanted {
            return None;
        }
        *place = wanted;
    }
    Some(pattern)
}

fn step(features: Features, pattern: [u8; 16], size: usize) -> Option<Step> {
    let bytes = size < 64 || features.has(AVX512BW);
    let matches = |wanted: &dyn Fn(usize) -> usize| {
        let mut all = pattern.iter().enumerate();
        all.all(|(at, &it)| it == ANY || it as usize == wanted(at))
    };
    if matches(&|at| at) {
        return Some(Step::Keep);
    }
    let right = |it: u8| it != ANY && it >= 16;
    let single = !pattern.iter().any(|&it| right(it));
    let dwords = units::<4>(&pattern);
    if let Some(dwords) = dwords.filter(|_| single) {
        return Some(Step::Dwords(selector(&dwords)));
    }
    let orders = [[0, 1], [1, 0], [0, 0]];
    let orders = if single { &orders[2..] } else { &orders[..2] };
    for (at, opcode) in [0x60, 0x61, 0x62, 0x6c].into_iter().enumerate() {
        if at < 2 && !bytes {
            continue;
        }
        let unit = 1 << at;
        for &order in orders {
            for high in [0, 8] {
                if matches(&|at| {
                    order[at / unit % 2] * 16 + high + at / unit / 2 * unit + at % unit
                }) {
                    let opcode = opcode + if at == 3 { high / 8 } else { high } as u8;
                    let op = simd(1, 1, opcode);
                    return Some(Step::Unpack(if at == 3 { quad(op) } else { op }, order));
                }
            }
        }
    }
    if features.has(SSSE3) && bytes {
        for &order in orders {
            for amount in 1..16 {
                if matches(&|at| order[(at + amount) / 16] * 16 + (at + amount) % 16) {
                    return Some(Step::Align(amount as u8, order));
                }
            }
        }
    }
    if let Some(dwords) = dwords {
        for order in [[0, 1], [1, 0]] {
            let mut all = dwords.iter().enumerate();
            if all.all(|(at, &it)| it == ANY || it as usize / 4 == order[at / 2]) {
                return Some(Step::Halves(selector(&dwords), order));
            }
        }
    }
    if let Some(words) = units::<8>(&pattern) {
        let mut all = words.iter().enumerate();
        if size < 64
            && features.has(SSE4_1)
            && all.all(|(at, &it)| it == ANY || it as usize % 8 == at)
        {
            let picked = (0..8).filter(|&at| words[at] != ANY && words[at] >= 8);
            return Some(Step::Blend(picked.fold(0, |all, at| all | 1 << at)));
        }
        for high in [false, true] {
            let (moved, kept) = if high { (4..8, 0..4) } else { (0..4, 4..8) };
            if single
                && bytes
                && kept
                    .into_iter()
                    .all(|at| matches!(words[at], ANY) || words[at] as usize == at)
                && moved
                    .clone()
                    .all(|at| words[at] == ANY || moved.contains(&(words[at] as usize)))
            {
                return Some(Step::Words(high, selector(&words[moved])));
            }
        }
    }
    if let Some(dwords) = dwords {
        let mut picked = [0; 4];
        let mut counts = [0, 2];
        let mut order = [ANY; 4];
        for (dword, to) in dwords.into_iter().zip(&mut order) {
            if dword == ANY {
                continue;
            }
            let side = dword as usize / 4;
            let known = side * 2..counts[side];
            let at = known.clone().find(|&at| picked[at] == dword % 4);
            let at = at.unwrap_or(known.end);
            if at == side * 2 + 2 {
                break;
            }
            picked[at] = dword % 4;
            counts[side] = known.end.max(at + 1);
            *to = at as u8;
        }
        if (0..4).all(|at| (dwords[at] == ANY) == (order[at] == ANY)) {
            return Some(Step::Gather(selector(&picked), selector(&order)));
        }
    }
    (features.has(SSSE3) && bytes).then_some(Step::Bytes(pattern))
}

pub fn plan(features: Features, shape: &Shape) -> Option<Plan> {
    let size = shape.size();
    let sources = &shape.sources[..size];
    let mut all = sources.iter().enumerate();
    if all.all(|(at, &it)| it == ANY || it as usize == at) {
        return Some(Plan::Copy);
    }
    let bytes = size < 64 || features.has(AVX512BW);
    if features.has(AVX2) {
        for unit in [8, 4, 2, 1] {
            let mut parts = sources.chunks_exact(unit);
            if (unit >= 4 || bytes) && parts.all(|it| matches!(aligned_run(it), Some(0 | ANY))) {
                return Some(Plan::Broadcast(unit));
            }
        }
    }
    if shape.out <= 16 {
        let mut parts = [ANY; 2];
        let mut pattern = [ANY; 16];
        let mut fits = true;
        for (&source, to) in sources.iter().zip(&mut pattern) {
            if source == ANY {
                continue;
            }
            let part = source / 16;
            match parts.iter().position(|&it| it == part || it == ANY) {
                Some(at) => {
                    parts[at] = part;
                    *to = source % 16 + at as u8 * 16;
                }
                None => fits = false,
            }
        }
        if fits && let Some(step) = step(features, pattern, 16) {
            return Some(Plan::Parts(parts, step));
        }
    }
    if size == 16 || !features.has(if size == 32 { AVX } else { AVX512F }) {
        return None;
    }
    let half = |unit: u8| match unit {
        ANY => 0,
        unit => unit % 4 + unit / 4 * 2,
    };
    if size == 32
        && let Some([low, high]) = units::<2>(sources)
    {
        return Some(Plan::Halves(half(low) | half(high) << 4));
    }
    if !features.has(AVX2) {
        return None;
    }
    if let Some(step) = repeated(sources).and_then(|it| step(features, it, size)) {
        return Some(Plan::InLane(step));
    }
    if shape.single
        && size == 32
        && let Some(quads) = units::<4>(sources)
    {
        return Some(Plan::Quads(selector(&quads)));
    }
    let evex = has_evex(features, size as u32);
    let aligned = |unit: usize| {
        let mut parts = sources.chunks_exact(unit);
        parts.all(|it| aligned_run(it).is_some())
    };
    for unit in [8, 4] {
        if aligned(unit) && (evex || shape.single && unit == 4) {
            return Some(Plan::Permute(unit));
        }
    }
    let mut lanes = sources.iter().enumerate();
    let in_lane = lanes.all(|(at, &it)| it == ANY || it as usize % 64 / 16 == at / 16);
    if in_lane && bytes && shape.single {
        return Some(Plan::Bytes);
    }
    if evex && features.has(AVX512BW) && aligned(2) {
        return Some(Plan::Permute(2));
    }
    if evex && features.has(AVX512VBMI) {
        return Some(Plan::Permute(1));
    }
    if in_lane && bytes {
        return Some(Plan::Bytes);
    }
    (shape.single && size == 32).then_some(Plan::Crossing)
}

impl Emitter<'_> {
    pub fn shuffle_lanes(&mut self, lane: Lane, out: Reg, regs: [Reg; 2], indices: List) {
        let function = self.function;
        let shape = Shape::new(function, lane, regs, indices);
        let Some(plan) = plan(self.features, &shape) else {
            return self.fail(format!("shuffling {lane:?} lanes is not supported"));
        };
        let [first, second] = [self.first, self.second];
        let size = shape.size();
        let ty = vector_of(size as u32);
        let a = self.input(shape.regs[0], THIRD);
        let b = if shape.single {
            a
        } else {
            self.input(shape.regs[1], FOURTH)
        };
        match plan {
            Plan::Copy => return self.settle_vector(out, a),
            Plan::Broadcast(unit) => {
                let op = match unit {
                    1 => simd(1, 2, 0x78),
                    2 => simd(1, 2, 0x79),
                    4 => simd(1, 2, 0x58),
                    _ => quad(simd(1, 2, 0x59)),
                };
                self.apply(op, function.regs[out as usize], first, a);
            }
            Plan::Parts(parts, step) => {
                let mut inputs = [a; 2];
                for ((part, input), to) in parts.into_iter().zip(&mut inputs).zip([first, second]) {
                    if part == ANY {
                        continue;
                    }
                    *input = if part >= 4 { b } else { a };
                    if part % 4 != 0 {
                        let from = vector_of(shape.input as u32);
                        self.part(from, to, *input, part % 4);
                        *input = to;
                    }
                }
                self.shuffle_step(Type::V128, inputs, step);
            }
            Plan::InLane(step) => self.shuffle_step(ty, [a, b], step),
            Plan::Halves(order) => self.join_imm(simd(1, 3, 0x06), ty, first, a, b, order),
            Plan::Quads(order) => {
                let op = Simd {
                    wide: Wide::Always,
                    ..simd(1, 3, 0x00)
                };
                self.apply_imm(op, ty, first, a, order);
            }
            Plan::Permute(unit) => {
                let mut order = [0; 64];
                for (to, part) in order.chunks_exact_mut(unit).zip(shape.sources.chunks(unit)) {
                    if let Some(start) = aligned_run(part).filter(|&it| it != ANY) {
                        let start = start as usize;
                        to[0] = (start % 64 / unit + start / 64 * (size / unit)) as u8;
                    }
                }
                let order = Rm::Mem(self.literal(&order[..size]));
                self.load_vector(ty, first, order);
                let op = match (shape.single, unit) {
                    (true, 4..) => simd(1, 2, 0x36),
                    (true, _) => simd(1, 2, 0x8d),
                    (_, 4..) => simd(1, 2, 0x76),
                    _ => simd(1, 2, 0x75),
                };
                let op = if matches!(unit, 2 | 8) { quad(op) } else { op };
                if shape.single {
                    let op = if unit == 4 { op } else { evex(op) };
                    self.join(op, ty, first, first, a);
                } else {
                    self.join(evex(op), ty, first, a, b);
                }
            }
            Plan::Bytes => {
                let left = self.byte_order(&shape, |_, it| it < 64);
                self.join(SHUFFLE_BYTES, ty, first, a, left);
                if !shape.single {
                    let right = self.byte_order(&shape, |_, it| it >= 64);
                    self.join(SHUFFLE_BYTES, ty, second, b, right);
                    self.join(OR, ty, first, first, second);
                }
            }
            Plan::Crossing => {
                let op = Simd {
                    wide: Wide::Always,
                    ..simd(1, 3, 0x00)
                };
                self.apply_imm(op, ty, second, a, 0x4e);
                let near = self.byte_order(&shape, |at, it| it as usize / 16 == at / 16);
                self.join(SHUFFLE_BYTES, ty, first, a, near);
                let far = self.byte_order(&shape, |at, it| it as usize / 16 != at / 16);
                self.join(SHUFFLE_BYTES, ty, second, second, far);
                self.join(OR, ty, first, first, second);
            }
        }
        self.settle_vector(out, first);
    }

    fn byte_order(&mut self, shape: &Shape, wanted: impl Fn(usize, u8) -> bool) -> Rm {
        let order: [u8; 64] = std::array::from_fn(|at| match shape.sources[at] {
            source if source != ANY && wanted(at, source) => source % 16,
            _ => NOTHING,
        });
        Rm::Mem(self.literal(&order[..shape.size()]))
    }

    fn shuffle_step(&mut self, ty: Type, inputs: [u8; 2], step: Step) {
        let [first, second] = [self.first, self.second];
        let [a, b] = inputs;
        match step {
            Step::Keep => self.move_vector(ty, first, a),
            Step::Dwords(order) => self.apply_imm(SHUFFLE_DWORDS, ty, first, a, order),
            Step::Unpack(op, [x, y]) => self.join(op, ty, first, inputs[x], inputs[y]),
            Step::Align(amount, [low, high]) => {
                let op = simd(1, 3, 0x0f);
                self.join_imm(op, ty, first, inputs[high], inputs[low], amount);
            }
            Step::Halves(order, [x, y]) => {
                self.join_imm(simd(0, 1, 0xc6), ty, first, inputs[x], inputs[y], order);
            }
            Step::Blend(picked) => self.join_imm(simd(1, 3, 0x0e), ty, first, a, b, picked),
            Step::Words(high, order) => {
                let op = simd(if high { 2 } else { 3 }, 1, 0x70);
                self.apply_imm(op, ty, first, a, order);
            }
            Step::Gather(picked, order) => {
                self.join_imm(simd(0, 1, 0xc6), ty, first, a, b, picked);
                self.apply_imm(SHUFFLE_DWORDS, ty, first, first, order);
            }
            Step::Bytes(pattern) => {
                let side = |right: bool| {
                    pattern.map(|it| {
                        if it != ANY && (it >= 16) == right {
                            it % 16
                        } else {
                            NOTHING
                        }
                    })
                };
                if pattern.iter().any(|&it| it != ANY && it >= 16) {
                    let order = self.repeated(ty, side(true));
                    self.join(SHUFFLE_BYTES, ty, second, b, order);
                }
                let order = self.repeated(ty, side(false));
                self.join(SHUFFLE_BYTES, ty, first, a, order);
                if pattern.iter().any(|&it| it != ANY && it >= 16) {
                    self.join(OR, ty, first, first, second);
                }
            }
        }
    }
}
