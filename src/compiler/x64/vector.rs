use super::emit::*;
use super::encode::*;
use super::features::*;
use super::float::*;
use super::shuffle;
use crate::compiler::low::split::vector_of;
use crate::compiler::low::*;
use crate::compiler::regalloc::Place;

pub const THIRD: u8 = VECTOR + 3;
pub const FOURTH: u8 = VECTOR + 2;

const EQUAL: u8 = 0;
const LESS: u8 = 1;
const LESS_EQUAL: u8 = 2;
const NOT_EQUAL: u8 = 4;
const NOT_LESS: u8 = 5;
const NOT_LESS_EQUAL: u8 = 6;
const ORDERED: u8 = 7;
const UNORDERED: u8 = 3;

const RIGHT: u8 = 2;
const RIGHT_SIGNED: u8 = 4;
const LEFT: u8 = 6;

pub const SHUFFLE_BYTES: Simd = simd(1, 2, 0x00);
pub const SHUFFLE_DWORDS: Simd = simd(1, 1, 0x70);
const TERNARY: Simd = simd(1, 3, 0x25);
const COMPARE_DWORDS: Simd = simd(1, 1, 0x76);

const BITS: [u8; 16] = [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4];
const REVERSED: [u8; 16] = [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15];

impl From<u8> for Rm {
    fn from(register: u8) -> Rm {
        Rm::Reg(register)
    }
}

pub fn quad(op: Simd) -> Simd {
    Simd {
        wide: Wide::Evex,
        ..op
    }
}

pub fn evex(op: Simd) -> Simd {
    Simd { evex: true, ..op }
}

fn always(op: Simd) -> Simd {
    Simd {
        wide: Wide::Always,
        ..op
    }
}

fn wide_if(wide: bool, op: Simd) -> Simd {
    if wide { quad(op) } else { op }
}

pub fn reaches(features: Features, lane: Lane, bytes: u32) -> bool {
    match bytes {
        0..=16 => true,
        32 => features.has(if lane.is_int() { AVX2 } else { AVX }),
        _ => features.has(if lane.bytes() < 4 { AVX512BW } else { AVX512F }),
    }
}

pub fn has_evex(features: Features, bytes: u32) -> bool {
    features.has(AVX512F) && (bytes == 64 || features.has(AVX512VL))
}

fn by_size(lane: Lane, opcodes: [u8; 4]) -> Simd {
    let size = lane.bytes();
    wide_if(
        size == 8,
        simd(1, 1, opcodes[size.trailing_zeros() as usize]),
    )
}

fn packed(lane: Lane, opcode: u8) -> Simd {
    let wide = lane.bytes() == 8;
    wide_if(wide, simd(wide as u8, 1, opcode))
}

fn single(op: Binary, lane: Lane, bytes: u32, features: Features) -> Option<Simd> {
    Some(match op {
        Binary::Add => by_size(lane, [0xfc, 0xfd, 0xfe, 0xd4]),
        Binary::Sub => by_size(lane, [0xf8, 0xf9, 0xfa, 0xfb]),
        Binary::And => AND,
        Binary::Or => OR,
        Binary::Xor => XOR,
        Binary::Mul => match lane {
            Lane::I16 => simd(1, 1, 0xd5),
            Lane::I32 if features.has(SSE4_1) => simd(1, 2, 0x40),
            Lane::I64 if features.has(AVX512DQ) && has_evex(features, bytes) => {
                evex(quad(simd(1, 2, 0x40)))
            }
            _ => return None,
        },
        Binary::MulHighSigned if lane == Lane::I16 => simd(1, 1, 0xe5),
        Binary::MulHighUnsigned if lane == Lane::I16 => simd(1, 1, 0xe4),
        Binary::FloatAdd => packed(lane, 0x58),
        Binary::FloatSub => packed(lane, 0x5c),
        Binary::FloatMul => packed(lane, 0x59),
        Binary::FloatDiv => packed(lane, 0x5e),
        _ => return None,
    })
}

fn extreme(op: Reduce, lane: Lane, features: Features) -> Option<Simd> {
    let at = match lane {
        Lane::I8 => 0,
        Lane::I16 => 1,
        Lane::I32 => 2,
        _ => return None,
    };
    let (map, opcode) = match op {
        Reduce::MinUnsigned => [(1, 0xda), (2, 0x3a), (2, 0x3b)][at],
        Reduce::MaxUnsigned => [(1, 0xde), (2, 0x3e), (2, 0x3f)][at],
        Reduce::MinSigned => [(2, 0x38), (1, 0xea), (2, 0x39)][at],
        Reduce::MaxSigned => [(2, 0x3c), (1, 0xee), (2, 0x3d)][at],
        _ => return None,
    };
    (map == 1 || features.has(SSE4_1)).then_some(simd(1, map, opcode))
}

fn joins(op: Reduce, lane: Lane, features: Features) -> Option<Simd> {
    let op = match op {
        _ if !lane.is_int() => return None,
        Reduce::Add => Binary::Add,
        Reduce::And => Binary::And,
        Reduce::Or => Binary::Or,
        Reduce::Xor => Binary::Xor,
        Reduce::Mul if lane != Lane::I64 => Binary::Mul,
        _ => return extreme(op, lane, features),
    };
    single(op, lane, 16, features)
}

pub fn native(function: &Function, inst: &Inst, lanes: u32, features: Features) -> bool {
    let float = |lane: Lane| matches!(lane, Lane::F32 | Lane::F64);
    let fits = |lane: Lane| reaches(features, lane, lanes * lane.bytes());
    let fits_like = |like: Lane, lane: Lane| reaches(features, like, lanes * lane.bytes());
    match *inst {
        Inst::VectorUnary { op, lane, .. } => match op {
            Unary::Neg | Unary::Not => fits(lane),
            Unary::FloatNeg | Unary::FloatAbs => fits_like(Lane::F32, lane),
            Unary::Sqrt => float(lane) && fits(lane),
            Unary::Floor | Unary::Ceil | Unary::Truncate | Unary::RoundEven => {
                float(lane) && fits(lane) && features.has(SSE4_1)
            }
            _ => fits_like(Lane::I8, lane) && features.has(SSSE3),
        },
        Inst::VectorBinary { op, lane, .. } => match op {
            Binary::DivSigned | Binary::DivUnsigned | Binary::RemSigned | Binary::RemUnsigned => {
                false
            }
            Binary::MulHighSigned | Binary::MulHighUnsigned => {
                let wide = op == Binary::MulHighUnsigned || features.has(SSE4_1);
                fits(lane) && (lane == Lane::I16 || lane == Lane::I32 && wide)
            }
            Binary::Shl | Binary::ShrSigned | Binary::ShrUnsigned if lane == Lane::I16 => {
                features.has(AVX512BW) && has_evex(features, lanes * 2)
            }
            Binary::Shl
            | Binary::ShrSigned
            | Binary::ShrUnsigned
            | Binary::RotateLeft
            | Binary::RotateRight => lane.bytes() >= 4 && features.has(AVX2) && fits(lane),
            Binary::CopySign => fits_like(Lane::F32, lane),
            _ => fits(lane) && lane != Lane::F16,
        },
        Inst::VectorShift {
            op, lane, amount, ..
        } => {
            let spread = op == Binary::ShrSigned && lane == Lane::I64;
            fits(lane)
                && match amount {
                    Value::Bits(_) => true,
                    Value::Reg(_) => {
                        lane != Lane::I8 && (!spread || has_evex(features, lanes * lane.bytes()))
                    }
                }
        }
        Inst::VectorMulAdd { lane, .. } => float(lane) && fits(lane) && features.has(FMA),
        Inst::VectorSaturating { op, lane, .. } => {
            lane.bytes() <= 2
                && fits(lane)
                && !matches!(op, Overflow::MulSigned | Overflow::MulUnsigned)
        }
        Inst::VectorCompare { cond, lane, .. } => {
            let equal = matches!(cond, Cond::Eq | Cond::Ne);
            fits(lane) && lane != Lane::F16 && (lane != Lane::I64 || equal || features.has(SSE4_2))
        }
        Inst::VectorConvert { op, from, to, .. } => converts(features, op, from, to, lanes),
        Inst::Shuffle {
            lane,
            left,
            right,
            indices,
            ..
        } => {
            let shape = shuffle::Shape::new(function, lane, [left, right], indices);
            shuffle::plan(features, &shape).is_some()
        }
        Inst::Reduce { op, lane, .. } => joins(op, lane, features).is_some(),
        _ => true,
    }
}

fn converts(features: Features, op: Convert, from: Lane, to: Lane, lanes: u32) -> bool {
    let bytes = lanes * from.bytes().max(to.bytes());
    let ints = reaches(features, Lane::I32, bytes);
    let quads = features.has(AVX512DQ) && has_evex(features, bytes);
    match op {
        Convert::Bits => true,
        _ if from == to => true,
        Convert::FloatToFloat if from == Lane::F16 || to == Lane::F16 => {
            let other = if from == Lane::F16 { to } else { from };
            other == Lane::F32 && features.has(F16C) && reaches(features, Lane::F32, bytes)
        }
        _ if from == Lane::F16 || to == Lane::F16 => false,
        Convert::FloatToFloat => reaches(features, Lane::F32, bytes),
        Convert::Truncate | Convert::ZeroExtend | Convert::SignExtend => {
            let words = from.bytes().max(to.bytes()) == 2;
            ints && (bytes < 64 || !words || features.has(AVX512BW))
        }
        _ if from == Lane::I64 || to == Lane::I64 => quads,
        Convert::FloatToUnsigned | Convert::FloatToUnsignedUnchecked
            if from == Lane::F64 && to == Lane::I32 =>
        {
            ints && features.has(SSE4_1)
        }
        _ => ints,
    }
}

pub fn needs_temporaries(function: &Function, inst: &Inst, features: Features) -> bool {
    match *inst {
        Inst::VectorUnary { op, .. } => matches!(
            op,
            Unary::SwapBytes
                | Unary::ReverseBits
                | Unary::CountOnes
                | Unary::LeadingZeros
                | Unary::TrailingZeros
        ),
        Inst::VectorBinary { op, lane, out, .. } => {
            let bytes = function.regs[out as usize].bytes();
            op != Binary::CopySign && single(op, lane, bytes, features).is_none()
        }
        Inst::VectorShift { amount, .. } => matches!(amount, Value::Reg(_)),
        Inst::Insert { .. }
        | Inst::VectorCompare { .. }
        | Inst::VectorSelect { .. }
        | Inst::VectorConvert { .. }
        | Inst::VectorMulAdd { .. }
        | Inst::Shuffle { .. } => true,
        _ => false,
    }
}

impl Emitter<'_> {
    pub fn apply(&mut self, op: Simd, ty: Type, to: u8, from: impl Into<Rm>) {
        self.simd(op, ty, to, from.into(), 0);
    }

    pub fn apply_imm(&mut self, op: Simd, ty: Type, to: u8, from: impl Into<Rm>, imm: u8) {
        self.simd(op, ty, to, from.into(), 1);
        self.s.asm.bytes.push(imm);
    }

    pub fn join(&mut self, op: Simd, ty: Type, to: u8, left: u8, right: impl Into<Rm>) {
        let op = match op {
            AND | AND_NOT | OR | XOR if ty == Type::V512 => {
                let opcode = [0xdb, 0xdf, 0xeb, 0xef][op.opcode as usize - 0x54];
                simd(1, 1, opcode)
            }
            _ => op,
        };
        self.simd3(op, ty, to, left, right.into(), 0);
    }

    pub fn join_imm(
        &mut self,
        op: Simd,
        ty: Type,
        to: u8,
        left: u8,
        right: impl Into<Rm>,
        imm: u8,
    ) {
        self.simd3(op, ty, to, left, right.into(), 1);
        self.s.asm.bytes.push(imm);
    }

    pub fn repeated(&mut self, ty: Type, bytes: [u8; 16]) -> Rm {
        let all = [bytes; 4];
        let size = ty.bytes().max(16) as usize;
        Rm::Mem(self.literal(&all.as_flattened()[..size]))
    }

    fn lanes(&mut self, ty: Type, lane: Lane, bits: u64) -> Rm {
        self.pattern(ty, lane.ty(), bits)
    }

    fn ones(&mut self, ty: Type, to: u8) {
        if ty == Type::V512 {
            self.join_imm(TERNARY, ty, to, to, to, 0xff);
        } else {
            self.join(COMPARE_DWORDS, ty, to, to, to);
        }
    }

    pub fn input(&mut self, reg: Reg, scratch: u8) -> u8 {
        self.vector(Value::Reg(reg), self.function.regs[reg as usize], scratch)
    }

    pub fn part(&mut self, ty: Type, to: u8, from: u8, index: u8) {
        if index == 0 {
            return self.move_vector(Type::V128, to, from);
        }
        self.apply_imm(simd(1, 3, 0x19), ty, from, to, index);
    }

    fn upper_half(&mut self, ty: Type, to: u8, from: u8) {
        if ty == Type::V512 {
            self.apply_imm(always(simd(1, 3, 0x1b)), ty, from, to, 1);
        } else {
            self.part(ty, to, from, 1);
        }
    }

    fn shift_imm(&mut self, ty: Type, lane: Lane, digit: u8, to: u8, from: u8, amount: u8) {
        let mut op = by_size(lane, [0x71, 0x71, 0x72, 0x73]);
        if digit == RIGHT_SIGNED && lane == Lane::I64 {
            op = evex(quad(simd(1, 1, 0x72)));
        }
        self.shift_group(op, ty, digit, to, from, amount);
    }

    fn shift_group(&mut self, op: Simd, ty: Type, digit: u8, to: u8, from: u8, imm: u8) {
        if self.avx {
            let length = ty.bytes().max(16) as u8;
            let from = Rm::Reg(from & 31);
            self.s.asm.vex(op, length, digit, Some(to & 31), from, 1);
        } else {
            self.move_vector(ty, to, from);
            self.legacy(op, digit, Rm::Reg(to & 31), 1);
        }
        self.s.asm.bytes.push(imm);
    }

    fn shift_lanes(&mut self, op: Binary, ty: Type, lane: Lane, to: u8, from: u8, amount: u8) {
        let width = lane.bytes() as u8 * 8;
        let digit = match op {
            Binary::Shl => LEFT,
            Binary::ShrUnsigned => RIGHT,
            Binary::ShrSigned => RIGHT_SIGNED,
            _ => {
                let left = match op {
                    Binary::RotateLeft => amount,
                    _ => (width - amount) % width,
                };
                if left == 0 {
                    return self.move_vector(ty, to, from);
                }
                if width >= 32 && has_evex(self.features, ty.bytes()) {
                    let op = evex(wide_if(width == 64, simd(1, 1, 0x72)));
                    return self.shift_group(op, ty, 1, to, from, left);
                }
                let other = self.second;
                self.shift_lanes(Binary::Shl, ty, lane, other, from, left);
                self.shift_lanes(Binary::ShrUnsigned, ty, lane, to, from, width - left);
                return self.join(OR, ty, to, to, other);
            }
        };
        let long = lane == Lane::I64 && !has_evex(self.features, ty.bytes());
        let spread = digit == RIGHT_SIGNED && (lane == Lane::I8 || long);
        let shifted = if spread { RIGHT } else { digit };
        self.shift_imm(ty, lane, shifted, to, from, amount);
        if lane == Lane::I8 {
            let kept = if op == Binary::Shl {
                0xff << amount & 0xff
            } else {
                0xff >> amount
            };
            let kept = self.lanes(ty, lane, kept);
            self.join(AND, ty, to, to, kept);
        }
        if spread {
            let sign = self.lanes(ty, lane, 1 << (width - 1 - amount));
            self.join(XOR, ty, to, to, sign);
            self.join(by_size(lane, [0xf8, 0xf9, 0xfa, 0xfb]), ty, to, to, sign);
        }
    }

    fn compare_floats(&mut self, ty: Type, lane: Lane, to: u8, left: u8, right: Rm, imm: u8) {
        let op = packed(lane, 0xc2);
        if ty == Type::V512 {
            self.join_imm(op, ty, 1, left, right, imm);
            return self.spread_mask(lane, to);
        }
        self.join_imm(op, ty, to, left, right, imm);
    }

    fn spread_mask(&mut self, lane: Lane, to: u8) {
        let ty = Type::V512;
        if lane.bytes() < 4 {
            let op = evex(wide_if(lane.bytes() == 2, simd(2, 2, 0x28)));
            return self.apply(op, ty, to, 1);
        }
        let op = Simd {
            mask: 1,
            zero: true,
            ..wide_if(lane.bytes() == 8, TERNARY)
        };
        self.join_imm(op, ty, to, to, to, 0xff);
    }

    fn compare_ints(&mut self, cond: Cond, ty: Type, lane: Lane, to: u8, left: u8, right: u8) {
        let unsigned = matches!(
            cond,
            Cond::LtUnsigned | Cond::LeUnsigned | Cond::GtUnsigned | Cond::GeUnsigned
        );
        if ty == Type::V512 {
            let imm = match cond {
                Cond::Eq => EQUAL,
                Cond::Ne => NOT_EQUAL,
                Cond::LtSigned | Cond::LtUnsigned => LESS,
                Cond::LeSigned | Cond::LeUnsigned => LESS_EQUAL,
                Cond::GtSigned | Cond::GtUnsigned => NOT_LESS_EQUAL,
                _ => NOT_LESS,
            };
            let opcode = if lane.bytes() < 4 { 0x3f } else { 0x1f } - unsigned as u8;
            let wide = matches!(lane.bytes(), 2 | 8);
            let op = wide_if(wide, simd(1, 3, opcode));
            self.join_imm(op, ty, 1, left, right, imm);
            return self.spread_mask(lane, to);
        }
        let equal = match lane {
            Lane::I64 => simd(1, 2, 0x29),
            _ => by_size(lane, [0x74, 0x75, 0x76, 0]),
        };
        let greater = match lane {
            Lane::I64 => simd(1, 2, 0x37),
            _ => by_size(lane, [0x64, 0x65, 0x66, 0]),
        };
        let (limit, swapped, inverted) = match cond {
            Cond::Eq | Cond::Ne => {
                if lane == Lane::I64 && !self.features.has(SSE4_1) {
                    self.join(COMPARE_DWORDS, ty, to, left, right);
                    self.apply_imm(SHUFFLE_DWORDS, ty, self.second, to, 0xb1);
                    self.join(AND, ty, to, to, self.second);
                } else {
                    self.join(equal, ty, to, left, right);
                }
                if cond == Cond::Ne {
                    self.invert(ty, to);
                }
                return;
            }
            Cond::LtSigned | Cond::LtUnsigned => (Reduce::MaxUnsigned, true, true),
            Cond::GeSigned | Cond::GeUnsigned => (Reduce::MaxUnsigned, true, false),
            Cond::GtSigned | Cond::GtUnsigned => (Reduce::MinUnsigned, false, true),
            _ => (Reduce::MinUnsigned, false, false),
        };
        if unsigned && let Some(op) = extreme(limit, lane, self.features) {
            self.join(op, ty, to, left, right);
            self.join(equal, ty, to, to, left);
            if inverted {
                self.invert(ty, to);
            }
            return;
        }
        let (mut more, mut less) = if swapped {
            (right, left)
        } else {
            (left, right)
        };
        if unsigned {
            let sign = self.lanes(ty, lane, 1 << (lane.bytes() * 8 - 1));
            self.join(XOR, ty, to, more, sign);
            self.join(XOR, ty, self.second, less, sign);
            (more, less) = (to, self.second);
        }
        self.join(greater, ty, to, more, less);
        if !inverted {
            self.invert(ty, to);
        }
    }

    fn invert(&mut self, ty: Type, to: u8) {
        self.ones(ty, self.second);
        self.join(XOR, ty, to, to, self.second);
    }

    fn blend(&mut self, ty: Type, mask: u8, yes: u8, no: u8) {
        if ty == Type::V512 {
            self.join_imm(TERNARY, ty, mask, yes, no, 0xca);
        } else if self.avx && (ty != Type::V256 || self.features.has(AVX2)) {
            self.join_imm(simd(1, 3, 0x4c), ty, mask, no, yes, (mask & 15) << 4);
        } else {
            self.join(XOR, ty, no, no, yes);
            self.join(AND_NOT, ty, mask, mask, no);
            self.join(XOR, ty, mask, mask, yes);
        }
    }

    pub fn vector_inst(&mut self, inst: &Inst) {
        let function = self.function;
        let ty = |reg: Reg| function.regs[reg as usize];
        match *inst {
            Inst::Splat { lane, out, value } => self.splat(lane, out, value),
            Inst::Extract {
                lane,
                out,
                vector,
                index,
            } => self.extract(lane, out, vector, index),
            Inst::Insert {
                lane,
                out,
                vector,
                value,
                index,
            } => self.insert(lane, out, vector, value, index),
            Inst::VectorUnary {
                op,
                lane,
                out,
                value,
            } => self.vector_unary(op, lane, out, value),
            Inst::VectorBinary {
                op,
                lane,
                out,
                left,
                right,
            } => match single(op, lane, ty(out).bytes(), self.features) {
                Some(simd) => {
                    let ordered = matches!(op, Binary::Sub | Binary::FloatSub | Binary::FloatDiv);
                    self.join_single(simd, !ordered, out, left, right);
                }
                None => self.vector_binary(op, lane, out, left, right),
            },
            Inst::VectorShift {
                op,
                lane,
                out,
                value,
                amount,
            } => self.vector_shift(op, lane, out, value, amount),
            Inst::VectorMulAdd { lane, out, a, b, c } => {
                let ty = ty(out);
                let [a, b] = [(a, THIRD), (b, FOURTH)].map(|it| self.input(it.0, it.1));
                self.fetch_vector(self.first, Value::Reg(c), ty);
                let op = simd(1, 2, 0xb8);
                let op = if lane == Lane::F64 { always(op) } else { op };
                self.join(op, ty, self.first, a, b);
                self.settle_vector(out, self.first);
            }
            Inst::VectorSaturating {
                op,
                lane,
                out,
                left,
                right,
            } => {
                let opcode = match op {
                    Overflow::AddSigned => 0xec,
                    Overflow::AddUnsigned => 0xdc,
                    Overflow::SubSigned => 0xe8,
                    _ => 0xd8,
                };
                let commutes = matches!(op, Overflow::AddSigned | Overflow::AddUnsigned);
                let op = simd(1, 1, opcode + (lane == Lane::I16) as u8);
                self.join_single(op, commutes, out, left, right);
            }
            Inst::VectorCompare {
                cond,
                lane,
                out,
                left,
                right,
            } => {
                let ty = ty(out);
                let [mut left, mut right] =
                    [(left, THIRD), (right, FOURTH)].map(|it| self.input(it.0, it.1));
                if lane.is_int() {
                    self.compare_ints(cond, ty, lane, self.first, left, right);
                } else {
                    if matches!(cond, Cond::FloatGt | Cond::FloatGe) {
                        (left, right) = (right, left);
                    }
                    let imm = match cond {
                        Cond::FloatEq => EQUAL,
                        Cond::FloatNe => NOT_EQUAL,
                        Cond::FloatLt | Cond::FloatGt => LESS,
                        _ => LESS_EQUAL,
                    };
                    self.compare_floats(ty, lane, self.first, left, Rm::Reg(right), imm);
                }
                self.settle_vector(out, self.first);
            }
            Inst::VectorSelect {
                out, mask, yes, no, ..
            } => {
                let ty = ty(out);
                let yes = self.input(yes, THIRD);
                self.fetch_vector(self.first, Value::Reg(mask), ty);
                self.fetch_vector(self.second, Value::Reg(no), ty);
                self.blend(ty, self.first, yes, self.second);
                self.settle_vector(out, self.first);
            }
            Inst::VectorConvert {
                op,
                from,
                to,
                out,
                value,
            } => {
                let lanes = function.lanes(inst).unwrap_or(1);
                let input = self.input(value, THIRD);
                let result = self.convert_lanes(op, from, to, lanes, input);
                self.settle_vector(out, result);
            }
            Inst::Shuffle {
                lane,
                out,
                left,
                right,
                indices,
            } => self.shuffle_lanes(lane, out, [left, right], indices),
            Inst::Bitmask { lane, out, value } => self.bitmask(lane, out, value),
            Inst::Reduce {
                op,
                lane,
                out,
                value,
            } => self.reduce(op, lane, out, value),
            _ => self.fail(format!("{inst:?} is not supported")),
        }
    }

    fn join_single(&mut self, op: Simd, commutes: bool, out: Reg, left: Reg, right: Reg) {
        let ty = self.function.regs[out as usize];
        let (mut left, mut right) = (left, right);
        let mut to = self.target(out, self.first);
        if !self.avx && self.place(right) == Place::Reg(to) {
            if commutes {
                (left, right) = (right, left);
            } else {
                to = self.first;
            }
        }
        let by = match self.operand(right) {
            Rm::Mem(_) if ty == Type::V64 => Rm::Reg(self.input(right, self.second)),
            by => by,
        };
        let scratch = if by == Rm::Reg(to) { self.first } else { to };
        let from = self.input(left, scratch);
        self.join(op, ty, to, from, by);
        self.settle_vector(out, to);
    }

    fn vector_unary(&mut self, op: Unary, lane: Lane, out: Reg, value: Reg) {
        let ty = self.function.regs[out as usize];
        let sign = 1 << (lane.bytes() * 8 - 1);
        let bytes = lane.bytes() as usize;
        let to = self.target(out, self.first);
        match op {
            Unary::FloatNeg | Unary::FloatAbs => {
                let from = self.input(value, to);
                let (op, bits) = match op {
                    Unary::FloatNeg => (XOR, sign),
                    _ => (AND, sign - 1),
                };
                let by = self.lanes(ty, lane, bits);
                self.join(op, ty, to, from, by);
                return self.settle_vector(out, to);
            }
            Unary::Not => {
                let from = self.input(value, to);
                self.ones(ty, self.second);
                self.join(XOR, ty, to, from, self.second);
                return self.settle_vector(out, to);
            }
            Unary::Neg => {
                let from = self.input(value, self.second);
                self.join(XOR, Type::V128, self.first, self.first, self.first);
                let op = by_size(lane, [0xf8, 0xf9, 0xfa, 0xfb]);
                self.join(op, ty, self.first, self.first, from);
                return self.settle_vector(out, self.first);
            }
            Unary::Sqrt => {
                let from = self.input(value, to);
                self.apply(packed(lane, 0x51), ty, to, from);
                return self.settle_vector(out, to);
            }
            Unary::Floor | Unary::Ceil | Unary::Truncate | Unary::RoundEven => {
                let from = self.input(value, to);
                let round = match op {
                    Unary::Floor => 9,
                    Unary::Ceil => 10,
                    Unary::Truncate => 11,
                    _ => 8,
                };
                let wide = lane == Lane::F64;
                let op = wide_if(wide, simd(1, 3, 8 + wide as u8));
                self.apply_imm(op, ty, to, from, round);
                return self.settle_vector(out, to);
            }
            Unary::LeadingZeros
                if bytes >= 4
                    && self.features.has(AVX512CD)
                    && has_evex(self.features, ty.bytes()) =>
            {
                let from = self.input(value, to);
                let op = evex(wide_if(bytes == 8, simd(1, 2, 0x44)));
                self.apply(op, ty, to, from);
                return self.settle_vector(out, to);
            }
            _ => {}
        }
        let first = self.first;
        let from = self.input(value, THIRD);
        if op == Unary::SwapBytes && bytes == 1 {
            return self.settle_vector(out, from);
        }
        if matches!(op, Unary::SwapBytes | Unary::ReverseBits) && bytes > 1 {
            let order = std::array::from_fn(|at| (at ^ (bytes - 1)) as u8);
            let order = self.repeated(ty, order);
            self.join(SHUFFLE_BYTES, ty, first, from, order);
            if op == Unary::SwapBytes {
                return self.settle_vector(out, first);
            }
            self.move_vector(ty, THIRD, first);
        } else if op == Unary::TrailingZeros {
            self.ones(ty, self.second);
            let add = by_size(lane, [0xfc, 0xfd, 0xfe, 0xd4]);
            self.join(add, ty, first, from, self.second);
            self.join(AND_NOT, ty, THIRD, from, first);
        } else {
            self.move_vector(ty, THIRD, from);
        }
        if op == Unary::LeadingZeros {
            let mut amount = 1;
            while amount < bytes as u8 * 8 {
                self.shift_lanes(Binary::ShrUnsigned, ty, lane, first, THIRD, amount);
                self.join(OR, ty, THIRD, THIRD, first);
                amount *= 2;
            }
            self.invert(ty, THIRD);
        }
        let [low, high, join] = if op == Unary::ReverseBits {
            [REVERSED.map(|it| it << 4), REVERSED, [0xeb; 16]]
        } else {
            [BITS, BITS, [0xfc; 16]]
        };
        let nibble = self.lanes(ty, Lane::I8, 15);
        self.join(AND, ty, first, THIRD, nibble);
        self.shift_imm(ty, Lane::I16, RIGHT, THIRD, THIRD, 4);
        self.join(AND, ty, THIRD, THIRD, nibble);
        for (to, table, index) in [(FOURTH, low, first), (self.second, high, THIRD)] {
            let table = self.repeated(ty, table);
            self.load_vector(vector_of(ty.bytes().max(16)), to, table);
            self.join(SHUFFLE_BYTES, ty, to, to, index);
        }
        self.join(simd(1, 1, join[0]), ty, first, FOURTH, self.second);
        if op != Unary::ReverseBits {
            match lane {
                Lane::I64 => {
                    let zero = self.lanes(ty, lane, 0);
                    self.join(simd(1, 1, 0xf6), ty, first, first, zero);
                }
                Lane::I16 | Lane::I32 => {
                    let one = self.lanes(ty, Lane::I8, 1);
                    self.join(simd(1, 2, 0x04), ty, first, first, one);
                    if lane == Lane::I32 {
                        let one = self.lanes(ty, Lane::I16, 1);
                        self.join(simd(1, 1, 0xf5), ty, first, first, one);
                    }
                }
                _ => {}
            }
        }
        self.settle_vector(out, first);
    }

    fn vector_binary(&mut self, op: Binary, lane: Lane, out: Reg, left: Reg, right: Reg) {
        let ty = self.function.regs[out as usize];
        let [first, second] = [self.first, self.second];
        let width = lane.bytes() as u64 * 8;
        if op == Binary::CopySign {
            let sign = 1 << (width - 1);
            self.fetch_vector(first, Value::Reg(left), ty);
            self.fetch_vector(second, Value::Reg(right), ty);
            let bits = self.lanes(ty, lane, sign - 1);
            self.join(AND, ty, first, first, bits);
            let bits = self.lanes(ty, lane, sign);
            self.join(AND, ty, second, second, bits);
            self.join(OR, ty, first, first, second);
            return self.settle_vector(out, first);
        }
        let [a, b] = [(left, THIRD), (right, FOURTH)].map(|it| self.input(it.0, it.1));
        let multiply = match op {
            Binary::MulHighSigned => simd(1, 2, 0x28),
            _ => quad(simd(1, 1, 0xf4)),
        };
        let multiply = quad(multiply);
        let long = Lane::I64;
        match (op, lane) {
            (Binary::Mul, Lane::I8) => {
                let words = simd(1, 1, 0xd5);
                self.shift_imm(ty, Lane::I16, RIGHT, first, a, 8);
                let high = self.lanes(ty, Lane::I16, 0xff00);
                self.join(AND, ty, second, b, high);
                self.join(words, ty, first, first, second);
                self.join(words, ty, second, a, b);
                let low = self.lanes(ty, Lane::I16, 0x00ff);
                self.join(AND, ty, second, second, low);
                self.join(OR, ty, first, first, second);
            }
            (Binary::Mul, Lane::I64) => {
                let add = by_size(lane, [0, 0, 0, 0xd4]);
                self.shift_imm(ty, long, RIGHT, first, a, 32);
                self.join(multiply, ty, first, first, b);
                self.shift_imm(ty, long, RIGHT, second, b, 32);
                self.join(multiply, ty, second, second, a);
                self.join(add, ty, first, first, second);
                self.shift_imm(ty, long, LEFT, first, first, 32);
                self.join(multiply, ty, second, a, b);
                self.join(add, ty, first, first, second);
            }
            (Binary::Mul | Binary::MulHighSigned | Binary::MulHighUnsigned, _) => {
                self.shift_imm(ty, long, RIGHT, first, a, 32);
                self.shift_imm(ty, long, RIGHT, second, b, 32);
                self.join(multiply, ty, first, first, second);
                self.join(multiply, ty, second, a, b);
                if op == Binary::Mul {
                    self.apply_imm(SHUFFLE_DWORDS, ty, first, first, 0x08);
                    self.apply_imm(SHUFFLE_DWORDS, ty, second, second, 0x08);
                    self.join(simd(1, 1, 0x62), ty, second, second, first);
                    return self.settle_vector(out, second);
                }
                self.shift_imm(ty, long, RIGHT, second, second, 32);
                let high = self.lanes(ty, long, 0xffff_ffff << 32);
                self.join(AND, ty, first, first, high);
                self.join(OR, ty, first, first, second);
            }
            (Binary::FloatMin | Binary::FloatMax, _) => {
                let opcode = if op == Binary::FloatMin { 0x5d } else { 0x5f };
                self.join(packed(lane, opcode), ty, second, b, a);
                self.compare_floats(ty, lane, first, a, Rm::Reg(a), UNORDERED);
                self.blend(ty, first, b, second);
            }
            (Binary::RotateLeft | Binary::RotateRight, _)
                if has_evex(self.features, ty.bytes()) =>
            {
                let opcode = if op == Binary::RotateLeft { 0x15 } else { 0x14 };
                let op = evex(wide_if(lane == long, simd(1, 2, opcode)));
                self.join(op, ty, first, a, b);
            }
            _ => {
                let most = self.lanes(ty, lane, width - 1);
                let by_lane = |opcode: u8| match lane {
                    Lane::I16 => evex(quad(simd(1, 2, opcode - 0x35))),
                    Lane::I32 => simd(1, 2, opcode),
                    _ => always(simd(1, 2, opcode)),
                };
                let (left, right) = (by_lane(0x47), by_lane(0x45));
                self.join(AND, ty, first, b, most);
                match op {
                    Binary::Shl => self.join(left, ty, first, a, first),
                    Binary::ShrUnsigned => self.join(right, ty, first, a, first),
                    Binary::ShrSigned if lane == long && !has_evex(self.features, ty.bytes()) => {
                        let sign = self.lanes(ty, lane, 1 << 63);
                        self.load_vector(ty, second, sign);
                        self.join(right, ty, second, second, first);
                        self.join(right, ty, first, a, first);
                        self.join(XOR, ty, first, first, second);
                        self.join(quad(simd(1, 1, 0xfb)), ty, first, first, second);
                    }
                    Binary::ShrSigned => {
                        let op = match lane {
                            Lane::I16 => evex(quad(simd(1, 2, 0x11))),
                            Lane::I32 => simd(1, 2, 0x46),
                            _ => evex(quad(simd(1, 2, 0x46))),
                        };
                        self.join(op, ty, first, a, first);
                    }
                    _ => {
                        let (there, back) = if op == Binary::RotateLeft {
                            (left, right)
                        } else {
                            (right, left)
                        };
                        self.join(there, ty, first, a, first);
                        self.join(XOR, ty, second, second, second);
                        let subtract = by_size(lane, [0, 0, 0xfa, 0xfb]);
                        self.join(subtract, ty, second, second, b);
                        self.join(AND, ty, second, second, most);
                        self.join(back, ty, second, a, second);
                        self.join(OR, ty, first, first, second);
                    }
                }
            }
        }
        self.settle_vector(out, first);
    }

    fn vector_shift(&mut self, op: Binary, lane: Lane, out: Reg, value: Reg, amount: Value) {
        let ty = self.function.regs[out as usize];
        let width = lane.bytes() * 8;
        let [first, second] = [self.first, self.second];
        let amount = match amount {
            Value::Bits(bits) => {
                let from = self.input(value, first);
                let amount = (bits % width as u64) as u8;
                self.shift_lanes(op, ty, lane, first, from, amount);
                return self.settle_vector(out, first);
            }
            Value::Reg(reg) => reg,
        };
        let from = self.input(value, THIRD);
        let left = by_size(lane, [0, 0xf1, 0xf2, 0xf3]);
        let right = by_size(lane, [0, 0xd1, 0xd2, 0xd3]);
        self.fetch(RAX, Value::Reg(amount), lane.ty());
        self.arithmetic_bits(4, 4, Rm::Reg(RAX), width as i32 - 1);
        self.move_between(second, RAX);
        let op = match op {
            Binary::Shl => left,
            Binary::ShrUnsigned => right,
            Binary::ShrSigned if lane == Lane::I64 => evex(quad(simd(1, 1, 0xe2))),
            Binary::ShrSigned => by_size(lane, [0, 0xe1, 0xe2, 0]),
            _ => {
                let (there, back) = if op == Binary::RotateLeft {
                    (left, right)
                } else {
                    (right, left)
                };
                self.join(there, ty, first, from, second);
                self.s.asm.sized(4, 0xf7, 3, Rm::Reg(RAX), 0);
                self.arithmetic_bits(4, 0, Rm::Reg(RAX), width as i32);
                self.move_between(FOURTH, RAX);
                self.join(back, ty, second, from, FOURTH);
                self.join(OR, ty, first, first, second);
                return self.settle_vector(out, first);
            }
        };
        self.join(op, ty, first, from, second);
        self.settle_vector(out, first);
    }

    fn widen_lanes(&mut self, from: Lane, to: Lane, sign: bool, lanes: u32, out: u8, input: u8) {
        let ty = vector_of((lanes * to.bytes()).max(16));
        let [small, large] = [from, to].map(|it| it.bytes().trailing_zeros() as u8);
        if self.features.has(SSE4_1) {
            let step = [0, 3, 5][small as usize] + large - small - 1;
            let opcode = if sign { 0x20 } else { 0x30 } + step;
            return self.apply(simd(1, 2, opcode), ty, out, input);
        }
        self.move_vector(ty, out, input);
        for size in small..large {
            let unpack = simd(1, 1, 0x60 + size);
            if !sign {
                let zero = self.lanes(ty, Lane::I8, 0);
                self.join(unpack, ty, out, out, zero);
            } else if size == 2 {
                self.shift_imm(ty, Lane::I32, RIGHT_SIGNED, self.second, out, 31);
                self.join(unpack, ty, out, out, self.second);
            } else {
                let lane = [Lane::I16, Lane::I32][size as usize];
                self.join(unpack, ty, out, out, out);
                self.shift_imm(ty, lane, RIGHT_SIGNED, out, out, 8 << size);
            }
        }
    }

    fn narrow_lanes(&mut self, from: Lane, to: Lane, lanes: u32, out: u8, input: u8) {
        let bytes = (lanes * from.bytes()).max(16);
        let ty = vector_of(bytes);
        let [large, small] = [from, to].map(|it| it.bytes().trailing_zeros() as u8);
        if bytes == 16 && large == 3 && small == 2 {
            return self.apply_imm(SHUFFLE_DWORDS, ty, out, input, 0x08);
        }
        if has_evex(self.features, bytes) && (large > 1 || self.features.has(AVX512BW)) {
            let step = [0, 3, 5][small as usize] + large - small - 1;
            return self.apply(evex(simd(2, 2, 0x30 + step)), ty, input, out);
        }
        if self.features.has(SSSE3) {
            let half = Type::V128;
            let order = std::array::from_fn(|at| {
                let start = (at >> small) << large;
                if start < 16 {
                    (start + at % (1 << small)) as u8
                } else {
                    0x80
                }
            });
            let order = self.repeated(half, order);
            if bytes == 32 {
                self.upper_half(ty, self.second, input);
                self.join(SHUFFLE_BYTES, half, self.second, self.second, order);
            }
            self.join(SHUFFLE_BYTES, half, out, input, order);
            if bytes == 32 {
                let opcode = [0, 0x6c, 0x62, 0x61][(large - small) as usize];
                let unpack = wide_if(opcode == 0x6c, simd(1, 1, opcode));
                self.join(unpack, half, out, out, self.second);
            }
            return;
        }
        self.move_vector(ty, out, input);
        for size in (small..large).rev() {
            match size {
                2 => self.apply_imm(SHUFFLE_DWORDS, ty, out, out, 0x08),
                1 => {
                    self.shift_imm(ty, Lane::I32, LEFT, out, out, 16);
                    self.shift_imm(ty, Lane::I32, RIGHT_SIGNED, out, out, 16);
                    self.join(simd(1, 1, 0x6b), ty, out, out, out);
                }
                _ => {
                    let low = self.lanes(ty, Lane::I16, 0xff);
                    self.join(AND, ty, out, out, low);
                    self.join(simd(1, 1, 0x67), ty, out, out, out);
                }
            }
        }
    }

    fn convert_lanes(&mut self, op: Convert, from: Lane, to: Lane, lanes: u32, input: u8) -> u8 {
        let first = self.first;
        let [source, result] = [from, to].map(|it| vector_of((lanes * it.bytes()).max(16)));
        let longest = if from.bytes() > to.bytes() {
            source
        } else {
            result
        };
        match op {
            Convert::Bits => return input,
            _ if from == to => return input,
            Convert::Truncate => self.narrow_lanes(from, to, lanes, first, input),
            Convert::ZeroExtend | Convert::SignExtend => {
                let sign = op == Convert::SignExtend;
                self.widen_lanes(from, to, sign, lanes, first, input);
            }
            Convert::FloatToFloat => match (from, to) {
                (Lane::F16, _) => self.apply(simd(1, 2, 0x13), longest, first, input),
                (_, Lane::F16) => {
                    self.apply_imm(simd(1, 3, 0x1d), longest, input, first, 0);
                }
                _ => self.apply(packed(from, 0x5a), longest, first, input),
            },
            Convert::SignedToFloat | Convert::UnsignedToFloat => {
                let sign = op == Convert::SignedToFloat;
                self.lanes_to_float(from, to, sign, lanes, input);
            }
            _ => self.lanes_to_int(op, from, to, lanes, input),
        }
        first
    }

    fn lanes_to_float(&mut self, from: Lane, to: Lane, sign: bool, lanes: u32, input: u8) {
        let [first, second] = [self.first, self.second];
        let ty = vector_of((lanes * from.bytes().max(to.bytes())).max(16));
        let double = to == Lane::F64;
        if from == Lane::I64 {
            let op = match (double, sign) {
                (true, true) => simd(2, 1, 0xe6),
                (true, false) => simd(2, 1, 0x7a),
                (false, true) => simd(0, 1, 0x5b),
                (false, false) => simd(3, 1, 0x7a),
            };
            return self.apply(evex(quad(op)), ty, first, input);
        }
        let mut input = input;
        if from != Lane::I32 {
            self.widen_lanes(from, Lane::I32, sign, lanes, first, input);
            input = first;
        } else if !sign {
            if has_evex(self.features, ty.bytes()) {
                let op = simd(if double { 2 } else { 3 }, 1, 0x7a);
                return self.apply(evex(op), ty, first, input);
            }
            if double {
                self.widen_lanes(from, Lane::I64, false, lanes, first, input);
                let bias = self.lanes(ty, to, 0x4330_0000_0000_0000);
                self.join(OR, ty, first, first, bias);
                return self.join(packed(to, 0x5c), ty, first, first, bias);
            }
            self.shift_imm(ty, from, RIGHT, second, input, 16);
            let low = self.lanes(ty, from, 0xffff);
            self.join(AND, ty, first, input, low);
            let bias = self.lanes(ty, from, 0x4b00_0000);
            self.join(OR, ty, first, first, bias);
            let bias = self.lanes(ty, from, 0x5300_0000);
            self.join(OR, ty, second, second, bias);
            let bias = self.lanes(ty, from, 0x5300_0080);
            self.join(packed(to, 0x5c), ty, second, second, bias);
            return self.join(packed(to, 0x58), ty, first, first, second);
        }
        let op = if double {
            simd(2, 1, 0xe6)
        } else {
            simd(0, 1, 0x5b)
        };
        self.apply(op, ty, first, input);
    }

    fn lanes_to_int(&mut self, op: Convert, from: Lane, to: Lane, lanes: u32, input: u8) {
        let [first, second] = [self.first, self.second];
        let (mut from, mut input) = (from, input);
        if from == Lane::F32 && to == Lane::I64 {
            let ty = vector_of((lanes * 8).max(16));
            self.apply(simd(0, 1, 0x5a), ty, THIRD, input);
            (from, input) = (Lane::F64, THIRD);
        }
        let ty = vector_of((lanes * from.bytes()).max(16));
        let single = from == Lane::F32;
        let bits = |value: f64| {
            if single {
                (value as f32).to_bits() as u64
            } else {
                value.to_bits()
            }
        };
        let sign = matches!(op, Convert::FloatToSigned | Convert::FloatToSignedUnchecked);
        let unchecked = matches!(
            op,
            Convert::FloatToSignedUnchecked | Convert::FloatToUnsignedUnchecked
        );
        let width = to.bytes() * 8;
        let small = width < 32;
        let limit = (1u128 << (width - sign as u32)) as f64;
        let [min, max] = [0x5d, 0x5f].map(|it| packed(from, it));
        let to_int = if single {
            simd(2, 1, 0x5b)
        } else {
            quad(simd(1, 1, 0xe6))
        };
        let direct = unchecked && (sign || small);
        if !direct {
            if sign {
                self.compare_floats(ty, from, first, input, Rm::Reg(input), ORDERED);
                self.join(AND, ty, first, first, input);
            } else {
                let zero = self.lanes(ty, from, 0);
                self.join(max, ty, first, input, zero);
            }
            if small && sign {
                let least = self.lanes(ty, from, bits(-limit));
                self.join(max, ty, first, first, least);
            }
            if small || !single && width == 32 {
                let most = self.lanes(ty, from, bits(limit - 1.0));
                self.join(min, ty, first, first, most);
            }
            input = first;
        }
        if sign || small {
            let fix = !direct && !small && (single || width == 64);
            if fix {
                let limit = self.lanes(ty, from, bits(limit));
                self.compare_floats(ty, from, second, first, limit, NOT_LESS);
            }
            let op = if width == 64 {
                evex(quad(simd(1, 1, 0x7a)))
            } else {
                to_int
            };
            self.apply(op, ty, first, input);
            if fix {
                self.join(XOR, ty, first, first, second);
            }
            if small {
                self.narrow_lanes(Lane::I32, to, lanes, first, first);
            }
        } else if width == 64 {
            self.apply(evex(quad(simd(1, 1, 0x78))), ty, first, input);
        } else if has_evex(self.features, ty.bytes()) {
            let op = evex(wide_if(!single, simd(0, 1, 0x78)));
            self.apply(op, ty, first, input);
        } else if single {
            self.apply(to_int, ty, second, first);
            let half = self.lanes(ty, from, bits(limit / 2.0));
            self.join(packed(from, 0x5c), ty, FOURTH, first, half);
            self.apply(to_int, ty, FOURTH, FOURTH);
            self.shift_imm(ty, Lane::I32, RIGHT_SIGNED, THIRD, second, 31);
            self.join(AND, ty, FOURTH, FOURTH, THIRD);
            self.join(OR, ty, second, second, FOURTH);
            let limit = self.lanes(ty, from, bits(limit));
            self.compare_floats(ty, from, first, first, limit, NOT_LESS);
            self.join(OR, ty, first, first, second);
        } else {
            self.apply_imm(simd(1, 3, 9), ty, first, first, 11);
            let bias = self.lanes(ty, from, 0x4330_0000_0000_0000);
            self.join(packed(from, 0x58), ty, first, first, bias);
            if ty == Type::V256 {
                self.upper_half(ty, second, first);
                self.join_imm(simd(0, 1, 0xc6), Type::V128, first, first, second, 0x88);
            } else {
                self.apply_imm(SHUFFLE_DWORDS, ty, first, first, 0x08);
            }
        }
    }

    fn splat(&mut self, lane: Lane, out: Reg, value: Reg) {
        let ty = self.function.regs[out as usize];
        let size = lane.bytes();
        let at = size.trailing_zeros() as usize;
        let to = self.target(out, self.first);
        let wide = size == 8;
        let bytes = self.features.has(AVX512BW);
        let from = if lane.is_int() {
            let from = self.int(Value::Reg(value), lane.ty(), RAX);
            if has_evex(self.features, ty.bytes().max(16)) && (size >= 4 || bytes) {
                let op = evex(wide_if(wide, simd(1, 2, [0x7a, 0x7b, 0x7c, 0x7c][at])));
                self.apply(op, ty, to, from);
                return self.settle_vector(out, to);
            }
            self.move_between(self.first, from);
            self.first
        } else {
            self.input(value, self.first)
        };
        if self.features.has(AVX2) {
            let op = wide_if(wide, simd(1, 2, [0x78, 0x79, 0x58, 0x59][at]));
            let halves = ty == Type::V512 && size < 4 && !bytes;
            self.apply(op, if halves { Type::V256 } else { ty }, to, from);
            if halves {
                self.join_imm(always(simd(1, 3, 0x1a)), ty, to, to, to, 1);
            }
            return self.settle_vector(out, to);
        }
        let part = Type::V128;
        let mut from = from;
        if size == 1 {
            self.move_vector(part, self.first, from);
            self.join(simd(1, 1, 0x60), part, self.first, self.first, self.first);
            from = self.first;
        }
        if size <= 2 {
            self.apply_imm(simd(3, 1, 0x70), part, to, from, 0);
            from = to;
        }
        self.apply_imm(SHUFFLE_DWORDS, part, to, from, if wide { 0x44 } else { 0 });
        if ty == Type::V256 {
            self.join_imm(simd(1, 3, 0x18), ty, to, to, to, 1);
        }
        self.settle_vector(out, to);
    }

    fn extract(&mut self, lane: Lane, out: Reg, vector: Reg, index: u8) {
        let size = lane.bytes() as u8;
        let offset = index * size;
        let function = self.function;
        let ty = function.regs[vector as usize];
        let mut from = match self.operand(vector) {
            Rm::Reg(register) => register,
            Rm::Mem(spot) => {
                let from = Rm::Mem(spot.plus(offset as u32));
                if lane.is_int() {
                    let to = self.target(out, RAX);
                    self.load_small(size, to, from);
                    return self.settle(out, to);
                }
                let to = self.target(out, self.first);
                self.load_vector(lane.ty(), to, from);
                return self.settle_vector(out, to);
            }
        };
        if offset >= 16 {
            self.part(ty, self.first, from, offset / 16);
            from = self.first;
        }
        let part = Type::V128;
        let offset = offset % 16;
        let index = offset / size;
        if !lane.is_int() {
            let to = self.target(out, self.first);
            if index == 0 {
                self.move_vector(part, to, from);
            } else if lane == Lane::F16 {
                self.shift_group(simd(1, 1, 0x73), part, 3, to, from, offset);
            } else {
                let order = if lane == Lane::F64 { 0xee } else { index };
                self.apply_imm(SHUFFLE_DWORDS, part, to, from, order);
            }
            return self.settle_vector(out, to);
        }
        let to = self.target(out, RAX);
        let extended = self.features.has(SSE4_1);
        if index == 0 {
            self.leave_vector(size.max(4), to, from);
        } else if size == 1 && extended {
            self.apply_imm(simd(1, 3, 0x14), part, from, to, index);
        } else if size <= 2 {
            self.apply_imm(simd(1, 1, 0xc5), part, to, from, offset / 2);
            if offset % 2 == 1 {
                self.shift_bits(4, 5, to, 8);
            }
        } else if extended {
            let op = simd(1, 3, 0x16);
            let op = if size == 8 { always(op) } else { op };
            self.apply_imm(op, part, from, to, index);
        } else {
            let order = if size == 8 { 0xee } else { index };
            self.apply_imm(SHUFFLE_DWORDS, part, self.first, from, order);
            self.leave_vector(size, to, self.first);
        }
        self.settle(out, to);
    }

    fn insert(&mut self, lane: Lane, out: Reg, vector: Reg, value: Reg, index: u8) {
        let function = self.function;
        let ty = function.regs[out as usize];
        let size = lane.bytes() as u8;
        let whole = self.input(vector, THIRD);
        let place = index * size / 16;
        let part = Type::V128;
        let first = self.first;
        self.part(ty, first, whole, place);
        let offset = index * size % 16;
        let index = offset / size;
        let extended = self.features.has(SSE4_1);
        let words = simd(1, 1, 0xc4);
        if lane.is_int() {
            let mut from = self.int(Value::Reg(value), lane.ty(), RAX);
            match size {
                1 if extended => self.join_imm(simd(1, 3, 0x20), part, first, first, from, index),
                1 => {
                    self.widen(R11, Rm::Reg(from), Type::I8, false);
                    self.apply_imm(simd(1, 1, 0xc5), part, RAX, first, offset / 2);
                    let kept = if offset.is_multiple_of(2) {
                        0xff00
                    } else {
                        0x00ff
                    };
                    self.arithmetic_bits(4, 4, Rm::Reg(RAX), kept);
                    if offset % 2 == 1 {
                        self.shift_bits(4, 4, R11, 8);
                    }
                    self.s.asm.sized(4, 0x0b, RAX, Rm::Reg(R11), 0);
                    self.join_imm(words, part, first, first, RAX, offset / 2);
                }
                2 => self.join_imm(words, part, first, first, from, index),
                _ if extended => {
                    let op = simd(1, 3, 0x22);
                    let op = if size == 8 { always(op) } else { op };
                    self.join_imm(op, part, first, first, from, index);
                }
                4 => {
                    self.join_imm(words, part, first, first, from, index * 2);
                    if from != RAX {
                        self.s.asm.sized(4, 0x8b, RAX, Rm::Reg(from), 0);
                        from = RAX;
                    }
                    self.shift_bits(4, 5, from, 16);
                    self.join_imm(words, part, first, first, from, index * 2 + 1);
                }
                _ => {
                    self.move_between(self.second, from);
                    let op = [simd(3, 1, 0x10), quad(simd(1, 1, 0x6c))][index as usize];
                    self.join(op, part, first, first, self.second);
                }
            }
        } else {
            let from = self.input(value, self.second);
            match lane {
                Lane::F16 => {
                    self.leave_vector(4, RAX, from);
                    self.join_imm(words, part, first, first, RAX, index);
                }
                Lane::F32 if index == 0 => {
                    self.join(simd(2, 1, 0x10), part, first, first, from);
                }
                Lane::F32 if extended => {
                    self.join_imm(simd(1, 3, 0x21), part, first, first, from, index << 4);
                }
                Lane::F32 => {
                    self.leave_vector(4, RAX, from);
                    self.join_imm(words, part, first, first, RAX, index * 2);
                    self.shift_bits(4, 5, RAX, 16);
                    self.join_imm(words, part, first, first, RAX, index * 2 + 1);
                }
                _ => {
                    let op = [simd(3, 1, 0x10), quad(simd(1, 1, 0x6c))][index as usize];
                    self.join(op, part, first, first, from);
                }
            }
        }
        if ty.bytes() > 16 {
            self.join_imm(simd(1, 3, 0x18), ty, first, whole, first, place);
        }
        self.settle_vector(out, first);
    }

    fn bitmask(&mut self, lane: Lane, out: Reg, value: Reg) {
        let ty = self.function.regs[value as usize];
        let from = self.input(value, self.first);
        let to = self.target(out, RAX);
        let size = lane.bytes();
        if ty == Type::V512 && (size >= 4 || self.features.has(AVX512BW)) {
            self.join(XOR, Type::V128, self.second, self.second, self.second);
            let opcode = if size < 4 { 0x3f } else { 0x1f };
            let op = wide_if(matches!(size, 2 | 8), simd(1, 3, opcode));
            self.join_imm(op, ty, 1, from, self.second, LESS);
            let op = match size {
                1 => always(simd(3, 1, 0x93)),
                2 => simd(3, 1, 0x93),
                _ => simd(0, 1, 0x93),
            };
            self.apply(op, Type::V128, to, 1);
            return self.settle(out, to);
        }
        let halves = match ty {
            Type::V512 => true,
            Type::V256 => size == 2 || size == 1 && !self.features.has(AVX2),
            _ => false,
        };
        if !halves {
            self.mask_part(ty, lane, to, from);
            return self.settle(out, to);
        }
        let half = vector_of(ty.bytes() / 2);
        if ty == Type::V256 && size == 2 {
            self.upper_half(ty, self.second, from);
            self.join(simd(1, 1, 0x63), half, self.first, from, self.second);
            self.mask_part(half, Lane::I8, to, self.first);
            return self.settle(out, to);
        }
        self.upper_half(ty, self.second, from);
        if size == 2 {
            self.join(simd(1, 1, 0x63), half, self.first, from, self.second);
            let order = 0xd8;
            self.apply_imm(
                always(simd(1, 3, 0x00)),
                half,
                self.first,
                self.first,
                order,
            );
            self.mask_part(half, Lane::I8, to, self.first);
            return self.settle(out, to);
        }
        self.mask_part(half, lane, R11, self.second);
        self.mask_part(half, lane, RAX, from);
        self.shift_bits(8, 4, R11, half.bytes());
        self.s.asm.sized(8, 0x0b, RAX, Rm::Reg(R11), 0);
        self.settle(out, RAX);
    }

    fn mask_part(&mut self, ty: Type, lane: Lane, to: u8, from: u8) {
        match lane.bytes() {
            1 => self.apply(simd(1, 1, 0xd7), ty, to, from),
            2 => {
                let zero = self.lanes(ty, Lane::I8, 0);
                self.join(simd(1, 1, 0x63), ty, self.first, from, zero);
                self.apply(simd(1, 1, 0xd7), ty, to, self.first);
            }
            _ => self.apply(packed(lane, 0x50), ty, to, from),
        }
        let lanes = ty.bytes() / lane.bytes();
        if ty == Type::V64 {
            self.arithmetic_bits(4, 4, Rm::Reg(to), (1 << lanes) - 1);
        }
    }

    fn reduce(&mut self, op: Reduce, lane: Lane, out: Reg, value: Reg) {
        let Some(op) = joins(op, lane, self.features) else {
            return self.fail(format!("{op:?} of {lane:?} is not supported"));
        };
        let [first, second] = [self.first, self.second];
        let mut bytes = self.function.regs[value as usize].bytes();
        let mut from = self.input(value, first);
        while bytes > lane.bytes() {
            let ty = vector_of(bytes.max(16));
            match bytes {
                32 | 64 => self.upper_half(ty, second, from),
                8 | 16 => {
                    let order = if bytes == 16 { 0xee } else { 0x55 };
                    self.apply_imm(SHUFFLE_DWORDS, ty, second, from, order);
                }
                4 => self.shift_imm(ty, Lane::I32, RIGHT, second, from, 16),
                _ => self.shift_imm(ty, Lane::I16, RIGHT, second, from, 8),
            }
            bytes /= 2;
            self.join(op, vector_of(bytes.max(16)), first, from, second);
            from = first;
        }
        let to = self.target(out, RAX);
        self.leave_vector(lane.bytes().max(4) as u8, to, from);
        self.settle(out, to);
    }
}
