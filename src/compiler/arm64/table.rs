use super::{Mode, Shape};
use Kind::*;
use Mode::{Post, Pre};
use Shape::{B4, B8, B16, D1, D2, H2, H4, H8, Q1, S2, S4};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Empty,
    R(u8),
    Rsp(u8),
    W(u8),
    X(u8),
    Xsp(u8),
    Any(u8),
    General(u8),
    Both,
    EvenW(u8),
    EvenX(u8),
    NextW,
    NextX,
    Shifted,
    Rotated,
    Extended,
    V(u8),
    Same,
    Wide(u8),
    Paired(u8),
    F(u8),
    WideF(u8),
    ByteV(u8),
    HalfV(u8),
    WordV(u8),
    Narrow(u8),
    Is(Shape, u8),
    Index5(u8),
    Index4,
    Top(u8),
    Element,
    ElementIs(Shape),
    Complex,
    Picked(Shape, u8, u8),
    List(u8),
    ListLane(u8),
    ListTop,
    Table,
    From(u8, Shape),
    Scaled,
    Indexed,
    Near(Mode),
    Far(Mode),
    Pair(Mode),
    Signed(Mode),
    Base,
    After,
    AfterElements,
    Step(Mode, i8),
    Add,
    Subtract,
    Bits,
    NotBits,
    Half,
    Move,
    MoveNot,
    U(u8, u8),
    Times(u8, u8, u8),
    Signed8,
    Below(u8),
    Left,
    Lsb,
    Count,
    Last,
    Fraction,
    Bit,
    Domain,
    Zero,
    Real(u8),
    RealSplit,
    RealZero,
    Quarter(u8),
    HalfTurn,
    Right,
    Up,
    Whole,
    Spread,
    Ones,
    Mask,
    Slide,
    Test(u8),
    Inverse,
    Rel26,
    Rel19,
    Rel14,
    Literal,
    Here,
    Page,
    System,
    State,
}

pub const Q: u16 = 1;
pub const SIZE: u16 = 1 << 1;
pub const SZ: u16 = 1 << 2;
pub const SF: u16 = 1 << 3;
pub const N: u16 = 1 << 4;
pub const TOP: u16 = 1 << 5;
pub const SIZE30: u16 = 1 << 6;
pub const SZ30: u16 = 1 << 7;
pub const SIZE10: u16 = 1 << 8;
pub const FTYPE: u16 = 1 << 9;
pub const IMMH: u16 = 1 << 10;
pub const QUAD: u16 = 1 << 11;

pub const ALL: u8 = 0xff;
pub const LOW: u8 = 0x55;
pub const HIGH: u8 = 0xaa;
pub const BYTES: u8 = 0x03;
pub const HALVES: u8 = 0x0c;
pub const WORDS: u8 = 0x30;
pub const DOUBLES: u8 = 0xc0;
const BHS: u8 = BYTES | HALVES | WORDS;
const HS: u8 = HALVES | WORDS;
const HSD: u8 = HALVES | WORDS | DOUBLES;
const SD: u8 = WORDS | DOUBLES;
const FULL: u8 = 0xbf;
const REAL: u8 = 0xb0;

const U1: u32 = 1 << 29;
const A1: u32 = 1 << 23;

#[derive(Clone, Copy, Debug)]
pub struct Form {
    pub opcode: u32,
    pub kinds: [Kind; 5],
    pub count: u8,
    pub only: u8,
    pub fit: u16,
}

const fn f(opcode: u32, kinds: &[Kind]) -> Form {
    let mut all = [Empty; 5];
    let mut index = 0;
    while index < kinds.len() {
        all[index] = kinds[index];
        index += 1;
    }
    Form {
        opcode,
        kinds: all,
        count: kinds.len() as u8,
        only: ALL,
        fit: 0,
    }
}

impl Form {
    const fn fit(self, fit: u16) -> Form {
        Form { fit, ..self }
    }

    const fn only(self, only: u8) -> Form {
        Form { only, ..self }
    }
}

const fn plain(opcode: u32) -> [Form; 1] {
    [f(opcode, &[])]
}

const fn cond(opcode: u32) -> [Form; 1] {
    [f(opcode, &[Rel19])]
}

const fn flags(shifted: u32, immediate: u32, opposite: u32, extended: u32) -> [Form; 4] {
    [
        f(shifted, &[R(0), R(5), Shifted]).fit(SF),
        f(immediate, &[R(0), Rsp(5), Add]).fit(SF),
        f(opposite, &[R(0), Rsp(5), Subtract]).fit(SF),
        f(extended, &[R(0), Rsp(5), Extended]).fit(SF),
    ]
}

const fn compare(shifted: u32, immediate: u32, opposite: u32, extended: u32) -> [Form; 4] {
    [
        f(shifted, &[R(5), Shifted]).fit(SF),
        f(immediate, &[Rsp(5), Add]).fit(SF),
        f(opposite, &[Rsp(5), Subtract]).fit(SF),
        f(extended, &[Rsp(5), Extended]).fit(SF),
    ]
}

const fn three(opcode: u32) -> [Form; 1] {
    [f(opcode, &[R(0), R(5), R(16)]).fit(SF)]
}

const fn two(opcode: u32) -> [Form; 1] {
    [f(opcode, &[R(0), R(5)]).fit(SF)]
}

const fn check(opcode: u32) -> [Form; 1] {
    [f(opcode, &[W(0), W(5), W(16)])]
}

const fn multiply(opcode: u32) -> [Form; 1] {
    [f(opcode, &[R(0), R(5), R(16), R(10)]).fit(SF)]
}

const fn long(opcode: u32) -> [Form; 1] {
    [f(opcode, &[X(0), W(5), W(16), X(10)])]
}

const fn select(opcode: u32) -> [Form; 1] {
    [f(opcode, &[R(0), R(5), R(16), Test(12)]).fit(SF)]
}

const fn step(opcode: u32) -> [Form; 1] {
    [f(opcode, &[R(0), Both, Inverse]).fit(SF)]
}

const fn conditional(opcode: u32) -> [Form; 2] {
    [
        f(opcode, &[R(5), R(16), U(0, 4), Test(12)]).fit(SF),
        f(opcode | 0x800, &[R(5), U(16, 5), U(0, 4), Test(12)]).fit(SF),
    ]
}

const fn field(opcode: u32, first: Kind, second: Kind) -> [Form; 1] {
    [f(opcode, &[R(0), R(5), first, second]).fit(SF | N)]
}

const fn minmax(register: u32, immediate: u32, last: Kind, u: u32, op: u32) -> [Form; 3] {
    [
        f(register, &[R(0), R(5), R(16)]).fit(SF),
        f(immediate, &[R(0), R(5), last]).fit(SF),
        f(0x0e200400 | u | op << 11, &[V(0), V(5), V(16)])
            .fit(Q | SIZE)
            .only(BHS),
    ]
}

const fn sign(opcode: u32) -> [Form; 1] {
    [f(opcode, &[X(0), Xsp(5)])]
}

const fn exception(opcode: u32) -> [Form; 1] {
    [f(opcode, &[U(5, 16)])]
}

const fn barrier(opcode: u32) -> [Form; 1] {
    [f(opcode, &[U(8, 4)])]
}

const fn access(opcode: u32, kind: Kind, only: u8, fit: u16) -> [Form; 5] {
    [
        f(opcode | 0x0100_0000, &[kind, Scaled]).only(only).fit(fit),
        f(opcode, &[kind, Near(Mode::Offset)]).only(only).fit(fit),
        f(opcode | 0x0020_0800, &[kind, Indexed])
            .only(only)
            .fit(fit),
        f(opcode | 0xc00, &[kind, Near(Pre)]).only(only).fit(fit),
        f(opcode | 0x400, &[kind, Near(Post)]).only(only).fit(fit),
    ]
}

const fn small(opcode: u32, only: u8) -> [Form; 5] {
    access(opcode, W(0), only, SIZE30)
}

const fn both(first: [Form; 5], second: [Form; 5]) -> [Form; 10] {
    let mut all = [first[0]; 10];
    let mut index = 0;
    while index < 5 {
        all[index] = first[index];
        all[index + 5] = second[index];
        index += 1;
    }
    all
}

const fn whole(opcode: u32, literals: bool) -> [Form; 18] {
    let general = access(0x3800_0000 | opcode, R(0), SD, SIZE30);
    let float = access(0x3c00_0000 | opcode, F(0), ALL, SIZE30);
    let quad = access(0x3c80_0000 | opcode, Is(Shape::Q, 0), ALL, QUAD);
    let mut all = [f(0, &[]).only(0); 18];
    let mut index = 0;
    while index < 5 {
        all[index] = general[index];
        all[index + 5] = float[index];
        all[index + 10] = quad[index];
        index += 1;
    }
    if literals {
        all[15] = f(0x1800_0000, &[R(0), Literal]).fit(SZ30);
        all[16] = f(0x1c00_0000, &[F(0), Literal]).fit(SZ30).only(SD);
        all[17] = f(0x9c00_0000, &[Is(Shape::Q, 0), Literal]);
    }
    all
}

const fn unscaled(opcode: u32) -> [Form; 3] {
    let near = Near(Mode::Offset);
    [
        f(0x3800_0000 | opcode, &[R(0), near]).fit(SIZE30),
        f(0x3c00_0000 | opcode, &[F(0), near]).fit(SIZE30),
        f(0x3c80_0000 | opcode, &[Is(Shape::Q, 0), near]),
    ]
}

const fn offset(opcode: u32, kind: Kind, only: u8) -> [Form; 1] {
    [f(opcode, &[kind, Near(Mode::Offset)])
        .fit(SIZE30)
        .only(only)]
}

const fn widening(opcode: u32, only: u8) -> [Form; 2] {
    [
        f(opcode | 0x40_0000, &[W(0), Near(Mode::Offset)])
            .fit(SIZE30)
            .only(only),
        f(opcode, &[X(0), Near(Mode::Offset)])
            .fit(SIZE30)
            .only(only),
    ]
}

const fn pair(opcode: u32) -> [Form; 9] {
    let modes = [
        (0x0100_0000, Pair(Mode::Offset)),
        (0x0180_0000, Pair(Pre)),
        (0x0080_0000, Pair(Post)),
    ];
    let mut all = [f(0, &[]); 9];
    let mut index = 0;
    while index < 3 {
        let (mode, mem) = modes[index];
        let opcode = opcode | mode;
        all[index] = f(0x2800_0000 | opcode, &[R(0), R(10), mem]).fit(SF);
        all[index + 3] = f(0x2c00_0000 | opcode, &[F(0), F(10), mem])
            .fit(SZ30)
            .only(SD);
        let quad = [Is(Shape::Q, 0), Is(Shape::Q, 10), mem];
        all[index + 6] = f(0xac00_0000 | opcode, &quad).fit(QUAD);
        index += 1;
    }
    all
}

const fn pair_x(opcode: u32, only: u8, fit: u16) -> [Form; 3] {
    [
        f(opcode | 0x0100_0000, &[X(0), X(10), Pair(Mode::Offset)])
            .only(only)
            .fit(fit),
        f(opcode | 0x0180_0000, &[X(0), X(10), Pair(Pre)])
            .only(only)
            .fit(fit),
        f(opcode | 0x0080_0000, &[X(0), X(10), Pair(Post)])
            .only(only)
            .fit(fit),
    ]
}

const fn pair_far(opcode: u32) -> [Form; 3] {
    let mem = Pair(Mode::Offset);
    let quad = [Is(Shape::Q, 0), Is(Shape::Q, 10), mem];
    [
        f(0x2800_0000 | opcode, &[R(0), R(10), mem]).fit(SF),
        f(0x2c00_0000 | opcode, &[F(0), F(10), mem])
            .fit(SZ30)
            .only(SD),
        f(0xac00_0000 | opcode, &quad).fit(QUAD),
    ]
}

const fn direct(opcode: u32) -> [Form; 1] {
    [f(opcode, &[R(0), Base]).fit(SIZE30)]
}

const fn direct_w(opcode: u32, only: u8) -> [Form; 1] {
    [f(opcode, &[W(0), Base]).fit(SIZE30).only(only)]
}

const fn exclusive(opcode: u32) -> [Form; 1] {
    [f(opcode, &[W(16), R(0), Base]).fit(SIZE30)]
}

const fn exclusive_w(opcode: u32, only: u8) -> [Form; 1] {
    [f(opcode, &[W(16), W(0), Base]).fit(SIZE30).only(only)]
}

const fn atomic(opcode: u32) -> [Form; 1] {
    [f(opcode, &[R(16), R(0), Base]).fit(SIZE30)]
}

const fn quiet(opcode: u32) -> [Form; 1] {
    [f(opcode, &[R(16), Base]).fit(SIZE30)]
}

const fn quiet_w(opcode: u32, only: u8) -> [Form; 1] {
    [f(opcode, &[W(16), Base]).fit(SIZE30).only(only)]
}

const fn swap_pair(opcode: u32) -> [Form; 2] {
    [
        f(opcode, &[EvenW(16), NextW, EvenW(0), NextW, Base]),
        f(opcode | 1 << 30, &[EvenX(16), NextX, EvenX(0), NextX, Base]),
    ]
}

const fn atomic_pair(opcode: u32) -> [Form; 1] {
    [f(opcode, &[X(0), X(16), Base])]
}

const fn tags(opcode: u32) -> [Form; 3] {
    [
        f(opcode | 0x800, &[Xsp(0), Far(Mode::Offset)]),
        f(opcode | 0xc00, &[Xsp(0), Far(Pre)]),
        f(opcode | 0x400, &[Xsp(0), Far(Post)]),
    ]
}

const fn signed(opcode: u32) -> [Form; 2] {
    [
        f(opcode, &[X(0), Signed(Mode::Offset)]),
        f(opcode | 0x800, &[X(0), Signed(Pre)]),
    ]
}

const fn same(u: u32, op: u32, only: u8) -> Form {
    f(0x0e20_0400 | u | op << 11, &[V(0), V(5), V(16)])
        .fit(Q | SIZE)
        .only(only)
}

const fn same1(u: u32, op: u32, only: u8) -> Form {
    f(0x5e20_0400 | u | op << 11, &[F(0), F(5), F(16)])
        .fit(SIZE)
        .only(only)
}

const fn integer(u: u32, op: u32, only: u8) -> [Form; 1] {
    [same(u, op, only)]
}

const fn saturate(u: u32, op: u32) -> [Form; 2] {
    [same(u, op, FULL), same1(u, op, ALL)]
}

const fn swapped(u: u32, op: u32) -> [Form; 2] {
    [
        f(0x0e20_0400 | u | op << 11, &[V(0), V(16), V(5)])
            .fit(Q | SIZE)
            .only(FULL),
        f(0x5e20_0400 | u | op << 11, &[F(0), F(16), F(5)])
            .fit(SIZE)
            .only(DOUBLES),
    ]
}

const fn tested(u: u32, op: u32, zero_u: u32, zero_op: u32) -> [Form; 4] {
    [
        same(u, op, FULL),
        same1(u, op, DOUBLES),
        f(0x0e20_0800 | zero_u | zero_op << 12, &[V(0), V(5), Zero])
            .fit(Q | SIZE)
            .only(FULL),
        f(0x5e20_0800 | zero_u | zero_op << 12, &[F(0), F(5), Zero])
            .fit(SIZE)
            .only(DOUBLES),
    ]
}

const fn doubled(u: u32, op: u32, lane_u: u32, lane: u32) -> [Form; 4] {
    [
        same(u, op, HS),
        same1(u, op, HS),
        by_lane(lane_u, lane),
        f(0x5f00_0000 | lane_u | lane << 12, &[F(0), F(5), Element])
            .fit(SIZE)
            .only(HS),
    ]
}

const fn rounded(op: u32, lane: u32) -> [Form; 4] {
    [
        f(0x2e00_8400 | op << 11, &[V(0), V(5), V(16)])
            .fit(Q | SIZE)
            .only(HS),
        f(0x7e00_8400 | op << 11, &[F(0), F(5), F(16)])
            .fit(SIZE)
            .only(HS),
        by_lane(U1, lane),
        f(0x7f00_0000 | lane << 12, &[F(0), F(5), Element])
            .fit(SIZE)
            .only(HS),
    ]
}

const fn by_lane(u: u32, op: u32) -> Form {
    f(0x0f00_0000 | u | op << 12, &[V(0), V(5), Element])
        .fit(Q | SIZE)
        .only(HS)
}

const fn bitwise(opcode: u32) -> Form {
    f(opcode, &[V(0), V(5), V(16)]).fit(Q).only(BYTES)
}

const fn real(u: u32, a: u32, op: u32) -> Form {
    f(0x0e20_0400 | u | a | op << 11, &[V(0), V(5), V(16)])
        .fit(Q | SZ)
        .only(REAL)
}

const fn real_h(u: u32, a: u32, op: u32) -> Form {
    f(
        0x0e40_0400 | u | a | (op & 7) << 11,
        &[HalfV(0), HalfV(5), HalfV(16)],
    )
    .fit(Q)
}

const fn real1(u: u32, a: u32, op: u32) -> Form {
    f(0x5e20_0400 | u | a | op << 11, &[F(0), F(5), F(16)])
        .fit(SZ)
        .only(SD)
}

const fn real1_h(u: u32, a: u32, op: u32) -> Form {
    f(
        0x5e40_0400 | u | a | (op & 7) << 11,
        &[Is(Shape::H, 0), Is(Shape::H, 5), Is(Shape::H, 16)],
    )
}

const fn reals(u: u32, a: u32, op: u32) -> [Form; 2] {
    [real(u, a, op), real_h(u, a, op)]
}

const fn reals1(u: u32, a: u32, op: u32) -> [Form; 4] {
    [
        real(u, a, op),
        real_h(u, a, op),
        real1(u, a, op),
        real1_h(u, a, op),
    ]
}

const fn reals_swapped(u: u32, a: u32, op: u32) -> [Form; 4] {
    let half = Shape::H;
    let low = u | a | (op & 7) << 11;
    [
        f(0x0e20_0400 | u | a | op << 11, &[V(0), V(16), V(5)])
            .fit(Q | SZ)
            .only(REAL),
        f(0x0e40_0400 | low, &[HalfV(0), HalfV(16), HalfV(5)]).fit(Q),
        f(0x5e20_0400 | u | a | op << 11, &[F(0), F(16), F(5)])
            .fit(SZ)
            .only(SD),
        f(0x5e40_0400 | low, &[Is(half, 0), Is(half, 16), Is(half, 5)]),
    ]
}

const fn misc_real(u: u32, a: u32, op: u32) -> Form {
    f(0x0e20_0800 | u | a | op << 12, &[V(0), V(5)])
        .fit(Q | SZ)
        .only(REAL)
}

const fn misc_real_h(u: u32, a: u32, op: u32) -> Form {
    f(0x0e78_0800 | u | a | op << 12, &[HalfV(0), HalfV(5)]).fit(Q)
}

const fn misc_real1(u: u32, a: u32, op: u32) -> Form {
    f(0x5e20_0800 | u | a | op << 12, &[F(0), F(5)])
        .fit(SZ)
        .only(SD)
}

const fn misc_real1_h(u: u32, a: u32, op: u32) -> Form {
    f(
        0x5e78_0800 | u | a | op << 12,
        &[Is(Shape::H, 0), Is(Shape::H, 5)],
    )
}

const fn estimate(u: u32, a: u32, op: u32) -> [Form; 4] {
    [
        misc_real(u, a, op),
        misc_real_h(u, a, op),
        misc_real1(u, a, op),
        misc_real1_h(u, a, op),
    ]
}

const fn float2(opcode: u32) -> Form {
    f(opcode, &[F(0), F(5)]).fit(FTYPE).only(HSD)
}

const fn float3(opcode: u32) -> Form {
    f(opcode, &[F(0), F(5), F(16)]).fit(FTYPE).only(HSD)
}

const fn rounds(scalar: u32, u: u32, a: u32, op: u32) -> [Form; 3] {
    [float2(scalar), misc_real(u, a, op), misc_real_h(u, a, op)]
}

const fn rounds_sized(scalar: u32, u: u32, op: u32) -> [Form; 2] {
    [
        f(scalar, &[F(0), F(5)]).fit(FTYPE).only(SD),
        misc_real(u, 0, op),
    ]
}

const fn zeroed(u: u32, a: u32, op: u32, zero_u: u32, zero_op: u32) -> [Form; 8] {
    let zero = zero_u | A1 | zero_op << 12;
    let half = Shape::H;
    [
        real(u, a, op),
        real_h(u, a, op),
        real1(u, a, op),
        real1_h(u, a, op),
        f(0x0e20_0800 | zero, &[V(0), V(5), RealZero])
            .fit(Q | SZ)
            .only(REAL),
        f(0x0e78_0800 | zero, &[HalfV(0), HalfV(5), RealZero]).fit(Q),
        f(0x5e20_0800 | zero, &[F(0), F(5), RealZero])
            .fit(SZ)
            .only(SD),
        f(0x5e78_0800 | zero, &[Is(half, 0), Is(half, 5), RealZero]),
    ]
}

const fn below(u: u32, a: u32, op: u32, zero_u: u32, zero_op: u32) -> [Form; 8] {
    let [first, second, third, fourth] = reals_swapped(u, a, op);
    let [_, _, _, _, fifth, sixth, seventh, eighth] = zeroed(u, a, op, zero_u, zero_op);
    [first, second, third, fourth, fifth, sixth, seventh, eighth]
}

const fn real_lane(u: u32, op: u32) -> [Form; 4] {
    let op = 0x0f00_0000 | u | op << 12;
    let half = ElementIs(Shape::H);
    [
        f(op, &[V(0), V(5), Element]).fit(Q | SIZE).only(REAL),
        f(op, &[HalfV(0), HalfV(5), half]).fit(Q),
        f(op | 0x5000_0000, &[F(0), F(5), Element])
            .fit(SIZE)
            .only(SD),
        f(op | 0x5000_0000, &[Is(Shape::H, 0), Is(Shape::H, 5), half]),
    ]
}

const fn fused(a: u32, lane: u32) -> [Form; 6] {
    let [first, second, third, fourth] = real_lane(0, lane);
    [
        real(0, a, 0x19),
        real_h(0, a, 0x19),
        first,
        second,
        third,
        fourth,
    ]
}

const fn mixed(vector: u32, lane: u32) -> [Form; 2] {
    let half = ElementIs(Shape::H);
    [
        f(vector, &[WordV(0), Narrow(5), Narrow(16)]).fit(Q),
        f(lane, &[WordV(0), Narrow(5), half]).fit(Q),
    ]
}

const fn general(opcode: u32) -> [Form; 3] {
    [
        f(opcode | 0x20_0000, &[R(0), Is(Shape::S, 5)]).fit(SF),
        f(opcode | 0x60_0000, &[R(0), Is(Shape::D, 5)]).fit(SF),
        f(opcode | 0xe0_0000, &[R(0), Is(Shape::H, 5)]).fit(SF),
    ]
}

const fn convert(opcode: u32, u: u32, a: u32, op: u32) -> [Form; 7] {
    let [first, second, third] = general(0x1e00_0000 | opcode);
    [
        first,
        second,
        third,
        misc_real(u, a, op),
        misc_real_h(u, a, op),
        misc_real1(u, a, op),
        misc_real1_h(u, a, op),
    ]
}

const fn truncate(opcode: u32, fixed: u32, u: u32) -> [Form; 12] {
    let [a, b, c, d, e, g, h] = convert(opcode, u, A1, 0x1b);
    [
        a,
        b,
        c,
        d,
        e,
        g,
        h,
        f(fixed, &[R(0), Is(Shape::S, 5), Fraction]).fit(SF),
        f(fixed | 0x40_0000, &[R(0), Is(Shape::D, 5), Fraction]).fit(SF),
        f(fixed | 0xc0_0000, &[R(0), Is(Shape::H, 5), Fraction]).fit(SF),
        f(0x0f00_fc00 | u, &[V(0), V(5), Right])
            .fit(Q)
            .only(FULL & HSD),
        f(0x5f00_fc00 | u, &[F(0), F(5), Right]).only(HSD),
    ]
}

const fn from_integer(opcode: u32, fixed: u32, u: u32) -> [Form; 12] {
    [
        f(opcode | 0x20_0000, &[Is(Shape::S, 0), R(5)]).fit(SF),
        f(opcode | 0x60_0000, &[Is(Shape::D, 0), R(5)]).fit(SF),
        f(opcode | 0xe0_0000, &[Is(Shape::H, 0), R(5)]).fit(SF),
        misc_real(u, 0, 0x1d),
        misc_real_h(u, 0, 0x1d),
        misc_real1(u, 0, 0x1d),
        misc_real1_h(u, 0, 0x1d),
        f(fixed, &[Is(Shape::S, 0), R(5), Fraction]).fit(SF),
        f(fixed | 0x40_0000, &[Is(Shape::D, 0), R(5), Fraction]).fit(SF),
        f(fixed | 0xc0_0000, &[Is(Shape::H, 0), R(5), Fraction]).fit(SF),
        f(0x0f00_e400 | u, &[V(0), V(5), Right])
            .fit(Q)
            .only(FULL & HSD),
        f(0x5f00_e400 | u, &[F(0), F(5), Right]).only(HSD),
    ]
}

const fn misc(u: u32, op: u32, only: u8) -> Form {
    f(0x0e20_0800 | u | op << 12, &[V(0), V(5)])
        .fit(Q | SIZE)
        .only(only)
}

const fn misc1(u: u32, op: u32, only: u8) -> Form {
    f(0x5e20_0800 | u | op << 12, &[F(0), F(5)])
        .fit(SIZE)
        .only(only)
}

const fn long_pair(u: u32, op: u32) -> [Form; 1] {
    [f(0x0e20_0800 | u | op << 12, &[Paired(0), V(5)])
        .fit(Q | SIZE)
        .only(BHS)]
}

const fn narrowed(u: u32, op: u32, half: u8) -> [Form; 1] {
    [f(0x0e20_0800 | u | op << 12, &[V(0), Wide(5)])
        .fit(Q | SIZE)
        .only(BHS & half)]
}

const fn narrowed1(u: u32, op: u32) -> [Form; 2] {
    [
        f(0x0e20_0800 | u | op << 12, &[V(0), Wide(5)])
            .fit(Q | SIZE)
            .only(BHS & LOW),
        f(0x5e20_0800 | u | op << 12, &[F(0), WideF(5)])
            .fit(SIZE)
            .only(BHS),
    ]
}

const fn longer(u: u32, op: u32, half: u8) -> Form {
    f(0x0e20_0000 | u | op << 12, &[Wide(0), V(5), V(16)])
        .fit(Q | SIZE)
        .only(BHS & half)
}

const fn difference(u: u32, op: u32, half: u8) -> [Form; 1] {
    [longer(u, op, half)]
}

const fn wider(u: u32, op: u32, half: u8) -> [Form; 1] {
    [f(0x0e20_0000 | u | op << 12, &[Wide(0), Wide(5), V(16)])
        .fit(Q | SIZE)
        .only(BHS & half)]
}

const fn high_half(u: u32, op: u32, half: u8) -> [Form; 1] {
    [f(0x0e20_0000 | u | op << 12, &[V(0), Wide(5), Wide(16)])
        .fit(Q | SIZE)
        .only(BHS & half)]
}

const fn long_lane(u: u32, op: u32, half: u8) -> Form {
    f(0x0f00_0000 | u | op << 12, &[Wide(0), V(5), Element])
        .fit(Q | SIZE)
        .only(HS & half)
}

const fn long_multiply(u: u32, op: u32, lane: u32, half: u8) -> [Form; 2] {
    [longer(u, op, half), long_lane(u, lane, half)]
}

const fn long_double(op: u32, lane: u32, half: u8) -> [Form; 2] {
    [
        f(0x0e20_0000 | op << 12, &[Wide(0), V(5), V(16)])
            .fit(Q | SIZE)
            .only(HS & half),
        long_lane(0, lane, half),
    ]
}

const fn long_double1(op: u32, lane: u32) -> [Form; 4] {
    let [first, second] = long_double(op, lane, LOW);
    [
        first,
        second,
        f(0x5e20_0000 | op << 12, &[WideF(0), F(5), F(16)])
            .fit(SIZE)
            .only(HS),
        f(0x5f00_0000 | lane << 12, &[WideF(0), F(5), Element])
            .fit(SIZE)
            .only(HS),
    ]
}

const fn across(u: u32, op: u32) -> [Form; 1] {
    [f(0x0e30_0800 | u | op << 12, &[F(0), V(5)])
        .fit(Q | SIZE)
        .only(0x2f)]
}

const fn across_long(u: u32) -> [Form; 1] {
    [f(0x0e30_3800 | u, &[WideF(0), V(5)])
        .fit(Q | SIZE)
        .only(0x2f)]
}

const fn across_real(opcode: u32) -> [Form; 2] {
    [
        f(0x6e30_0800 | opcode, &[Is(Shape::S, 0), Is(S4, 5)]),
        f(0x0e30_0800 | opcode, &[Is(Shape::H, 0), HalfV(5)]).fit(Q),
    ]
}

const fn pairwise_real(u: u32, a: u32, op: u32, opcode: u32) -> [Form; 4] {
    [
        real(u, a, op),
        real_h(u, a, op),
        f(0x7e30_0800 | opcode, &[F(0), V(5)]).fit(SZ).only(0x90),
        f(0x5e30_0800 | opcode, &[Is(Shape::H, 0), Is(H2, 5)]),
    ]
}

const fn shift(u: u32, op: u32, amount: Kind) -> Form {
    f(0x0f00_0400 | u | op << 11, &[V(0), V(5), amount])
        .fit(Q)
        .only(FULL)
}

const fn shift1(u: u32, op: u32, amount: Kind, only: u8) -> Form {
    f(0x5f00_0400 | u | op << 11, &[F(0), F(5), amount]).only(only)
}

const fn shifts(u: u32, op: u32, amount: Kind) -> [Form; 2] {
    [shift(u, op, amount), shift1(u, op, amount, DOUBLES)]
}

const fn saturate_shift(u: u32, op: u32) -> [Form; 4] {
    [
        same(u, op, FULL),
        same1(u, op, ALL),
        shift(u, 0x0e, Up),
        shift1(u, 0x0e, Up, ALL),
    ]
}

const fn shift_narrow(u: u32, op: u32, half: u8) -> [Form; 1] {
    [f(0x0f00_0400 | u | op << 11, &[V(0), Wide(5), Right])
        .fit(Q)
        .only(BHS & half)]
}

const fn shift_narrow1(u: u32, op: u32) -> [Form; 2] {
    let [first] = shift_narrow(u, op, LOW);
    [
        first,
        f(0x5f00_0400 | u | op << 11, &[F(0), WideF(5), Right]).only(BHS),
    ]
}

const fn shift_long(u: u32, half: u8) -> [Form; 1] {
    [f(0x0f00_a400 | u, &[Wide(0), V(5), Up])
        .fit(Q)
        .only(BHS & half)]
}

const fn extend_long(u: u32, half: u8) -> [Form; 1] {
    [f(0x0f00_a400 | u, &[Wide(0), V(5)])
        .fit(Q | IMMH)
        .only(BHS & half)]
}

const fn permute(opcode: u32) -> [Form; 1] {
    [f(opcode, &[V(0), V(5), V(16)]).fit(Q | SIZE).only(FULL)]
}

const fn dot(vector: u32, lane: u32) -> [Form; 2] {
    [
        f(vector, &[WordV(0), ByteV(5), ByteV(16)]).fit(Q),
        f(lane, &[WordV(0), ByteV(5), ElementIs(B4)]).fit(Q),
    ]
}

const fn matrix(opcode: u32) -> [Form; 1] {
    [f(opcode, &[Is(S4, 0), Is(B16, 5), Is(B16, 16)])]
}

const fn half_long(vector: u32, lane: u32) -> [Form; 2] {
    [
        f(vector, &[Is(S4, 0), Is(H8, 5), Is(H8, 16)]),
        f(lane, &[Is(S4, 0), Is(H8, 5), ElementIs(Shape::H)]),
    ]
}

const fn cipher(opcode: u32) -> [Form; 1] {
    [f(opcode, &[Is(B16, 0), Is(B16, 5)])]
}

const fn hash_words(opcode: u32) -> [Form; 1] {
    [f(opcode, &[Is(S4, 0), Is(S4, 5), Is(S4, 16)])]
}

const fn hash_word(opcode: u32) -> [Form; 1] {
    [f(opcode, &[Is(Shape::Q, 0), Is(Shape::S, 5), Is(S4, 16)])]
}

const fn hash_quads(opcode: u32, last: Shape) -> [Form; 1] {
    [f(opcode, &[Is(Shape::Q, 0), Is(Shape::Q, 5), Is(last, 16)])]
}

const fn hash_update(opcode: u32, shape: Shape) -> [Form; 1] {
    [f(opcode, &[Is(shape, 0), Is(shape, 5)])]
}

const fn mix_bytes(opcode: u32) -> [Form; 1] {
    [f(
        opcode,
        &[Is(B16, 0), Is(B16, 5), Is(B16, 16), Is(B16, 10)],
    )]
}

const fn mix_words(opcode: u32) -> [Form; 1] {
    [f(opcode, &[Is(S4, 0), Is(S4, 5), Picked(Shape::S, 12, 2)])]
}

const fn structure(op: u32, count: u8, only: u8) -> [Form; 2] {
    [
        f(0x0c00_0000 | op, &[List(count), Base])
            .fit(Q | SIZE10)
            .only(only),
        f(0x0c80_0000 | op, &[List(count), After])
            .fit(Q | SIZE10)
            .only(only),
    ]
}

const fn structure_lane(op: u32, count: u8) -> [Form; 2] {
    [
        f(0x0d00_0000 | op, &[ListLane(count), Base]),
        f(0x0d80_0000 | op, &[ListLane(count), AfterElements]),
    ]
}

const fn structures(op: u32, lane: u32, count: u8) -> [Form; 4] {
    let [first, second] = structure(op, count, FULL);
    let [third, fourth] = structure_lane(lane, count);
    [first, second, third, fourth]
}

const fn structures1(load: u32) -> [Form; 10] {
    let [a, b] = structure(load | 0x7000, 1, ALL);
    let [c, d] = structure(load | 0xa000, 2, ALL);
    let [e, g] = structure(load | 0x6000, 3, ALL);
    let [h, i] = structure(load | 0x2000, 4, ALL);
    let [j, k] = structure_lane(load, 1);
    [a, b, c, d, e, g, h, i, j, k]
}

const fn repeat(opcode: u32, count: u8) -> [Form; 2] {
    [
        f(opcode, &[List(count), Base]).fit(Q | SIZE10),
        f(opcode | 0x80_0000, &[List(count), AfterElements]).fit(Q | SIZE10),
    ]
}

const fn lookup(opcode: u32) -> [Form; 1] {
    [f(opcode, &[V(0), Table, V(16)]).fit(Q).only(BYTES)]
}

macro_rules! instructions {
    ($($name:ident = $forms:expr;)*) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        #[repr(u16)]
        pub enum Inst {
            $($name,)*
        }

        pub static FORMS: &[&[Form]] = &[$(&$forms,)*];
        pub static NAMES: &[(&str, Inst)] = &[$((stringify!($name), Inst::$name),)*];
    };
}

instructions! {
    Mov = [
        f(0x2a0003e0, &[R(0), R(16)]).fit(SF),
        f(0x52800000, &[R(0), Move]).fit(SF),
        f(0x12800000, &[R(0), MoveNot]).fit(SF),
        f(0x320003e0, &[Rsp(0), Bits]).fit(SF),
        f(0x11000000, &[Rsp(0), Rsp(5)]).fit(SF),
        f(0x0ea01c00, &[V(0), Same]).fit(Q),
        f(0x6e000400, &[Index5(0), Index4]),
        f(0x4e001c00, &[Index5(0), General(5)]),
        f(0x0e003c00, &[W(0), Index5(5)]).only(WORDS),
        f(0x4e003c00, &[X(0), Index5(5)]).only(DOUBLES),
        f(0x5e000400, &[F(0), Index5(5)]),
    ];
    Movz = [f(0x52800000, &[R(0), Half]).fit(SF)];
    Movn = [f(0x12800000, &[R(0), Half]).fit(SF)];
    Movk = [f(0x72800000, &[R(0), Half]).fit(SF)];
    Adr = [f(0x10000000, &[X(0), Here])];
    Adrp = [f(0x90000000, &[X(0), Page])];

    Add = [
        f(0x0b000000, &[R(0), R(5), Shifted]).fit(SF),
        f(0x11000000, &[Rsp(0), Rsp(5), Add]).fit(SF),
        f(0x51000000, &[Rsp(0), Rsp(5), Subtract]).fit(SF),
        f(0x0b200000, &[Rsp(0), Rsp(5), Extended]).fit(SF),
        same(0, 0x10, FULL), same1(0, 0x10, DOUBLES),
    ];
    Sub = [
        f(0x4b000000, &[R(0), R(5), Shifted]).fit(SF),
        f(0x51000000, &[Rsp(0), Rsp(5), Add]).fit(SF),
        f(0x11000000, &[Rsp(0), Rsp(5), Subtract]).fit(SF),
        f(0x4b200000, &[Rsp(0), Rsp(5), Extended]).fit(SF),
        same(U1, 0x10, FULL), same1(U1, 0x10, DOUBLES),
    ];
    Adds = flags(0x2b000000, 0x31000000, 0x71000000, 0x2b200000);
    Subs = flags(0x6b000000, 0x71000000, 0x31000000, 0x6b200000);
    Cmn = compare(0x2b00001f, 0x3100001f, 0x7100001f, 0x2b20001f);
    Cmp = compare(0x6b00001f, 0x7100001f, 0x3100001f, 0x6b20001f);
    Neg = [f(0x4b0003e0, &[R(0), Shifted]).fit(SF), misc(U1, 0xb, FULL), misc1(U1, 0xb, DOUBLES)];
    Negs = [f(0x6b0003e0, &[R(0), Shifted]).fit(SF)];
    Adc = three(0x1a000000);
    Adcs = three(0x3a000000);
    Sbc = three(0x5a000000);
    Sbcs = three(0x7a000000);
    Ngc = [f(0x5a0003e0, &[R(0), R(16)]).fit(SF)];
    Ngcs = [f(0x7a0003e0, &[R(0), R(16)]).fit(SF)];
    Ccmn = conditional(0x3a400000);
    Ccmp = conditional(0x7a400000);

    And = [
        f(0x0a000000, &[R(0), R(5), Rotated]).fit(SF), f(0x12000000, &[Rsp(0), R(5), Bits]).fit(SF),
        bitwise(0x0e201c00),
    ];
    Orr = [
        f(0x2a000000, &[R(0), R(5), Rotated]).fit(SF), f(0x32000000, &[Rsp(0), R(5), Bits]).fit(SF),
        bitwise(0x0ea01c00),
        f(0x0f001400, &[V(0), Spread]).fit(Q).only(WORDS), f(0x0f009400, &[V(0), Spread]).fit(Q).only(HALVES),
    ];
    Eor = [
        f(0x4a000000, &[R(0), R(5), Rotated]).fit(SF), f(0x52000000, &[Rsp(0), R(5), Bits]).fit(SF),
        bitwise(0x2e201c00),
    ];
    Ands = [
        f(0x6a000000, &[R(0), R(5), Rotated]).fit(SF),
        f(0x72000000, &[R(0), R(5), Bits]).fit(SF),
    ];
    Bic = [
        f(0x0a200000, &[R(0), R(5), Rotated]).fit(SF), f(0x12000000, &[Rsp(0), R(5), NotBits]).fit(SF),
        bitwise(0x0e601c00),
        f(0x2f001400, &[V(0), Spread]).fit(Q).only(WORDS), f(0x2f009400, &[V(0), Spread]).fit(Q).only(HALVES),
    ];
    Orn = [
        f(0x2a200000, &[R(0), R(5), Rotated]).fit(SF), f(0x32000000, &[Rsp(0), R(5), NotBits]).fit(SF),
        bitwise(0x0ee01c00),
    ];
    Eon = [
        f(0x4a200000, &[R(0), R(5), Rotated]).fit(SF),
        f(0x52000000, &[Rsp(0), R(5), NotBits]).fit(SF),
    ];
    Bics = [f(0x6a200000, &[R(0), R(5), Rotated]).fit(SF), f(0x72000000, &[R(0), R(5), NotBits]).fit(SF)];
    Tst = [f(0x6a00001f, &[R(5), Rotated]).fit(SF), f(0x7200001f, &[R(5), Bits]).fit(SF)];
    Mvn = [f(0x2a2003e0, &[R(0), Rotated]).fit(SF), f(0x2e205800, &[V(0), V(5)]).fit(Q).only(BYTES)];

    Sbfm = field(0x13000000, Below(16), Below(10));
    Bfm = field(0x33000000, Below(16), Below(10));
    Ubfm = field(0x53000000, Below(16), Below(10));
    Sbfiz = field(0x13000000, Lsb, Count);
    Bfi = field(0x33000000, Lsb, Count);
    Ubfiz = field(0x53000000, Lsb, Count);
    Sbfx = field(0x13000000, Below(16), Last);
    Bfxil = field(0x33000000, Below(16), Last);
    Ubfx = field(0x53000000, Below(16), Last);
    Bfc = [f(0x330003e0, &[R(0), Lsb, Count]).fit(SF | N)];
    Extr = [f(0x13800000, &[R(0), R(5), R(16), Below(10)]).fit(SF | N)];
    Lsl = [f(0x53000000, &[R(0), R(5), Left]).fit(SF | N), f(0x1ac02000, &[R(0), R(5), R(16)]).fit(SF)];
    Lsr = [f(0x53007c00, &[R(0), R(5), Below(16)]).fit(SF | N | TOP), f(0x1ac02400, &[R(0), R(5), R(16)]).fit(SF)];
    Asr = [f(0x13007c00, &[R(0), R(5), Below(16)]).fit(SF | N | TOP), f(0x1ac02800, &[R(0), R(5), R(16)]).fit(SF)];
    Ror = [f(0x13800000, &[R(0), Both, Below(10)]).fit(SF | N), f(0x1ac02c00, &[R(0), R(5), R(16)]).fit(SF)];
    Lslv = three(0x1ac02000);
    Lsrv = three(0x1ac02400);
    Asrv = three(0x1ac02800);
    Rorv = three(0x1ac02c00);
    Sxtb = [f(0x13001c00, &[W(0), W(5)]), f(0x93401c00, &[X(0), Any(5)])];
    Sxth = [f(0x13003c00, &[W(0), W(5)]), f(0x93403c00, &[X(0), Any(5)])];
    Sxtw = [f(0x93407c00, &[X(0), Any(5)])];
    Uxtb = [f(0x53001c00, &[Any(0), W(5)])];
    Uxth = [f(0x53003c00, &[Any(0), W(5)])];
    Uxtw = [f(0xd3407c00, &[X(0), Any(5)])];

    Csel = select(0x1a800000);
    Csinc = select(0x1a800400);
    Csinv = select(0x5a800000);
    Csneg = select(0x5a800400);
    Cset = [f(0x1a9f07e0, &[R(0), Inverse]).fit(SF)];
    Csetm = [f(0x5a9f03e0, &[R(0), Inverse]).fit(SF)];
    Cinc = step(0x1a800400);
    Cinv = step(0x5a800000);
    Cneg = step(0x5a800400);

    Rbit = [two(0x5ac00000)[0], f(0x2e605800, &[V(0), V(5)]).fit(Q).only(BYTES)];
    Rev16 = [two(0x5ac00400)[0], misc(0, 1, BYTES)];
    Rev = [f(0x5ac00800, &[W(0), W(5)]), f(0xdac00c00, &[X(0), X(5)])];
    Rev32 = [f(0xdac00800, &[X(0), X(5)]), misc(U1, 0, BYTES | HALVES)];
    Rev64 = [f(0xdac00c00, &[X(0), X(5)]), misc(0, 0, BHS)];
    Clz = [two(0x5ac01000)[0], misc(U1, 4, BHS)];
    Cls = [two(0x5ac01400)[0], misc(0, 4, BHS)];
    Ctz = two(0x5ac01800);
    Cnt = [two(0x5ac01c00)[0], misc(0, 5, BYTES)];
    Abs = [two(0x5ac02000)[0], misc(0, 0xb, FULL), misc1(0, 0xb, DOUBLES)];
    Smax = minmax(0x1ac06000, 0x11c00000, Signed8, 0, 0xc);
    Umax = minmax(0x1ac06400, 0x11c40000, U(10, 8), U1, 0xc);
    Smin = minmax(0x1ac06800, 0x11c80000, Signed8, 0, 0xd);
    Umin = minmax(0x1ac06c00, 0x11cc0000, U(10, 8), U1, 0xd);
    Udiv = three(0x1ac00800);
    Sdiv = three(0x1ac00c00);
    Crc32b = check(0x1ac04000);
    Crc32h = check(0x1ac04400);
    Crc32w = check(0x1ac04800);
    Crc32x = [f(0x9ac04c00, &[W(0), W(5), X(16)])];
    Crc32cb = check(0x1ac05000);
    Crc32ch = check(0x1ac05400);
    Crc32cw = check(0x1ac05800);
    Crc32cx = [f(0x9ac05c00, &[W(0), W(5), X(16)])];
    Madd = multiply(0x1b000000);
    Msub = multiply(0x1b008000);
    Mul = [three(0x1b007c00)[0], same(0, 0x13, BHS), by_lane(0, 8)];
    Mneg = three(0x1b00fc00);
    Smaddl = long(0x9b200000);
    Smsubl = long(0x9b208000);
    Umaddl = long(0x9ba00000);
    Umsubl = long(0x9ba08000);
    Smnegl = [f(0x9b20fc00, &[X(0), W(5), W(16)])];
    Umnegl = [f(0x9ba0fc00, &[X(0), W(5), W(16)])];
    Smulh = [f(0x9b407c00, &[X(0), X(5), X(16)])];
    Umulh = [f(0x9bc07c00, &[X(0), X(5), X(16)])];

    B = [f(0x14000000, &[Rel26])];
    Bl = [f(0x94000000, &[Rel26])];
    Beq = cond(0x54000000);
    Bne = cond(0x54000001);
    Bhs = cond(0x54000002);
    Blo = cond(0x54000003);
    Bmi = cond(0x54000004);
    Bpl = cond(0x54000005);
    Bvs = cond(0x54000006);
    Bvc = cond(0x54000007);
    Bhi = cond(0x54000008);
    Bls = cond(0x54000009);
    Bge = cond(0x5400000a);
    Blt = cond(0x5400000b);
    Bgt = cond(0x5400000c);
    Ble = cond(0x5400000d);
    Bal = cond(0x5400000e);
    Bnv = cond(0x5400000f);
    Bceq = cond(0x54000010);
    Bcne = cond(0x54000011);
    Bchs = cond(0x54000012);
    Bclo = cond(0x54000013);
    Bcmi = cond(0x54000014);
    Bcpl = cond(0x54000015);
    Bcvs = cond(0x54000016);
    Bcvc = cond(0x54000017);
    Bchi = cond(0x54000018);
    Bcls = cond(0x54000019);
    Bcge = cond(0x5400001a);
    Bclt = cond(0x5400001b);
    Bcgt = cond(0x5400001c);
    Bcle = cond(0x5400001d);
    Bcal = cond(0x5400001e);
    Bcnv = cond(0x5400001f);
    Cbz = [f(0x34000000, &[R(0), Rel19]).fit(SF)];
    Cbnz = [f(0x35000000, &[R(0), Rel19]).fit(SF)];
    Tbz = [f(0x36000000, &[R(0), Bit, Rel14])];
    Tbnz = [f(0x37000000, &[R(0), Bit, Rel14])];
    Br = [f(0xd61f0000, &[X(5)])];
    Blr = [f(0xd63f0000, &[X(5)])];
    Ret = [f(0xd65f03c0, &[]), f(0xd65f0000, &[X(5)])];
    Eret = plain(0xd69f03e0);
    Drps = plain(0xd6bf03e0);
    Braa = [f(0xd71f0800, &[X(5), Xsp(0)])];
    Brab = [f(0xd71f0c00, &[X(5), Xsp(0)])];
    Blraa = [f(0xd73f0800, &[X(5), Xsp(0)])];
    Blrab = [f(0xd73f0c00, &[X(5), Xsp(0)])];
    Braaz = [f(0xd61f081f, &[X(5)])];
    Brabz = [f(0xd61f0c1f, &[X(5)])];
    Blraaz = [f(0xd63f081f, &[X(5)])];
    Blrabz = [f(0xd63f0c1f, &[X(5)])];
    Retaa = plain(0xd65f0bff);
    Retab = plain(0xd65f0fff);
    Eretaa = plain(0xd69f0bff);
    Eretab = plain(0xd69f0fff);

    Svc = exception(0xd4000001);
    Hvc = exception(0xd4000002);
    Smc = exception(0xd4000003);
    Brk = exception(0xd4200000);
    Hlt = exception(0xd4400000);
    Dcps1 = [f(0xd4a00001, &[]), f(0xd4a00001, &[U(5, 16)])];
    Dcps2 = [f(0xd4a00002, &[]), f(0xd4a00002, &[U(5, 16)])];
    Dcps3 = [f(0xd4a00003, &[]), f(0xd4a00003, &[U(5, 16)])];
    Udf = [f(0x00000000, &[U(0, 16)])];
    Hint = [f(0xd503201f, &[U(5, 7)])];
    Nop = plain(0xd503201f);
    Yield = plain(0xd503203f);
    Wfe = plain(0xd503205f);
    Wfi = plain(0xd503207f);
    Sev = plain(0xd503209f);
    Sevl = plain(0xd50320bf);
    Dgh = plain(0xd50320df);
    Xpaclri = plain(0xd50320ff);
    Pacia1716 = plain(0xd503211f);
    Pacib1716 = plain(0xd503215f);
    Autia1716 = plain(0xd503219f);
    Autib1716 = plain(0xd50321df);
    Esb = plain(0xd503221f);
    Csdb = plain(0xd503229f);
    Clrbhb = plain(0xd50322df);
    Paciaz = plain(0xd503231f);
    Paciasp = plain(0xd503233f);
    Pacibz = plain(0xd503235f);
    Pacibsp = plain(0xd503237f);
    Autiaz = plain(0xd503239f);
    Autiasp = plain(0xd50323bf);
    Autibz = plain(0xd50323df);
    Autibsp = plain(0xd50323ff);
    Wfet = [f(0xd5031000, &[X(0)])];
    Wfit = [f(0xd5031020, &[X(0)])];
    Clrex = [f(0xd5033f5f, &[]), f(0xd503305f, &[U(8, 4)])];
    Dsb = [f(0xd503309f, &[U(8, 4)]), f(0xd503323f, &[Domain])];
    Dmb = barrier(0xd50330bf);
    Isb = [f(0xd5033fdf, &[]), f(0xd50330df, &[U(8, 4)])];
    Sb = plain(0xd50330ff);
    Ssbb = plain(0xd503309f);
    Pssbb = plain(0xd503349f);
    Cfinv = plain(0xd500401f);
    Xaflag = plain(0xd500403f);
    Axflag = plain(0xd500405f);
    Rmif = [f(0xba000400, &[X(5), U(15, 6), U(0, 4)])];
    Setf8 = [f(0x3a00080d, &[W(5)])];
    Setf16 = [f(0x3a00480d, &[W(5)])];
    Mrs = [f(0xd5200000, &[X(0), System])];
    Msr = [f(0xd5000000, &[System, X(0)]), f(0xd500001f, &[State, U(8, 4)])];
    Sys = [f(0xd5080000, &[System, X(0)]), f(0xd508001f, &[System])];
    Sysl = [f(0xd5280000, &[X(0), System])];

    Pacia = sign(0xdac10000);
    Pacib = sign(0xdac10400);
    Pacda = sign(0xdac10800);
    Pacdb = sign(0xdac10c00);
    Autia = sign(0xdac11000);
    Autib = sign(0xdac11400);
    Autda = sign(0xdac11800);
    Autdb = sign(0xdac11c00);
    Paciza = [f(0xdac123e0, &[X(0)])];
    Pacizb = [f(0xdac127e0, &[X(0)])];
    Pacdza = [f(0xdac12be0, &[X(0)])];
    Pacdzb = [f(0xdac12fe0, &[X(0)])];
    Autiza = [f(0xdac133e0, &[X(0)])];
    Autizb = [f(0xdac137e0, &[X(0)])];
    Autdza = [f(0xdac13be0, &[X(0)])];
    Autdzb = [f(0xdac13fe0, &[X(0)])];
    Xpaci = [f(0xdac143e0, &[X(0)])];
    Xpacd = [f(0xdac147e0, &[X(0)])];
    Pacga = [f(0x9ac03000, &[X(0), X(5), Xsp(16)])];
    Ldraa = signed(0xf8200400);
    Ldrab = signed(0xf8a00400);

    Irg = [f(0x9ac01000, &[Xsp(0), Xsp(5), X(16)]), f(0x9adf1000, &[Xsp(0), Xsp(5)])];
    Gmi = [f(0x9ac01400, &[X(0), Xsp(5), X(16)])];
    Subp = [f(0x9ac00000, &[X(0), Xsp(5), Xsp(16)])];
    Subps = [f(0xbac00000, &[X(0), Xsp(5), Xsp(16)])];
    Cmpp = [f(0xbac0001f, &[Xsp(5), Xsp(16)])];
    Addg = [f(0x91800000, &[Xsp(0), Xsp(5), Times(16, 6, 4), U(10, 4)])];
    Subg = [f(0xd1800000, &[Xsp(0), Xsp(5), Times(16, 6, 4), U(10, 4)])];
    Stg = tags(0xd9200000);
    Stzg = tags(0xd9600000);
    St2g = tags(0xd9a00000);
    Stz2g = tags(0xd9e00000);
    Ldg = [f(0xd9600000, &[X(0), Far(Mode::Offset)])];
    Ldgm = [f(0xd9e00000, &[X(0), Base])];
    Stgm = [f(0xd9a00000, &[X(0), Base])];
    Stzgm = [f(0xd9200000, &[X(0), Base])];
    Stgp = pair_x(0x68000000, ALL, QUAD);

    Ldr = whole(0x400000, true);
    Str = whole(0, false);
    Ldrb = small(0x38400000, BYTES);
    Strb = small(0x38000000, BYTES);
    Ldrh = small(0x38400000, HALVES);
    Strh = small(0x38000000, HALVES);
    Ldrsb = both(small(0x38c00000, BYTES), access(0x38800000, X(0), BYTES, SIZE30));
    Ldrsh = both(small(0x38c00000, HALVES), access(0x38800000, X(0), HALVES, SIZE30));
    Ldrsw = {
        let [a, b, c, d, e] = access(0x38800000, X(0), WORDS, SIZE30);
        [a, b, c, d, e, f(0x98000000, &[X(0), Literal])]
    };
    Ldur = unscaled(0x400000);
    Stur = unscaled(0);
    Ldurb = offset(0x38400000, W(0), BYTES);
    Sturb = offset(0x38000000, W(0), BYTES);
    Ldurh = offset(0x38400000, W(0), HALVES);
    Sturh = offset(0x38000000, W(0), HALVES);
    Ldursb = widening(0x38800000, BYTES);
    Ldursh = widening(0x38800000, HALVES);
    Ldursw = offset(0x38800000, X(0), WORDS);
    Ldtr = offset(0x38400800, R(0), SD);
    Sttr = offset(0x38000800, R(0), SD);
    Ldtrb = offset(0x38400800, W(0), BYTES);
    Sttrb = offset(0x38000800, W(0), BYTES);
    Ldtrh = offset(0x38400800, W(0), HALVES);
    Sttrh = offset(0x38000800, W(0), HALVES);
    Ldtrsb = widening(0x38800800, BYTES);
    Ldtrsh = widening(0x38800800, HALVES);
    Ldtrsw = offset(0x38800800, X(0), WORDS);
    Ldp = pair(0x400000);
    Stp = pair(0);
    Ldnp = pair_far(0x400000);
    Stnp = pair_far(0);
    Ldpsw = pair_x(0x68400000, WORDS, 0);
    Prfm = [
        f(0xf9800000, &[U(0, 5), Scaled]).only(DOUBLES), f(0xf8800000, &[U(0, 5), Near(Mode::Offset)]),
        f(0xf8a00800, &[U(0, 5), Indexed]).only(DOUBLES), f(0xd8000000, &[U(0, 5), Literal]),
    ];
    Prfum = [f(0xf8800000, &[U(0, 5), Near(Mode::Offset)])];

    Ldxr = direct(0x085f7c00);
    Ldxrb = direct_w(0x085f7c00, BYTES);
    Ldxrh = direct_w(0x085f7c00, HALVES);
    Ldaxr = direct(0x085ffc00);
    Ldaxrb = direct_w(0x085ffc00, BYTES);
    Ldaxrh = direct_w(0x085ffc00, HALVES);
    Stxr = exclusive(0x08007c00);
    Stxrb = exclusive_w(0x08007c00, BYTES);
    Stxrh = exclusive_w(0x08007c00, HALVES);
    Stlxr = exclusive(0x0800fc00);
    Stlxrb = exclusive_w(0x0800fc00, BYTES);
    Stlxrh = exclusive_w(0x0800fc00, HALVES);
    Ldxp = [f(0x887f0000, &[R(0), R(10), Base]).fit(SZ30)];
    Ldaxp = [f(0x887f8000, &[R(0), R(10), Base]).fit(SZ30)];
    Stxp = [f(0x88200000, &[W(16), R(0), R(10), Base]).fit(SZ30)];
    Stlxp = [f(0x88208000, &[W(16), R(0), R(10), Base]).fit(SZ30)];
    Ldar = direct(0x08dffc00);
    Ldarb = direct_w(0x08dffc00, BYTES);
    Ldarh = direct_w(0x08dffc00, HALVES);
    Stlr = [
        f(0x089ffc00, &[R(0), Base]).fit(SIZE30),
        f(0x99800800, &[W(0), Step(Pre, -4)]), f(0xd9800800, &[X(0), Step(Pre, -8)]),
    ];
    Stlrb = direct_w(0x089ffc00, BYTES);
    Stlrh = direct_w(0x089ffc00, HALVES);
    Ldlar = direct(0x08df7c00);
    Ldlarb = direct_w(0x08df7c00, BYTES);
    Ldlarh = direct_w(0x08df7c00, HALVES);
    Stllr = direct(0x089f7c00);
    Stllrb = direct_w(0x089f7c00, BYTES);
    Stllrh = direct_w(0x089f7c00, HALVES);
    Ldapr = [
        f(0x38bfc000, &[R(0), Base]).fit(SIZE30),
        f(0x99c00800, &[W(0), Step(Post, 4)]), f(0xd9c00800, &[X(0), Step(Post, 8)]),
    ];
    Ldaprb = direct_w(0x38bfc000, BYTES);
    Ldaprh = direct_w(0x38bfc000, HALVES);
    Ldapur = [
        f(0x19400000, &[R(0), Near(Mode::Offset)]).fit(SIZE30),
        f(0x1d400800, &[F(0), Near(Mode::Offset)]).fit(SIZE30),
        f(0x1dc00800, &[Is(Shape::Q, 0), Near(Mode::Offset)]),
    ];
    Stlur = [
        f(0x19000000, &[R(0), Near(Mode::Offset)]).fit(SIZE30),
        f(0x1d000800, &[F(0), Near(Mode::Offset)]).fit(SIZE30),
        f(0x1d800800, &[Is(Shape::Q, 0), Near(Mode::Offset)]),
    ];
    Ldapurb = offset(0x19400000, W(0), BYTES);
    Stlurb = offset(0x19000000, W(0), BYTES);
    Ldapurh = offset(0x19400000, W(0), HALVES);
    Stlurh = offset(0x19000000, W(0), HALVES);
    Ldapursb = widening(0x19800000, BYTES);
    Ldapursh = widening(0x19800000, HALVES);
    Ldapursw = offset(0x19800000, X(0), WORDS);
    Ldiapp = [
        f(0x99401800, &[W(0), W(16), Base]), f(0xd9401800, &[X(0), X(16), Base]),
        f(0x99400800, &[W(0), W(16), Step(Post, 8)]), f(0xd9400800, &[X(0), X(16), Step(Post, 16)]),
    ];
    Stilp = [
        f(0x99001800, &[W(0), W(16), Base]), f(0xd9001800, &[X(0), X(16), Base]),
        f(0x99000800, &[W(0), W(16), Step(Pre, -8)]), f(0xd9000800, &[X(0), X(16), Step(Pre, -16)]),
    ];
    Ldap1 = [f(0x0d418400, &[ListTop, Base])];
    Stl1 = [f(0x0d018400, &[ListTop, Base])];
    Ld64b = [f(0xf83fd000, &[EvenX(0), Base])];
    St64b = [f(0xf83f9000, &[EvenX(0), Base])];
    St64bv = [f(0xf820b000, &[X(16), EvenX(0), Base])];
    St64bv0 = [f(0xf820a000, &[X(16), EvenX(0), Base])];

    Cas = atomic(0x08a07c00);
    Casb = exclusive_w(0x08a07c00, BYTES);
    Cash = exclusive_w(0x08a07c00, HALVES);
    Casa = atomic(0x08e07c00);
    Casab = exclusive_w(0x08e07c00, BYTES);
    Casah = exclusive_w(0x08e07c00, HALVES);
    Casl = atomic(0x08a0fc00);
    Caslb = exclusive_w(0x08a0fc00, BYTES);
    Caslh = exclusive_w(0x08a0fc00, HALVES);
    Casal = atomic(0x08e0fc00);
    Casalb = exclusive_w(0x08e0fc00, BYTES);
    Casalh = exclusive_w(0x08e0fc00, HALVES);
    Casp = swap_pair(0x08207c00);
    Caspa = swap_pair(0x08607c00);
    Caspl = swap_pair(0x0820fc00);
    Caspal = swap_pair(0x0860fc00);
    Swp = atomic(0x38208000);
    Swpb = exclusive_w(0x38208000, BYTES);
    Swph = exclusive_w(0x38208000, HALVES);
    Swpa = atomic(0x38a08000);
    Swpab = exclusive_w(0x38a08000, BYTES);
    Swpah = exclusive_w(0x38a08000, HALVES);
    Swpl = atomic(0x38608000);
    Swplb = exclusive_w(0x38608000, BYTES);
    Swplh = exclusive_w(0x38608000, HALVES);
    Swpal = atomic(0x38e08000);
    Swpalb = exclusive_w(0x38e08000, BYTES);
    Swpalh = exclusive_w(0x38e08000, HALVES);
    Ldadd = atomic(0x38200000);
    Ldaddb = exclusive_w(0x38200000, BYTES);
    Ldaddh = exclusive_w(0x38200000, HALVES);
    Ldadda = atomic(0x38a00000);
    Ldaddab = exclusive_w(0x38a00000, BYTES);
    Ldaddah = exclusive_w(0x38a00000, HALVES);
    Ldaddl = atomic(0x38600000);
    Ldaddlb = exclusive_w(0x38600000, BYTES);
    Ldaddlh = exclusive_w(0x38600000, HALVES);
    Ldaddal = atomic(0x38e00000);
    Ldaddalb = exclusive_w(0x38e00000, BYTES);
    Ldaddalh = exclusive_w(0x38e00000, HALVES);
    Ldclr = atomic(0x38201000);
    Ldclrb = exclusive_w(0x38201000, BYTES);
    Ldclrh = exclusive_w(0x38201000, HALVES);
    Ldclra = atomic(0x38a01000);
    Ldclrab = exclusive_w(0x38a01000, BYTES);
    Ldclrah = exclusive_w(0x38a01000, HALVES);
    Ldclrl = atomic(0x38601000);
    Ldclrlb = exclusive_w(0x38601000, BYTES);
    Ldclrlh = exclusive_w(0x38601000, HALVES);
    Ldclral = atomic(0x38e01000);
    Ldclralb = exclusive_w(0x38e01000, BYTES);
    Ldclralh = exclusive_w(0x38e01000, HALVES);
    Ldeor = atomic(0x38202000);
    Ldeorb = exclusive_w(0x38202000, BYTES);
    Ldeorh = exclusive_w(0x38202000, HALVES);
    Ldeora = atomic(0x38a02000);
    Ldeorab = exclusive_w(0x38a02000, BYTES);
    Ldeorah = exclusive_w(0x38a02000, HALVES);
    Ldeorl = atomic(0x38602000);
    Ldeorlb = exclusive_w(0x38602000, BYTES);
    Ldeorlh = exclusive_w(0x38602000, HALVES);
    Ldeoral = atomic(0x38e02000);
    Ldeoralb = exclusive_w(0x38e02000, BYTES);
    Ldeoralh = exclusive_w(0x38e02000, HALVES);
    Ldset = atomic(0x38203000);
    Ldsetb = exclusive_w(0x38203000, BYTES);
    Ldseth = exclusive_w(0x38203000, HALVES);
    Ldseta = atomic(0x38a03000);
    Ldsetab = exclusive_w(0x38a03000, BYTES);
    Ldsetah = exclusive_w(0x38a03000, HALVES);
    Ldsetl = atomic(0x38603000);
    Ldsetlb = exclusive_w(0x38603000, BYTES);
    Ldsetlh = exclusive_w(0x38603000, HALVES);
    Ldsetal = atomic(0x38e03000);
    Ldsetalb = exclusive_w(0x38e03000, BYTES);
    Ldsetalh = exclusive_w(0x38e03000, HALVES);
    Ldsmax = atomic(0x38204000);
    Ldsmaxb = exclusive_w(0x38204000, BYTES);
    Ldsmaxh = exclusive_w(0x38204000, HALVES);
    Ldsmaxa = atomic(0x38a04000);
    Ldsmaxab = exclusive_w(0x38a04000, BYTES);
    Ldsmaxah = exclusive_w(0x38a04000, HALVES);
    Ldsmaxl = atomic(0x38604000);
    Ldsmaxlb = exclusive_w(0x38604000, BYTES);
    Ldsmaxlh = exclusive_w(0x38604000, HALVES);
    Ldsmaxal = atomic(0x38e04000);
    Ldsmaxalb = exclusive_w(0x38e04000, BYTES);
    Ldsmaxalh = exclusive_w(0x38e04000, HALVES);
    Ldsmin = atomic(0x38205000);
    Ldsminb = exclusive_w(0x38205000, BYTES);
    Ldsminh = exclusive_w(0x38205000, HALVES);
    Ldsmina = atomic(0x38a05000);
    Ldsminab = exclusive_w(0x38a05000, BYTES);
    Ldsminah = exclusive_w(0x38a05000, HALVES);
    Ldsminl = atomic(0x38605000);
    Ldsminlb = exclusive_w(0x38605000, BYTES);
    Ldsminlh = exclusive_w(0x38605000, HALVES);
    Ldsminal = atomic(0x38e05000);
    Ldsminalb = exclusive_w(0x38e05000, BYTES);
    Ldsminalh = exclusive_w(0x38e05000, HALVES);
    Ldumax = atomic(0x38206000);
    Ldumaxb = exclusive_w(0x38206000, BYTES);
    Ldumaxh = exclusive_w(0x38206000, HALVES);
    Ldumaxa = atomic(0x38a06000);
    Ldumaxab = exclusive_w(0x38a06000, BYTES);
    Ldumaxah = exclusive_w(0x38a06000, HALVES);
    Ldumaxl = atomic(0x38606000);
    Ldumaxlb = exclusive_w(0x38606000, BYTES);
    Ldumaxlh = exclusive_w(0x38606000, HALVES);
    Ldumaxal = atomic(0x38e06000);
    Ldumaxalb = exclusive_w(0x38e06000, BYTES);
    Ldumaxalh = exclusive_w(0x38e06000, HALVES);
    Ldumin = atomic(0x38207000);
    Lduminb = exclusive_w(0x38207000, BYTES);
    Lduminh = exclusive_w(0x38207000, HALVES);
    Ldumina = atomic(0x38a07000);
    Lduminab = exclusive_w(0x38a07000, BYTES);
    Lduminah = exclusive_w(0x38a07000, HALVES);
    Lduminl = atomic(0x38607000);
    Lduminlb = exclusive_w(0x38607000, BYTES);
    Lduminlh = exclusive_w(0x38607000, HALVES);
    Lduminal = atomic(0x38e07000);
    Lduminalb = exclusive_w(0x38e07000, BYTES);
    Lduminalh = exclusive_w(0x38e07000, HALVES);
    Stadd = quiet(0x3820001f);
    Staddb = quiet_w(0x3820001f, BYTES);
    Staddh = quiet_w(0x3820001f, HALVES);
    Staddl = quiet(0x3860001f);
    Staddlb = quiet_w(0x3860001f, BYTES);
    Staddlh = quiet_w(0x3860001f, HALVES);
    Stclr = quiet(0x3820101f);
    Stclrb = quiet_w(0x3820101f, BYTES);
    Stclrh = quiet_w(0x3820101f, HALVES);
    Stclrl = quiet(0x3860101f);
    Stclrlb = quiet_w(0x3860101f, BYTES);
    Stclrlh = quiet_w(0x3860101f, HALVES);
    Steor = quiet(0x3820201f);
    Steorb = quiet_w(0x3820201f, BYTES);
    Steorh = quiet_w(0x3820201f, HALVES);
    Steorl = quiet(0x3860201f);
    Steorlb = quiet_w(0x3860201f, BYTES);
    Steorlh = quiet_w(0x3860201f, HALVES);
    Stset = quiet(0x3820301f);
    Stsetb = quiet_w(0x3820301f, BYTES);
    Stseth = quiet_w(0x3820301f, HALVES);
    Stsetl = quiet(0x3860301f);
    Stsetlb = quiet_w(0x3860301f, BYTES);
    Stsetlh = quiet_w(0x3860301f, HALVES);
    Stsmax = quiet(0x3820401f);
    Stsmaxb = quiet_w(0x3820401f, BYTES);
    Stsmaxh = quiet_w(0x3820401f, HALVES);
    Stsmaxl = quiet(0x3860401f);
    Stsmaxlb = quiet_w(0x3860401f, BYTES);
    Stsmaxlh = quiet_w(0x3860401f, HALVES);
    Stsmin = quiet(0x3820501f);
    Stsminb = quiet_w(0x3820501f, BYTES);
    Stsminh = quiet_w(0x3820501f, HALVES);
    Stsminl = quiet(0x3860501f);
    Stsminlb = quiet_w(0x3860501f, BYTES);
    Stsminlh = quiet_w(0x3860501f, HALVES);
    Stumax = quiet(0x3820601f);
    Stumaxb = quiet_w(0x3820601f, BYTES);
    Stumaxh = quiet_w(0x3820601f, HALVES);
    Stumaxl = quiet(0x3860601f);
    Stumaxlb = quiet_w(0x3860601f, BYTES);
    Stumaxlh = quiet_w(0x3860601f, HALVES);
    Stumin = quiet(0x3820701f);
    Stuminb = quiet_w(0x3820701f, BYTES);
    Stuminh = quiet_w(0x3820701f, HALVES);
    Stuminl = quiet(0x3860701f);
    Stuminlb = quiet_w(0x3860701f, BYTES);
    Stuminlh = quiet_w(0x3860701f, HALVES);
    Ldclrp = atomic_pair(0x19201000);
    Ldclrpa = atomic_pair(0x19a01000);
    Ldclrpl = atomic_pair(0x19601000);
    Ldclrpal = atomic_pair(0x19e01000);
    Ldsetp = atomic_pair(0x19203000);
    Ldsetpa = atomic_pair(0x19a03000);
    Ldsetpl = atomic_pair(0x19603000);
    Ldsetpal = atomic_pair(0x19e03000);
    Swpp = atomic_pair(0x19208000);
    Swppa = atomic_pair(0x19a08000);
    Swppl = atomic_pair(0x19608000);
    Swppal = atomic_pair(0x19e08000);

    Fmov = [
        float2(0x1e204000),
        f(0x1e260000, &[W(0), Is(Shape::S, 5)]), f(0x1e270000, &[Is(Shape::S, 0), W(5)]),
        f(0x9e660000, &[X(0), Is(Shape::D, 5)]), f(0x9e670000, &[Is(Shape::D, 0), X(5)]),
        f(0x1ee60000, &[W(0), Is(Shape::H, 5)]), f(0x1ee70000, &[Is(Shape::H, 0), W(5)]),
        f(0x9ee60000, &[X(0), Is(Shape::H, 5)]), f(0x9ee70000, &[Is(Shape::H, 0), X(5)]),
        f(0x1e201000, &[F(0), Real(13)]).fit(FTYPE).only(HSD),
        f(0x1e2703e0, &[Is(Shape::S, 0), RealZero]), f(0x9e6703e0, &[Is(Shape::D, 0), RealZero]),
        f(0x1ee703e0, &[Is(Shape::H, 0), RealZero]),
        f(0x9eae0000, &[X(0), Top(5)]), f(0x9eaf0000, &[Top(0), X(5)]),
        f(0x0f00f400, &[WordV(0), RealSplit]).fit(Q), f(0x6f00f400, &[Is(D2, 0), RealSplit]),
        f(0x0f00fc00, &[HalfV(0), RealSplit]).fit(Q),
    ];
    Fabs = rounds(0x1e20c000, 0, A1, 0x0f);
    Fneg = rounds(0x1e214000, U1, A1, 0x0f);
    Fsqrt = rounds(0x1e21c000, U1, A1, 0x1f);
    Frintn = rounds(0x1e244000, 0, 0, 0x18);
    Frintp = rounds(0x1e24c000, 0, A1, 0x18);
    Frintm = rounds(0x1e254000, 0, 0, 0x19);
    Frintz = rounds(0x1e25c000, 0, A1, 0x19);
    Frinta = rounds(0x1e264000, U1, 0, 0x18);
    Frintx = rounds(0x1e274000, U1, 0, 0x19);
    Frinti = rounds(0x1e27c000, U1, A1, 0x19);
    Frint32z = rounds_sized(0x1e284000, 0, 0x1e);
    Frint32x = rounds_sized(0x1e28c000, U1, 0x1e);
    Frint64z = rounds_sized(0x1e294000, 0, 0x1f);
    Frint64x = rounds_sized(0x1e29c000, U1, 0x1f);
    Fcvt = [
        f(0x1e22c000, &[Is(Shape::D, 0), Is(Shape::S, 5)]), f(0x1e624000, &[Is(Shape::S, 0), Is(Shape::D, 5)]),
        f(0x1e23c000, &[Is(Shape::H, 0), Is(Shape::S, 5)]), f(0x1ee24000, &[Is(Shape::S, 0), Is(Shape::H, 5)]),
        f(0x1e63c000, &[Is(Shape::H, 0), Is(Shape::D, 5)]), f(0x1ee2c000, &[Is(Shape::D, 0), Is(Shape::H, 5)]),
    ];
    Bfcvt = [f(0x1e634000, &[Is(Shape::H, 0), Is(Shape::S, 5)])];
    Fmul = {
        let [a, b, c, d] = real_lane(0, 9);
        [float3(0x1e200800), real(U1, 0, 0x1b), real_h(U1, 0, 0x1b), a, b, c, d]
    };
    Fdiv = [float3(0x1e201800), real(U1, 0, 0x1f), real_h(U1, 0, 0x1f)];
    Fadd = [float3(0x1e202800), real(0, 0, 0x1a), real_h(0, 0, 0x1a)];
    Fsub = [float3(0x1e203800), real(0, A1, 0x1a), real_h(0, A1, 0x1a)];
    Fmax = [float3(0x1e204800), real(0, 0, 0x1e), real_h(0, 0, 0x1e)];
    Fmin = [float3(0x1e205800), real(0, A1, 0x1e), real_h(0, A1, 0x1e)];
    Fmaxnm = [float3(0x1e206800), real(0, 0, 0x18), real_h(0, 0, 0x18)];
    Fminnm = [float3(0x1e207800), real(0, A1, 0x18), real_h(0, A1, 0x18)];
    Fnmul = [float3(0x1e208800)];
    Fmadd = [f(0x1f000000, &[F(0), F(5), F(16), F(10)]).fit(FTYPE).only(HSD)];
    Fmsub = [f(0x1f008000, &[F(0), F(5), F(16), F(10)]).fit(FTYPE).only(HSD)];
    Fnmadd = [f(0x1f200000, &[F(0), F(5), F(16), F(10)]).fit(FTYPE).only(HSD)];
    Fnmsub = [f(0x1f208000, &[F(0), F(5), F(16), F(10)]).fit(FTYPE).only(HSD)];
    Fcmp = [
        f(0x1e202000, &[F(5), F(16)]).fit(FTYPE).only(HSD), f(0x1e202008, &[F(5), RealZero]).fit(FTYPE).only(HSD),
    ];
    Fcmpe = [
        f(0x1e202010, &[F(5), F(16)]).fit(FTYPE).only(HSD), f(0x1e202018, &[F(5), RealZero]).fit(FTYPE).only(HSD),
    ];
    Fccmp = [f(0x1e200400, &[F(5), F(16), U(0, 4), Test(12)]).fit(FTYPE).only(HSD)];
    Fccmpe = [f(0x1e200410, &[F(5), F(16), U(0, 4), Test(12)]).fit(FTYPE).only(HSD)];
    Fcsel = [f(0x1e200c00, &[F(0), F(5), F(16), Test(12)]).fit(FTYPE).only(HSD)];
    Fcvtns = convert(0x000000, 0, 0, 0x1a);
    Fcvtnu = convert(0x010000, U1, 0, 0x1a);
    Fcvtas = convert(0x040000, 0, 0, 0x1c);
    Fcvtau = convert(0x050000, U1, 0, 0x1c);
    Fcvtps = convert(0x080000, 0, A1, 0x1a);
    Fcvtpu = convert(0x090000, U1, A1, 0x1a);
    Fcvtms = convert(0x100000, 0, 0, 0x1b);
    Fcvtmu = convert(0x110000, U1, 0, 0x1b);
    Fcvtzs = truncate(0x180000, 0x1e180000, 0);
    Fcvtzu = truncate(0x190000, 0x1e190000, U1);
    Scvtf = from_integer(0x1e020000, 0x1e020000, 0);
    Ucvtf = from_integer(0x1e030000, 0x1e030000, U1);
    Fjcvtzs = [f(0x1e7e0000, &[W(0), Is(Shape::D, 5)])];

    Shadd = integer(0, 0x00, BHS);
    Uhadd = integer(U1, 0x00, BHS);
    Sqadd = saturate(0, 0x01);
    Uqadd = saturate(U1, 0x01);
    Srhadd = integer(0, 0x02, BHS);
    Urhadd = integer(U1, 0x02, BHS);
    Shsub = integer(0, 0x04, BHS);
    Uhsub = integer(U1, 0x04, BHS);
    Sqsub = saturate(0, 0x05);
    Uqsub = saturate(U1, 0x05);
    Cmgt = tested(0, 0x06, 0, 0x8);
    Cmge = tested(0, 0x07, U1, 0x8);
    Cmeq = tested(U1, 0x11, 0, 0x9);
    Cmhi = [same(U1, 0x06, FULL), same1(U1, 0x06, DOUBLES)];
    Cmhs = [same(U1, 0x07, FULL), same1(U1, 0x07, DOUBLES)];
    Cmtst = [same(0, 0x11, FULL), same1(0, 0x11, DOUBLES)];
    Cmle = {
        let [a, b] = swapped(0, 0x07);
        let [_, _, c, d] = tested(0, 0x07, U1, 0x9);
        [a, b, c, d]
    };
    Cmlt = {
        let [a, b] = swapped(0, 0x06);
        let [_, _, c, d] = tested(0, 0x06, 0, 0xa);
        [a, b, c, d]
    };
    Cmlo = swapped(U1, 0x06);
    Cmls = swapped(U1, 0x07);
    Sshl = [same(0, 0x08, FULL), same1(0, 0x08, DOUBLES)];
    Ushl = [same(U1, 0x08, FULL), same1(U1, 0x08, DOUBLES)];
    Sqshl = saturate_shift(0, 0x09);
    Uqshl = saturate_shift(U1, 0x09);
    Sqshlu = [shift(U1, 0x0c, Up), shift1(U1, 0x0c, Up, ALL)];
    Srshl = [same(0, 0x0a, FULL), same1(0, 0x0a, DOUBLES)];
    Urshl = [same(U1, 0x0a, FULL), same1(U1, 0x0a, DOUBLES)];
    Sqrshl = saturate(0, 0x0b);
    Uqrshl = saturate(U1, 0x0b);
    Sabd = integer(0, 0x0e, BHS);
    Uabd = integer(U1, 0x0e, BHS);
    Saba = integer(0, 0x0f, BHS);
    Uaba = integer(U1, 0x0f, BHS);
    Mla = [same(0, 0x12, BHS), by_lane(U1, 0x0)];
    Mls = [same(U1, 0x12, BHS), by_lane(U1, 0x4)];
    Pmul = integer(U1, 0x13, BYTES);
    Smaxp = integer(0, 0x14, BHS);
    Umaxp = integer(U1, 0x14, BHS);
    Sminp = integer(0, 0x15, BHS);
    Uminp = integer(U1, 0x15, BHS);
    Addp = [same(0, 0x17, FULL), f(0x5ef1b800, &[Is(Shape::D, 0), Is(D2, 5)])];
    Sqdmulh = doubled(0, 0x16, 0, 0xc);
    Sqrdmulh = doubled(U1, 0x16, 0, 0xd);
    Sqrdmlah = rounded(0, 0xd);
    Sqrdmlsh = rounded(1, 0xf);
    Bsl = [bitwise(0x2e601c00)];
    Bit = [bitwise(0x2ea01c00)];
    Bif = [bitwise(0x2ee01c00)];
    Not = [f(0x2e205800, &[V(0), V(5)]).fit(Q).only(BYTES)];

    Fmulx = {
        let [a, b, c, d] = reals1(0, 0, 0x1b);
        let [e, g, h, i] = real_lane(U1, 0x9);
        [a, b, c, d, e, g, h, i]
    };
    Fmla = fused(0, 0x1);
    Fmls = fused(A1, 0x5);
    Frecps = reals1(0, 0, 0x1f);
    Frsqrts = reals1(0, A1, 0x1f);
    Fabd = reals1(U1, A1, 0x1a);
    Facge = reals1(U1, 0, 0x1d);
    Facgt = reals1(U1, A1, 0x1d);
    Facle = reals_swapped(U1, 0, 0x1d);
    Faclt = reals_swapped(U1, A1, 0x1d);
    Fcmeq = zeroed(0, 0, 0x1c, 0, 0xd);
    Fcmge = zeroed(U1, 0, 0x1c, U1, 0xc);
    Fcmgt = zeroed(U1, A1, 0x1c, 0, 0xc);
    Fcmle = below(U1, 0, 0x1c, U1, 0xd);
    Fcmlt = below(U1, A1, 0x1c, 0, 0xe);
    Faddp = pairwise_real(U1, 0, 0x1a, 0xd000);
    Fmaxp = pairwise_real(U1, 0, 0x1e, 0xf000);
    Fminp = pairwise_real(U1, A1, 0x1e, 0x80f000);
    Fmaxnmp = pairwise_real(U1, 0, 0x18, 0xc000);
    Fminnmp = pairwise_real(U1, A1, 0x18, 0x80c000);
    Fmaxv = across_real(0xf000);
    Fminv = across_real(0x80f000);
    Fmaxnmv = across_real(0xc000);
    Fminnmv = across_real(0x80c000);
    Famax = reals(0, A1, 0x1b);
    Famin = reals(U1, A1, 0x1b);
    Fscale = reals(U1, A1, 0x1f);
    Frecpe = estimate(0, A1, 0x1d);
    Frsqrte = estimate(U1, A1, 0x1d);
    Frecpx = [misc_real1(0, A1, 0x1f), misc_real1_h(0, A1, 0x1f)];
    Urecpe = [f(0x0ea1c800, &[WordV(0), WordV(5)]).fit(Q)];
    Ursqrte = [f(0x2ea1c800, &[WordV(0), WordV(5)]).fit(Q)];
    Fcvtl = [f(0x0e217800, &[Is(S4, 0), Is(H4, 5)]), f(0x0e617800, &[Is(D2, 0), Is(S2, 5)])];
    Fcvtl2 = [f(0x4e217800, &[Is(S4, 0), Is(H8, 5)]), f(0x4e617800, &[Is(D2, 0), Is(S4, 5)])];
    Fcvtn = [f(0x0e216800, &[Is(H4, 0), Is(S4, 5)]), f(0x0e616800, &[Is(S2, 0), Is(D2, 5)])];
    Fcvtn2 = [f(0x4e216800, &[Is(H8, 0), Is(S4, 5)]), f(0x4e616800, &[Is(S4, 0), Is(D2, 5)])];
    Fcvtxn = [f(0x2e616800, &[Is(S2, 0), Is(D2, 5)]), f(0x7e616800, &[Is(Shape::S, 0), Is(Shape::D, 5)])];
    Fcvtxn2 = [f(0x6e616800, &[Is(S4, 0), Is(D2, 5)])];
    Bfcvtn = [f(0x0ea16800, &[Is(H4, 0), Is(S4, 5)])];
    Bfcvtn2 = [f(0x4ea16800, &[Is(H8, 0), Is(S4, 5)])];
    Fmlal = mixed(0x0e20ec00, 0x0f800000);
    Fmlsl = mixed(0x0ea0ec00, 0x0f804000);
    Fmlal2 = mixed(0x2e20cc00, 0x2f808000);
    Fmlsl2 = mixed(0x2ea0cc00, 0x2f80c000);
    Fcadd = [
        f(0x2e00e400, &[V(0), V(5), V(16), HalfTurn]).fit(Q | SIZE).only(REAL),
        f(0x2e40e400, &[HalfV(0), HalfV(5), HalfV(16), HalfTurn]).fit(Q),
    ];
    Fcmla = [
        f(0x2e00c400, &[V(0), V(5), V(16), Quarter(11)]).fit(Q | SIZE).only(REAL),
        f(0x2e40c400, &[HalfV(0), HalfV(5), HalfV(16), Quarter(11)]).fit(Q),
        f(0x2f401000, &[V(0), V(5), Complex, Quarter(13)]).fit(Q).only(HALVES),
        f(0x6f801000, &[Is(S4, 0), Is(S4, 5), Complex, Quarter(13)]).only(WORDS),
    ];

    Sdot = dot(0x0e809400, 0x0f80e000);
    Udot = dot(0x2e809400, 0x2f80e000);
    Usdot = dot(0x0e809c00, 0x0f80f000);
    Sudot = [f(0x0f00f000, &[WordV(0), ByteV(5), ElementIs(B4)]).fit(Q)];
    Smmla = matrix(0x4e80a400);
    Ummla = matrix(0x6e80a400);
    Usmmla = matrix(0x4e80ac00);
    Bfdot = [
        f(0x2e40fc00, &[WordV(0), HalfV(5), HalfV(16)]).fit(Q), f(0x0f40f000, &[WordV(0), HalfV(5), ElementIs(H2)]).fit(Q),
    ];
    Bfmmla = [f(0x6e40ec00, &[Is(S4, 0), Is(H8, 5), Is(H8, 16)])];
    Bfmlalb = half_long(0x2ec0fc00, 0x0fc0f000);
    Bfmlalt = half_long(0x6ec0fc00, 0x4fc0f000);

    Saddl = difference(0, 0x0, LOW);
    Saddl2 = difference(0, 0x0, HIGH);
    Uaddl = difference(U1, 0x0, LOW);
    Uaddl2 = difference(U1, 0x0, HIGH);
    Saddw = wider(0, 0x1, LOW);
    Saddw2 = wider(0, 0x1, HIGH);
    Uaddw = wider(U1, 0x1, LOW);
    Uaddw2 = wider(U1, 0x1, HIGH);
    Ssubl = difference(0, 0x2, LOW);
    Ssubl2 = difference(0, 0x2, HIGH);
    Usubl = difference(U1, 0x2, LOW);
    Usubl2 = difference(U1, 0x2, HIGH);
    Ssubw = wider(0, 0x3, LOW);
    Ssubw2 = wider(0, 0x3, HIGH);
    Usubw = wider(U1, 0x3, LOW);
    Usubw2 = wider(U1, 0x3, HIGH);
    Addhn = high_half(0, 0x4, LOW);
    Addhn2 = high_half(0, 0x4, HIGH);
    Raddhn = high_half(U1, 0x4, LOW);
    Raddhn2 = high_half(U1, 0x4, HIGH);
    Subhn = high_half(0, 0x6, LOW);
    Subhn2 = high_half(0, 0x6, HIGH);
    Rsubhn = high_half(U1, 0x6, LOW);
    Rsubhn2 = high_half(U1, 0x6, HIGH);
    Sabal = difference(0, 0x5, LOW);
    Sabal2 = difference(0, 0x5, HIGH);
    Uabal = difference(U1, 0x5, LOW);
    Uabal2 = difference(U1, 0x5, HIGH);
    Sabdl = difference(0, 0x7, LOW);
    Sabdl2 = difference(0, 0x7, HIGH);
    Uabdl = difference(U1, 0x7, LOW);
    Uabdl2 = difference(U1, 0x7, HIGH);
    Smlal = long_multiply(0, 0x8, 0x2, LOW);
    Smlal2 = long_multiply(0, 0x8, 0x2, HIGH);
    Umlal = long_multiply(U1, 0x8, 0x2, LOW);
    Umlal2 = long_multiply(U1, 0x8, 0x2, HIGH);
    Smlsl = long_multiply(0, 0xa, 0x6, LOW);
    Smlsl2 = long_multiply(0, 0xa, 0x6, HIGH);
    Umlsl = long_multiply(U1, 0xa, 0x6, LOW);
    Umlsl2 = long_multiply(U1, 0xa, 0x6, HIGH);
    Smull = [
        f(0x9b207c00, &[X(0), W(5), W(16)]), longer(0, 0xc, LOW), long_lane(0, 0xa, LOW),
    ];
    Smull2 = long_multiply(0, 0xc, 0xa, HIGH);
    Umull = [
        f(0x9ba07c00, &[X(0), W(5), W(16)]), longer(U1, 0xc, LOW), long_lane(U1, 0xa, LOW),
    ];
    Umull2 = long_multiply(U1, 0xc, 0xa, HIGH);
    Sqdmlal = long_double1(0x9, 0x3);
    Sqdmlal2 = long_double(0x9, 0x3, HIGH);
    Sqdmlsl = long_double1(0xb, 0x7);
    Sqdmlsl2 = long_double(0xb, 0x7, HIGH);
    Sqdmull = long_double1(0xd, 0xb);
    Sqdmull2 = long_double(0xd, 0xb, HIGH);
    Pmull = [
        f(0x0e20e000, &[Is(H8, 0), Is(B8, 5), Is(B8, 16)]), f(0x0ee0e000, &[Is(Q1, 0), Is(D1, 5), Is(D1, 16)]),
    ];
    Pmull2 = [
        f(0x4e20e000, &[Is(H8, 0), Is(B16, 5), Is(B16, 16)]), f(0x4ee0e000, &[Is(Q1, 0), Is(D2, 5), Is(D2, 16)]),
    ];

    Saddlp = long_pair(0, 0x2);
    Uaddlp = long_pair(U1, 0x2);
    Sadalp = long_pair(0, 0x6);
    Uadalp = long_pair(U1, 0x6);
    Suqadd = [misc(0, 0x3, FULL), misc1(0, 0x3, ALL)];
    Usqadd = [misc(U1, 0x3, FULL), misc1(U1, 0x3, ALL)];
    Sqabs = [misc(0, 0x7, FULL), misc1(0, 0x7, ALL)];
    Sqneg = [misc(U1, 0x7, FULL), misc1(U1, 0x7, ALL)];
    Xtn = narrowed(0, 0x12, LOW);
    Xtn2 = narrowed(0, 0x12, HIGH);
    Sqxtn = narrowed1(0, 0x14);
    Sqxtn2 = narrowed(0, 0x14, HIGH);
    Uqxtn = narrowed1(U1, 0x14);
    Uqxtn2 = narrowed(U1, 0x14, HIGH);
    Sqxtun = narrowed1(U1, 0x12);
    Sqxtun2 = narrowed(U1, 0x12, HIGH);
    Shll = [f(0x2e213800, &[Wide(0), V(5), Whole]).fit(Q | SIZE).only(BHS & LOW)];
    Shll2 = [f(0x2e213800, &[Wide(0), V(5), Whole]).fit(Q | SIZE).only(BHS & HIGH)];
    Saddlv = across_long(0);
    Uaddlv = across_long(U1);
    Smaxv = across(0, 0x0a);
    Umaxv = across(U1, 0x0a);
    Sminv = across(0, 0x1a);
    Uminv = across(U1, 0x1a);
    Addv = across(0, 0x1b);

    Sshr = shifts(0, 0x00, Right);
    Ushr = shifts(U1, 0x00, Right);
    Ssra = shifts(0, 0x02, Right);
    Usra = shifts(U1, 0x02, Right);
    Srshr = shifts(0, 0x04, Right);
    Urshr = shifts(U1, 0x04, Right);
    Srsra = shifts(0, 0x06, Right);
    Ursra = shifts(U1, 0x06, Right);
    Sri = shifts(U1, 0x08, Right);
    Shl = shifts(0, 0x0a, Up);
    Sli = shifts(U1, 0x0a, Up);
    Shrn = shift_narrow(0, 0x10, LOW);
    Shrn2 = shift_narrow(0, 0x10, HIGH);
    Rshrn = shift_narrow(0, 0x11, LOW);
    Rshrn2 = shift_narrow(0, 0x11, HIGH);
    Sqshrn = shift_narrow1(0, 0x12);
    Sqshrn2 = shift_narrow(0, 0x12, HIGH);
    Sqrshrn = shift_narrow1(0, 0x13);
    Sqrshrn2 = shift_narrow(0, 0x13, HIGH);
    Sqshrun = shift_narrow1(U1, 0x10);
    Sqshrun2 = shift_narrow(U1, 0x10, HIGH);
    Sqrshrun = shift_narrow1(U1, 0x11);
    Sqrshrun2 = shift_narrow(U1, 0x11, HIGH);
    Uqshrn = shift_narrow1(U1, 0x12);
    Uqshrn2 = shift_narrow(U1, 0x12, HIGH);
    Uqrshrn = shift_narrow1(U1, 0x13);
    Uqrshrn2 = shift_narrow(U1, 0x13, HIGH);
    Sshll = shift_long(0, LOW);
    Sshll2 = shift_long(0, HIGH);
    Ushll = shift_long(U1, LOW);
    Ushll2 = shift_long(U1, HIGH);
    Sxtl = extend_long(0, LOW);
    Sxtl2 = extend_long(0, HIGH);
    Uxtl = extend_long(U1, LOW);
    Uxtl2 = extend_long(U1, HIGH);

    Dup = [
        f(0x0e000c00, &[V(0), General(5)]).fit(Q).only(FULL), f(0x0e000400, &[V(0), Index5(5)]).fit(Q).only(FULL),
        f(0x5e000400, &[F(0), Index5(5)]),
    ];
    Ins = [f(0x6e000400, &[Index5(0), Index4]), f(0x4e001c00, &[Index5(0), General(5)])];
    Umov = [f(0x0e003c00, &[W(0), Index5(5)]).only(BHS), f(0x4e003c00, &[X(0), Index5(5)]).only(DOUBLES)];
    Smov = [f(0x0e002c00, &[W(0), Index5(5)]).only(BYTES | HALVES), f(0x4e002c00, &[X(0), Index5(5)]).only(BHS)];
    Ext = [f(0x2e000000, &[V(0), V(5), V(16), Slide]).fit(Q).only(BYTES)];
    Uzp1 = permute(0x0e001800);
    Uzp2 = permute(0x0e005800);
    Trn1 = permute(0x0e002800);
    Trn2 = permute(0x0e006800);
    Zip1 = permute(0x0e003800);
    Zip2 = permute(0x0e007800);
    Tbl = lookup(0x0e000000);
    Tbx = lookup(0x0e001000);
    Luti2 = [
        f(0x4e801000, &[Is(B16, 0), From(1, B16), Picked(Shape::B, 13, 2)]),
        f(0x4ec00000, &[Is(H8, 0), From(1, H8), Picked(Shape::B, 12, 3)]),
    ];
    Luti4 = [
        f(0x4e402000, &[Is(B16, 0), From(1, B16), Picked(Shape::B, 14, 1)]),
        f(0x4e401000, &[Is(H8, 0), From(2, H8), Picked(Shape::B, 13, 2)]),
    ];
    Movi = [
        f(0x0f00e400, &[V(0), Spread]).fit(Q).only(BYTES),
        f(0x0f000400, &[V(0), Spread]).fit(Q).only(WORDS), f(0x0f008400, &[V(0), Spread]).fit(Q).only(HALVES),
        f(0x0f00c400, &[V(0), Ones]).fit(Q).only(WORDS),
        f(0x2f00e400, &[Is(Shape::D, 0), Mask]), f(0x6f00e400, &[Is(D2, 0), Mask]),
    ];
    Mvni = [
        f(0x2f000400, &[V(0), Spread]).fit(Q).only(WORDS), f(0x2f008400, &[V(0), Spread]).fit(Q).only(HALVES),
        f(0x2f00c400, &[V(0), Ones]).fit(Q).only(WORDS),
    ];

    Ld1 = structures1(0x400000);
    St1 = structures1(0);
    Ld2 = structures(0x408000, 0x600000, 2);
    St2 = structures(0x008000, 0x200000, 2);
    Ld3 = structures(0x404000, 0x402000, 3);
    St3 = structures(0x004000, 0x002000, 3);
    Ld4 = structures(0x400000, 0x602000, 4);
    St4 = structures(0x000000, 0x202000, 4);
    Ld1r = repeat(0x0d40c000, 1);
    Ld2r = repeat(0x0d60c000, 2);
    Ld3r = repeat(0x0d40e000, 3);
    Ld4r = repeat(0x0d60e000, 4);

    Aese = cipher(0x4e284800);
    Aesd = cipher(0x4e285800);
    Aesmc = cipher(0x4e286800);
    Aesimc = cipher(0x4e287800);
    Sha1c = hash_word(0x5e000000);
    Sha1p = hash_word(0x5e001000);
    Sha1m = hash_word(0x5e002000);
    Sha1su0 = hash_words(0x5e003000);
    Sha1h = [f(0x5e280800, &[Is(Shape::S, 0), Is(Shape::S, 5)])];
    Sha1su1 = hash_update(0x5e281800, S4);
    Sha256h = hash_quads(0x5e004000, S4);
    Sha256h2 = hash_quads(0x5e005000, S4);
    Sha256su0 = hash_update(0x5e282800, S4);
    Sha256su1 = hash_words(0x5e006000);
    Sha512h = hash_quads(0xce608000, D2);
    Sha512h2 = hash_quads(0xce608400, D2);
    Sha512su0 = hash_update(0xcec08000, D2);
    Sha512su1 = [f(0xce608800, &[Is(D2, 0), Is(D2, 5), Is(D2, 16)])];
    Rax1 = [f(0xce608c00, &[Is(D2, 0), Is(D2, 5), Is(D2, 16)])];
    Xar = [f(0xce800000, &[Is(D2, 0), Is(D2, 5), Is(D2, 16), U(10, 6)])];
    Eor3 = mix_bytes(0xce000000);
    Bcax = mix_bytes(0xce200000);
    Sm3ss1 = [f(0xce400000, &[Is(S4, 0), Is(S4, 5), Is(S4, 16), Is(S4, 10)])];
    Sm3tt1a = mix_words(0xce408000);
    Sm3tt1b = mix_words(0xce408400);
    Sm3tt2a = mix_words(0xce408800);
    Sm3tt2b = mix_words(0xce408c00);
    Sm3partw1 = hash_words(0xce60c000);
    Sm3partw2 = hash_words(0xce60c400);
    Sm4e = hash_update(0xcec08400, S4);
    Sm4ekey = hash_words(0xce60c800);
}
