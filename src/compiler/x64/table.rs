use Kind::*;
use Map::*;
use Prefix::*;
use W::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Empty,
    R8,
    R16,
    R32,
    R64,
    Rv,
    Rz,
    Ry,
    Rd,
    Rm8,
    Rm16,
    Rm32,
    Rm64,
    Rmv,
    Rmy,
    Rdm8,
    Rdm16,
    Nv,
    Ny,
    N16,
    N32,
    N64,
    M,
    M8,
    M16,
    M32,
    M48,
    M64,
    M80,
    M128,
    M256,
    M512,
    Mvl,
    Mv,
    My,
    Al,
    Ax,
    Eax,
    Rax,
    Av,
    Cl,
    Dx,
    One,
    I8,
    I8s,
    I16,
    Iz,
    I64,
    Rel,
    Moffs,
    FsGs,
    Seg,
    Cr,
    Dr,
    St0,
    St,
    Mm,
    MmM32,
    MmM64,
    Nmm,
    X,
    Y,
    Z,
    V,
    H,
    Q,
    X0,
    Xn,
    Yn,
    Vn,
    Xm8,
    Xm16,
    Xm32,
    Xm64,
    Xm128,
    Ym256,
    Zm512,
    Vm,
    Hm,
    Qm,
    Em,
    Sv,
    Sh,
    K,
    K2,
    Kn,
    Km8,
    Km16,
    Km32,
    Km64,
    Di,
    Si,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Space {
    Legacy,
    Vex,
    Evex,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Map {
    Base,
    M0f,
    M38,
    M3a,
    M5 = 5,
    M6 = 6,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prefix {
    NP,
    P66,
    PF3,
    PF2,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum W {
    Ignored,
    W0,
    W1,
    ByWidth,
}

pub const WORD: u32 = 1 << 0;
pub const LENGTH: u32 = 1 << 1;
pub const PLUS: u32 = 1 << 3;
pub const DIGIT: u32 = 1 << 4;
pub const FIXED: u32 = 1 << 5;
pub const TWICE: u32 = 1 << 6;
pub const WAIT: u32 = 1 << 7;
pub const REVERSED: u32 = 1 << 8;
pub const COMMUTES: u32 = 1 << 9;
pub const MASKED: u32 = 1 << 10;
pub const ROUNDS: u32 = 1 << 11;
pub const SUPPRESSES: u32 = 1 << 12;
pub const LONG: u32 = 1 << 13;
pub const L1: u32 = 1 << 14;
pub const EXPLICIT: u32 = 1 << 15;
pub const SHORT_ADDRESS: u32 = 1 << 16;
pub const NOT_BOTH_EAX: u32 = 1 << 17;

#[derive(Clone, Copy, Debug)]
pub struct Form {
    pub kinds: [Kind; 5],
    pub count: u8,
    pub space: Space,
    pub map: Map,
    pub prefix: Prefix,
    pub w: W,
    pub opcode: u8,
    pub modrm: u8,
    pub store: u8,
    pub broadcast: u8,
    pub element: u8,
    pub flags: u32,
}

impl Form {
    const fn new(space: Space, map: Map, prefix: Prefix, w: W, opcode: u8, kinds: &[Kind]) -> Self {
        let mut all = [Empty; 5];
        let mut flags = 0;
        let mut at = 0;
        while at < kinds.len() {
            all[at] = kinds[at];
            flags |= match kinds[at] {
                Rv | Rz | Ry | Rmv | Rmy | Nv | Ny | Mv | My | Av => WORD,
                V | H | Q | Vn | Vm | Hm | Qm | Em | Mvl | Sv | Sh => LENGTH,
                Di | Si => WORD,
                _ => 0,
            };
            at += 1;
        }
        Form {
            kinds: all,
            count: kinds.len() as u8,
            space,
            map,
            prefix,
            w,
            opcode,
            modrm: 0,
            store: 0,
            broadcast: 0,
            element: 0,
            flags,
        }
    }

    const fn flag(mut self, flag: u32) -> Self {
        self.flags |= flag;
        self
    }

    const fn p(mut self, prefix: Prefix) -> Self {
        self.prefix = prefix;
        self
    }

    const fn w(mut self) -> Self {
        self.w = W1;
        self
    }

    const fn d(mut self, digit: u8) -> Self {
        self.modrm = digit;
        self.flag(DIGIT)
    }

    const fn m(mut self, modrm: u8) -> Self {
        self.modrm = modrm;
        self.flag(FIXED)
    }

    const fn plus(self) -> Self {
        self.flag(PLUS)
    }

    const fn c(self) -> Self {
        self.flag(COMMUTES)
    }

    const fn k(self) -> Self {
        self.flag(MASKED)
    }

    const fn er(self) -> Self {
        self.flag(ROUNDS)
    }

    const fn sae(self) -> Self {
        self.flag(SUPPRESSES)
    }

    const fn long(self) -> Self {
        self.flag(LONG)
    }

    const fn l1(self) -> Self {
        self.flag(L1)
    }

    const fn b(mut self, size: u8) -> Self {
        self.broadcast = size;
        self
    }

    const fn n(mut self, size: u8) -> Self {
        self.element = size;
        self
    }

    const fn sized(mut self, size: u8) -> Self {
        self.element = size;
        self.flags &= !WORD;
        self
    }

    const fn alt(mut self, store: u8) -> Self {
        self.store = store;
        self
    }
}

const fn o0(opcode: u8, kinds: &[Kind]) -> Form {
    Form::new(Space::Legacy, Base, NP, ByWidth, opcode, kinds)
}

const fn o1(prefix: Prefix, opcode: u8, kinds: &[Kind]) -> Form {
    Form::new(Space::Legacy, M0f, prefix, ByWidth, opcode, kinds)
}

const fn o2(prefix: Prefix, opcode: u8, kinds: &[Kind]) -> Form {
    Form::new(Space::Legacy, M38, prefix, ByWidth, opcode, kinds)
}

const fn o3(prefix: Prefix, opcode: u8, kinds: &[Kind]) -> Form {
    Form::new(Space::Legacy, M3a, prefix, ByWidth, opcode, kinds)
}

const fn v1(prefix: Prefix, w: W, opcode: u8, kinds: &[Kind]) -> Form {
    Form::new(Space::Vex, M0f, prefix, w, opcode, kinds)
}

const fn v2(prefix: Prefix, w: W, opcode: u8, kinds: &[Kind]) -> Form {
    Form::new(Space::Vex, M38, prefix, w, opcode, kinds)
}

const fn v3(prefix: Prefix, w: W, opcode: u8, kinds: &[Kind]) -> Form {
    Form::new(Space::Vex, M3a, prefix, w, opcode, kinds)
}

const fn e1(prefix: Prefix, w: W, opcode: u8, kinds: &[Kind]) -> Form {
    Form::new(Space::Evex, M0f, prefix, w, opcode, kinds)
}

const fn e2(prefix: Prefix, w: W, opcode: u8, kinds: &[Kind]) -> Form {
    Form::new(Space::Evex, M38, prefix, w, opcode, kinds)
}

const fn e3(prefix: Prefix, w: W, opcode: u8, kinds: &[Kind]) -> Form {
    Form::new(Space::Evex, M3a, prefix, w, opcode, kinds)
}

const fn e5(prefix: Prefix, w: W, opcode: u8, kinds: &[Kind]) -> Form {
    Form::new(Space::Evex, M5, prefix, w, opcode, kinds)
}

const fn e6(prefix: Prefix, w: W, opcode: u8, kinds: &[Kind]) -> Form {
    Form::new(Space::Evex, M6, prefix, w, opcode, kinds)
}

const fn alu(n: u8) -> [Form; 9] {
    [
        o0(n * 8, &[Rm8, R8]),
        o0(n * 8 + 1, &[Rmv, Rv]),
        o0(n * 8 + 2, &[R8, Rm8]),
        o0(n * 8 + 3, &[Rv, Rmv]),
        o0(0x83, &[Rmv, I8s]).d(n),
        o0(n * 8 + 4, &[Al, I8]),
        o0(n * 8 + 5, &[Av, Iz]),
        o0(0x80, &[Rm8, I8]).d(n),
        o0(0x81, &[Rmv, Iz]).d(n),
    ]
}

const fn shift(n: u8) -> [Form; 8] {
    [
        o0(0xd0, &[Rm8, One]).d(n),
        o0(0xd1, &[Rmv, One]).d(n),
        o0(0xd2, &[Rm8, Cl]).d(n),
        o0(0xd3, &[Rmv, Cl]).d(n),
        o0(0xc0, &[Rm8, I8]).d(n),
        o0(0xc1, &[Rmv, I8]).d(n),
        o0(0xd0, &[Rm8]).d(n),
        o0(0xd1, &[Rmv]).d(n),
    ]
}

const fn unary(byte: u8, word: u8, n: u8) -> [Form; 2] {
    [o0(byte, &[Rm8]).d(n), o0(word, &[Rmv]).d(n)]
}

const fn wide(byte: u8, word: u8, n: u8) -> [Form; 4] {
    [
        o0(byte, &[Rm8]).d(n),
        o0(word, &[Rmv]).d(n),
        o0(byte, &[Al, Rm8]).d(n),
        o0(word, &[Av, Rmv]).d(n),
    ]
}

const fn bits(opcode: u8, n: u8) -> [Form; 2] {
    [o1(NP, opcode, &[Rmv, Rv]), o1(NP, 0xba, &[Rmv, I8]).d(n)]
}

const fn jump(n: u8) -> [Form; 1] {
    [o1(NP, 0x80 + n, &[Rel])]
}

const fn select(n: u8) -> [Form; 1] {
    [o1(NP, 0x40 + n, &[Rv, Rmv])]
}

const fn set(n: u8) -> [Form; 1] {
    [o1(NP, 0x90 + n, &[Rm8]).d(0)]
}

const fn bare(opcode: u8) -> [Form; 1] {
    [o0(opcode, &[])]
}

const fn bare1(prefix: Prefix, opcode: u8) -> [Form; 1] {
    [o1(prefix, opcode, &[])]
}

const fn fixed(prefix: Prefix, opcode: u8, modrm: u8) -> [Form; 1] {
    [o1(prefix, opcode, &[]).m(modrm)]
}

const fn copy(opcode: u8, size: u8, prefix: Prefix, w: W, first: Kind, second: Kind) -> [Form; 2] {
    let mut plain = o0(opcode, &[]).p(prefix);
    plain.w = w;
    let mut full = o0(opcode, &[first, second]).p(prefix).sized(size);
    full.w = w;
    [plain, full]
}

const fn x87(modrm: u8) -> [Form; 1] {
    [o0(0xd9, &[]).m(modrm)]
}

const fn farith(n: u8, to: u8) -> [Form; 5] {
    [
        o0(0xd8, &[M32]).d(n),
        o0(0xdc, &[M64]).d(n),
        o0(0xd8, &[St0, St]).m(0xc0 + n * 8),
        o0(0xdc, &[St, St0]).m(to),
        o0(0xd8, &[St]).m(0xc0 + n * 8),
    ]
}

const fn fpop(opcode: u8, modrm: u8) -> [Form; 3] {
    [
        o0(opcode, &[St, St0]).m(modrm),
        o0(opcode, &[St]).m(modrm),
        o0(opcode, &[]).m(modrm + 1),
    ]
}

const fn fstack(opcode: u8, modrm: u8) -> [Form; 3] {
    [
        o0(opcode, &[St0, St]).m(modrm),
        o0(opcode, &[St]).m(modrm),
        o0(opcode, &[]).m(modrm + 1),
    ]
}

const fn fint(n: u8) -> [Form; 2] {
    [o0(0xda, &[M32]).d(n), o0(0xde, &[M16]).d(n)]
}

const fn sse(prefix: Prefix, opcode: u8) -> [Form; 1] {
    [o1(prefix, opcode, &[X, Xm128])]
}

const fn sse2(opcode: u8) -> [Form; 1] {
    [o2(P66, opcode, &[X, Xm128])]
}

const fn scalar(prefix: Prefix, opcode: u8, from: Kind) -> [Form; 1] {
    [o1(prefix, opcode, &[X, from])]
}

const fn mmx(opcode: u8) -> [Form; 2] {
    [o1(P66, opcode, &[X, Xm128]), o1(NP, opcode, &[Mm, MmM64])]
}

const fn mmx2(opcode: u8) -> [Form; 2] {
    [o2(P66, opcode, &[X, Xm128]), o2(NP, opcode, &[Mm, MmM64])]
}

const fn mmx_low(opcode: u8) -> [Form; 2] {
    [o1(P66, opcode, &[X, Xm128]), o1(NP, opcode, &[Mm, MmM32])]
}

const fn mmx_shift(opcode: u8, by: u8, n: u8) -> [Form; 4] {
    [
        o1(P66, opcode, &[X, Xm128]),
        o1(NP, opcode, &[Mm, MmM64]),
        o1(P66, by, &[Xn, I8]).d(n),
        o1(NP, by, &[Nmm, I8]).d(n),
    ]
}

const fn c<const N: usize>(mut forms: [Form; N]) -> [Form; N] {
    let mut at = 0;
    while at < N {
        forms[at] = forms[at].c();
        at += 1;
    }
    forms
}

const fn explicit(form: Form) -> Form {
    form.flag(EXPLICIT)
}

const fn fp(prefix: Prefix, w: W, size: u8, opcode: u8, rounding: u32) -> [Form; 2] {
    [
        v1(prefix, Ignored, opcode, &[V, V, Vm]),
        e1(prefix, w, opcode, &[V, V, Vm])
            .k()
            .b(size)
            .flag(rounding),
    ]
}

const fn fps(prefix: Prefix, w: W, from: Kind, opcode: u8, rounding: u32) -> [Form; 2] {
    [
        v1(prefix, Ignored, opcode, &[X, X, from]),
        e1(prefix, w, opcode, &[X, X, from]).k().flag(rounding),
    ]
}

const fn fma4(opcode: u8) -> [Form; 2] {
    [
        v3(P66, W1, opcode, &[V, V, V, Vm]),
        v3(P66, W0, opcode, &[V, V, Vm, V]),
    ]
}

const fn fma4_scalar(opcode: u8, from: Kind) -> [Form; 2] {
    [
        v3(P66, W1, opcode, &[X, X, X, from]),
        v3(P66, W0, opcode, &[X, X, from, X]),
    ]
}

const fn ph(prefix: Prefix, opcode: u8, rounding: u32) -> [Form; 1] {
    [e5(prefix, W0, opcode, &[V, V, Vm]).k().b(2).flag(rounding)]
}

const fn sh(prefix: Prefix, opcode: u8, rounding: u32) -> [Form; 1] {
    [e5(prefix, W0, opcode, &[X, X, Xm16]).k().flag(rounding)]
}

const fn small(opcode: u8) -> [Form; 2] {
    [
        v1(P66, Ignored, opcode, &[V, V, Vm]),
        e1(P66, Ignored, opcode, &[V, V, Vm]).k(),
    ]
}

const fn small2(opcode: u8) -> [Form; 2] {
    [
        v2(P66, Ignored, opcode, &[V, V, Vm]),
        e2(P66, Ignored, opcode, &[V, V, Vm]).k(),
    ]
}

const fn int(w: W, size: u8, opcode: u8) -> [Form; 2] {
    [
        v1(P66, Ignored, opcode, &[V, V, Vm]),
        e1(P66, w, opcode, &[V, V, Vm]).k().b(size),
    ]
}

const fn int2(w: W, size: u8, opcode: u8) -> [Form; 2] {
    [
        v2(P66, Ignored, opcode, &[V, V, Vm]),
        e2(P66, w, opcode, &[V, V, Vm]).k().b(size),
    ]
}

const fn only1(w: W, size: u8, opcode: u8) -> [Form; 1] {
    [e1(P66, w, opcode, &[V, V, Vm]).k().b(size)]
}

const fn only2(w: W, size: u8, opcode: u8) -> [Form; 1] {
    [e2(P66, w, opcode, &[V, V, Vm]).k().b(size)]
}

const fn compare(w: W, size: u8, opcode: u8, wide: bool) -> [Form; 2] {
    let kinds = [K, V, Vm];
    if wide {
        [
            v2(P66, Ignored, opcode, &[V, V, Vm]),
            e2(P66, w, opcode, &kinds).k().b(size),
        ]
    } else {
        [
            v1(P66, Ignored, opcode, &[V, V, Vm]),
            e1(P66, w, opcode, &kinds).k().b(size),
        ]
    }
}

const fn avx(prefix: Prefix, opcode: u8) -> [Form; 1] {
    [v1(prefix, Ignored, opcode, &[V, V, Vm])]
}

const fn avx2(opcode: u8) -> [Form; 1] {
    [v2(P66, Ignored, opcode, &[V, V, Vm])]
}

const fn vshift(w: W, size: u8, opcode: u8, by: u8, n: u8) -> [Form; 4] {
    [
        v1(P66, Ignored, opcode, &[V, V, Xm128]),
        v1(P66, Ignored, by, &[V, Vn, I8]).d(n),
        e1(P66, w, opcode, &[V, V, Xm128]).k(),
        e1(P66, w, by, &[V, Vm, I8]).d(n).k().b(size),
    ]
}

const fn by_count(w: W, size: u8, opcode: u8) -> [Form; 2] {
    [
        v2(P66, w, opcode, &[V, V, Vm]),
        e2(P66, w, opcode, &[V, V, Vm]).k().b(size),
    ]
}

const fn rotate(w: W, size: u8, n: u8) -> [Form; 1] {
    [e1(P66, w, 0x72, &[V, Vm, I8]).d(n).k().b(size)]
}

const fn widen(opcode: u8, from: Kind) -> [Form; 2] {
    [
        v2(P66, Ignored, opcode, &[V, from]),
        e2(P66, Ignored, opcode, &[V, from]).k(),
    ]
}

const fn narrow(opcode: u8, to: Kind) -> [Form; 1] {
    [e2(PF3, W0, opcode, &[to, V]).k()]
}

const fn fma(w: W, size: u8, opcode: u8) -> [Form; 2] {
    [
        v2(P66, w, opcode, &[V, V, Vm]),
        e2(P66, w, opcode, &[V, V, Vm]).k().b(size).er(),
    ]
}

const fn fmas(w: W, from: Kind, opcode: u8) -> [Form; 2] {
    [
        v2(P66, w, opcode, &[X, X, from]),
        e2(P66, w, opcode, &[X, X, from]).k().er(),
    ]
}

const fn fmaph(opcode: u8) -> [Form; 1] {
    [e6(P66, W0, opcode, &[V, V, Vm]).k().b(2).er()]
}

const fn fmash(opcode: u8) -> [Form; 1] {
    [e6(P66, W0, opcode, &[X, X, Xm16]).k().er()]
}

const fn aes(opcode: u8) -> [Form; 2] {
    [
        v2(P66, Ignored, opcode, &[V, V, Vm]),
        e2(P66, Ignored, opcode, &[V, V, Vm]),
    ]
}

const fn dot(opcode: u8) -> [Form; 2] {
    [
        explicit(v2(P66, W0, opcode, &[V, V, Vm])),
        e2(P66, W0, opcode, &[V, V, Vm]).k().b(4),
    ]
}

const fn dot2(prefix: Prefix, opcode: u8) -> [Form; 1] {
    [v2(prefix, W0, opcode, &[V, V, Vm])]
}

const fn mask(prefix: Prefix, w: W, opcode: u8) -> [Form; 1] {
    [v1(prefix, w, opcode, &[K, K, Kn]).l1()]
}

const fn mask2(prefix: Prefix, w: W, opcode: u8) -> [Form; 1] {
    [v1(prefix, w, opcode, &[K, Kn])]
}

const fn kshift(w: W, opcode: u8) -> [Form; 1] {
    [v3(P66, w, opcode, &[K, Kn, I8])]
}

const fn shiftx(prefix: Prefix) -> [Form; 1] {
    [v2(prefix, ByWidth, 0xf7, &[Ry, Rmy, Ry])]
}

const fn lowest(n: u8) -> [Form; 1] {
    [v2(NP, ByWidth, 0xf3, &[Ry, Rmy]).d(n)]
}

const fn cmpxadd(n: u8) -> [Form; 1] {
    [v2(P66, ByWidth, 0xe0 + n, &[My, Ry, Ry])]
}

const fn to_int(prefix: Prefix, from: Kind, opcode: u8, rounding: u32) -> [Form; 2] {
    [
        v1(prefix, ByWidth, opcode, &[Ry, from]),
        e1(prefix, ByWidth, opcode, &[Ry, from]).flag(rounding),
    ]
}

const fn to_unsigned(prefix: Prefix, from: Kind, opcode: u8, rounding: u32) -> [Form; 1] {
    [e1(prefix, ByWidth, opcode, &[Ry, from]).flag(rounding)]
}

const fn to_int16(opcode: u8, rounding: u32) -> [Form; 1] {
    [e5(PF3, ByWidth, opcode, &[Ry, Xm16]).flag(rounding)]
}

const fn cvt(
    prefix: Prefix,
    w: W,
    opcode: u8,
    to: Kind,
    from: Kind,
    size: u8,
    rounding: u32,
) -> [Form; 1] {
    [e1(prefix, w, opcode, &[to, from])
        .k()
        .b(size)
        .flag(rounding)]
}

const fn cvt16(
    prefix: Prefix,
    w: W,
    opcode: u8,
    to: Kind,
    from: Kind,
    size: u8,
    rounding: u32,
) -> [Form; 1] {
    [e5(prefix, w, opcode, &[to, from])
        .k()
        .b(size)
        .flag(rounding)]
}

const fn imm3(w: W, size: u8, opcode: u8, rounding: u32) -> [Form; 1] {
    [e3(P66, w, opcode, &[V, V, Vm, I8])
        .k()
        .b(size)
        .flag(rounding)]
}

const fn imm3s(w: W, from: Kind, opcode: u8) -> [Form; 1] {
    [e3(P66, w, opcode, &[X, X, from, I8]).k().sae()]
}

const fn one3(prefix: Prefix, w: W, size: u8, opcode: u8, rounding: u32) -> [Form; 1] {
    [e3(prefix, w, opcode, &[V, Vm, I8])
        .k()
        .b(size)
        .flag(rounding)]
}

const fn test(prefix: Prefix, w: W, size: u8, opcode: u8) -> [Form; 1] {
    [e2(prefix, w, opcode, &[K, V, Vm]).k().b(size)]
}

const fn moves(prefix: Prefix, w: W, load: u8, store: u8) -> [Form; 4] {
    [
        v1(prefix, Ignored, load, &[V, Vm]).alt(store),
        v1(prefix, Ignored, store, &[Vm, V]),
        e1(prefix, w, load, &[V, Vm]).k(),
        e1(prefix, w, store, &[Vm, V]).k(),
    ]
}

const fn moves2(prefix: Prefix, w: W) -> [Form; 2] {
    [
        e1(prefix, w, 0x6f, &[V, Vm]).k(),
        e1(prefix, w, 0x7f, &[Vm, V]).k(),
    ]
}

const fn half(prefix: Prefix, w: W, opcode: u8) -> [Form; 4] {
    [
        v1(prefix, Ignored, opcode, &[X, X, M64]),
        v1(prefix, Ignored, opcode + 1, &[M64, X]),
        e1(prefix, w, opcode, &[X, X, M64]),
        e1(prefix, w, opcode + 1, &[M64, X]),
    ]
}

const fn gather(w: W, size: u8, opcode: u8, to: Kind, index: Kind) -> [Form; 2] {
    [
        v2(P66, w, opcode, &[to, index, to]).n(size),
        e2(P66, w, opcode, &[to, index]).k().n(size),
    ]
}

const fn scatter(w: W, size: u8, opcode: u8, from: Kind, index: Kind) -> [Form; 1] {
    [e2(P66, w, opcode, &[index, from]).k().n(size)]
}

const fn estimate(w: W, size: u8, opcode: u8, rounding: u32) -> [Form; 1] {
    [e2(P66, w, opcode, &[V, Vm]).k().b(size).flag(rounding)]
}

const fn estimates(w: W, from: Kind, opcode: u8, rounding: u32) -> [Form; 1] {
    [e2(P66, w, opcode, &[X, X, from]).k().flag(rounding)]
}

const fn insert(w: W, opcode: u8) -> [Form; 1] {
    [e3(P66, w, opcode, &[V, V, Xm128, I8]).k().long()]
}

const fn insert_half(w: W, opcode: u8) -> [Form; 1] {
    [e3(P66, w, opcode, &[Z, Z, Ym256, I8]).k()]
}

const fn extract(w: W, opcode: u8) -> [Form; 1] {
    [e3(P66, w, opcode, &[Xm128, V, I8]).k().long()]
}

const fn extract_half(w: W, opcode: u8) -> [Form; 1] {
    [e3(P66, w, opcode, &[Ym256, Z, I8]).k()]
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
        o0(0x88, &[Rm8, R8]), o0(0x89, &[Rmv, Rv]), o0(0x8a, &[R8, Rm8]), o0(0x8b, &[Rv, Rmv]),
        o0(0xb8, &[Rz, Iz]).plus(), o0(0xc7, &[Rmv, Iz]).d(0), o0(0xb8, &[R64, I64]).plus().w(),
        o0(0xb0, &[R8, I8]).plus(), o0(0xc6, &[Rm8, I8]).d(0),
        o0(0xa0, &[Al, Moffs]), o0(0xa1, &[Av, Moffs]), o0(0xa2, &[Moffs, Al]), o0(0xa3, &[Moffs, Av]),
        o0(0x8e, &[Seg, M16]), o0(0x8e, &[Seg, Nv]), o0(0x8c, &[M16, Seg]), o0(0x8c, &[Ny, Seg]), o0(0x8c, &[N16, Seg]),
        o1(NP, 0x20, &[N64, Cr]), o1(NP, 0x22, &[Cr, N64]), o1(NP, 0x21, &[N64, Dr]), o1(NP, 0x23, &[Dr, N64]),
    ];
    Movw = [o0(0x8c, &[N16, Seg]).p(P66)];
    Movabs = [
        o0(0xb8, &[R64, I64]).plus().w(),
        o0(0xa0, &[Al, Moffs]), o0(0xa1, &[Av, Moffs]), o0(0xa2, &[Moffs, Al]), o0(0xa3, &[Moffs, Av]),
    ];
    Lea = [o0(0x8d, &[Rv, M])];
    Add = alu(0);
    Or = alu(1);
    Adc = alu(2);
    Sbb = alu(3);
    And = alu(4);
    Sub = alu(5);
    Xor = alu(6);
    Cmp = alu(7);
    Test = [
        o0(0x84, &[Rm8, R8]), o0(0x85, &[Rmv, Rv]), o0(0x84, &[R8, M8]), o0(0x85, &[Rv, Mv]),
        o0(0xa8, &[Al, I8]), o0(0xa9, &[Av, Iz]), o0(0xf6, &[Rm8, I8]).d(0), o0(0xf7, &[Rmv, Iz]).d(0),
    ];
    Inc = unary(0xfe, 0xff, 0);
    Dec = unary(0xfe, 0xff, 1);
    Not = unary(0xf6, 0xf7, 2);
    Neg = unary(0xf6, 0xf7, 3);
    Mul = wide(0xf6, 0xf7, 4);
    Imul = [
        o0(0xf6, &[Rm8]).d(5), o0(0xf7, &[Rmv]).d(5), o1(NP, 0xaf, &[Rv, Rmv]),
        o0(0x6b, &[Rv, Rmv, I8s]), o0(0x69, &[Rv, Rmv, Iz]),
        o0(0x6b, &[Rv, I8s]).flag(TWICE), o0(0x69, &[Rv, Iz]).flag(TWICE),
    ];
    Div = wide(0xf6, 0xf7, 6);
    Idiv = wide(0xf6, 0xf7, 7);
    Rol = shift(0);
    Ror = shift(1);
    Rcl = shift(2);
    Rcr = shift(3);
    Shl = shift(4);
    Sal = shift(4);
    Shr = shift(5);
    Sar = shift(7);
    Shld = [o1(NP, 0xa4, &[Rmv, Rv, I8]), o1(NP, 0xa5, &[Rmv, Rv, Cl]), o1(NP, 0xa5, &[Rmv, Rv])];
    Shrd = [o1(NP, 0xac, &[Rmv, Rv, I8]), o1(NP, 0xad, &[Rmv, Rv, Cl]), o1(NP, 0xad, &[Rmv, Rv])];
    Bt = bits(0xa3, 4);
    Bts = bits(0xab, 5);
    Btr = bits(0xb3, 6);
    Btc = bits(0xbb, 7);
    Bsf = [o1(NP, 0xbc, &[Rv, Rmv])];
    Bsr = [o1(NP, 0xbd, &[Rv, Rmv])];
    Tzcnt = [o1(PF3, 0xbc, &[Rv, Rmv])];
    Lzcnt = [o1(PF3, 0xbd, &[Rv, Rmv])];
    Popcnt = [o1(PF3, 0xb8, &[Rv, Rmv])];
    Bswap = [o1(NP, 0xc8, &[Ry]).plus()];
    Movzx = [o1(NP, 0xb6, &[Rv, Rm8]), o1(NP, 0xb7, &[Ry, Rm16])];
    Movsx = [o1(NP, 0xbe, &[Rv, Rm8]), o1(NP, 0xbf, &[Ry, Rm16]), o0(0x63, &[R64, M32]).w()];
    Movsxd = [o0(0x63, &[R64, Rm32]).w()];
    Movbe = [o2(NP, 0xf0, &[Rv, Mv]), o2(NP, 0xf1, &[Mv, Rv])];
    Xchg = [
        o0(0x90, &[Rax, Rax]), o0(0x90, &[Rv, Av]).plus().flag(NOT_BOTH_EAX), o0(0x90, &[Av, Rv]).plus().flag(NOT_BOTH_EAX),
        o0(0x86, &[R8, Rm8]), o0(0x87, &[Rv, Rmv]), o0(0x86, &[M8, R8]), o0(0x87, &[Mv, Rv]),
    ];
    Xadd = [o1(NP, 0xc0, &[Rm8, R8]), o1(NP, 0xc1, &[Rmv, Rv])];
    Cmpxchg = [o1(NP, 0xb0, &[Rm8, R8]), o1(NP, 0xb1, &[Rmv, Rv])];
    Cmpxchg8b = [o1(NP, 0xc7, &[M64]).d(1)];
    Cmpxchg16b = [o1(NP, 0xc7, &[M128]).d(1).w()];
    Push = [
        o0(0x50, &[R64]).plus(), o0(0x50, &[R16]).plus().p(P66), o0(0x6a, &[I8s]), o0(0x68, &[Iz]),
        o0(0xff, &[Rm64]).d(6), o0(0xff, &[Rm16]).d(6).p(P66), o1(P66, 0xa0, &[FsGs]).plus(),
    ];
    Pop = [
        o0(0x58, &[R64]).plus(), o0(0x58, &[R16]).plus().p(P66),
        o0(0x8f, &[Rm64]).d(0), o0(0x8f, &[Rm16]).d(0).p(P66), o1(P66, 0xa1, &[FsGs]).plus(),
    ];
    Pushq = [
        o0(0x50, &[R64]).plus(), o0(0x6a, &[I8s]), o0(0x68, &[Iz]), o0(0xff, &[M64]).d(6), o1(NP, 0xa0, &[FsGs]).plus(),
    ];
    Popq = [o0(0x58, &[R64]).plus(), o0(0x8f, &[M64]).d(0), o1(NP, 0xa1, &[FsGs]).plus()];
    Pushw = [
        o0(0x50, &[R16]).plus().p(P66), o0(0x6a, &[I8s]).p(P66), o0(0x68, &[I16]).p(P66), o0(0xff, &[M16]).d(6).p(P66),
        o1(P66, 0xa0, &[FsGs]).plus(),
    ];
    Pushf = bare(0x9c);
    Pushfq = bare(0x9c);
    Popf = bare(0x9d);
    Popfq = bare(0x9d);
    Pushfw = [o0(0x9c, &[]).p(P66)];
    Popfw = [o0(0x9d, &[]).p(P66)];
    Cbw = [o0(0x98, &[]).p(P66)];
    Cwde = bare(0x98);
    Cdqe = [o0(0x98, &[]).w()];
    Cwd = [o0(0x99, &[]).p(P66)];
    Cdq = bare(0x99);
    Cqo = [o0(0x99, &[]).w()];
    Jmp = [o0(0xe9, &[Rel]), o0(0xff, &[Rm64]).d(4), o0(0xff, &[M48]).d(5)];
    Call = [o0(0xe8, &[Rel]), o0(0xff, &[Rm64]).d(2), o0(0xff, &[M48]).d(3)];
    Ljmp = [o0(0xff, &[M48]).d(5), o0(0xff, &[M32]).d(5).p(P66), o0(0xff, &[M80]).d(5).w()];
    Lcall = [o0(0xff, &[M48]).d(3), o0(0xff, &[M32]).d(3).p(P66), o0(0xff, &[M80]).d(3).w()];
    Ret = [o0(0xc3, &[]), o0(0xc2, &[I16])];
    Retw = [o0(0xc3, &[]).p(P66), o0(0xc2, &[I16]).p(P66)];
    Retfw = [o0(0xcb, &[]).p(P66), o0(0xca, &[I16]).p(P66)];
    Retf = [o0(0xcb, &[]), o0(0xca, &[I16])];
    Retfq = [o0(0xcb, &[]).w(), o0(0xca, &[I16]).w()];
    Iret = [o0(0xcf, &[]).p(P66)];
    Iretd = bare(0xcf);
    Iretq = [o0(0xcf, &[]).w()];
    Jo = jump(0);
    Jno = jump(1);
    Jb = jump(2);
    Jae = jump(3);
    Je = jump(4);
    Jne = jump(5);
    Jbe = jump(6);
    Ja = jump(7);
    Js = jump(8);
    Jns = jump(9);
    Jp = jump(10);
    Jnp = jump(11);
    Jl = jump(12);
    Jge = jump(13);
    Jle = jump(14);
    Jg = jump(15);
    Seto = set(0);
    Setno = set(1);
    Setb = set(2);
    Setae = set(3);
    Sete = set(4);
    Setne = set(5);
    Setbe = set(6);
    Seta = set(7);
    Sets = set(8);
    Setns = set(9);
    Setp = set(10);
    Setnp = set(11);
    Setl = set(12);
    Setge = set(13);
    Setle = set(14);
    Setg = set(15);
    Cmovo = select(0);
    Cmovno = select(1);
    Cmovb = select(2);
    Cmovae = select(3);
    Cmove = select(4);
    Cmovne = select(5);
    Cmovbe = select(6);
    Cmova = select(7);
    Cmovs = select(8);
    Cmovns = select(9);
    Cmovp = select(10);
    Cmovnp = select(11);
    Cmovl = select(12);
    Cmovge = select(13);
    Cmovle = select(14);
    Cmovg = select(15);
    Cmpoxadd = cmpxadd(0);
    Cmpnoxadd = cmpxadd(1);
    Cmpbxadd = cmpxadd(2);
    Cmpaexadd = cmpxadd(3);
    Cmpexadd = cmpxadd(4);
    Cmpnexadd = cmpxadd(5);
    Cmpbexadd = cmpxadd(6);
    Cmpaxadd = cmpxadd(7);
    Cmpsxadd = cmpxadd(8);
    Cmpnsxadd = cmpxadd(9);
    Cmppxadd = cmpxadd(10);
    Cmpnpxadd = cmpxadd(11);
    Cmplxadd = cmpxadd(12);
    Cmpgexadd = cmpxadd(13);
    Cmplexadd = cmpxadd(14);
    Cmpgxadd = cmpxadd(15);
    Loop = [o0(0xe2, &[Rel])];
    Loope = [o0(0xe1, &[Rel])];
    Loopne = [o0(0xe0, &[Rel])];
    Jrcxz = [o0(0xe3, &[Rel])];
    Jecxz = [o0(0xe3, &[Rel]).flag(SHORT_ADDRESS)];
    Xbegin = [o0(0xc7, &[Rel]).m(0xf8)];
    Xabort = [o0(0xc6, &[I8]).m(0xf8)];
    Xend = fixed(NP, 0x01, 0xd5);
    Xtest = fixed(NP, 0x01, 0xd6);
    Int = [o0(0xcd, &[I8])];
    Int3 = bare(0xcc);
    Int1 = bare(0xf1);
    Ud2 = bare1(NP, 0x0b);
    Ud1 = [o1(NP, 0xb9, &[Rv, Rmv])];
    Ud0 = [o1(NP, 0xff, &[Rv, Rmv])];
    Hlt = bare(0xf4);
    Leave = bare(0xc9);
    Enter = [o0(0xc8, &[I16, I8])];
    Nop = [o0(0x90, &[]), o1(NP, 0x1f, &[Rmv]).d(0), o1(NP, 0x1f, &[Rmv, Rv])];
    Pause = [o0(0x90, &[]).p(PF3)];
    Clc = bare(0xf8);
    Stc = bare(0xf9);
    Cmc = bare(0xf5);
    Cld = bare(0xfc);
    Std = bare(0xfd);
    Cli = bare(0xfa);
    Sti = bare(0xfb);
    Lahf = bare(0x9f);
    Sahf = bare(0x9e);
    Xlatb = bare(0xd7);
    Movs = [o0(0xa4, &[Di, Si]).sized(1), o0(0xa5, &[Di, Si])];
    Movsb = copy(0xa4, 1, NP, W0, Di, Si);
    Movsw = copy(0xa5, 2, P66, W0, Di, Si);
    Movsq = copy(0xa5, 8, NP, W1, Di, Si);
    Movsd = [
        o0(0xa5, &[]), o0(0xa5, &[Di, Si]).sized(4),
        o1(PF2, 0x10, &[X, Xm64]), o1(PF2, 0x11, &[Xm64, X]),
    ];
    Cmps = [o0(0xa6, &[Si, Di]).sized(1), o0(0xa7, &[Si, Di])];
    Cmpsb = copy(0xa6, 1, NP, W0, Si, Di);
    Cmpsw = copy(0xa7, 2, P66, W0, Si, Di);
    Cmpsq = copy(0xa7, 8, NP, W1, Si, Di);
    Cmpsd = [o0(0xa7, &[]), o0(0xa7, &[Si, Di]).sized(4), o1(PF2, 0xc2, &[X, Xm64, I8])];
    Stos = [o0(0xaa, &[Di, Al]).sized(1), o0(0xab, &[Di, Av]), o0(0xaa, &[Di]).sized(1), o0(0xab, &[Di])];
    Stosb = copy(0xaa, 1, NP, W0, Di, Al);
    Stosw = copy(0xab, 2, P66, W0, Di, Ax);
    Stosd = copy(0xab, 4, NP, W0, Di, Eax);
    Stosq = copy(0xab, 8, NP, W1, Di, Rax);
    Lods = [o0(0xac, &[Al, Si]).sized(1), o0(0xad, &[Av, Si]), o0(0xac, &[Si]).sized(1), o0(0xad, &[Si])];
    Lodsb = copy(0xac, 1, NP, W0, Al, Si);
    Lodsw = copy(0xad, 2, P66, W0, Ax, Si);
    Lodsd = copy(0xad, 4, NP, W0, Eax, Si);
    Lodsq = copy(0xad, 8, NP, W1, Rax, Si);
    Scas = [o0(0xae, &[Al, Di]).sized(1), o0(0xaf, &[Av, Di]), o0(0xae, &[Di]).sized(1), o0(0xaf, &[Di])];
    Scasb = copy(0xae, 1, NP, W0, Al, Di);
    Scasw = copy(0xaf, 2, P66, W0, Ax, Di);
    Scasd = copy(0xaf, 4, NP, W0, Eax, Di);
    Scasq = copy(0xaf, 8, NP, W1, Rax, Di);
    Ins = [o0(0x6c, &[Di, Dx]).sized(1), o0(0x6d, &[Di, Dx])];
    Insb = copy(0x6c, 1, NP, W0, Di, Dx);
    Insw = copy(0x6d, 2, P66, W0, Di, Dx);
    Insd = copy(0x6d, 4, NP, W0, Di, Dx);
    Outs = [o0(0x6e, &[Dx, Si]).sized(1), o0(0x6f, &[Dx, Si])];
    Outsb = copy(0x6e, 1, NP, W0, Dx, Si);
    Outsw = copy(0x6f, 2, P66, W0, Dx, Si);
    Outsd = copy(0x6f, 4, NP, W0, Dx, Si);
    In = [
        o0(0xec, &[Al, Dx]), o0(0xed, &[Ax, Dx]).p(P66), o0(0xed, &[Eax, Dx]),
        o0(0xe4, &[Al, I8]), o0(0xe5, &[Ax, I8]).p(P66), o0(0xe5, &[Eax, I8]),
    ];
    Out = [
        o0(0xee, &[Dx, Al]), o0(0xef, &[Dx, Ax]).p(P66), o0(0xef, &[Dx, Eax]),
        o0(0xe6, &[I8, Al]), o0(0xe7, &[I8, Ax]).p(P66), o0(0xe7, &[I8, Eax]),
    ];
    Cpuid = bare1(NP, 0xa2);
    Rdtsc = bare1(NP, 0x31);
    Rdtscp = fixed(NP, 0x01, 0xf9);
    Rdpmc = bare1(NP, 0x33);
    Rdmsr = bare1(NP, 0x32);
    Wrmsr = bare1(NP, 0x30);
    Xgetbv = fixed(NP, 0x01, 0xd0);
    Xsetbv = fixed(NP, 0x01, 0xd1);
    Syscall = bare1(NP, 0x05);
    Sysret = bare1(NP, 0x07);
    Sysretq = [o1(NP, 0x07, &[]).w()];
    Sysenter = bare1(NP, 0x34);
    Sysexit = bare1(NP, 0x35);
    Sysexitq = [o1(NP, 0x35, &[]).w()];
    Swapgs = fixed(NP, 0x01, 0xf8);
    Rdfsbase = [o1(PF3, 0xae, &[Ny]).d(0)];
    Rdgsbase = [o1(PF3, 0xae, &[Ny]).d(1)];
    Wrfsbase = [o1(PF3, 0xae, &[Ny]).d(2)];
    Wrgsbase = [o1(PF3, 0xae, &[Ny]).d(3)];
    Rdpkru = fixed(NP, 0x01, 0xee);
    Wrpkru = fixed(NP, 0x01, 0xef);
    Clac = fixed(NP, 0x01, 0xca);
    Stac = fixed(NP, 0x01, 0xcb);
    Encls = fixed(NP, 0x01, 0xcf);
    Enclu = fixed(NP, 0x01, 0xd7);
    Enclv = fixed(NP, 0x01, 0xc0);
    Monitor = fixed(NP, 0x01, 0xc8);
    Mwait = fixed(NP, 0x01, 0xc9);
    Monitorx = fixed(NP, 0x01, 0xfa);
    Mwaitx = fixed(NP, 0x01, 0xfb);
    Clzero = fixed(NP, 0x01, 0xfc);
    Rdpru = fixed(NP, 0x01, 0xfd);
    Serialize = fixed(NP, 0x01, 0xe8);
    Xsusldtrk = fixed(PF2, 0x01, 0xe8);
    Xresldtrk = fixed(PF2, 0x01, 0xe9);
    Setssbsy = fixed(PF3, 0x01, 0xe8);
    Saveprevssp = fixed(PF3, 0x01, 0xea);
    Uiret = fixed(PF3, 0x01, 0xec);
    Testui = fixed(PF3, 0x01, 0xed);
    Clui = fixed(PF3, 0x01, 0xee);
    Stui = fixed(PF3, 0x01, 0xef);
    Senduipi = [o1(PF3, 0xc7, &[N64]).d(6)];
    Vmcall = fixed(NP, 0x01, 0xc1);
    Vmlaunch = fixed(NP, 0x01, 0xc2);
    Vmresume = fixed(NP, 0x01, 0xc3);
    Vmxoff = fixed(NP, 0x01, 0xc4);
    Pconfig = fixed(NP, 0x01, 0xc5);
    Vmfunc = fixed(NP, 0x01, 0xd4);
    Vmmcall = fixed(NP, 0x01, 0xd9);
    Stgi = fixed(NP, 0x01, 0xdc);
    Clgi = fixed(NP, 0x01, 0xdd);
    Vmrun = fixed(NP, 0x01, 0xd8);
    Vmload = fixed(NP, 0x01, 0xda);
    Vmsave = fixed(NP, 0x01, 0xdb);
    Skinit = fixed(NP, 0x01, 0xde);
    Invlpga = fixed(NP, 0x01, 0xdf);
    Invlpgb = fixed(NP, 0x01, 0xfe);
    Tlbsync = fixed(NP, 0x01, 0xff);
    Psmash = fixed(PF3, 0x01, 0xff);
    Pvalidate = fixed(PF2, 0x01, 0xff);
    Rmpadjust = fixed(PF3, 0x01, 0xfe);
    Rmpupdate = fixed(PF2, 0x01, 0xfe);
    Rmpquery = fixed(PF3, 0x01, 0xfd);
    Pbndkb = fixed(NP, 0x01, 0xc7);
    Wrmsrns = fixed(NP, 0x01, 0xc6);
    Rdmsrlist = fixed(PF2, 0x01, 0xc6);
    Wrmsrlist = fixed(PF3, 0x01, 0xc6);
    Erets = fixed(PF2, 0x01, 0xca);
    Eretu = fixed(PF3, 0x01, 0xca);
    Tdcall = fixed(P66, 0x01, 0xcc);
    Seamret = fixed(P66, 0x01, 0xcd);
    Seamops = fixed(P66, 0x01, 0xce);
    Seamcall = fixed(P66, 0x01, 0xcf);
    Getsec = bare1(NP, 0x37);
    Rsm = bare1(NP, 0xaa);
    Ibhf = [o1(PF3, 0x1e, &[]).m(0xf8).w()];
    Lss = [o1(NP, 0xb2, &[Rv, M])];
    Lfs = [o1(NP, 0xb4, &[Rv, M])];
    Lgs = [o1(NP, 0xb5, &[Rv, M])];
    Lkgs = [o1(PF2, 0x00, &[Rm16]).d(6)];
    Movrs = [o2(NP, 0x8a, &[R8, M8]), o2(NP, 0x8b, &[Rv, Mv])];
    Urdmsr = [o2(PF2, 0xf8, &[R64, N64])];
    Uwrmsr = [o2(PF3, 0xf8, &[R64, N64])];
    Vmptrld = [o1(NP, 0xc7, &[M64]).d(6)];
    Vmptrst = [o1(NP, 0xc7, &[M64]).d(7)];
    Vmclear = [o1(P66, 0xc7, &[M64]).d(6)];
    Vmxon = [o1(PF3, 0xc7, &[M64]).d(6)];
    Vmread = [o1(NP, 0x78, &[Rm64, R64])];
    Vmwrite = [o1(NP, 0x79, &[R64, Rm64])];
    Invept = [o2(P66, 0x80, &[R64, M128])];
    Invvpid = [o2(P66, 0x81, &[R64, M128])];
    Invpcid = [o2(P66, 0x82, &[R64, M128])];
    Invlpg = [o1(NP, 0x01, &[M]).d(7)];
    Invd = bare1(NP, 0x08);
    Wbinvd = bare1(NP, 0x09);
    Wbnoinvd = bare1(PF3, 0x09);
    Clts = bare1(NP, 0x06);
    Sgdt = [o1(NP, 0x01, &[M]).d(0)];
    Sidt = [o1(NP, 0x01, &[M]).d(1)];
    Lgdt = [o1(NP, 0x01, &[M]).d(2)];
    Lidt = [o1(NP, 0x01, &[M]).d(3)];
    Smsw = [o1(NP, 0x01, &[M16]).d(4), o1(NP, 0x01, &[Nv]).d(4)];
    Lmsw = [o1(NP, 0x01, &[Rm16]).d(6)];
    Sldt = [o1(NP, 0x00, &[M16]).d(0), o1(NP, 0x00, &[Nv]).d(0)];
    Str = [o1(NP, 0x00, &[M16]).d(1), o1(NP, 0x00, &[Nv]).d(1)];
    Lldt = [o1(NP, 0x00, &[Rm16]).d(2)];
    Ltr = [o1(NP, 0x00, &[Rm16]).d(3)];
    Verr = [o1(NP, 0x00, &[Rm16]).d(4)];
    Verw = [o1(NP, 0x00, &[Rm16]).d(5)];
    Lar = [o1(NP, 0x02, &[Rv, Rm16]), o1(NP, 0x02, &[Rv, Nv])];
    Lsl = [o1(NP, 0x03, &[Rv, Rm16]), o1(NP, 0x03, &[Rv, Nv])];
    Lfence = fixed(NP, 0xae, 0xe8);
    Mfence = fixed(NP, 0xae, 0xf0);
    Sfence = fixed(NP, 0xae, 0xf8);
    Clflush = [o1(NP, 0xae, &[M8]).d(7)];
    Clflushopt = [o1(P66, 0xae, &[M8]).d(7)];
    Clwb = [o1(P66, 0xae, &[M8]).d(6)];
    Cldemote = [o1(NP, 0x1c, &[M8]).d(0)];
    Prefetch = [o1(NP, 0x0d, &[M8]).d(0)];
    Prefetchw = [o1(NP, 0x0d, &[M8]).d(1)];
    Prefetchwt1 = [o1(NP, 0x0d, &[M8]).d(2)];
    Prefetchnta = [o1(NP, 0x18, &[M8]).d(0)];
    Prefetcht0 = [o1(NP, 0x18, &[M8]).d(1)];
    Prefetcht1 = [o1(NP, 0x18, &[M8]).d(2)];
    Prefetcht2 = [o1(NP, 0x18, &[M8]).d(3)];
    Prefetchrst2 = [o1(NP, 0x18, &[M8]).d(4)];
    Prefetchit1 = [o1(NP, 0x18, &[M8]).d(6)];
    Prefetchit0 = [o1(NP, 0x18, &[M8]).d(7)];
    Rdrand = [o1(NP, 0xc7, &[Nv]).d(6)];
    Rdseed = [o1(NP, 0xc7, &[Nv]).d(7)];
    Rdpid = [o1(PF3, 0xc7, &[N64]).d(7)];
    Endbr64 = fixed(PF3, 0x1e, 0xfa);
    Endbr32 = fixed(PF3, 0x1e, 0xfb);
    Rdsspd = [o1(PF3, 0x1e, &[N32]).d(1)];
    Rdsspq = [o1(PF3, 0x1e, &[N64]).d(1).w()];
    Incsspd = [o1(PF3, 0xae, &[N32]).d(5)];
    Incsspq = [o1(PF3, 0xae, &[N64]).d(5).w()];
    Rstorssp = [o1(PF3, 0x01, &[M]).d(5)];
    Clrssbsy = [o1(PF3, 0xae, &[M]).d(6)];
    Wrssd = [o2(NP, 0xf6, &[M32, R32])];
    Wrssq = [o2(NP, 0xf6, &[M64, R64]).w()];
    Wrussd = [o2(P66, 0xf5, &[M32, R32])];
    Wrussq = [o2(P66, 0xf5, &[M64, R64]).w()];
    Umonitor = [o1(PF3, 0xae, &[N64]).d(6), o1(PF3, 0xae, &[N32]).d(6).flag(SHORT_ADDRESS)];
    Umwait = [o1(PF2, 0xae, &[N32]).d(6)];
    Tpause = [o1(P66, 0xae, &[N32]).d(6)];
    Ptwrite = [o1(PF3, 0xae, &[Rmy]).d(4)];
    Movdiri = [o2(NP, 0xf9, &[My, Ry])];
    Movdir64b = [o2(P66, 0xf8, &[R64, M512])];
    Enqcmd = [o2(PF2, 0xf8, &[R64, M512])];
    Enqcmds = [o2(PF3, 0xf8, &[R64, M512])];
    Aadd = [o2(NP, 0xfc, &[My, Ry])];
    Aand = [o2(P66, 0xfc, &[My, Ry])];
    Aor = [o2(PF2, 0xfc, &[My, Ry])];
    Axor = [o2(PF3, 0xfc, &[My, Ry])];
    Crc32 = [
        o2(PF2, 0xf0, &[R32, Rm8]), o2(PF2, 0xf0, &[R64, Rm8]).w(), o2(PF2, 0xf1, &[R32, Rm16]).n(2),
        o2(PF2, 0xf1, &[R32, Rm32]), o2(PF2, 0xf1, &[R64, Rm64]).w(),
    ];
    Adcx = [o2(P66, 0xf6, &[Ry, Rmy])];
    Adox = [o2(PF3, 0xf6, &[Ry, Rmy])];
    Fxsave = [o1(NP, 0xae, &[M]).d(0)];
    Fxsave64 = [o1(NP, 0xae, &[M]).d(0).w()];
    Fxrstor = [o1(NP, 0xae, &[M]).d(1)];
    Fxrstor64 = [o1(NP, 0xae, &[M]).d(1).w()];
    Ldmxcsr = [o1(NP, 0xae, &[M32]).d(2)];
    Stmxcsr = [o1(NP, 0xae, &[M32]).d(3)];
    Xsave = [o1(NP, 0xae, &[M]).d(4)];
    Xsave64 = [o1(NP, 0xae, &[M]).d(4).w()];
    Xrstor = [o1(NP, 0xae, &[M]).d(5)];
    Xrstor64 = [o1(NP, 0xae, &[M]).d(5).w()];
    Xsaveopt = [o1(NP, 0xae, &[M]).d(6)];
    Xsaveopt64 = [o1(NP, 0xae, &[M]).d(6).w()];
    Xsavec = [o1(NP, 0xc7, &[M]).d(4)];
    Xsavec64 = [o1(NP, 0xc7, &[M]).d(4).w()];
    Xsaves = [o1(NP, 0xc7, &[M]).d(5)];
    Xsaves64 = [o1(NP, 0xc7, &[M]).d(5).w()];
    Xrstors = [o1(NP, 0xc7, &[M]).d(3)];
    Xrstors64 = [o1(NP, 0xc7, &[M]).d(3).w()];
    Andn = [v2(NP, ByWidth, 0xf2, &[Ry, Ry, Rmy])];
    Bextr = shiftx(NP);
    Shlx = shiftx(P66);
    Sarx = shiftx(PF3);
    Shrx = shiftx(PF2);
    Bzhi = [v2(NP, ByWidth, 0xf5, &[Ry, Rmy, Ry])];
    Pdep = [v2(PF2, ByWidth, 0xf5, &[Ry, Ry, Rmy])];
    Pext = [v2(PF3, ByWidth, 0xf5, &[Ry, Ry, Rmy])];
    Mulx = [v2(PF2, ByWidth, 0xf6, &[Ry, Ry, Rmy])];
    Rorx = [v3(PF2, ByWidth, 0xf0, &[Ry, Rmy, I8])];
    Blsr = lowest(1);
    Blsmsk = lowest(2);
    Blsi = lowest(3);

    Fld = [o0(0xd9, &[M32]).d(0), o0(0xdd, &[M64]).d(0), o0(0xdb, &[M80]).d(5), o0(0xd9, &[St]).m(0xc0)];
    Fst = [o0(0xd9, &[M32]).d(2), o0(0xdd, &[M64]).d(2), o0(0xdd, &[St]).m(0xd0)];
    Fstp = [o0(0xd9, &[M32]).d(3), o0(0xdd, &[M64]).d(3), o0(0xdb, &[M80]).d(7), o0(0xdd, &[St]).m(0xd8)];
    Fild = [o0(0xdf, &[M16]).d(0), o0(0xdb, &[M32]).d(0), o0(0xdf, &[M64]).d(5)];
    Fist = [o0(0xdf, &[M16]).d(2), o0(0xdb, &[M32]).d(2)];
    Fistp = [o0(0xdf, &[M16]).d(3), o0(0xdb, &[M32]).d(3), o0(0xdf, &[M64]).d(7)];
    Fisttp = [o0(0xdf, &[M16]).d(1), o0(0xdb, &[M32]).d(1), o0(0xdd, &[M64]).d(1)];
    Fbld = [o0(0xdf, &[M80]).d(4)];
    Fbstp = [o0(0xdf, &[M80]).d(6)];
    Fadd = farith(0, 0xc0);
    Fmul = farith(1, 0xc8);
    Fsub = farith(4, 0xe8);
    Fsubr = farith(5, 0xe0);
    Fdiv = farith(6, 0xf8);
    Fdivr = farith(7, 0xf0);
    Fcom = [o0(0xd8, &[M32]).d(2), o0(0xdc, &[M64]).d(2), o0(0xd8, &[St0, St]).m(0xd0), o0(0xd8, &[St]).m(0xd0), o0(0xd8, &[]).m(0xd1)];
    Fcomp = [o0(0xd8, &[M32]).d(3), o0(0xdc, &[M64]).d(3), o0(0xd8, &[St0, St]).m(0xd8), o0(0xd8, &[St]).m(0xd8), o0(0xd8, &[]).m(0xd9)];
    Faddp = fpop(0xde, 0xc0);
    Fmulp = fpop(0xde, 0xc8);
    Fsubp = fpop(0xde, 0xe8);
    Fsubrp = fpop(0xde, 0xe0);
    Fdivp = fpop(0xde, 0xf8);
    Fdivrp = fpop(0xde, 0xf0);
    Fiadd = fint(0);
    Fimul = fint(1);
    Ficom = fint(2);
    Ficomp = fint(3);
    Fisub = fint(4);
    Fisubr = fint(5);
    Fidiv = fint(6);
    Fidivr = fint(7);
    Fcompp = [o0(0xde, &[]).m(0xd9)];
    Fucompp = [o0(0xda, &[]).m(0xe9)];
    Fxch = fstack(0xd9, 0xc8);
    Fucom = fstack(0xdd, 0xe0);
    Fucomp = fstack(0xdd, 0xe8);
    Fcomi = fstack(0xdb, 0xf0);
    Fucomi = fstack(0xdb, 0xe8);
    Fcompi = fstack(0xdf, 0xf0);
    Fcomip = fstack(0xdf, 0xf0);
    Fucompi = fstack(0xdf, 0xe8);
    Fucomip = fstack(0xdf, 0xe8);
    Fcmovb = [o0(0xda, &[St0, St]).m(0xc0)];
    Fcmove = [o0(0xda, &[St0, St]).m(0xc8)];
    Fcmovbe = [o0(0xda, &[St0, St]).m(0xd0)];
    Fcmovu = [o0(0xda, &[St0, St]).m(0xd8)];
    Fcmovnb = [o0(0xdb, &[St0, St]).m(0xc0)];
    Fcmovne = [o0(0xdb, &[St0, St]).m(0xc8)];
    Fcmovnbe = [o0(0xdb, &[St0, St]).m(0xd0)];
    Fcmovnu = [o0(0xdb, &[St0, St]).m(0xd8)];
    Fnop = x87(0xd0);
    Fchs = x87(0xe0);
    Fabs = x87(0xe1);
    Ftst = x87(0xe4);
    Fxam = x87(0xe5);
    Fld1 = x87(0xe8);
    Fldl2t = x87(0xe9);
    Fldl2e = x87(0xea);
    Fldpi = x87(0xeb);
    Fldlg2 = x87(0xec);
    Fldln2 = x87(0xed);
    Fldz = x87(0xee);
    F2xm1 = x87(0xf0);
    Fyl2x = x87(0xf1);
    Fptan = x87(0xf2);
    Fpatan = x87(0xf3);
    Fxtract = x87(0xf4);
    Fprem1 = x87(0xf5);
    Fdecstp = x87(0xf6);
    Fincstp = x87(0xf7);
    Fprem = x87(0xf8);
    Fyl2xp1 = x87(0xf9);
    Fsqrt = x87(0xfa);
    Fsincos = x87(0xfb);
    Frndint = x87(0xfc);
    Fscale = x87(0xfd);
    Fsin = x87(0xfe);
    Fcos = x87(0xff);
    Ffree = [o0(0xdd, &[St]).m(0xc0)];
    Ffreep = [o0(0xdf, &[St]).m(0xc0)];
    Fldcw = [o0(0xd9, &[M16]).d(5)];
    Fnstcw = [o0(0xd9, &[M16]).d(7)];
    Fstcw = [o0(0xd9, &[M16]).d(7).flag(WAIT)];
    Fnstsw = [o0(0xdf, &[Ax]).m(0xe0), o0(0xdf, &[]).m(0xe0), o0(0xdd, &[M16]).d(7)];
    Fstsw = [o0(0xdf, &[Ax]).m(0xe0).flag(WAIT), o0(0xdf, &[]).m(0xe0).flag(WAIT), o0(0xdd, &[M16]).d(7).flag(WAIT)];
    Fnclex = [o0(0xdb, &[]).m(0xe2)];
    Fclex = [o0(0xdb, &[]).m(0xe2).flag(WAIT)];
    Fninit = [o0(0xdb, &[]).m(0xe3)];
    Finit = [o0(0xdb, &[]).m(0xe3).flag(WAIT)];
    Fldenv = [o0(0xd9, &[M]).d(4)];
    Fnstenv = [o0(0xd9, &[M]).d(6)];
    Fstenv = [o0(0xd9, &[M]).d(6).flag(WAIT)];
    Frstor = [o0(0xdd, &[M]).d(4)];
    Fnsave = [o0(0xdd, &[M]).d(6)];
    Fsave = [o0(0xdd, &[M]).d(6).flag(WAIT)];
    Wait = bare(0x9b);
    Fwait = bare(0x9b);
    Emms = bare1(NP, 0x77);
    Femms = bare1(NP, 0x0e);

    Movups = [o1(NP, 0x10, &[X, Xm128]), o1(NP, 0x11, &[Xm128, X])];
    Movupd = [o1(P66, 0x10, &[X, Xm128]), o1(P66, 0x11, &[Xm128, X])];
    Movss = [o1(PF3, 0x10, &[X, Xm32]), o1(PF3, 0x11, &[Xm32, X])];
    Movlps = [o1(NP, 0x12, &[X, M64]), o1(NP, 0x13, &[M64, X])];
    Movlpd = [o1(P66, 0x12, &[X, M64]), o1(P66, 0x13, &[M64, X])];
    Movhps = [o1(NP, 0x16, &[X, M64]), o1(NP, 0x17, &[M64, X])];
    Movhpd = [o1(P66, 0x16, &[X, M64]), o1(P66, 0x17, &[M64, X])];
    Movhlps = [o1(NP, 0x12, &[X, Xn])];
    Movlhps = [o1(NP, 0x16, &[X, Xn])];
    Movsldup = sse(PF3, 0x12);
    Movshdup = sse(PF3, 0x16);
    Movddup = scalar(PF2, 0x12, Xm64);
    Movaps = [o1(NP, 0x28, &[X, Xm128]), o1(NP, 0x29, &[Xm128, X])];
    Movapd = [o1(P66, 0x28, &[X, Xm128]), o1(P66, 0x29, &[Xm128, X])];
    Movdqa = [o1(P66, 0x6f, &[X, Xm128]), o1(P66, 0x7f, &[Xm128, X])];
    Movdqu = [o1(PF3, 0x6f, &[X, Xm128]), o1(PF3, 0x7f, &[Xm128, X])];
    Movntps = [o1(NP, 0x2b, &[M128, X])];
    Movntpd = [o1(P66, 0x2b, &[M128, X])];
    Movntdq = [o1(P66, 0xe7, &[M128, X])];
    Movntq = [o1(NP, 0xe7, &[M64, Mm])];
    Movnti = [o1(NP, 0xc3, &[My, Ry])];
    Movntss = [o1(PF3, 0x2b, &[M32, X])];
    Movntsd = [o1(PF2, 0x2b, &[M64, X])];
    Movntdqa = [o2(P66, 0x2a, &[X, M128])];
    Movmskps = [o1(NP, 0x50, &[Rd, Xn])];
    Movmskpd = [o1(P66, 0x50, &[Rd, Xn])];
    Movd = [
        o1(P66, 0x6e, &[X, Rm32]), o1(P66, 0x7e, &[Rm32, X]), o1(NP, 0x6e, &[Mm, Rm32]), o1(NP, 0x7e, &[Rm32, Mm]),
        o1(P66, 0x6e, &[X, N64]).w(), o1(P66, 0x7e, &[N64, X]).w(), o1(NP, 0x6e, &[Mm, N64]).w(), o1(NP, 0x7e, &[N64, Mm]).w(),
    ];
    Movq = [
        o1(PF3, 0x7e, &[X, Xm64]), o1(P66, 0xd6, &[M64, X]), o1(P66, 0x6e, &[X, N64]).w(), o1(P66, 0x7e, &[N64, X]).w(),
        o1(NP, 0x6f, &[Mm, MmM64]), o1(NP, 0x7f, &[M64, Mm]), o1(NP, 0x6e, &[Mm, N64]).w(), o1(NP, 0x7e, &[N64, Mm]).w(),
    ];
    Movdq2q = [o1(PF2, 0xd6, &[Mm, Xn])];
    Movq2dq = [o1(PF3, 0xd6, &[X, Nmm])];
    Maskmovdqu = [o1(P66, 0xf7, &[X, Xn])];
    Maskmovq = [o1(NP, 0xf7, &[Mm, Nmm])];
    Lddqu = [o1(PF2, 0xf0, &[X, M128])];
    Addps = sse(NP, 0x58);
    Addpd = sse(P66, 0x58);
    Addss = scalar(PF3, 0x58, Xm32);
    Addsd = scalar(PF2, 0x58, Xm64);
    Mulps = sse(NP, 0x59);
    Mulpd = sse(P66, 0x59);
    Mulss = scalar(PF3, 0x59, Xm32);
    Mulsd = scalar(PF2, 0x59, Xm64);
    Subps = sse(NP, 0x5c);
    Subpd = sse(P66, 0x5c);
    Subss = scalar(PF3, 0x5c, Xm32);
    Subsd = scalar(PF2, 0x5c, Xm64);
    Minps = sse(NP, 0x5d);
    Minpd = sse(P66, 0x5d);
    Minss = scalar(PF3, 0x5d, Xm32);
    Minsd = scalar(PF2, 0x5d, Xm64);
    Divps = sse(NP, 0x5e);
    Divpd = sse(P66, 0x5e);
    Divss = scalar(PF3, 0x5e, Xm32);
    Divsd = scalar(PF2, 0x5e, Xm64);
    Maxps = sse(NP, 0x5f);
    Maxpd = sse(P66, 0x5f);
    Maxss = scalar(PF3, 0x5f, Xm32);
    Maxsd = scalar(PF2, 0x5f, Xm64);
    Sqrtps = sse(NP, 0x51);
    Sqrtpd = sse(P66, 0x51);
    Sqrtss = scalar(PF3, 0x51, Xm32);
    Sqrtsd = scalar(PF2, 0x51, Xm64);
    Rsqrtps = sse(NP, 0x52);
    Rsqrtss = scalar(PF3, 0x52, Xm32);
    Rcpps = sse(NP, 0x53);
    Rcpss = scalar(PF3, 0x53, Xm32);
    Andps = sse(NP, 0x54);
    Andpd = sse(P66, 0x54);
    Andnps = sse(NP, 0x55);
    Andnpd = sse(P66, 0x55);
    Orps = sse(NP, 0x56);
    Orpd = sse(P66, 0x56);
    Xorps = sse(NP, 0x57);
    Xorpd = sse(P66, 0x57);
    Unpcklps = sse(NP, 0x14);
    Unpcklpd = sse(P66, 0x14);
    Unpckhps = sse(NP, 0x15);
    Unpckhpd = sse(P66, 0x15);
    Ucomiss = scalar(NP, 0x2e, Xm32);
    Ucomisd = scalar(P66, 0x2e, Xm64);
    Comiss = scalar(NP, 0x2f, Xm32);
    Comisd = scalar(P66, 0x2f, Xm64);
    Haddps = sse(PF2, 0x7c);
    Haddpd = sse(P66, 0x7c);
    Hsubps = sse(PF2, 0x7d);
    Hsubpd = sse(P66, 0x7d);
    Addsubps = sse(PF2, 0xd0);
    Addsubpd = sse(P66, 0xd0);
    Cmpps = [o1(NP, 0xc2, &[X, Xm128, I8])];
    Cmppd = [o1(P66, 0xc2, &[X, Xm128, I8])];
    Cmpss = [o1(PF3, 0xc2, &[X, Xm32, I8])];
    Shufps = [o1(NP, 0xc6, &[X, Xm128, I8])];
    Shufpd = [o1(P66, 0xc6, &[X, Xm128, I8])];
    Cvtps2pd = scalar(NP, 0x5a, Xm64);
    Cvtpd2ps = sse(P66, 0x5a);
    Cvtss2sd = scalar(PF3, 0x5a, Xm32);
    Cvtsd2ss = scalar(PF2, 0x5a, Xm64);
    Cvtdq2ps = sse(NP, 0x5b);
    Cvtps2dq = sse(P66, 0x5b);
    Cvttps2dq = sse(PF3, 0x5b);
    Cvtdq2pd = scalar(PF3, 0xe6, Xm64);
    Cvtpd2dq = sse(PF2, 0xe6);
    Cvttpd2dq = sse(P66, 0xe6);
    Cvtsi2ss = [o1(PF3, 0x2a, &[X, Rmy])];
    Cvtsi2sd = [o1(PF2, 0x2a, &[X, Rmy])];
    Cvttss2si = [o1(PF3, 0x2c, &[Ry, Xm32])];
    Cvttsd2si = [o1(PF2, 0x2c, &[Ry, Xm64])];
    Cvtss2si = [o1(PF3, 0x2d, &[Ry, Xm32])];
    Cvtsd2si = [o1(PF2, 0x2d, &[Ry, Xm64])];
    Cvtpi2ps = [o1(NP, 0x2a, &[X, MmM64])];
    Cvtpi2pd = [o1(P66, 0x2a, &[X, MmM64])];
    Cvttps2pi = [o1(NP, 0x2c, &[Mm, Xm64])];
    Cvttpd2pi = [o1(P66, 0x2c, &[Mm, Xm128])];
    Cvtps2pi = [o1(NP, 0x2d, &[Mm, Xm64])];
    Cvtpd2pi = [o1(P66, 0x2d, &[Mm, Xm128])];
    Punpcklbw = mmx_low(0x60);
    Punpcklwd = mmx_low(0x61);
    Punpckldq = mmx_low(0x62);
    Packsswb = mmx(0x63);
    Pcmpgtb = mmx(0x64);
    Pcmpgtw = mmx(0x65);
    Pcmpgtd = mmx(0x66);
    Packuswb = mmx(0x67);
    Punpckhbw = mmx(0x68);
    Punpckhwd = mmx(0x69);
    Punpckhdq = mmx(0x6a);
    Packssdw = mmx(0x6b);
    Punpcklqdq = sse(P66, 0x6c);
    Punpckhqdq = sse(P66, 0x6d);
    Pcmpeqb = mmx(0x74);
    Pcmpeqw = mmx(0x75);
    Pcmpeqd = mmx(0x76);
    Paddq = mmx(0xd4);
    Pmullw = mmx(0xd5);
    Psubusb = mmx(0xd8);
    Psubusw = mmx(0xd9);
    Pminub = mmx(0xda);
    Pand = mmx(0xdb);
    Paddusb = mmx(0xdc);
    Paddusw = mmx(0xdd);
    Pmaxub = mmx(0xde);
    Pandn = mmx(0xdf);
    Pavgb = mmx(0xe0);
    Pavgw = mmx(0xe3);
    Pmulhuw = mmx(0xe4);
    Pmulhw = mmx(0xe5);
    Psubsb = mmx(0xe8);
    Psubsw = mmx(0xe9);
    Pminsw = mmx(0xea);
    Por = mmx(0xeb);
    Paddsb = mmx(0xec);
    Paddsw = mmx(0xed);
    Pmaxsw = mmx(0xee);
    Pxor = mmx(0xef);
    Pmuludq = mmx(0xf4);
    Pmaddwd = mmx(0xf5);
    Psadbw = mmx(0xf6);
    Psubb = mmx(0xf8);
    Psubw = mmx(0xf9);
    Psubd = mmx(0xfa);
    Psubq = mmx(0xfb);
    Paddb = mmx(0xfc);
    Paddw = mmx(0xfd);
    Paddd = mmx(0xfe);
    Psrlw = mmx_shift(0xd1, 0x71, 2);
    Psraw = mmx_shift(0xe1, 0x71, 4);
    Psllw = mmx_shift(0xf1, 0x71, 6);
    Psrld = mmx_shift(0xd2, 0x72, 2);
    Psrad = mmx_shift(0xe2, 0x72, 4);
    Pslld = mmx_shift(0xf2, 0x72, 6);
    Psrlq = mmx_shift(0xd3, 0x73, 2);
    Psllq = mmx_shift(0xf3, 0x73, 6);
    Psrldq = [o1(P66, 0x73, &[Xn, I8]).d(3)];
    Pslldq = [o1(P66, 0x73, &[Xn, I8]).d(7)];
    Pshufd = [o1(P66, 0x70, &[X, Xm128, I8])];
    Pshufhw = [o1(PF3, 0x70, &[X, Xm128, I8])];
    Pshuflw = [o1(PF2, 0x70, &[X, Xm128, I8])];
    Pshufw = [o1(NP, 0x70, &[Mm, MmM64, I8])];
    Pinsrw = [o1(P66, 0xc4, &[X, Rdm16, I8]), o1(NP, 0xc4, &[Mm, Rdm16, I8])];
    Pextrw = [o1(P66, 0xc5, &[Rd, Xn, I8]), o1(NP, 0xc5, &[Rd, Nmm, I8]), o3(P66, 0x15, &[M16, X, I8])];
    Pmovmskb = [o1(P66, 0xd7, &[Rd, Xn]), o1(NP, 0xd7, &[Rd, Nmm])];
    Pshufb = mmx2(0x00);
    Phaddw = mmx2(0x01);
    Phaddd = mmx2(0x02);
    Phaddsw = mmx2(0x03);
    Pmaddubsw = mmx2(0x04);
    Phsubw = mmx2(0x05);
    Phsubd = mmx2(0x06);
    Phsubsw = mmx2(0x07);
    Psignb = mmx2(0x08);
    Psignw = mmx2(0x09);
    Psignd = mmx2(0x0a);
    Pmulhrsw = mmx2(0x0b);
    Pabsb = mmx2(0x1c);
    Pabsw = mmx2(0x1d);
    Pabsd = mmx2(0x1e);
    Palignr = [o3(P66, 0x0f, &[X, Xm128, I8]), o3(NP, 0x0f, &[Mm, MmM64, I8])];
    Pblendvb = [o2(P66, 0x10, &[X, Xm128, X0]), o2(P66, 0x10, &[X, Xm128])];
    Blendvps = [o2(P66, 0x14, &[X, Xm128, X0]), o2(P66, 0x14, &[X, Xm128])];
    Blendvpd = [o2(P66, 0x15, &[X, Xm128, X0]), o2(P66, 0x15, &[X, Xm128])];
    Ptest = sse2(0x17);
    Pmovsxbw = [o2(P66, 0x20, &[X, Xm64])];
    Pmovsxbd = [o2(P66, 0x21, &[X, Xm32])];
    Pmovsxbq = [o2(P66, 0x22, &[X, Xm16])];
    Pmovsxwd = [o2(P66, 0x23, &[X, Xm64])];
    Pmovsxwq = [o2(P66, 0x24, &[X, Xm32])];
    Pmovsxdq = [o2(P66, 0x25, &[X, Xm64])];
    Pmovzxbw = [o2(P66, 0x30, &[X, Xm64])];
    Pmovzxbd = [o2(P66, 0x31, &[X, Xm32])];
    Pmovzxbq = [o2(P66, 0x32, &[X, Xm16])];
    Pmovzxwd = [o2(P66, 0x33, &[X, Xm64])];
    Pmovzxwq = [o2(P66, 0x34, &[X, Xm32])];
    Pmovzxdq = [o2(P66, 0x35, &[X, Xm64])];
    Pmuldq = sse2(0x28);
    Pcmpeqq = sse2(0x29);
    Packusdw = sse2(0x2b);
    Pcmpgtq = sse2(0x37);
    Pminsb = sse2(0x38);
    Pminsd = sse2(0x39);
    Pminuw = sse2(0x3a);
    Pminud = sse2(0x3b);
    Pmaxsb = sse2(0x3c);
    Pmaxsd = sse2(0x3d);
    Pmaxuw = sse2(0x3e);
    Pmaxud = sse2(0x3f);
    Pmulld = sse2(0x40);
    Phminposuw = sse2(0x41);
    Roundps = [o3(P66, 0x08, &[X, Xm128, I8])];
    Roundpd = [o3(P66, 0x09, &[X, Xm128, I8])];
    Roundss = [o3(P66, 0x0a, &[X, Xm32, I8])];
    Roundsd = [o3(P66, 0x0b, &[X, Xm64, I8])];
    Blendps = [o3(P66, 0x0c, &[X, Xm128, I8])];
    Blendpd = [o3(P66, 0x0d, &[X, Xm128, I8])];
    Pblendw = [o3(P66, 0x0e, &[X, Xm128, I8])];
    Dpps = [o3(P66, 0x40, &[X, Xm128, I8])];
    Dppd = [o3(P66, 0x41, &[X, Xm128, I8])];
    Mpsadbw = [o3(P66, 0x42, &[X, Xm128, I8])];
    Pextrb = [o3(P66, 0x14, &[Rdm8, X, I8])];
    Pextrd = [o3(P66, 0x16, &[Rm32, X, I8])];
    Pextrq = [o3(P66, 0x16, &[Rm64, X, I8]).w()];
    Extractps = [o3(P66, 0x17, &[Rm32, X, I8]), o3(P66, 0x17, &[N64, X, I8])];
    Pinsrb = [o3(P66, 0x20, &[X, Rdm8, I8])];
    Insertps = [o3(P66, 0x21, &[X, Xm32, I8])];
    Pinsrd = [o3(P66, 0x22, &[X, Rm32, I8])];
    Pinsrq = [o3(P66, 0x22, &[X, Rm64, I8]).w()];
    Pcmpestrm = [o3(P66, 0x60, &[X, Xm128, I8])];
    Pcmpestri = [o3(P66, 0x61, &[X, Xm128, I8])];
    Pcmpestrmq = [o3(P66, 0x60, &[X, Xm128, I8]).w()];
    Pcmpestriq = [o3(P66, 0x61, &[X, Xm128, I8]).w()];
    Pcmpistrm = [o3(P66, 0x62, &[X, Xm128, I8])];
    Pcmpistri = [o3(P66, 0x63, &[X, Xm128, I8])];
    Extrq = [o1(P66, 0x78, &[Xn, I8, I8]).d(0), o1(P66, 0x79, &[X, Xn])];
    Insertq = [o1(PF2, 0x78, &[X, Xn, I8, I8]), o1(PF2, 0x79, &[X, Xn])];
    Aesimc = sse2(0xdb);
    Aesenc = sse2(0xdc);
    Aesenclast = sse2(0xdd);
    Aesdec = sse2(0xde);
    Aesdeclast = sse2(0xdf);
    Aeskeygenassist = [o3(P66, 0xdf, &[X, Xm128, I8])];
    Pclmulqdq = [o3(P66, 0x44, &[X, Xm128, I8])];
    Sha1rnds4 = [o3(NP, 0xcc, &[X, Xm128, I8])];
    Sha1nexte = [o2(NP, 0xc8, &[X, Xm128])];
    Sha1msg1 = [o2(NP, 0xc9, &[X, Xm128])];
    Sha1msg2 = [o2(NP, 0xca, &[X, Xm128])];
    Sha256rnds2 = [o2(NP, 0xcb, &[X, Xm128, X0]), o2(NP, 0xcb, &[X, Xm128])];
    Sha256msg1 = [o2(NP, 0xcc, &[X, Xm128])];
    Sha256msg2 = [o2(NP, 0xcd, &[X, Xm128])];
    Gf2p8mulb = sse2(0xcf);
    Gf2p8affineqb = [o3(P66, 0xce, &[X, Xm128, I8])];
    Gf2p8affineinvqb = [o3(P66, 0xcf, &[X, Xm128, I8])];
    Aesenc128kl = [o2(PF3, 0xdc, &[X, M])];
    Aesdec128kl = [o2(PF3, 0xdd, &[X, M])];
    Aesenc256kl = [o2(PF3, 0xde, &[X, M])];
    Aesdec256kl = [o2(PF3, 0xdf, &[X, M])];
    Aesencwide128kl = [o2(PF3, 0xd8, &[M]).d(0)];
    Aesdecwide128kl = [o2(PF3, 0xd8, &[M]).d(1)];
    Aesencwide256kl = [o2(PF3, 0xd8, &[M]).d(2)];
    Aesdecwide256kl = [o2(PF3, 0xd8, &[M]).d(3)];
    Encodekey128 = [o2(PF3, 0xfa, &[R32, N32])];
    Encodekey256 = [o2(PF3, 0xfb, &[R32, N32])];
    Loadiwkey = [o2(PF3, 0xdc, &[X, Xn])];

    Vaddps = c(fp(NP, W0, 4, 0x58, ROUNDS));
    Vaddpd = c(fp(P66, W1, 8, 0x58, ROUNDS));
    Vaddss = fps(PF3, W0, Xm32, 0x58, ROUNDS);
    Vaddsd = fps(PF2, W1, Xm64, 0x58, ROUNDS);
    Vaddph = ph(NP, 0x58, ROUNDS);
    Vaddsh = sh(PF3, 0x58, ROUNDS);
    Vmulps = c(fp(NP, W0, 4, 0x59, ROUNDS));
    Vmulpd = c(fp(P66, W1, 8, 0x59, ROUNDS));
    Vmulss = fps(PF3, W0, Xm32, 0x59, ROUNDS);
    Vmulsd = fps(PF2, W1, Xm64, 0x59, ROUNDS);
    Vmulph = ph(NP, 0x59, ROUNDS);
    Vmulsh = sh(PF3, 0x59, ROUNDS);
    Vsubps = fp(NP, W0, 4, 0x5c, ROUNDS);
    Vsubpd = fp(P66, W1, 8, 0x5c, ROUNDS);
    Vsubss = fps(PF3, W0, Xm32, 0x5c, ROUNDS);
    Vsubsd = fps(PF2, W1, Xm64, 0x5c, ROUNDS);
    Vsubph = ph(NP, 0x5c, ROUNDS);
    Vsubsh = sh(PF3, 0x5c, ROUNDS);
    Vminps = fp(NP, W0, 4, 0x5d, SUPPRESSES);
    Vminpd = fp(P66, W1, 8, 0x5d, SUPPRESSES);
    Vminss = fps(PF3, W0, Xm32, 0x5d, SUPPRESSES);
    Vminsd = fps(PF2, W1, Xm64, 0x5d, SUPPRESSES);
    Vminph = ph(NP, 0x5d, SUPPRESSES);
    Vminsh = sh(PF3, 0x5d, SUPPRESSES);
    Vdivps = fp(NP, W0, 4, 0x5e, ROUNDS);
    Vdivpd = fp(P66, W1, 8, 0x5e, ROUNDS);
    Vdivss = fps(PF3, W0, Xm32, 0x5e, ROUNDS);
    Vdivsd = fps(PF2, W1, Xm64, 0x5e, ROUNDS);
    Vdivph = ph(NP, 0x5e, ROUNDS);
    Vdivsh = sh(PF3, 0x5e, ROUNDS);
    Vmaxps = fp(NP, W0, 4, 0x5f, SUPPRESSES);
    Vmaxpd = fp(P66, W1, 8, 0x5f, SUPPRESSES);
    Vmaxss = fps(PF3, W0, Xm32, 0x5f, SUPPRESSES);
    Vmaxsd = fps(PF2, W1, Xm64, 0x5f, SUPPRESSES);
    Vmaxph = ph(NP, 0x5f, SUPPRESSES);
    Vmaxsh = sh(PF3, 0x5f, SUPPRESSES);
    Vsqrtps = [v1(NP, Ignored, 0x51, &[V, Vm]), e1(NP, W0, 0x51, &[V, Vm]).k().b(4).er()];
    Vsqrtpd = [v1(P66, Ignored, 0x51, &[V, Vm]), e1(P66, W1, 0x51, &[V, Vm]).k().b(8).er()];
    Vsqrtss = fps(PF3, W0, Xm32, 0x51, ROUNDS);
    Vsqrtsd = fps(PF2, W1, Xm64, 0x51, ROUNDS);
    Vsqrtph = cvt16(NP, W0, 0x51, V, Vm, 2, ROUNDS);
    Vsqrtsh = sh(PF3, 0x51, ROUNDS);
    Vrsqrtps = [v1(NP, Ignored, 0x52, &[V, Vm])];
    Vrsqrtss = [v1(PF3, Ignored, 0x52, &[X, X, Xm32])];
    Vrcpps = [v1(NP, Ignored, 0x53, &[V, Vm])];
    Vrcpss = [v1(PF3, Ignored, 0x53, &[X, X, Xm32])];
    Vandps = c(fp(NP, W0, 4, 0x54, 0));
    Vandpd = c(fp(P66, W1, 8, 0x54, 0));
    Vandnps = fp(NP, W0, 4, 0x55, 0);
    Vandnpd = fp(P66, W1, 8, 0x55, 0);
    Vorps = c(fp(NP, W0, 4, 0x56, 0));
    Vorpd = c(fp(P66, W1, 8, 0x56, 0));
    Vxorps = c(fp(NP, W0, 4, 0x57, 0));
    Vxorpd = c(fp(P66, W1, 8, 0x57, 0));
    Vunpcklps = fp(NP, W0, 4, 0x14, 0);
    Vunpcklpd = fp(P66, W1, 8, 0x14, 0);
    Vunpckhps = fp(NP, W0, 4, 0x15, 0);
    Vunpckhpd = fp(P66, W1, 8, 0x15, 0);
    Vhaddps = avx(PF2, 0x7c);
    Vhaddpd = avx(P66, 0x7c);
    Vhsubps = avx(PF2, 0x7d);
    Vhsubpd = avx(P66, 0x7d);
    Vaddsubps = avx(PF2, 0xd0);
    Vaddsubpd = avx(P66, 0xd0);
    Vucomiss = [v1(NP, Ignored, 0x2e, &[X, Xm32]), e1(NP, W0, 0x2e, &[X, Xm32]).sae()];
    Vucomisd = [v1(P66, Ignored, 0x2e, &[X, Xm64]), e1(P66, W1, 0x2e, &[X, Xm64]).sae()];
    Vucomish = [e5(NP, W0, 0x2e, &[X, Xm16]).sae()];
    Vcomiss = [v1(NP, Ignored, 0x2f, &[X, Xm32]), e1(NP, W0, 0x2f, &[X, Xm32]).sae()];
    Vcomisd = [v1(P66, Ignored, 0x2f, &[X, Xm64]), e1(P66, W1, 0x2f, &[X, Xm64]).sae()];
    Vcomish = [e5(NP, W0, 0x2f, &[X, Xm16]).sae()];
    Vcmpps = [v1(NP, Ignored, 0xc2, &[V, V, Vm, I8]), e1(NP, W0, 0xc2, &[K, V, Vm, I8]).k().b(4).sae()];
    Vcmppd = [v1(P66, Ignored, 0xc2, &[V, V, Vm, I8]), e1(P66, W1, 0xc2, &[K, V, Vm, I8]).k().b(8).sae()];
    Vcmpss = [v1(PF3, Ignored, 0xc2, &[X, X, Xm32, I8]), e1(PF3, W0, 0xc2, &[K, X, Xm32, I8]).k().sae()];
    Vcmpsd = [v1(PF2, Ignored, 0xc2, &[X, X, Xm64, I8]), e1(PF2, W1, 0xc2, &[K, X, Xm64, I8]).k().sae()];
    Vcmpph = [e3(NP, W0, 0xc2, &[K, V, Vm, I8]).k().b(2).sae()];
    Vcmpsh = [e3(PF3, W0, 0xc2, &[K, X, Xm16, I8]).k().sae()];
    Vshufps = [v1(NP, Ignored, 0xc6, &[V, V, Vm, I8]), e1(NP, W0, 0xc6, &[V, V, Vm, I8]).k().b(4)];
    Vshufpd = [v1(P66, Ignored, 0xc6, &[V, V, Vm, I8]), e1(P66, W1, 0xc6, &[V, V, Vm, I8]).k().b(8)];
    Vmovups = moves(NP, W0, 0x10, 0x11);
    Vmovupd = moves(P66, W1, 0x10, 0x11);
    Vmovaps = moves(NP, W0, 0x28, 0x29);
    Vmovapd = moves(P66, W1, 0x28, 0x29);
    Vmovdqa = [v1(P66, Ignored, 0x6f, &[V, Vm]).alt(0x7f), v1(P66, Ignored, 0x7f, &[Vm, V])];
    Vmovdqu = [v1(PF3, Ignored, 0x6f, &[V, Vm]).alt(0x7f), v1(PF3, Ignored, 0x7f, &[Vm, V])];
    Vmovdqa32 = moves2(P66, W0);
    Vmovdqa64 = moves2(P66, W1);
    Vmovdqu8 = moves2(PF2, W0);
    Vmovdqu16 = moves2(PF2, W1);
    Vmovdqu32 = moves2(PF3, W0);
    Vmovdqu64 = moves2(PF3, W1);
    Vmovss = [
        v1(PF3, Ignored, 0x10, &[X, X, Xn]).alt(0x11), v1(PF3, Ignored, 0x10, &[X, M32]), v1(PF3, Ignored, 0x11, &[M32, X]),
        e1(PF3, W0, 0x10, &[X, X, Xn]).k(), e1(PF3, W0, 0x10, &[X, M32]).k(), e1(PF3, W0, 0x11, &[M32, X]).k(),
    ];
    Vmovsd = [
        v1(PF2, Ignored, 0x10, &[X, X, Xn]).alt(0x11), v1(PF2, Ignored, 0x10, &[X, M64]), v1(PF2, Ignored, 0x11, &[M64, X]),
        e1(PF2, W1, 0x10, &[X, X, Xn]).k(), e1(PF2, W1, 0x10, &[X, M64]).k(), e1(PF2, W1, 0x11, &[M64, X]).k(),
    ];
    Vmovsh = [
        e5(PF3, W0, 0x10, &[X, X, Xn]).k(), e5(PF3, W0, 0x10, &[X, M16]).k(), e5(PF3, W0, 0x11, &[M16, X]).k(),
    ];
    Vmovlps = half(NP, W0, 0x12);
    Vmovlpd = half(P66, W1, 0x12);
    Vmovhps = half(NP, W0, 0x16);
    Vmovhpd = half(P66, W1, 0x16);
    Vmovhlps = [v1(NP, Ignored, 0x12, &[X, X, Xn]), e1(NP, W0, 0x12, &[X, X, Xn])];
    Vmovlhps = [v1(NP, Ignored, 0x16, &[X, X, Xn]), e1(NP, W0, 0x16, &[X, X, Xn])];
    Vmovsldup = [v1(PF3, Ignored, 0x12, &[V, Vm]), e1(PF3, W0, 0x12, &[V, Vm]).k()];
    Vmovshdup = [v1(PF3, Ignored, 0x16, &[V, Vm]), e1(PF3, W0, 0x16, &[V, Vm]).k()];
    Vmovddup = [
        v1(PF2, Ignored, 0x12, &[X, Xm64]), v1(PF2, Ignored, 0x12, &[Y, Ym256]),
        e1(PF2, W1, 0x12, &[X, Xm64]).k(), e1(PF2, W1, 0x12, &[Y, Ym256]).k(), e1(PF2, W1, 0x12, &[Z, Zm512]).k(),
    ];
    Vmovntps = [v1(NP, Ignored, 0x2b, &[Mvl, V]), e1(NP, W0, 0x2b, &[Mvl, V])];
    Vmovntpd = [v1(P66, Ignored, 0x2b, &[Mvl, V]), e1(P66, W1, 0x2b, &[Mvl, V])];
    Vmovntdq = [v1(P66, Ignored, 0xe7, &[Mvl, V]), e1(P66, W0, 0xe7, &[Mvl, V])];
    Vmovntdqa = [v2(P66, Ignored, 0x2a, &[V, Mvl]), e2(P66, W0, 0x2a, &[V, Mvl])];
    Vmovmskps = [v1(NP, Ignored, 0x50, &[Rd, Vn])];
    Vmovmskpd = [v1(P66, Ignored, 0x50, &[Rd, Vn])];
    Vpmovmskb = [v1(P66, Ignored, 0xd7, &[Rd, Vn])];
    Vmovd = [
        v1(P66, W0, 0x6e, &[X, Rm32]), v1(P66, W0, 0x7e, &[Rm32, X]), v1(P66, W1, 0x6e, &[X, N64]), v1(P66, W1, 0x7e, &[N64, X]),
        e1(P66, W0, 0x6e, &[X, Rm32]), e1(P66, W0, 0x7e, &[Rm32, X]),
    ];
    Vmovq = [
        v1(PF3, Ignored, 0x7e, &[X, Xm64]).alt(0xd6), v1(P66, Ignored, 0xd6, &[M64, X]),
        v1(P66, W1, 0x6e, &[X, N64]), v1(P66, W1, 0x7e, &[N64, X]),
        e1(PF3, W1, 0x7e, &[X, Xm64]), e1(P66, W1, 0xd6, &[M64, X]), e1(P66, W1, 0x6e, &[X, N64]), e1(P66, W1, 0x7e, &[N64, X]),
    ];
    Vmovw = [e5(P66, W1, 0x6e, &[X, N64]), e5(P66, W1, 0x7e, &[N64, X]), e5(P66, W0, 0x6e, &[X, Rdm16]), e5(P66, W0, 0x7e, &[Rdm16, X])];
    Vlddqu = [v1(PF2, Ignored, 0xf0, &[V, Mvl])];
    Vmaskmovdqu = [v1(P66, Ignored, 0xf7, &[X, Xn])];
    Vmaskmovps = [v2(P66, W0, 0x2c, &[V, V, Mvl]), v2(P66, W0, 0x2e, &[Mvl, V, V]).flag(REVERSED)];
    Vmaskmovpd = [v2(P66, W0, 0x2d, &[V, V, Mvl]), v2(P66, W0, 0x2f, &[Mvl, V, V]).flag(REVERSED)];
    Vpmaskmovd = [v2(P66, W0, 0x8c, &[V, V, Mvl]), v2(P66, W0, 0x8e, &[Mvl, V, V]).flag(REVERSED)];
    Vpmaskmovq = [v2(P66, W1, 0x8c, &[V, V, Mvl]), v2(P66, W1, 0x8e, &[Mvl, V, V]).flag(REVERSED)];
    Vldmxcsr = [v1(NP, Ignored, 0xae, &[M32]).d(2)];
    Vstmxcsr = [v1(NP, Ignored, 0xae, &[M32]).d(3)];
    Vzeroupper = [v1(NP, Ignored, 0x77, &[])];
    Vzeroall = [v1(NP, Ignored, 0x77, &[]).l1()];

    Vcvtps2pd = [v1(NP, Ignored, 0x5a, &[V, Hm]), e1(NP, W0, 0x5a, &[V, Hm]).k().b(4).sae()];
    Vcvtpd2ps = [v1(P66, Ignored, 0x5a, &[H, Vm]), e1(P66, W1, 0x5a, &[H, Vm]).k().b(8).er()];
    Vcvtss2sd = fps(PF3, W0, Xm32, 0x5a, SUPPRESSES);
    Vcvtsd2ss = fps(PF2, W1, Xm64, 0x5a, ROUNDS);
    Vcvtdq2ps = [v1(NP, Ignored, 0x5b, &[V, Vm]), e1(NP, W0, 0x5b, &[V, Vm]).k().b(4).er()];
    Vcvtps2dq = [v1(P66, Ignored, 0x5b, &[V, Vm]), e1(P66, W0, 0x5b, &[V, Vm]).k().b(4).er()];
    Vcvttps2dq = [v1(PF3, Ignored, 0x5b, &[V, Vm]), e1(PF3, W0, 0x5b, &[V, Vm]).k().b(4).sae()];
    Vcvtdq2pd = [v1(PF3, Ignored, 0xe6, &[V, Hm]), e1(PF3, W0, 0xe6, &[V, Hm]).k().b(4)];
    Vcvtpd2dq = [v1(PF2, Ignored, 0xe6, &[H, Vm]), e1(PF2, W1, 0xe6, &[H, Vm]).k().b(8).er()];
    Vcvttpd2dq = [v1(P66, Ignored, 0xe6, &[H, Vm]), e1(P66, W1, 0xe6, &[H, Vm]).k().b(8).sae()];
    Vcvtsi2ss = [v1(PF3, ByWidth, 0x2a, &[X, X, Rmy]), e1(PF3, ByWidth, 0x2a, &[X, X, Rmy]).er()];
    Vcvtsi2sd = [v1(PF2, ByWidth, 0x2a, &[X, X, Rmy]), e1(PF2, ByWidth, 0x2a, &[X, X, Rmy]).er()];
    Vcvtsi2sh = [e5(PF3, ByWidth, 0x2a, &[X, X, Rmy]).er()];
    Vcvtusi2ss = [e1(PF3, ByWidth, 0x7b, &[X, X, Rmy]).er()];
    Vcvtusi2sd = [e1(PF2, ByWidth, 0x7b, &[X, X, Rmy]).er()];
    Vcvtusi2sh = [e5(PF3, ByWidth, 0x7b, &[X, X, Rmy]).er()];
    Vcvttss2si = to_int(PF3, Xm32, 0x2c, SUPPRESSES);
    Vcvttsd2si = to_int(PF2, Xm64, 0x2c, SUPPRESSES);
    Vcvtss2si = to_int(PF3, Xm32, 0x2d, ROUNDS);
    Vcvtsd2si = to_int(PF2, Xm64, 0x2d, ROUNDS);
    Vcvttss2usi = to_unsigned(PF3, Xm32, 0x78, SUPPRESSES);
    Vcvttsd2usi = to_unsigned(PF2, Xm64, 0x78, SUPPRESSES);
    Vcvtss2usi = to_unsigned(PF3, Xm32, 0x79, ROUNDS);
    Vcvtsd2usi = to_unsigned(PF2, Xm64, 0x79, ROUNDS);
    Vcvttsh2si = to_int16(0x2c, SUPPRESSES);
    Vcvtsh2si = to_int16(0x2d, ROUNDS);
    Vcvttsh2usi = to_int16(0x78, SUPPRESSES);
    Vcvtsh2usi = to_int16(0x79, ROUNDS);
    Vcvtqq2ps = cvt(NP, W1, 0x5b, H, Vm, 8, ROUNDS);
    Vcvtqq2pd = cvt(PF3, W1, 0xe6, V, Vm, 8, ROUNDS);
    Vcvttps2udq = cvt(NP, W0, 0x78, V, Vm, 4, SUPPRESSES);
    Vcvttpd2udq = cvt(NP, W1, 0x78, H, Vm, 8, SUPPRESSES);
    Vcvttps2uqq = cvt(P66, W0, 0x78, V, Hm, 4, SUPPRESSES);
    Vcvttpd2uqq = cvt(P66, W1, 0x78, V, Vm, 8, SUPPRESSES);
    Vcvtps2udq = cvt(NP, W0, 0x79, V, Vm, 4, ROUNDS);
    Vcvtpd2udq = cvt(NP, W1, 0x79, H, Vm, 8, ROUNDS);
    Vcvtps2uqq = cvt(P66, W0, 0x79, V, Hm, 4, ROUNDS);
    Vcvtpd2uqq = cvt(P66, W1, 0x79, V, Vm, 8, ROUNDS);
    Vcvttps2qq = cvt(P66, W0, 0x7a, V, Hm, 4, SUPPRESSES);
    Vcvttpd2qq = cvt(P66, W1, 0x7a, V, Vm, 8, SUPPRESSES);
    Vcvtps2qq = cvt(P66, W0, 0x7b, V, Hm, 4, ROUNDS);
    Vcvtpd2qq = cvt(P66, W1, 0x7b, V, Vm, 8, ROUNDS);
    Vcvtudq2pd = cvt(PF3, W0, 0x7a, V, Hm, 4, 0);
    Vcvtuqq2pd = cvt(PF3, W1, 0x7a, V, Vm, 8, ROUNDS);
    Vcvtudq2ps = cvt(PF2, W0, 0x7a, V, Vm, 4, ROUNDS);
    Vcvtuqq2ps = cvt(PF2, W1, 0x7a, H, Vm, 8, ROUNDS);
    Vcvtph2pd = cvt16(NP, W0, 0x5a, V, Qm, 2, SUPPRESSES);
    Vcvtpd2ph = cvt16(P66, W1, 0x5a, Q, Vm, 8, ROUNDS);
    Vcvtsh2sd = sh(PF3, 0x5a, SUPPRESSES);
    Vcvtsd2sh = [e5(PF2, W1, 0x5a, &[X, X, Xm64]).k().er()];
    Vcvtdq2ph = cvt16(NP, W0, 0x5b, H, Vm, 4, ROUNDS);
    Vcvtqq2ph = cvt16(NP, W1, 0x5b, Q, Vm, 8, ROUNDS);
    Vcvtph2dq = cvt16(P66, W0, 0x5b, V, Hm, 2, ROUNDS);
    Vcvttph2dq = cvt16(PF3, W0, 0x5b, V, Hm, 2, SUPPRESSES);
    Vcvttph2udq = cvt16(NP, W0, 0x78, V, Hm, 2, SUPPRESSES);
    Vcvttph2uqq = cvt16(P66, W0, 0x78, V, Qm, 2, SUPPRESSES);
    Vcvtph2udq = cvt16(NP, W0, 0x79, V, Hm, 2, ROUNDS);
    Vcvtph2uqq = cvt16(P66, W0, 0x79, V, Qm, 2, ROUNDS);
    Vcvttph2qq = cvt16(P66, W0, 0x7a, V, Qm, 2, SUPPRESSES);
    Vcvtph2qq = cvt16(P66, W0, 0x7b, V, Qm, 2, ROUNDS);
    Vcvtudq2ph = cvt16(PF2, W0, 0x7a, H, Vm, 4, ROUNDS);
    Vcvtuqq2ph = cvt16(PF2, W1, 0x7a, Q, Vm, 8, ROUNDS);
    Vcvttph2uw = cvt16(NP, W0, 0x7c, V, Vm, 2, SUPPRESSES);
    Vcvttph2w = cvt16(P66, W0, 0x7c, V, Vm, 2, SUPPRESSES);
    Vcvtph2uw = cvt16(NP, W0, 0x7d, V, Vm, 2, ROUNDS);
    Vcvtph2w = cvt16(P66, W0, 0x7d, V, Vm, 2, ROUNDS);
    Vcvtw2ph = cvt16(PF3, W0, 0x7d, V, Vm, 2, ROUNDS);
    Vcvtuw2ph = cvt16(PF2, W0, 0x7d, V, Vm, 2, ROUNDS);
    Vcvtps2phx = cvt16(P66, W0, 0x1d, H, Vm, 4, ROUNDS);
    Vcvtss2sh = [e5(NP, W0, 0x1d, &[X, X, Xm32]).k().er()];
    Vcvtph2psx = [e6(P66, W0, 0x13, &[V, Hm]).k().b(2).sae()];
    Vcvtsh2ss = [e6(NP, W0, 0x13, &[X, X, Xm16]).k().sae()];
    Vcvtph2ps = [v2(P66, W0, 0x13, &[V, Hm]), e2(P66, W0, 0x13, &[V, Hm]).k().sae()];
    Vcvtps2ph = [v3(P66, W0, 0x1d, &[Hm, V, I8]), e3(P66, W0, 0x1d, &[Hm, V, I8]).k().sae()];
    Vcvtne2ps2bf16 = [e2(PF2, W0, 0x72, &[V, V, Vm]).k().b(4)];
    Vcvtneps2bf16 = [explicit(v2(PF3, W0, 0x72, &[H, Vm])), e2(PF3, W0, 0x72, &[H, Vm]).k().b(4)];
    Vdpbf16ps = [e2(PF3, W0, 0x52, &[V, V, Vm]).k().b(4)];
    Vbcstnebf162ps = [v2(PF3, W0, 0xb1, &[V, M16])];
    Vbcstnesh2ps = [v2(P66, W0, 0xb1, &[V, M16])];
    Vcvtneebf162ps = [v2(PF3, W0, 0xb0, &[V, Mvl])];
    Vcvtneeph2ps = [v2(P66, W0, 0xb0, &[V, Mvl])];
    Vcvtneobf162ps = [v2(PF2, W0, 0xb0, &[V, Mvl])];
    Vcvtneoph2ps = [v2(NP, W0, 0xb0, &[V, Mvl])];

    Vpunpcklbw = small(0x60);
    Vpunpcklwd = small(0x61);
    Vpunpckldq = int(W0, 4, 0x62);
    Vpacksswb = small(0x63);
    Vpcmpgtb = compare(Ignored, 0, 0x64, false);
    Vpcmpgtw = compare(Ignored, 0, 0x65, false);
    Vpcmpgtd = compare(W0, 4, 0x66, false);
    Vpackuswb = small(0x67);
    Vpunpckhbw = small(0x68);
    Vpunpckhwd = small(0x69);
    Vpunpckhdq = int(W0, 4, 0x6a);
    Vpackssdw = int(W0, 4, 0x6b);
    Vpunpcklqdq = int(W1, 8, 0x6c);
    Vpunpckhqdq = int(W1, 8, 0x6d);
    Vpcmpeqb = c(compare(Ignored, 0, 0x74, false));
    Vpcmpeqw = c(compare(Ignored, 0, 0x75, false));
    Vpcmpeqd = c(compare(W0, 4, 0x76, false));
    Vpaddq = c(int(W1, 8, 0xd4));
    Vpmullw = c(small(0xd5));
    Vpsubusb = small(0xd8);
    Vpsubusw = small(0xd9);
    Vpminub = c(small(0xda));
    Vpand = c(avx(P66, 0xdb));
    Vpandd = only1(W0, 4, 0xdb);
    Vpandq = only1(W1, 8, 0xdb);
    Vpaddusb = c(small(0xdc));
    Vpaddusw = c(small(0xdd));
    Vpmaxub = c(small(0xde));
    Vpandn = avx(P66, 0xdf);
    Vpandnd = only1(W0, 4, 0xdf);
    Vpandnq = only1(W1, 8, 0xdf);
    Vpavgb = c(small(0xe0));
    Vpavgw = c(small(0xe3));
    Vpmulhuw = c(small(0xe4));
    Vpmulhw = c(small(0xe5));
    Vpsubsb = small(0xe8);
    Vpsubsw = small(0xe9);
    Vpminsw = c(small(0xea));
    Vpor = c(avx(P66, 0xeb));
    Vpord = only1(W0, 4, 0xeb);
    Vporq = only1(W1, 8, 0xeb);
    Vpaddsb = c(small(0xec));
    Vpaddsw = c(small(0xed));
    Vpmaxsw = c(small(0xee));
    Vpxor = c(avx(P66, 0xef));
    Vpxord = only1(W0, 4, 0xef);
    Vpxorq = only1(W1, 8, 0xef);
    Vpmuludq = c(int(W1, 8, 0xf4));
    Vpmaddwd = c(small(0xf5));
    Vpsadbw = [v1(P66, Ignored, 0xf6, &[V, V, Vm]).c(), e1(P66, Ignored, 0xf6, &[V, V, Vm])];
    Vpsubb = small(0xf8);
    Vpsubw = small(0xf9);
    Vpsubd = int(W0, 4, 0xfa);
    Vpsubq = int(W1, 8, 0xfb);
    Vpaddb = c(small(0xfc));
    Vpaddw = c(small(0xfd));
    Vpaddd = c(int(W0, 4, 0xfe));
    Vpsrlw = vshift(Ignored, 0, 0xd1, 0x71, 2);
    Vpsraw = vshift(Ignored, 0, 0xe1, 0x71, 4);
    Vpsllw = vshift(Ignored, 0, 0xf1, 0x71, 6);
    Vpsrld = vshift(W0, 4, 0xd2, 0x72, 2);
    Vpsrad = vshift(W0, 4, 0xe2, 0x72, 4);
    Vpslld = vshift(W0, 4, 0xf2, 0x72, 6);
    Vpsrlq = vshift(W1, 8, 0xd3, 0x73, 2);
    Vpsllq = vshift(W1, 8, 0xf3, 0x73, 6);
    Vpsraq = [e1(P66, W1, 0xe2, &[V, V, Xm128]).k(), e1(P66, W1, 0x72, &[V, Vm, I8]).d(4).k().b(8)];
    Vpsrldq = [v1(P66, Ignored, 0x73, &[V, Vn, I8]).d(3), e1(P66, Ignored, 0x73, &[V, Vm, I8]).d(3)];
    Vpslldq = [v1(P66, Ignored, 0x73, &[V, Vn, I8]).d(7), e1(P66, Ignored, 0x73, &[V, Vm, I8]).d(7)];
    Vprord = rotate(W0, 4, 0);
    Vprorq = rotate(W1, 8, 0);
    Vprold = rotate(W0, 4, 1);
    Vprolq = rotate(W1, 8, 1);
    Vpshufd = [v1(P66, Ignored, 0x70, &[V, Vm, I8]), e1(P66, W0, 0x70, &[V, Vm, I8]).k().b(4)];
    Vpshufhw = [v1(PF3, Ignored, 0x70, &[V, Vm, I8]), e1(PF3, Ignored, 0x70, &[V, Vm, I8]).k()];
    Vpshuflw = [v1(PF2, Ignored, 0x70, &[V, Vm, I8]), e1(PF2, Ignored, 0x70, &[V, Vm, I8]).k()];
    Vpinsrb = [v3(P66, W0, 0x20, &[X, X, Rdm8, I8]), e3(P66, Ignored, 0x20, &[X, X, Rdm8, I8])];
    Vpinsrw = [v1(P66, W0, 0xc4, &[X, X, Rdm16, I8]), e1(P66, Ignored, 0xc4, &[X, X, Rdm16, I8])];
    Vpinsrd = [v3(P66, W0, 0x22, &[X, X, Rm32, I8]), e3(P66, W0, 0x22, &[X, X, Rm32, I8])];
    Vpinsrq = [v3(P66, W1, 0x22, &[X, X, Rm64, I8]), e3(P66, W1, 0x22, &[X, X, Rm64, I8])];
    Vpextrb = [v3(P66, W0, 0x14, &[Rdm8, X, I8]), e3(P66, Ignored, 0x14, &[Rdm8, X, I8])];
    Vpextrw = [
        v1(P66, W0, 0xc5, &[Rd, Xn, I8]), v3(P66, W0, 0x15, &[M16, X, I8]),
        e1(P66, Ignored, 0xc5, &[Rd, Xn, I8]), e3(P66, Ignored, 0x15, &[M16, X, I8]),
    ];
    Vpextrd = [v3(P66, W0, 0x16, &[Rm32, X, I8]), e3(P66, W0, 0x16, &[Rm32, X, I8])];
    Vpextrq = [v3(P66, W1, 0x16, &[Rm64, X, I8]), e3(P66, W1, 0x16, &[Rm64, X, I8])];
    Vextractps = [
        v3(P66, Ignored, 0x17, &[Rm32, X, I8]), v3(P66, Ignored, 0x17, &[N64, X, I8]),
        e3(P66, Ignored, 0x17, &[Rm32, X, I8]), e3(P66, Ignored, 0x17, &[N64, X, I8]),
    ];
    Vinsertps = [v3(P66, Ignored, 0x21, &[X, X, Xm32, I8]), e3(P66, W0, 0x21, &[X, X, Xm32, I8])];

    Vpshufb = small2(0x00);
    Vphaddw = avx2(0x01);
    Vphaddd = avx2(0x02);
    Vphaddsw = avx2(0x03);
    Vpmaddubsw = small2(0x04);
    Vphsubw = avx2(0x05);
    Vphsubd = avx2(0x06);
    Vphsubsw = avx2(0x07);
    Vpsignb = avx2(0x08);
    Vpsignw = avx2(0x09);
    Vpsignd = avx2(0x0a);
    Vpmulhrsw = small2(0x0b);
    Vpermilps = [
        v2(P66, W0, 0x0c, &[V, V, Vm]), v3(P66, W0, 0x04, &[V, Vm, I8]),
        e2(P66, W0, 0x0c, &[V, V, Vm]).k().b(4), e3(P66, W0, 0x04, &[V, Vm, I8]).k().b(4),
    ];
    Vpermilpd = [
        v2(P66, W0, 0x0d, &[V, V, Vm]), v3(P66, W0, 0x05, &[V, Vm, I8]),
        e2(P66, W1, 0x0d, &[V, V, Vm]).k().b(8), e3(P66, W1, 0x05, &[V, Vm, I8]).k().b(8),
    ];
    Vtestps = [v2(P66, W0, 0x0e, &[V, Vm])];
    Vtestpd = [v2(P66, W0, 0x0f, &[V, Vm])];
    Vptest = [v2(P66, Ignored, 0x17, &[V, Vm])];
    Vpsrlvw = only2(W1, 0, 0x10);
    Vpsravw = only2(W1, 0, 0x11);
    Vpsllvw = only2(W1, 0, 0x12);
    Vprorvd = only2(W0, 4, 0x14);
    Vprorvq = only2(W1, 8, 0x14);
    Vprolvd = only2(W0, 4, 0x15);
    Vprolvq = only2(W1, 8, 0x15);
    Vpermps = [v2(P66, W0, 0x16, &[Y, Y, Ym256]), e2(P66, W0, 0x16, &[V, V, Vm]).k().b(4).long()];
    Vpermpd = [
        v3(P66, W1, 0x01, &[Y, Ym256, I8]), e2(P66, W1, 0x16, &[V, V, Vm]).k().b(8).long(),
        e3(P66, W1, 0x01, &[V, Vm, I8]).k().b(8).long(),
    ];
    Vpermd = [v2(P66, W0, 0x36, &[Y, Y, Ym256]), e2(P66, W0, 0x36, &[V, V, Vm]).k().b(4).long()];
    Vpermq = [
        v3(P66, W1, 0x00, &[Y, Ym256, I8]), e2(P66, W1, 0x36, &[V, V, Vm]).k().b(8).long(),
        e3(P66, W1, 0x00, &[V, Vm, I8]).k().b(8).long(),
    ];
    Vpermb = only2(W0, 0, 0x8d);
    Vpermw = only2(W1, 0, 0x8d);
    Vpermi2b = only2(W0, 0, 0x75);
    Vpermi2w = only2(W1, 0, 0x75);
    Vpermi2d = only2(W0, 4, 0x76);
    Vpermi2q = only2(W1, 8, 0x76);
    Vpermi2ps = only2(W0, 4, 0x77);
    Vpermi2pd = only2(W1, 8, 0x77);
    Vpermt2b = only2(W0, 0, 0x7d);
    Vpermt2w = only2(W1, 0, 0x7d);
    Vpermt2d = only2(W0, 4, 0x7e);
    Vpermt2q = only2(W1, 8, 0x7e);
    Vpermt2ps = only2(W0, 4, 0x7f);
    Vpermt2pd = only2(W1, 8, 0x7f);
    Vpmultishiftqb = only2(W1, 8, 0x83);
    Vperm2f128 = [v3(P66, W0, 0x06, &[Y, Y, Ym256, I8])];
    Vperm2i128 = [v3(P66, W0, 0x46, &[Y, Y, Ym256, I8])];
    Vbroadcastss = [v2(P66, W0, 0x18, &[V, Xm32]), e2(P66, W0, 0x18, &[V, Xm32]).k()];
    Vbroadcastsd = [v2(P66, W0, 0x19, &[Y, Xm64]), e2(P66, W1, 0x19, &[V, Xm64]).k().long()];
    Vbroadcastf128 = [v2(P66, W0, 0x1a, &[Y, M128])];
    Vbroadcasti128 = [v2(P66, W0, 0x5a, &[Y, M128])];
    Vbroadcastf32x2 = [e2(P66, W0, 0x19, &[V, Xm64]).k().long()];
    Vbroadcastf32x4 = [e2(P66, W0, 0x1a, &[V, M128]).k().long()];
    Vbroadcastf64x2 = [e2(P66, W1, 0x1a, &[V, M128]).k().long()];
    Vbroadcastf32x8 = [e2(P66, W0, 0x1b, &[Z, M256]).k()];
    Vbroadcastf64x4 = [e2(P66, W1, 0x1b, &[Z, M256]).k()];
    Vbroadcasti32x2 = [e2(P66, W0, 0x59, &[V, Xm64]).k()];
    Vbroadcasti32x4 = [e2(P66, W0, 0x5a, &[V, M128]).k().long()];
    Vbroadcasti64x2 = [e2(P66, W1, 0x5a, &[V, M128]).k().long()];
    Vbroadcasti32x8 = [e2(P66, W0, 0x5b, &[Z, M256]).k()];
    Vbroadcasti64x4 = [e2(P66, W1, 0x5b, &[Z, M256]).k()];
    Vpbroadcastb = [v2(P66, W0, 0x78, &[V, Xm8]), e2(P66, W0, 0x78, &[V, Xm8]).k(), e2(P66, W0, 0x7a, &[V, N32]).k()];
    Vpbroadcastw = [v2(P66, W0, 0x79, &[V, Xm16]), e2(P66, W0, 0x79, &[V, Xm16]).k(), e2(P66, W0, 0x7b, &[V, N32]).k()];
    Vpbroadcastd = [v2(P66, W0, 0x58, &[V, Xm32]), e2(P66, W0, 0x58, &[V, Xm32]).k(), e2(P66, W0, 0x7c, &[V, N32]).k()];
    Vpbroadcastq = [v2(P66, W0, 0x59, &[V, Xm64]), e2(P66, W1, 0x59, &[V, Xm64]).k(), e2(P66, W1, 0x7c, &[V, N64]).k()];
    Vpbroadcastmb2q = [e2(PF3, W1, 0x2a, &[V, Kn])];
    Vpbroadcastmw2d = [e2(PF3, W0, 0x3a, &[V, Kn])];
    Vpabsb = widen(0x1c, Vm);
    Vpabsw = widen(0x1d, Vm);
    Vpabsd = [v2(P66, Ignored, 0x1e, &[V, Vm]), e2(P66, W0, 0x1e, &[V, Vm]).k().b(4)];
    Vpabsq = estimate(W1, 8, 0x1f, 0);
    Vpmovsxbw = widen(0x20, Hm);
    Vpmovsxbd = widen(0x21, Qm);
    Vpmovsxbq = widen(0x22, Em);
    Vpmovsxwd = widen(0x23, Hm);
    Vpmovsxwq = widen(0x24, Qm);
    Vpmovsxdq = widen(0x25, Hm);
    Vpmovzxbw = widen(0x30, Hm);
    Vpmovzxbd = widen(0x31, Qm);
    Vpmovzxbq = widen(0x32, Em);
    Vpmovzxwd = widen(0x33, Hm);
    Vpmovzxwq = widen(0x34, Qm);
    Vpmovzxdq = widen(0x35, Hm);
    Vpmovuswb = narrow(0x10, Hm);
    Vpmovusdb = narrow(0x11, Qm);
    Vpmovusqb = narrow(0x12, Em);
    Vpmovusdw = narrow(0x13, Hm);
    Vpmovusqw = narrow(0x14, Qm);
    Vpmovusqd = narrow(0x15, Hm);
    Vpmovswb = narrow(0x20, Hm);
    Vpmovsdb = narrow(0x21, Qm);
    Vpmovsqb = narrow(0x22, Em);
    Vpmovsdw = narrow(0x23, Hm);
    Vpmovsqw = narrow(0x24, Qm);
    Vpmovsqd = narrow(0x25, Hm);
    Vpmovwb = narrow(0x30, Hm);
    Vpmovdb = narrow(0x31, Qm);
    Vpmovqb = narrow(0x32, Em);
    Vpmovdw = narrow(0x33, Hm);
    Vpmovqw = narrow(0x34, Qm);
    Vpmovqd = narrow(0x35, Hm);
    Vpmovm2b = [e2(PF3, W0, 0x28, &[V, Kn])];
    Vpmovm2w = [e2(PF3, W1, 0x28, &[V, Kn])];
    Vpmovm2d = [e2(PF3, W0, 0x38, &[V, Kn])];
    Vpmovm2q = [e2(PF3, W1, 0x38, &[V, Kn])];
    Vpmovb2m = [e2(PF3, W0, 0x29, &[K, Vn])];
    Vpmovw2m = [e2(PF3, W1, 0x29, &[K, Vn])];
    Vpmovd2m = [e2(PF3, W0, 0x39, &[K, Vn])];
    Vpmovq2m = [e2(PF3, W1, 0x39, &[K, Vn])];
    Vptestmb = test(P66, W0, 0, 0x26);
    Vptestmw = test(P66, W1, 0, 0x26);
    Vptestmd = test(P66, W0, 4, 0x27);
    Vptestmq = test(P66, W1, 8, 0x27);
    Vptestnmb = test(PF3, W0, 0, 0x26);
    Vptestnmw = test(PF3, W1, 0, 0x26);
    Vptestnmd = test(PF3, W0, 4, 0x27);
    Vptestnmq = test(PF3, W1, 8, 0x27);
    Vpmuldq = int2(W1, 8, 0x28);
    Vpcmpeqq = compare(W1, 8, 0x29, true);
    Vpackusdw = int2(W0, 4, 0x2b);
    Vpcmpgtq = compare(W1, 8, 0x37, true);
    Vpminsb = small2(0x38);
    Vpminsd = int2(W0, 4, 0x39);
    Vpminsq = only2(W1, 8, 0x39);
    Vpminuw = small2(0x3a);
    Vpminud = int2(W0, 4, 0x3b);
    Vpminuq = only2(W1, 8, 0x3b);
    Vpmaxsb = small2(0x3c);
    Vpmaxsd = int2(W0, 4, 0x3d);
    Vpmaxsq = only2(W1, 8, 0x3d);
    Vpmaxuw = small2(0x3e);
    Vpmaxud = int2(W0, 4, 0x3f);
    Vpmaxuq = only2(W1, 8, 0x3f);
    Vpmulld = int2(W0, 4, 0x40);
    Vpmullq = only2(W1, 8, 0x40);
    Vphminposuw = [v2(P66, Ignored, 0x41, &[X, Xm128])];
    Vscalefps = [e2(P66, W0, 0x2c, &[V, V, Vm]).k().b(4).er()];
    Vscalefpd = [e2(P66, W1, 0x2c, &[V, V, Vm]).k().b(8).er()];
    Vscalefss = estimates(W0, Xm32, 0x2d, ROUNDS);
    Vscalefsd = estimates(W1, Xm64, 0x2d, ROUNDS);
    Vscalefph = fmaph(0x2c);
    Vscalefsh = fmash(0x2d);
    Vgetexpps = estimate(W0, 4, 0x42, SUPPRESSES);
    Vgetexppd = estimate(W1, 8, 0x42, SUPPRESSES);
    Vgetexpss = estimates(W0, Xm32, 0x43, SUPPRESSES);
    Vgetexpsd = estimates(W1, Xm64, 0x43, SUPPRESSES);
    Vgetexpph = [e6(P66, W0, 0x42, &[V, Vm]).k().b(2).sae()];
    Vgetexpsh = [e6(P66, W0, 0x43, &[X, X, Xm16]).k().sae()];
    Vplzcntd = estimate(W0, 4, 0x44, 0);
    Vplzcntq = estimate(W1, 8, 0x44, 0);
    Vpsrlvd = by_count(W0, 4, 0x45);
    Vpsrlvq = by_count(W1, 8, 0x45);
    Vpsravd = by_count(W0, 4, 0x46);
    Vpsravq = only2(W1, 8, 0x46);
    Vpsllvd = by_count(W0, 4, 0x47);
    Vpsllvq = by_count(W1, 8, 0x47);
    Vrcp14ps = estimate(W0, 4, 0x4c, 0);
    Vrcp14pd = estimate(W1, 8, 0x4c, 0);
    Vrcp14ss = estimates(W0, Xm32, 0x4d, 0);
    Vrcp14sd = estimates(W1, Xm64, 0x4d, 0);
    Vrsqrt14ps = estimate(W0, 4, 0x4e, 0);
    Vrsqrt14pd = estimate(W1, 8, 0x4e, 0);
    Vrsqrt14ss = estimates(W0, Xm32, 0x4f, 0);
    Vrsqrt14sd = estimates(W1, Xm64, 0x4f, 0);
    Vrcpph = [e6(P66, W0, 0x4c, &[V, Vm]).k().b(2)];
    Vrcpsh = [e6(P66, W0, 0x4d, &[X, X, Xm16]).k()];
    Vrsqrtph = [e6(P66, W0, 0x4e, &[V, Vm]).k().b(2)];
    Vrsqrtsh = [e6(P66, W0, 0x4f, &[X, X, Xm16]).k()];
    Vpdpbusd = dot(0x50);
    Vpdpbusds = dot(0x51);
    Vpdpwssd = dot(0x52);
    Vpdpwssds = dot(0x53);
    Vpdpbssd = dot2(PF2, 0x50);
    Vpdpbssds = dot2(PF2, 0x51);
    Vpdpbsud = dot2(PF3, 0x50);
    Vpdpbsuds = dot2(PF3, 0x51);
    Vpdpbuud = dot2(NP, 0x50);
    Vpdpbuuds = dot2(NP, 0x51);
    Vpdpwsud = dot2(PF3, 0xd2);
    Vpdpwsuds = dot2(PF3, 0xd3);
    Vpdpwusd = dot2(P66, 0xd2);
    Vpdpwusds = dot2(P66, 0xd3);
    Vpdpwuud = dot2(NP, 0xd2);
    Vpdpwuuds = dot2(NP, 0xd3);
    Vpopcntb = estimate(W0, 0, 0x54, 0);
    Vpopcntw = estimate(W1, 0, 0x54, 0);
    Vpopcntd = estimate(W0, 4, 0x55, 0);
    Vpopcntq = estimate(W1, 8, 0x55, 0);
    Vpexpandb = [e2(P66, W0, 0x62, &[V, Vm]).k().n(1)];
    Vpexpandw = [e2(P66, W1, 0x62, &[V, Vm]).k().n(2)];
    Vpexpandd = [e2(P66, W0, 0x89, &[V, Vm]).k().n(4)];
    Vpexpandq = [e2(P66, W1, 0x89, &[V, Vm]).k().n(8)];
    Vexpandps = [e2(P66, W0, 0x88, &[V, Vm]).k().n(4)];
    Vexpandpd = [e2(P66, W1, 0x88, &[V, Vm]).k().n(8)];
    Vpcompressb = [e2(P66, W0, 0x63, &[Vm, V]).k().n(1)];
    Vpcompressw = [e2(P66, W1, 0x63, &[Vm, V]).k().n(2)];
    Vpcompressd = [e2(P66, W0, 0x8b, &[Vm, V]).k().n(4)];
    Vpcompressq = [e2(P66, W1, 0x8b, &[Vm, V]).k().n(8)];
    Vcompressps = [e2(P66, W0, 0x8a, &[Vm, V]).k().n(4)];
    Vcompresspd = [e2(P66, W1, 0x8a, &[Vm, V]).k().n(8)];
    Vpblendmd = only2(W0, 4, 0x64);
    Vpblendmq = only2(W1, 8, 0x64);
    Vblendmps = only2(W0, 4, 0x65);
    Vblendmpd = only2(W1, 8, 0x65);
    Vpblendmb = only2(W0, 0, 0x66);
    Vpblendmw = only2(W1, 0, 0x66);
    Vp2intersectd = [e2(PF2, W0, 0x68, &[K2, V, Vm]).b(4)];
    Vp2intersectq = [e2(PF2, W1, 0x68, &[K2, V, Vm]).b(8)];
    Vpshldvw = only2(W1, 0, 0x70);
    Vpshldvd = only2(W0, 4, 0x71);
    Vpshldvq = only2(W1, 8, 0x71);
    Vpshrdvw = only2(W1, 0, 0x72);
    Vpshrdvd = only2(W0, 4, 0x73);
    Vpshrdvq = only2(W1, 8, 0x73);
    Vpshufbitqmb = [e2(P66, W0, 0x8f, &[K, V, Vm]).k()];
    Vpgatherdd = gather(W0, 4, 0x90, V, Sv);
    Vpgatherdq = gather(W1, 8, 0x90, V, Sh);
    Vpgatherqd = gather(W0, 4, 0x91, H, Sv);
    Vpgatherqq = gather(W1, 8, 0x91, V, Sv);
    Vgatherdps = gather(W0, 4, 0x92, V, Sv);
    Vgatherdpd = gather(W1, 8, 0x92, V, Sh);
    Vgatherqps = gather(W0, 4, 0x93, H, Sv);
    Vgatherqpd = gather(W1, 8, 0x93, V, Sv);
    Vpscatterdd = scatter(W0, 4, 0xa0, V, Sv);
    Vpscatterdq = scatter(W1, 8, 0xa0, V, Sh);
    Vpscatterqd = scatter(W0, 4, 0xa1, H, Sv);
    Vpscatterqq = scatter(W1, 8, 0xa1, V, Sv);
    Vscatterdps = scatter(W0, 4, 0xa2, V, Sv);
    Vscatterdpd = scatter(W1, 8, 0xa2, V, Sh);
    Vscatterqps = scatter(W0, 4, 0xa3, H, Sv);
    Vscatterqpd = scatter(W1, 8, 0xa3, V, Sv);
    Vpmadd52luq = [explicit(v2(P66, W1, 0xb4, &[V, V, Vm])), e2(P66, W1, 0xb4, &[V, V, Vm]).k().b(8)];
    Vpmadd52huq = [explicit(v2(P66, W1, 0xb5, &[V, V, Vm])), e2(P66, W1, 0xb5, &[V, V, Vm]).k().b(8)];
    Vpconflictd = estimate(W0, 4, 0xc4, 0);
    Vpconflictq = estimate(W1, 8, 0xc4, 0);
    Vgf2p8mulb = [v2(P66, W0, 0xcf, &[V, V, Vm]), e2(P66, W0, 0xcf, &[V, V, Vm]).k()];
    Vgf2p8affineqb = [v3(P66, W1, 0xce, &[V, V, Vm, I8]), e3(P66, W1, 0xce, &[V, V, Vm, I8]).k().b(8)];
    Vgf2p8affineinvqb = [v3(P66, W1, 0xcf, &[V, V, Vm, I8]), e3(P66, W1, 0xcf, &[V, V, Vm, I8]).k().b(8)];
    Vaesimc = [v2(P66, Ignored, 0xdb, &[X, Xm128])];
    Vaesenc = aes(0xdc);
    Vaesenclast = aes(0xdd);
    Vaesdec = aes(0xde);
    Vaesdeclast = aes(0xdf);
    Vaeskeygenassist = [v3(P66, Ignored, 0xdf, &[X, Xm128, I8])];
    Vpclmulqdq = [v3(P66, Ignored, 0x44, &[V, V, Vm, I8]), e3(P66, Ignored, 0x44, &[V, V, Vm, I8])];
    Vsha512rnds2 = [v2(PF2, W0, 0xcb, &[Y, Y, Xn])];
    Vsha512msg1 = [v2(PF2, W0, 0xcc, &[Y, Xn])];
    Vsha512msg2 = [v2(PF2, W0, 0xcd, &[Y, Yn])];
    Vsm3msg1 = [v2(NP, W0, 0xda, &[X, X, Xm128])];
    Vsm3msg2 = [v2(P66, W0, 0xda, &[X, X, Xm128])];
    Vsm3rnds2 = [v3(P66, W0, 0xde, &[X, X, Xm128, I8])];
    Vsm4key4 = [v2(PF3, W0, 0xda, &[V, V, Vm])];
    Vsm4rnds4 = [v2(PF2, W0, 0xda, &[V, V, Vm])];

    Vfmaddsub132ps = fma(W0, 4, 0x96);
    Vfmaddsub132pd = fma(W1, 8, 0x96);
    Vfmsubadd132ps = fma(W0, 4, 0x97);
    Vfmsubadd132pd = fma(W1, 8, 0x97);
    Vfmadd132ps = fma(W0, 4, 0x98);
    Vfmadd132pd = fma(W1, 8, 0x98);
    Vfmadd132ss = fmas(W0, Xm32, 0x99);
    Vfmadd132sd = fmas(W1, Xm64, 0x99);
    Vfmsub132ps = fma(W0, 4, 0x9a);
    Vfmsub132pd = fma(W1, 8, 0x9a);
    Vfmsub132ss = fmas(W0, Xm32, 0x9b);
    Vfmsub132sd = fmas(W1, Xm64, 0x9b);
    Vfnmadd132ps = fma(W0, 4, 0x9c);
    Vfnmadd132pd = fma(W1, 8, 0x9c);
    Vfnmadd132ss = fmas(W0, Xm32, 0x9d);
    Vfnmadd132sd = fmas(W1, Xm64, 0x9d);
    Vfnmsub132ps = fma(W0, 4, 0x9e);
    Vfnmsub132pd = fma(W1, 8, 0x9e);
    Vfnmsub132ss = fmas(W0, Xm32, 0x9f);
    Vfnmsub132sd = fmas(W1, Xm64, 0x9f);
    Vfmaddsub213ps = fma(W0, 4, 0xa6);
    Vfmaddsub213pd = fma(W1, 8, 0xa6);
    Vfmsubadd213ps = fma(W0, 4, 0xa7);
    Vfmsubadd213pd = fma(W1, 8, 0xa7);
    Vfmadd213ps = fma(W0, 4, 0xa8);
    Vfmadd213pd = fma(W1, 8, 0xa8);
    Vfmadd213ss = fmas(W0, Xm32, 0xa9);
    Vfmadd213sd = fmas(W1, Xm64, 0xa9);
    Vfmsub213ps = fma(W0, 4, 0xaa);
    Vfmsub213pd = fma(W1, 8, 0xaa);
    Vfmsub213ss = fmas(W0, Xm32, 0xab);
    Vfmsub213sd = fmas(W1, Xm64, 0xab);
    Vfnmadd213ps = fma(W0, 4, 0xac);
    Vfnmadd213pd = fma(W1, 8, 0xac);
    Vfnmadd213ss = fmas(W0, Xm32, 0xad);
    Vfnmadd213sd = fmas(W1, Xm64, 0xad);
    Vfnmsub213ps = fma(W0, 4, 0xae);
    Vfnmsub213pd = fma(W1, 8, 0xae);
    Vfnmsub213ss = fmas(W0, Xm32, 0xaf);
    Vfnmsub213sd = fmas(W1, Xm64, 0xaf);
    Vfmaddsub231ps = fma(W0, 4, 0xb6);
    Vfmaddsub231pd = fma(W1, 8, 0xb6);
    Vfmsubadd231ps = fma(W0, 4, 0xb7);
    Vfmsubadd231pd = fma(W1, 8, 0xb7);
    Vfmadd231ps = fma(W0, 4, 0xb8);
    Vfmadd231pd = fma(W1, 8, 0xb8);
    Vfmadd231ss = fmas(W0, Xm32, 0xb9);
    Vfmadd231sd = fmas(W1, Xm64, 0xb9);
    Vfmsub231ps = fma(W0, 4, 0xba);
    Vfmsub231pd = fma(W1, 8, 0xba);
    Vfmsub231ss = fmas(W0, Xm32, 0xbb);
    Vfmsub231sd = fmas(W1, Xm64, 0xbb);
    Vfnmadd231ps = fma(W0, 4, 0xbc);
    Vfnmadd231pd = fma(W1, 8, 0xbc);
    Vfnmadd231ss = fmas(W0, Xm32, 0xbd);
    Vfnmadd231sd = fmas(W1, Xm64, 0xbd);
    Vfnmsub231ps = fma(W0, 4, 0xbe);
    Vfnmsub231pd = fma(W1, 8, 0xbe);
    Vfnmsub231ss = fmas(W0, Xm32, 0xbf);
    Vfnmsub231sd = fmas(W1, Xm64, 0xbf);
    Vfmaddsub132ph = fmaph(0x96);
    Vfmsubadd132ph = fmaph(0x97);
    Vfmadd132ph = fmaph(0x98);
    Vfmadd132sh = fmash(0x99);
    Vfmsub132ph = fmaph(0x9a);
    Vfmsub132sh = fmash(0x9b);
    Vfnmadd132ph = fmaph(0x9c);
    Vfnmadd132sh = fmash(0x9d);
    Vfnmsub132ph = fmaph(0x9e);
    Vfnmsub132sh = fmash(0x9f);
    Vfmaddsub213ph = fmaph(0xa6);
    Vfmsubadd213ph = fmaph(0xa7);
    Vfmadd213ph = fmaph(0xa8);
    Vfmadd213sh = fmash(0xa9);
    Vfmsub213ph = fmaph(0xaa);
    Vfmsub213sh = fmash(0xab);
    Vfnmadd213ph = fmaph(0xac);
    Vfnmadd213sh = fmash(0xad);
    Vfnmsub213ph = fmaph(0xae);
    Vfnmsub213sh = fmash(0xaf);
    Vfmaddsub231ph = fmaph(0xb6);
    Vfmsubadd231ph = fmaph(0xb7);
    Vfmadd231ph = fmaph(0xb8);
    Vfmadd231sh = fmash(0xb9);
    Vfmsub231ph = fmaph(0xba);
    Vfmsub231sh = fmash(0xbb);
    Vfnmadd231ph = fmaph(0xbc);
    Vfnmadd231sh = fmash(0xbd);
    Vfnmsub231ph = fmaph(0xbe);
    Vfnmsub231sh = fmash(0xbf);
    Vfmaddcph = [e6(PF3, W0, 0x56, &[V, V, Vm]).k().b(4).er()];
    Vfcmaddcph = [e6(PF2, W0, 0x56, &[V, V, Vm]).k().b(4).er()];
    Vfmaddcsh = [e6(PF3, W0, 0x57, &[X, X, Xm32]).k().er()];
    Vfcmaddcsh = [e6(PF2, W0, 0x57, &[X, X, Xm32]).k().er()];
    Vfmulcph = [e6(PF3, W0, 0xd6, &[V, V, Vm]).k().b(4).er()];
    Vfcmulcph = [e6(PF2, W0, 0xd6, &[V, V, Vm]).k().b(4).er()];
    Vfmulcsh = [e6(PF3, W0, 0xd7, &[X, X, Xm32]).k().er()];
    Vfcmulcsh = [e6(PF2, W0, 0xd7, &[X, X, Xm32]).k().er()];

    Vpblendd = [v3(P66, W0, 0x02, &[V, V, Vm, I8])];
    Vpblendw = [v3(P66, Ignored, 0x0e, &[V, V, Vm, I8])];
    Vblendps = [v3(P66, Ignored, 0x0c, &[V, V, Vm, I8])];
    Vblendpd = [v3(P66, Ignored, 0x0d, &[V, V, Vm, I8])];
    Vblendvps = [v3(P66, W0, 0x4a, &[V, V, Vm, V])];
    Vblendvpd = [v3(P66, W0, 0x4b, &[V, V, Vm, V])];
    Vpblendvb = [v3(P66, W0, 0x4c, &[V, V, Vm, V])];
    Vfmaddsubps = fma4(0x5c);
    Vfmaddsubpd = fma4(0x5d);
    Vfmsubaddps = fma4(0x5e);
    Vfmsubaddpd = fma4(0x5f);
    Vfmaddps = fma4(0x68);
    Vfmaddpd = fma4(0x69);
    Vfmaddss = fma4_scalar(0x6a, Xm32);
    Vfmaddsd = fma4_scalar(0x6b, Xm64);
    Vfmsubps = fma4(0x6c);
    Vfmsubpd = fma4(0x6d);
    Vfmsubss = fma4_scalar(0x6e, Xm32);
    Vfmsubsd = fma4_scalar(0x6f, Xm64);
    Vfnmaddps = fma4(0x78);
    Vfnmaddpd = fma4(0x79);
    Vfnmaddss = fma4_scalar(0x7a, Xm32);
    Vfnmaddsd = fma4_scalar(0x7b, Xm64);
    Vfnmsubps = fma4(0x7c);
    Vfnmsubpd = fma4(0x7d);
    Vfnmsubss = fma4_scalar(0x7e, Xm32);
    Vfnmsubsd = fma4_scalar(0x7f, Xm64);
    Vroundps = [v3(P66, Ignored, 0x08, &[V, Vm, I8])];
    Vroundpd = [v3(P66, Ignored, 0x09, &[V, Vm, I8])];
    Vroundss = [v3(P66, Ignored, 0x0a, &[X, X, Xm32, I8])];
    Vroundsd = [v3(P66, Ignored, 0x0b, &[X, X, Xm64, I8])];
    Vdpps = [v3(P66, Ignored, 0x40, &[V, V, Vm, I8])];
    Vdppd = [v3(P66, Ignored, 0x41, &[X, X, Xm128, I8])];
    Vmpsadbw = [v3(P66, Ignored, 0x42, &[V, V, Vm, I8])];
    Vpcmpestrm = [v3(P66, Ignored, 0x60, &[X, Xm128, I8])];
    Vpcmpestri = [v3(P66, Ignored, 0x61, &[X, Xm128, I8])];
    Vpcmpestrmq = [v3(P66, W1, 0x60, &[X, Xm128, I8])];
    Vpcmpestriq = [v3(P66, W1, 0x61, &[X, Xm128, I8])];
    Vpcmpistrm = [v3(P66, Ignored, 0x62, &[X, Xm128, I8])];
    Vpcmpistri = [v3(P66, Ignored, 0x63, &[X, Xm128, I8])];
    Vpalignr = [v3(P66, Ignored, 0x0f, &[V, V, Vm, I8]), e3(P66, Ignored, 0x0f, &[V, V, Vm, I8]).k()];
    Vinsertf128 = [v3(P66, W0, 0x18, &[Y, Y, Xm128, I8])];
    Vinserti128 = [v3(P66, W0, 0x38, &[Y, Y, Xm128, I8])];
    Vextractf128 = [v3(P66, W0, 0x19, &[Xm128, Y, I8])];
    Vextracti128 = [v3(P66, W0, 0x39, &[Xm128, Y, I8])];
    Vinsertf32x4 = insert(W0, 0x18);
    Vinsertf64x2 = insert(W1, 0x18);
    Vinsertf32x8 = insert_half(W0, 0x1a);
    Vinsertf64x4 = insert_half(W1, 0x1a);
    Vinserti32x4 = insert(W0, 0x38);
    Vinserti64x2 = insert(W1, 0x38);
    Vinserti32x8 = insert_half(W0, 0x3a);
    Vinserti64x4 = insert_half(W1, 0x3a);
    Vextractf32x4 = extract(W0, 0x19);
    Vextractf64x2 = extract(W1, 0x19);
    Vextractf32x8 = extract_half(W0, 0x1b);
    Vextractf64x4 = extract_half(W1, 0x1b);
    Vextracti32x4 = extract(W0, 0x39);
    Vextracti64x2 = extract(W1, 0x39);
    Vextracti32x8 = extract_half(W0, 0x3b);
    Vextracti64x4 = extract_half(W1, 0x3b);
    Valignd = imm3(W0, 4, 0x03, 0);
    Valignq = imm3(W1, 8, 0x03, 0);
    Vshuff32x4 = [e3(P66, W0, 0x23, &[V, V, Vm, I8]).k().b(4).long()];
    Vshuff64x2 = [e3(P66, W1, 0x23, &[V, V, Vm, I8]).k().b(8).long()];
    Vshufi32x4 = [e3(P66, W0, 0x43, &[V, V, Vm, I8]).k().b(4).long()];
    Vshufi64x2 = [e3(P66, W1, 0x43, &[V, V, Vm, I8]).k().b(8).long()];
    Vpternlogd = imm3(W0, 4, 0x25, 0);
    Vpternlogq = imm3(W1, 8, 0x25, 0);
    Vdbpsadbw = imm3(W0, 0, 0x42, 0);
    Vpshldw = imm3(W1, 0, 0x70, 0);
    Vpshldd = imm3(W0, 4, 0x71, 0);
    Vpshldq = imm3(W1, 8, 0x71, 0);
    Vpshrdw = imm3(W1, 0, 0x72, 0);
    Vpshrdd = imm3(W0, 4, 0x73, 0);
    Vpshrdq = imm3(W1, 8, 0x73, 0);
    Vrangeps = imm3(W0, 4, 0x50, SUPPRESSES);
    Vrangepd = imm3(W1, 8, 0x50, SUPPRESSES);
    Vrangess = imm3s(W0, Xm32, 0x51);
    Vrangesd = imm3s(W1, Xm64, 0x51);
    Vfixupimmps = imm3(W0, 4, 0x54, SUPPRESSES);
    Vfixupimmpd = imm3(W1, 8, 0x54, SUPPRESSES);
    Vfixupimmss = imm3s(W0, Xm32, 0x55);
    Vfixupimmsd = imm3s(W1, Xm64, 0x55);
    Vrndscaleps = one3(P66, W0, 4, 0x08, SUPPRESSES);
    Vrndscalepd = one3(P66, W1, 8, 0x09, SUPPRESSES);
    Vrndscaless = imm3s(W0, Xm32, 0x0a);
    Vrndscalesd = imm3s(W1, Xm64, 0x0b);
    Vrndscaleph = one3(NP, W0, 2, 0x08, SUPPRESSES);
    Vrndscalesh = [e3(NP, W0, 0x0a, &[X, X, Xm16, I8]).k().sae()];
    Vgetmantps = one3(P66, W0, 4, 0x26, SUPPRESSES);
    Vgetmantpd = one3(P66, W1, 8, 0x26, SUPPRESSES);
    Vgetmantss = imm3s(W0, Xm32, 0x27);
    Vgetmantsd = imm3s(W1, Xm64, 0x27);
    Vgetmantph = one3(NP, W0, 2, 0x26, SUPPRESSES);
    Vgetmantsh = [e3(NP, W0, 0x27, &[X, X, Xm16, I8]).k().sae()];
    Vreduceps = one3(P66, W0, 4, 0x56, SUPPRESSES);
    Vreducepd = one3(P66, W1, 8, 0x56, SUPPRESSES);
    Vreducess = imm3s(W0, Xm32, 0x57);
    Vreducesd = imm3s(W1, Xm64, 0x57);
    Vreduceph = one3(NP, W0, 2, 0x56, SUPPRESSES);
    Vreducesh = [e3(NP, W0, 0x57, &[X, X, Xm16, I8]).k().sae()];
    Vfpclassps = [e3(P66, W0, 0x66, &[K, Vm, I8]).k().b(4)];
    Vfpclasspd = [e3(P66, W1, 0x66, &[K, Vm, I8]).k().b(8)];
    Vfpclassph = [e3(NP, W0, 0x66, &[K, Vm, I8]).k().b(2)];
    Vfpclassss = [e3(P66, W0, 0x67, &[K, Xm32, I8]).k()];
    Vfpclasssd = [e3(P66, W1, 0x67, &[K, Xm64, I8]).k()];
    Vfpclasssh = [e3(NP, W0, 0x67, &[K, Xm16, I8]).k()];
    Vpcmpb = [e3(P66, W0, 0x3f, &[K, V, Vm, I8]).k()];
    Vpcmpw = [e3(P66, W1, 0x3f, &[K, V, Vm, I8]).k()];
    Vpcmpub = [e3(P66, W0, 0x3e, &[K, V, Vm, I8]).k()];
    Vpcmpuw = [e3(P66, W1, 0x3e, &[K, V, Vm, I8]).k()];
    Vpcmpd = [e3(P66, W0, 0x1f, &[K, V, Vm, I8]).k().b(4)];
    Vpcmpq = [e3(P66, W1, 0x1f, &[K, V, Vm, I8]).k().b(8)];
    Vpcmpud = [e3(P66, W0, 0x1e, &[K, V, Vm, I8]).k().b(4)];
    Vpcmpuq = [e3(P66, W1, 0x1e, &[K, V, Vm, I8]).k().b(8)];

    Kmovb = [v1(P66, W0, 0x90, &[K, Km8]), v1(P66, W0, 0x91, &[M8, K]), v1(P66, W0, 0x92, &[K, N32]), v1(P66, W0, 0x93, &[R32, Kn])];
    Kmovw = [v1(NP, W0, 0x90, &[K, Km16]), v1(NP, W0, 0x91, &[M16, K]), v1(NP, W0, 0x92, &[K, N32]), v1(NP, W0, 0x93, &[R32, Kn])];
    Kmovd = [v1(P66, W1, 0x90, &[K, Km32]), v1(P66, W1, 0x91, &[M32, K]), v1(PF2, W0, 0x92, &[K, N32]), v1(PF2, W0, 0x93, &[R32, Kn])];
    Kmovq = [v1(NP, W1, 0x90, &[K, Km64]), v1(NP, W1, 0x91, &[M64, K]), v1(PF2, W1, 0x92, &[K, N64]), v1(PF2, W1, 0x93, &[R64, Kn])];
    Kandb = mask(P66, W0, 0x41);
    Kandw = mask(NP, W0, 0x41);
    Kandd = mask(P66, W1, 0x41);
    Kandq = mask(NP, W1, 0x41);
    Kandnb = mask(P66, W0, 0x42);
    Kandnw = mask(NP, W0, 0x42);
    Kandnd = mask(P66, W1, 0x42);
    Kandnq = mask(NP, W1, 0x42);
    Korb = mask(P66, W0, 0x45);
    Korw = mask(NP, W0, 0x45);
    Kord = mask(P66, W1, 0x45);
    Korq = mask(NP, W1, 0x45);
    Kxnorb = mask(P66, W0, 0x46);
    Kxnorw = mask(NP, W0, 0x46);
    Kxnord = mask(P66, W1, 0x46);
    Kxnorq = mask(NP, W1, 0x46);
    Kxorb = mask(P66, W0, 0x47);
    Kxorw = mask(NP, W0, 0x47);
    Kxord = mask(P66, W1, 0x47);
    Kxorq = mask(NP, W1, 0x47);
    Kaddb = mask(P66, W0, 0x4a);
    Kaddw = mask(NP, W0, 0x4a);
    Kaddd = mask(P66, W1, 0x4a);
    Kaddq = mask(NP, W1, 0x4a);
    Kunpckbw = mask(P66, W0, 0x4b);
    Kunpckwd = mask(NP, W0, 0x4b);
    Kunpckdq = mask(NP, W1, 0x4b);
    Knotb = mask2(P66, W0, 0x44);
    Knotw = mask2(NP, W0, 0x44);
    Knotd = mask2(P66, W1, 0x44);
    Knotq = mask2(NP, W1, 0x44);
    Kortestb = mask2(P66, W0, 0x98);
    Kortestw = mask2(NP, W0, 0x98);
    Kortestd = mask2(P66, W1, 0x98);
    Kortestq = mask2(NP, W1, 0x98);
    Ktestb = mask2(P66, W0, 0x99);
    Ktestw = mask2(NP, W0, 0x99);
    Ktestd = mask2(P66, W1, 0x99);
    Ktestq = mask2(NP, W1, 0x99);
    Kshiftrb = kshift(W0, 0x30);
    Kshiftrw = kshift(W1, 0x30);
    Kshiftrd = kshift(W0, 0x31);
    Kshiftrq = kshift(W1, 0x31);
    Kshiftlb = kshift(W0, 0x32);
    Kshiftlw = kshift(W1, 0x32);
    Kshiftld = kshift(W0, 0x33);
    Kshiftlq = kshift(W1, 0x33);
}
