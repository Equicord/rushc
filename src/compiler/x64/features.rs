use crate::compiler::low::Features;

macro_rules! features {
    ($($name:ident $text:literal,)*) => {
        #[allow(non_camel_case_types, clippy::upper_case_acronyms)]
        enum Bit { $($name,)* }
        $(pub const $name: Features = Features(1 << Bit::$name as u32);)*
        const ALL: &[(&str, Features)] = &[$(($text, $name),)*];
    };
}

features! {
    ADX "adx",
    AES "aes",
    AMX_AVX512 "amx-avx512",
    AMX_BF16 "amx-bf16",
    AMX_COMPLEX "amx-complex",
    AMX_FP8 "amx-fp8",
    AMX_FP16 "amx-fp16",
    AMX_INT8 "amx-int8",
    AMX_MOVRS "amx-movrs",
    AMX_TF32 "amx-tf32",
    AMX_TILE "amx-tile",
    APXF "apxf",
    AVX "avx",
    AVX10_1 "avx10.1",
    AVX10_2 "avx10.2",
    AVX2 "avx2",
    AVX512BF16 "avx512bf16",
    AVX512BITALG "avx512bitalg",
    AVX512BW "avx512bw",
    AVX512CD "avx512cd",
    AVX512DQ "avx512dq",
    AVX512F "avx512f",
    AVX512FP16 "avx512fp16",
    AVX512IFMA "avx512ifma",
    AVX512VBMI "avx512vbmi",
    AVX512VBMI2 "avx512vbmi2",
    AVX512VL "avx512vl",
    AVX512VNNI "avx512vnni",
    AVX512VP2INTERSECT "avx512vp2intersect",
    AVX512VPOPCNTDQ "avx512vpopcntdq",
    AVXIFMA "avxifma",
    AVXNECONVERT "avxneconvert",
    AVXVNNI "avxvnni",
    AVXVNNIINT16 "avxvnniint16",
    AVXVNNIINT8 "avxvnniint8",
    BMI1 "bmi1",
    BMI2 "bmi2",
    CLFLUSHOPT "clflushopt",
    CMPXCHG16B "cmpxchg16b",
    CRT_STATIC "crt-static",
    ERMSB "ermsb",
    F16C "f16c",
    FMA "fma",
    FMA4 "fma4",
    FXSR "fxsr",
    GFNI "gfni",
    KL "kl",
    LAHFSAHF "lahfsahf",
    LZCNT "lzcnt",
    MOVBE "movbe",
    MOVRS "movrs",
    PCLMULQDQ "pclmulqdq",
    POPCNT "popcnt",
    PRFCHW "prfchw",
    RDRAND "rdrand",
    RDSEED "rdseed",
    RTM "rtm",
    SHA "sha",
    SHA512 "sha512",
    SM3 "sm3",
    SM4 "sm4",
    SSE "sse",
    SSE2 "sse2",
    SSE3 "sse3",
    SSE4_1 "sse4.1",
    SSE4_2 "sse4.2",
    SSE4A "sse4a",
    SSSE3 "ssse3",
    TBM "tbm",
    VAES "vaes",
    VPCLMULQDQ "vpclmulqdq",
    WIDEKL "widekl",
    X87 "x87",
    XOP "xop",
    XSAVE "xsave",
    XSAVEC "xsavec",
    XSAVEOPT "xsaveopt",
    XSAVES "xsaves",
}

const IMPLIED: &[(Features, &[Features])] = &[
    (AVX10_2, &[AVX10_1]),
    (
        AVX10_1,
        &[
            AVX512BF16,
            AVX512BITALG,
            AVX512BW,
            AVX512CD,
            AVX512DQ,
            AVX512FP16,
            AVX512IFMA,
            AVX512VBMI,
            AVX512VBMI2,
            AVX512VL,
            AVX512VNNI,
            AVX512VPOPCNTDQ,
        ],
    ),
    (AVX512FP16, &[AVX512BW]),
    (AVX512BF16, &[AVX512BW]),
    (AVX512BITALG, &[AVX512BW]),
    (AVX512VBMI, &[AVX512BW]),
    (AVX512VBMI2, &[AVX512BW]),
    (AVX512BW, &[AVX512F]),
    (AVX512CD, &[AVX512F]),
    (AVX512DQ, &[AVX512F]),
    (AVX512IFMA, &[AVX512F]),
    (AVX512VL, &[AVX512F]),
    (AVX512VNNI, &[AVX512F]),
    (AVX512VP2INTERSECT, &[AVX512F]),
    (AVX512VPOPCNTDQ, &[AVX512F]),
    (AVX512F, &[AVX2, FMA, F16C]),
    (AVXIFMA, &[AVX2]),
    (AVXNECONVERT, &[AVX2]),
    (AVXVNNI, &[AVX2]),
    (AVXVNNIINT16, &[AVX2]),
    (AVXVNNIINT8, &[AVX2]),
    (VAES, &[AVX2, AES]),
    (VPCLMULQDQ, &[AVX, PCLMULQDQ]),
    (SHA512, &[AVX2]),
    (SM3, &[AVX]),
    (SM4, &[AVX2]),
    (AVX2, &[AVX]),
    (FMA, &[AVX]),
    (F16C, &[AVX]),
    (AVX, &[SSE4_2]),
    (SSE4_2, &[SSE4_1]),
    (SSE4_1, &[SSSE3]),
    (SSSE3, &[SSE3]),
];

impl Features {
    pub fn has(self, other: Features) -> bool {
        self.0 & other.0 != 0
    }
}

pub fn lookup(name: &str) -> Option<Features> {
    let found = ALL.iter().find(|(text, _)| *text == name)?;
    Some(found.1)
}

pub fn expand(mut features: Features) -> Features {
    for (feature, implied) in IMPLIED {
        if features.has(*feature) {
            features.0 |= implied.iter().fold(0, |all, it| all | it.0);
        }
    }
    features
}
