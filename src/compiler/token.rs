use super::lexer::{self, Error, Kind};
use std::collections::HashMap;

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
pub struct Symbol(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Name {
    pub text: Symbol,
    pub mark: u32,
}

impl Name {
    pub fn plain(text: Symbol) -> Name {
        Name { text, mark: 0 }
    }

    pub const NONE: Name = Name {
        text: word::EMPTY,
        mark: 0,
    };
}

macro_rules! words {
    ($($name:ident $text:literal)*) => {
        #[allow(non_camel_case_types, clippy::upper_case_acronyms)]
        #[repr(u32)]
        enum Index { $($name),* }
        pub mod word {
            use super::{Index, Symbol};
            $(pub const $name: Symbol = Symbol(Index::$name as u32);)*
        }
        const WORDS: &[&str] = &[$($text),*];
    };
}

words! {
    AS "as" BREAK "break" CONST "const" CONTINUE "continue" CRATE "crate" ELSE "else" ENUM "enum"
    EXTERN "extern" FALSE "false" FN "fn" FOR "for" IF "if" IMPL "impl" IN "in" LET "let" LOOP "loop"
    MATCH "match" MOD "mod" MOVE "move" MUT "mut" PUB "pub" REF "ref" RETURN "return" SELF "self"
    SELF_TYPE "Self" STATIC "static" STRUCT "struct" SUPER "super" TRAIT "trait" TRUE "true"
    TYPE "type" UNSAFE "unsafe" USE "use" WHERE "where" WHILE "while" DOLLAR_CRATE "$crate" UNDERSCORE "_"
    ABSTRACT "abstract" BECOME "become" BOX "box" DO "do" FINAL "final" MACRO "macro"
    OVERRIDE "override" PRIV "priv" TYPEOF "typeof" UNSIZED "unsized" VIRTUAL "virtual" YIELD "yield"
    ASYNC "async" AWAIT "await" DYN "dyn" TRY "try" GEN "gen" UNION "union" AUTO "auto"
    DEFAULT "default" MACRO_RULES "macro_rules" SAFE "safe" RAW "raw" BUILTIN "builtin" YEET "yeet"
    EXPR "expr" EXPR_2021 "expr_2021" TY "ty" PAT "pat" PAT_PARAM "pat_param" PATH "path" ITEM "item"
    STMT "stmt" BLOCK "block" META "meta" VIS "vis" LITERAL "literal" IDENT "ident"
    LIFETIME "lifetime" TT "tt" DOC "doc" COUNT "count" IGNORE "ignore" INDEX "index" LEN "len"
    CONCAT "concat" CFG "cfg" CFG_ATTR "cfg_attr" ALL "all" ANY "any" NOT "not" VERSION "version"
    TARGET "target" TEST "test" BENCH "bench" MACRO_USE "macro_use" MACRO_EXPORT "macro_export"
    PRELUDE "prelude" PRELUDE_IMPORT "prelude_import" NO_CORE "no_core" NO_STD "no_std"
    CORE "core" STD "std" RUSTC_BUILTIN_MACRO "rustc_builtin_macro" CFG_SELECT "cfg_select"
    COMPILE_ERROR "compile_error" INCLUDE "include" GLOBAL_ASM "global_asm" BOOL "bool"
    CHAR "char" F16 "f16" F32 "f32" F64 "f64" F128 "f128" I8 "i8" I16 "i16" I32 "i32" I64 "i64"
    I128 "i128" ISIZE "isize" STR "str" U8 "u8" U16 "u16" U32 "u32" U64 "u64" U128 "u128"
    USIZE "usize" ENV "env" PROC_MACRO "proc_macro" PROC_MACRO_DERIVE "proc_macro_derive"
    PROC_MACRO_ATTRIBUTE "proc_macro_attribute"
    LOCAL_INNER_MACROS "local_inner_macros" RECURSION_LIMIT "recursion_limit" EMPTY ""
    LANG "lang" PANIC_HANDLER "panic_handler" PANIC_IMPL "panic_impl" DERIVE "derive"
    ALLOW_INTERNAL_UNSTABLE "allow_internal_unstable" EDITION_PANIC "edition_panic"
    RUSTC_MACRO_TRANSPARENCY "rustc_macro_transparency" CLONE_TRAIT "Clone" COPY_TRAIT "Copy"
    DEBUG_TRAIT "Debug" DEFAULT_TRAIT "Default" EQ_TRAIT "Eq" HASH_TRAIT "Hash" ORD_TRAIT "Ord"
    PARTIAL_EQ_TRAIT "PartialEq" PARTIAL_ORD_TRAIT "PartialOrd" REPR "repr" PACKED "packed" DERIVE_CRATE "__derive_crate"
    CONST_PARAM_TY "ConstParamTy" DERIVE_CONST "derive_const" FORMAT_ARGS "format_args"
    FORMAT_ARGS_NL "format_args_nl" CONST_FORMAT_ARGS "const_format_args" CONCAT_BYTES "concat_bytes"
    STRINGIFY "stringify" LINE "line" COLUMN "column" FILE "file" MODULE_PATH "module_path"
    OPTION_ENV "option_env" INCLUDE_STR "include_str" INCLUDE_BYTES "include_bytes" ASM "asm"
    NAKED_ASM "naked_asm" CORE_PANIC "core_panic" STD_PANIC "std_panic" UNREACHABLE "unreachable"
    ASSERT "assert" PATTERN_TYPE "pattern_type" IS "is" NULL "null" OUT "out" LATEOUT "lateout"
    INOUT "inout" INLATEOUT "inlateout" SYM "sym" LABEL "label" OPTIONS "options"
    CLOBBER_ABI "clobber_abi" OFFSET_OF "offset_of" TYPE_ASCRIBE "type_ascribe" DEREF "deref"
    WRAP_BINDER "wrap_binder" UNWRAP_BINDER "unwrap_binder" STATIC_LIFETIME "'static"
    ANONYMOUS_LIFETIME "'_" START "start" END "end" NEW "new" ARGS "args" SOME "Some" NONE "None"
    INTO_ITER "into_iter" NEXT "next" BRANCH "branch" FROM_RESIDUAL "from_residual"
    FROM_OUTPUT "from_output" FROM_YEET "from_yeet" INTO_TRY_TYPE "into_try_type" ZERO "0"
    BREAK_VARIANT "Break" CONTINUE_VARIANT "Continue" RANGE "Range" RANGE_FROM "RangeFrom"
    RANGE_FULL "RangeFull" RANGE_TO "RangeTo" RANGE_TO_INCLUSIVE "RangeToInclusive"
    RANGE_INCLUSIVE_NEW "range_inclusive_new" FORMAT_ARGUMENTS "format_arguments"
    FORMAT_ARGUMENT "format_argument" FROM_STR "from_str" FROM_STR_NONCONST "from_str_nonconst"
    FROM_USIZE "from_usize"
    OUTPUT "Output" PIN "pin" PANIC "panic" FIELD_OF "field_of" LOG_SYNTAX "log_syntax"
    TRACE_MACROS "trace_macros" K "k"
}

impl Symbol {
    pub fn is_reserved(self) -> bool {
        self <= word::YIELD
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
pub struct Interner {
    ids: HashMap<Box<str>, Symbol>,
    texts: Vec<Box<str>>,
}

impl Default for Interner {
    fn default() -> Self {
        Self::new()
    }
}

impl Interner {
    pub fn new() -> Self {
        let mut interner = Interner {
            ids: HashMap::new(),
            texts: Vec::new(),
        };
        for word in WORDS {
            interner.intern(word);
        }
        interner
    }

    pub fn intern(&mut self, text: &str) -> Symbol {
        if let Some(&symbol) = self.ids.get(text) {
            return symbol;
        }
        let symbol = Symbol(self.texts.len() as u32);
        self.texts.push(text.into());
        self.ids.insert(text.into(), symbol);
        symbol
    }

    pub fn text(&self, symbol: Symbol) -> &str {
        &self.texts[symbol.0 as usize]
    }
}

#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct Token {
    pub kind: Kind,
    pub joint: bool,
    pub symbol: Symbol,
    pub start: u32,
    pub mark: u32,
}

impl Token {
    pub fn name(&self) -> Name {
        Name {
            text: self.symbol,
            mark: self.mark,
        }
    }
}

const JOINED: &[&str] = &[
    "<<=", ">>=", "...", "..=", "::", "->", "=>", "<-", "==", "!=", "<=", ">=", "&&", "||", "+=",
    "-=", "*=", "/=", "%=", "^=", "&=", "|=", "<<", ">>", "..",
];

pub fn tokens(text: &str, interner: &mut Interner) -> Result<Vec<Token>, Error> {
    let mut joined = 0;
    Ok(lexer::lex(text)?
        .iter()
        .map(|token| {
            let (start, end) = (token.start as usize, token.end as usize);
            if joined > 0 {
                joined -= 1;
            } else if let Kind::Punct(_) = token.kind {
                joined = JOINED
                    .iter()
                    .find(|joined| text[start..].starts_with(**joined))
                    .map_or(0, |joined| joined.len() - 1);
            }
            Token {
                kind: token.kind,
                joint: joined > 0,
                symbol: match token.kind {
                    Kind::Open(_) | Kind::Close(_) | Kind::Punct(_) => word::EMPTY,
                    Kind::RawIdent => interner.intern(&text[start + 2..end]),
                    _ => interner.intern(&text[start..end]),
                },
                start: token.start,
                mark: 0,
            }
        })
        .collect())
}
