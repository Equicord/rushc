use super::lexer::{self, Error, Kind};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Symbol(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Name {
    pub text: Symbol,
    pub mark: u32,
}

impl Name {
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
    CONCAT "concat" EMPTY ""
}

impl Symbol {
    pub fn is_reserved(self) -> bool {
        self <= word::YIELD
    }
}

pub struct Interner {
    ids: HashMap<Box<str>, Symbol>,
    texts: Vec<Box<str>>,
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

#[derive(Clone, Copy, Debug)]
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
