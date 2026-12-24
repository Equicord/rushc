use super::lexer::{self, Error, Kind};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Symbol(pub u32);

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
    TYPE "type" UNSAFE "unsafe" USE "use" WHERE "where" WHILE "while" UNDERSCORE "_"
    ABSTRACT "abstract" BECOME "become" BOX "box" DO "do" FINAL "final" MACRO "macro"
    OVERRIDE "override" PRIV "priv" TYPEOF "typeof" UNSIZED "unsized" VIRTUAL "virtual" YIELD "yield"
    ASYNC "async" AWAIT "await" DYN "dyn" TRY "try" GEN "gen" UNION "union" AUTO "auto"
    DEFAULT "default" MACRO_RULES "macro_rules" SAFE "safe" RAW "raw" BUILTIN "builtin" YEET "yeet"
    EMPTY ""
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
}

pub fn tokens(text: &str, interner: &mut Interner) -> Result<Vec<Token>, Error> {
    let raw = lexer::lex(text)?;
    Ok(raw
        .iter()
        .enumerate()
        .map(|(index, token)| Token {
            kind: token.kind,
            joint: raw
                .get(index + 1)
                .is_some_and(|next| next.start == token.end),
            symbol: match token.kind {
                Kind::Open(_) | Kind::Close(_) | Kind::Punct(_) => word::EMPTY,
                Kind::RawIdent => {
                    interner.intern(&text[token.start as usize + 2..token.end as usize])
                }
                _ => interner.intern(&text[token.start as usize..token.end as usize]),
            },
            start: token.start,
        })
        .collect())
}
