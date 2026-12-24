#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Kind {
    Ident,
    RawIdent,
    Lifetime,
    Int,
    Float,
    Char,
    Byte,
    Str,
    ByteStr,
    CStr,
    OuterDoc,
    InnerDoc,
    Open(u8),
    Close(u8),
    Punct(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: Kind,
    pub start: u32,
    pub end: u32,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Error {
    pub at: u32,
    pub message: &'static str,
}

struct Lexer<'a> {
    text: &'a str,
    bytes: &'a [u8],
    at: usize,
}

impl Lexer<'_> {
    fn peek(&self, ahead: usize) -> u8 {
        self.bytes.get(self.at + ahead).copied().unwrap_or(0)
    }

    fn char_at(&self, at: usize) -> Option<char> {
        match self.bytes.get(at)? {
            byte if byte.is_ascii() => Some(*byte as char),
            _ => self.text.get(at..)?.chars().next(),
        }
    }

    fn starts_ident(&self, at: usize) -> bool {
        self.char_at(at)
            .is_some_and(|c| c == '_' || c.is_alphabetic())
    }

    fn eat_ident(&mut self) {
        while let Some(c) = self.char_at(self.at)
            && (c == '_' || c.is_alphanumeric() || (!c.is_ascii() && !is_space(c)))
        {
            self.at += c.len_utf8();
        }
    }

    fn eat_digits(&mut self, hex: bool) {
        while self.peek(0) == b'_'
            || self.peek(0).is_ascii_digit()
            || (hex && self.peek(0).is_ascii_hexdigit())
        {
            self.at += 1;
        }
    }

    fn quoted(&mut self, quote: u8) -> Result<(), &'static str> {
        self.at += 1;
        while let Some(&byte) = self.bytes.get(self.at) {
            self.at += 1;
            if byte == quote {
                self.eat_ident();
                return Ok(());
            }
            if byte == b'\\' {
                self.at += 1;
            }
        }
        Err("this literal is never closed")
    }

    fn raw_string(&mut self) -> Result<(), &'static str> {
        let open = self.at;
        while self.peek(0) == b'#' {
            self.at += 1;
        }
        let hashes = self.at - open;
        if self.peek(0) != b'"' {
            return Err("a raw string needs a quote after its #");
        }
        self.at += 1;
        while let Some(&byte) = self.bytes.get(self.at) {
            self.at += 1;
            if byte == b'"' && (0..hashes).all(|ahead| self.peek(ahead) == b'#') {
                self.at += hashes;
                self.eat_ident();
                return Ok(());
            }
        }
        Err("this raw string is never closed")
    }

    fn number(&mut self) -> Kind {
        if self.peek(0) == b'0' && matches!(self.peek(1), b'x' | b'o' | b'b') {
            let hex = self.peek(1) == b'x';
            self.at += 2;
            self.eat_digits(hex);
            self.eat_ident();
            return Kind::Int;
        }
        let mut kind = Kind::Int;
        self.eat_digits(false);
        if self.peek(0) == b'.' && self.peek(1) != b'.' && !self.starts_ident(self.at + 1) {
            kind = Kind::Float;
            self.at += 1;
            self.eat_digits(false);
        }
        if matches!(self.peek(0), b'e' | b'E') {
            let mut ahead = 1;
            if matches!(self.peek(ahead), b'+' | b'-') {
                ahead += 1;
            }
            while self.peek(ahead) == b'_' {
                ahead += 1;
            }
            if self.peek(ahead).is_ascii_digit() {
                kind = Kind::Float;
                self.at += ahead;
                self.eat_digits(false);
            }
        }
        self.eat_ident();
        kind
    }

    fn block_comment(&mut self) -> Result<(), &'static str> {
        let mut depth = 0;
        while self.at < self.bytes.len() {
            match (self.peek(0), self.peek(1)) {
                (b'/', b'*') => {
                    depth += 1;
                    self.at += 2;
                }
                (b'*', b'/') => {
                    depth -= 1;
                    self.at += 2;
                    if depth == 0 {
                        return Ok(());
                    }
                }
                _ => self.at += 1,
            }
        }
        Err("this comment is never closed")
    }

    fn next(&mut self) -> Result<Option<Kind>, &'static str> {
        let kind = match (self.peek(0), self.peek(1), self.peek(2)) {
            (b'/', b'/', third) => {
                let kind = match third {
                    b'!' => Some(Kind::InnerDoc),
                    b'/' if self.peek(3) != b'/' => Some(Kind::OuterDoc),
                    _ => None,
                };
                self.at += self.bytes[self.at..]
                    .iter()
                    .position(|&byte| byte == b'\n')
                    .unwrap_or(self.bytes.len() - self.at);
                return Ok(kind);
            }
            (b'/', b'*', third) => {
                let kind = match third {
                    b'!' => Some(Kind::InnerDoc),
                    b'*' if !matches!(self.peek(3), b'*' | b'/') => Some(Kind::OuterDoc),
                    _ => None,
                };
                self.block_comment()?;
                return Ok(kind);
            }
            (b'r', b'#', _) if self.starts_ident(self.at + 2) => {
                self.at += 2;
                self.eat_ident();
                Kind::RawIdent
            }
            (b'r', b'"' | b'#', _) => {
                self.at += 1;
                self.raw_string()?;
                Kind::Str
            }
            (b'b', b'r', b'"' | b'#') => {
                self.at += 2;
                self.raw_string()?;
                Kind::ByteStr
            }
            (b'c', b'r', b'"' | b'#') => {
                self.at += 2;
                self.raw_string()?;
                Kind::CStr
            }
            (b'b', b'\'', _) => {
                self.at += 1;
                self.quoted(b'\'')?;
                Kind::Byte
            }
            (b'b', b'"', _) => {
                self.at += 1;
                self.quoted(b'"')?;
                Kind::ByteStr
            }
            (b'c', b'"', _) => {
                self.at += 1;
                self.quoted(b'"')?;
                Kind::CStr
            }
            (b'"', ..) => {
                self.quoted(b'"')?;
                Kind::Str
            }
            (b'\'', ..) => {
                let first = self
                    .char_at(self.at + 1)
                    .ok_or("a quote cannot end the file")?;
                let closed = self.peek(1 + first.len_utf8()) == b'\'';
                if first != '\\' && !closed && self.starts_ident(self.at + 1) {
                    self.at += if self.peek(1) == b'r' && self.peek(2) == b'#' {
                        3
                    } else {
                        1
                    };
                    self.eat_ident();
                    Kind::Lifetime
                } else if first == '\\' {
                    self.quoted(b'\'')?;
                    Kind::Char
                } else if closed {
                    self.at += 2 + first.len_utf8();
                    self.eat_ident();
                    Kind::Char
                } else {
                    return Err("this character literal is never closed");
                }
            }
            (b'0'..=b'9', ..) => self.number(),
            (open @ (b'(' | b'[' | b'{'), ..) => {
                self.at += 1;
                Kind::Open(open)
            }
            (close @ (b')' | b']' | b'}'), ..) => {
                self.at += 1;
                Kind::Close(close)
            }
            (
                punct @ (b'!' | b'#' | b'$' | b'%' | b'&' | b'*' | b'+' | b',' | b'-' | b'.' | b'/'
                | b':' | b';' | b'<' | b'=' | b'>' | b'?' | b'@' | b'^' | b'|' | b'~'),
                ..,
            ) => {
                self.at += 1;
                Kind::Punct(punct)
            }
            _ if self.starts_ident(self.at) => {
                self.eat_ident();
                Kind::Ident
            }
            _ => return Err("this character is not valid in Rust"),
        };
        Ok(Some(kind))
    }
}

fn is_space(c: char) -> bool {
    matches!(
        c,
        '\t'..='\r' | ' ' | '\u{85}' | '\u{200e}' | '\u{200f}' | '\u{2028}' | '\u{2029}'
    )
}

pub fn lex(text: &str) -> Result<Vec<Token>, Error> {
    if u32::try_from(text.len()).is_err() {
        return Err(Error {
            at: 0,
            message: "source files over 4 GB are not supported",
        });
    }
    let mut lexer = Lexer {
        text,
        bytes: text.as_bytes(),
        at: if text.starts_with('\u{feff}') { 3 } else { 0 },
    };
    if text[lexer.at..]
        .strip_prefix("#!")
        .is_some_and(|rest| !rest.trim_start().starts_with('['))
    {
        lexer.at = text.find('\n').unwrap_or(text.len());
    }
    let mut tokens = Vec::with_capacity(text.len() / 4);
    while let Some(c) = lexer.char_at(lexer.at) {
        if is_space(c) {
            lexer.at += c.len_utf8();
            continue;
        }
        let start = lexer.at as u32;
        match lexer.next() {
            Ok(Some(kind)) => tokens.push(Token {
                kind,
                start,
                end: lexer.at as u32,
            }),
            Ok(None) => {}
            Err(message) => return Err(Error { at: start, message }),
        }
    }
    Ok(tokens)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::{Path, PathBuf};
    use std::time::{Duration, Instant};

    fn kinds(text: &str) -> Vec<(Kind, &str)> {
        lex(text)
            .unwrap()
            .iter()
            .map(|token| (token.kind, &text[token.start as usize..token.end as usize]))
            .collect()
    }

    #[test]
    fn tells_lifetimes_from_characters() {
        assert_eq!(
            kinds(r"'a 'a' '\'' '\u{1F600}' 'static '(' 'é' b'\\' 'r#fn"),
            [
                (Kind::Lifetime, "'a"),
                (Kind::Char, "'a'"),
                (Kind::Char, r"'\''"),
                (Kind::Char, r"'\u{1F600}'"),
                (Kind::Lifetime, "'static"),
                (Kind::Char, "'('"),
                (Kind::Char, "'é'"),
                (Kind::Byte, r"b'\\'"),
                (Kind::Lifetime, "'r#fn"),
            ]
        );
    }

    #[test]
    fn numbers_stop_before_ranges_and_methods() {
        let dot = (Kind::Punct(b'.'), ".");
        assert_eq!(
            kinds("1..2 1.max 1. 1.5e-3f32 0xE+1 1_000u64 2e10"),
            [
                (Kind::Int, "1"),
                dot,
                dot,
                (Kind::Int, "2"),
                (Kind::Int, "1"),
                dot,
                (Kind::Ident, "max"),
                (Kind::Float, "1."),
                (Kind::Float, "1.5e-3f32"),
                (Kind::Int, "0xE"),
                (Kind::Punct(b'+'), "+"),
                (Kind::Int, "1"),
                (Kind::Int, "1_000u64"),
                (Kind::Float, "2e10"),
            ]
        );
    }

    #[test]
    fn strings_comments_and_docs() {
        assert_eq!(
            kinds(
                "r#\"a\"b\"# br\"\\\" c\"x\" r#type /* a /* b */ c */ /// d\n//// e\n//! f\n/**/ /** g */"
            ),
            [
                (Kind::Str, "r#\"a\"b\"#"),
                (Kind::ByteStr, "br\"\\\""),
                (Kind::CStr, "c\"x\""),
                (Kind::RawIdent, "r#type"),
                (Kind::OuterDoc, "/// d"),
                (Kind::InnerDoc, "//! f"),
                (Kind::OuterDoc, "/** g */"),
            ]
        );
    }

    #[test]
    fn reports_where_a_literal_was_opened() {
        assert_eq!(lex("let x = \"abc").unwrap_err().at, 8);
        assert_eq!(lex("/* /* */").unwrap_err().at, 0);
        assert_eq!(lex("'").unwrap_err().at, 0);
        assert_eq!(lex("\"\\").unwrap_err().at, 0);
    }

    fn sources(dir: &Path, found: &mut Vec<PathBuf>) {
        for entry in std::fs::read_dir(dir).unwrap().flatten() {
            let kind = entry.file_type().unwrap();
            if kind.is_dir() {
                sources(&entry.path(), found);
            } else if kind.is_file() && entry.path().extension().is_some_and(|e| e == "rs") {
                found.push(entry.path());
            }
        }
    }

    #[test]
    #[ignore = "reads every .rs file under the folders in RUSHC_CORPUS"]
    fn corpus() {
        for dir in std::env::split_paths(&std::env::var_os("RUSHC_CORPUS").unwrap()) {
            let mut files = Vec::new();
            sources(&dir, &mut files);
            let (mut bytes, mut lines, mut count, mut spent) = (0, 0, 0, Duration::ZERO);
            let mut failed = Vec::new();
            for file in &files {
                let Ok(text) = std::fs::read_to_string(file) else {
                    failed.push(format!("{}: not UTF-8", file.display()));
                    continue;
                };
                let start = Instant::now();
                let result = lex(&text);
                spent += start.elapsed();
                bytes += text.len();
                lines += text.lines().count();
                let tokens = match result {
                    Ok(tokens) => tokens,
                    Err(error) => {
                        let line = text[..error.at as usize].matches('\n').count() + 1;
                        failed.push(format!("{}:{line}: {}", file.display(), error.message));
                        continue;
                    }
                };
                count += tokens.len();
                let mut open = Vec::new();
                let balanced = tokens.iter().all(|token| match token.kind {
                    Kind::Open(b'(') => {
                        open.push(b')');
                        true
                    }
                    Kind::Open(byte) => {
                        open.push(byte + 2);
                        true
                    }
                    Kind::Close(byte) => open.pop() == Some(byte),
                    _ => true,
                });
                if !balanced || !open.is_empty() {
                    failed.push(format!("{}: unbalanced brackets", file.display()));
                }
            }
            println!(
                "{}: {} files, {lines} lines, {bytes} bytes, {count} tokens in {spent:?}, {} failed",
                dir.display(),
                files.len(),
                failed.len()
            );
            for failure in failed.iter().take(15) {
                println!("  {failure}");
            }
        }
    }
}
