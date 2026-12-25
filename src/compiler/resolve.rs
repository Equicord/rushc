use super::ast::*;
use super::command::Options;
use super::lexer::{Error, Kind};
use super::macros::{Macro, Marks};
use super::parser::{Parser, group_end, unit_end};
use super::token::{Interner, Name, Symbol, Token, tokens, word};
use std::collections::{HashMap, HashSet};
use std::path::{Path as FilePath, PathBuf};
use std::rc::Rc;

pub type ModuleId = u32;
pub type ItemId = u32;
pub type MacroId = u32;
pub type CrateId = u32;
pub type ScopeId = u32;
pub type BufferId = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Space {
    Types,
    Values,
    Macros,
}

const SPACES: [Space; 3] = [Space::Types, Space::Values, Space::Macros];

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Res {
    Module(ModuleId),
    Item(ItemId),
    Ctor(ItemId),
    Variant(ItemId, u32),
    Macro(MacroId),
    Primitive(Symbol),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Reach {
    Public,
    Within(ModuleId),
}

#[derive(Clone, Copy, Debug, serde::Serialize, serde::Deserialize)]
pub struct Entry {
    pub res: Res,
    pub reach: Reach,
    glob: Option<ModuleId>,
    ambiguous: bool,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub struct Module {
    pub parent: Option<ModuleId>,
    pub krate: CrateId,
    pub name: Symbol,
    pub item: Option<ItemId>,
    pub is_block: bool,
    pub names: HashMap<(Space, Name), Entry>,
    unnamed_traits: Vec<(ItemId, Reach)>,
    importers: Vec<(ModuleId, Reach)>,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub struct ItemData {
    pub item: Rc<Item>,
    pub metas: Vec<Range>,
    pub buffer: BufferId,
    pub module: ModuleId,
    pub scope: ScopeId,
    pub parent: Option<ItemId>,
    pub members: Vec<ItemId>,
    pub inner: Option<ModuleId>,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct MacroData {
    name: Symbol,
    krate: CrateId,
    module: ModuleId,
    opaque: bool,
    edition_panic: bool,
    buffer: BufferId,
    params: Option<Range>,
    body: Range,
    reach: Reach,
    local_inner: bool,
    builtin: Option<Symbol>,
    #[serde(skip)]
    rules: Option<Rc<Macro>>,
}

pub fn input_hash(bytes: &[u8]) -> u64 {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let mut hash = DefaultHasher::new();
    bytes.hash(&mut hash);
    hash.finish()
}

#[derive(serde::Serialize, serde::Deserialize)]
pub struct Crate {
    pub inputs: HashMap<PathBuf, Option<u64>>,
    pub name: Symbol,
    pub edition: u16,
    pub root: ModuleId,
    pub externs: HashMap<Symbol, CrateId>,
    outside_prelude: HashMap<Symbol, CrateId>,
    pub loaded: Vec<CrateId>,
    env: HashMap<String, String>,
    cfg: Cfg,
    recursion_limit: u32,
    pub features: HashSet<Symbol>,
    prelude: Option<ModuleId>,
    macro_prelude: HashMap<Symbol, MacroId>,
}

pub type Cfg = HashSet<(Symbol, Option<Symbol>)>;

#[derive(serde::Serialize, serde::Deserialize)]
enum Scope {
    Root,
    Macro(ScopeId, Symbol, MacroId),
    Pending(usize),
}

#[derive(Clone)]
pub struct Place {
    file_dir: PathBuf,
    own_dir: PathBuf,
    inline: bool,
}

struct Import {
    module: ModuleId,
    scope: ScopeId,
    buffer: BufferId,
    at: u32,
    global: bool,
    path: Vec<Name>,
    kind: ImportKind,
    reach: Reach,
    found: bool,
    problem: Option<&'static str>,
}

#[derive(Clone, Copy, PartialEq)]
enum ImportKind {
    Single(Name),
    Glob,
    Prelude,
}

struct Call {
    path: Vec<Name>,
    global: bool,
    body: Range,
    buffer: BufferId,
    at: u32,
    module: ModuleId,
    scope: ScopeId,
    slot: usize,
    place: Place,
    depth: u32,
    owner: Option<ItemId>,
}

struct Derive {
    item: ItemId,
    path: Vec<Name>,
    global: bool,
    at: u32,
    place: Place,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub struct Expansion {
    pub id: MacroId,
    pub at: u32,
    pub krate: CrateId,
    pub call_mark: u32,
    local_inner: bool,
}

#[derive(Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct BodyHash {
    pub signature: Option<u64>,
    pub body: u64,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct File {
    buffer: BufferId,
    krate: CrateId,
    base: u32,
    path: PathBuf,
    text: String,
    #[serde(skip)]
    newlines: std::cell::OnceCell<Vec<u32>>,
}

#[derive(Debug)]
pub struct Problem {
    pub at: u32,
    pub message: String,
}

#[derive(Clone, Copy)]
pub struct Site {
    pub module: ModuleId,
    pub scope: ScopeId,
    pub at: u32,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub struct Assembly {
    pub module: ModuleId,
    pub scope: ScopeId,
    pub tokens: Rc<[Token]>,
}

pub enum Miss {
    Later,
    Never(&'static str),
}

#[derive(Default, serde::Serialize, serde::Deserialize)]
pub struct Session {
    #[serde(skip)]
    pub source_override: Option<(PathBuf, &'static str)>,
    #[serde(skip)]
    pub late_inputs: Option<HashMap<PathBuf, Option<u64>>>,
    pub body_items: HashSet<ItemId>,
    included: HashSet<PathBuf>,
    pub interner: Interner,
    pub marks: Marks,
    files: Vec<File>,
    pub buffers: Vec<Rc<[Token]>>,
    pub expansions: Vec<Expansion>,
    pub crates: Vec<Crate>,
    pub modules: Vec<Module>,
    pub items: Vec<ItemData>,
    macros: Vec<MacroData>,
    scopes: Vec<Scope>,
    slots: Vec<Option<ScopeId>>,
    #[serde(skip)]
    imports: Vec<Import>,
    #[serde(skip)]
    calls: Vec<Call>,
    #[serde(skip)]
    derives: Vec<Derive>,
    pub lang: HashMap<Symbol, Res>,
    pub assemblies: Vec<Assembly>,
    pub bodies: HashMap<ItemId, Option<Rc<super::hir::Body>>>,
    #[serde(skip)]
    pub problems: Vec<Problem>,
    fallback: bool,
}

pub fn unescape(literal: &str) -> Option<Vec<u8>> {
    let literal = literal.trim_start_matches(['b', 'c']);
    if let Some(raw) = literal.strip_prefix('r') {
        let raw = raw.trim_matches('#');
        return Some(raw.strip_prefix('"')?.strip_suffix('"')?.into());
    }
    let quote = literal.chars().next()?;
    let mut text = Vec::new();
    let mut chars = literal
        .strip_prefix(quote)?
        .strip_suffix(quote)?
        .chars()
        .peekable();
    while let Some(next) = chars.next() {
        let next = match next {
            '\\' => match chars.next()? {
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                '0' => '\0',
                'x' => {
                    let digits: String = [chars.next()?, chars.next()?].iter().collect();
                    text.push(u8::from_str_radix(&digits, 16).ok()?);
                    continue;
                }
                'u' => {
                    let digits: String = chars
                        .by_ref()
                        .skip(1)
                        .take_while(|&next| next != '}')
                        .filter(|&next| next != '_')
                        .collect();
                    char::from_u32(u32::from_str_radix(&digits, 16).ok()?)?
                }
                '\n' => {
                    while chars.next_if(|next| next.is_ascii_whitespace()).is_some() {}
                    continue;
                }
                other => other,
            },
            other => other,
        };
        text.extend_from_slice(next.encode_utf8(&mut [0; 4]).as_bytes());
    }
    Some(text)
}

pub enum Number {
    Int(u128),
    Float(String),
}

pub fn number(literal: &str) -> Option<(Number, String)> {
    let digits = literal.replace('_', "");
    let (radix, digits) = match digits.get(..2) {
        Some("0x") => (16, &digits[2..]),
        Some("0o") => (8, &digits[2..]),
        Some("0b") => (2, &digits[2..]),
        _ => (10, &*digits),
    };
    let suffixes: &[char] = if radix == 16 {
        &['i', 'u']
    } else {
        &['i', 'u', 'f']
    };
    let (digits, suffix) = digits.split_at(digits.find(suffixes).unwrap_or(digits.len()));
    let is_float = radix == 10 && digits.contains(['.', 'e', 'E']) || suffix.starts_with('f');
    let value = if is_float {
        Number::Float(digits.into())
    } else {
        Number::Int(u128::from_str_radix(digits, radix).ok()?)
    };
    Some((value, suffix.into()))
}

pub fn unquote(literal: &str) -> Option<String> {
    String::from_utf8(unescape(literal)?).ok()
}

impl Session {
    pub fn new() -> Self {
        Session {
            scopes: vec![Scope::Root],
            ..Default::default()
        }
    }

    pub fn body_hashes(&self, krate: CrateId, stamp: u64) -> (u64, HashMap<ItemId, BodyHash>) {
        use std::hash::{DefaultHasher, Hash, Hasher};
        let mut hash = DefaultHasher::new();
        stamp.hash(&mut hash);
        let root = &self.crates[krate as usize];
        let mut inputs = root.inputs.clone();
        let mut by_file = HashMap::<BufferId, Vec<_>>::new();
        for (id, data) in self.items.iter().enumerate() {
            if self.modules[data.module as usize].krate != krate {
                continue;
            }
            if let Some(owner) = data.parent
                && match &self.items[owner as usize].item.kind {
                    ItemKind::Impl(i) => i.is_const,
                    ItemKind::Trait(t) => t.is_const,
                    _ => true,
                }
            {
                continue;
            }
            let ItemKind::Fn(f) = &data.item.kind else {
                continue;
            };
            let Some(body) = &f.body else { continue };
            if f.is_const || f.is_async || f.is_gen {
                continue;
            }
            let tokens = &self.buffers[data.buffer as usize];
            let start = body.at as usize;
            if tokens[start].kind != Kind::Open(b'{') {
                continue;
            }
            let end = group_end(tokens, start) - 1;
            if tokens[data.item.at as usize..start]
                .iter()
                .any(|t| self.interner.text(t.symbol) == "impl")
                || data
                    .metas
                    .iter()
                    .any(|m| self.interner.text(tokens[m.start as usize].symbol) == "define_opaque")
                || tokens[start..end].iter().any(|t| {
                    matches!(t.kind, Kind::Punct(b'#'))
                        || matches!(
                            self.interner.text(t.symbol),
                            "impl"
                                | "fn"
                                | "struct"
                                | "enum"
                                | "mod"
                                | "trait"
                                | "static"
                                | "extern"
                                | "const"
                                | "type"
                                | "use"
                        )
                })
            {
                continue;
            }
            let mut first = start;
            if data.parent.is_none()
                && matches!(data.item.vis, Vis::Private)
                && data.item.attrs.is_empty()
                && self.interner.text(data.item.name.text) != "main"
                && !f.is_extern
                && f.generics.params.is_empty()
                && f.generics.clauses.is_empty()
                && self.assemblies.is_empty()
            {
                let head = data.item.at as usize;
                if let Some(open) = (head..start).find(|&i| tokens[i].kind == Kind::Open(b'('))
                    && tokens[open..start].iter().all(|t| {
                        matches!(
                            t.kind,
                            Kind::Ident
                                | Kind::Punct(b':' | b',' | b'-' | b'>')
                                | Kind::Open(b'(')
                                | Kind::Close(b')')
                        )
                    })
                {
                    first = open;
                }
            }
            by_file.entry(data.buffer).or_default().push((
                tokens[first].start,
                tokens[start].start,
                tokens[end].start,
                id as ItemId,
            ));
        }
        let mut bodies = HashMap::new();
        for file in self.files.iter().filter(|file| file.krate == krate) {
            let Some(mut spans) = by_file.remove(&file.buffer) else {
                continue;
            };
            if self.included.contains(&file.path) || inputs.remove(&file.path).is_none() {
                continue;
            }
            file.path.hash(&mut hash);
            spans.sort_unstable();
            let mut from = 0;
            for (first, start, end, id) in spans {
                let first = (first - file.base) as usize;
                let start = (start - file.base) as usize;
                let end = (end - file.base) as usize + 1;
                if first < from {
                    continue;
                }
                file.text[from..first].hash(&mut hash);
                id.hash(&mut hash);
                (first == start).hash(&mut hash);
                let block = &file.text[first..end];
                block.matches('\n').count().hash(&mut hash);
                if !file.text[end..]
                    .split('\n')
                    .next()
                    .unwrap()
                    .trim()
                    .is_empty()
                {
                    block
                        .rsplit('\n')
                        .next()
                        .unwrap()
                        .chars()
                        .count()
                        .hash(&mut hash);
                }
                bodies.insert(
                    id,
                    BodyHash {
                        signature: (first != start)
                            .then(|| input_hash(&file.text.as_bytes()[first..start])),
                        body: input_hash(&file.text.as_bytes()[start..end]),
                    },
                );
                from = end;
            }
            file.text[from..].hash(&mut hash);
        }
        inputs
            .into_iter()
            .collect::<std::collections::BTreeMap<_, _>>()
            .hash(&mut hash);
        (hash.finish(), bodies)
    }

    pub fn position(&self, at: u32) -> Option<(&FilePath, usize, usize)> {
        let index = self.files.partition_point(|file| file.base <= at);
        let file = &self.files[index.checked_sub(1)?];
        let offset = at - file.base;
        let newlines = file.newlines.get_or_init(|| {
            file.text
                .match_indices('\n')
                .map(|(i, _)| i as u32)
                .collect()
        });
        let line = newlines.partition_point(|&i| i < offset);
        let start = if line == 0 { 0 } else { newlines[line - 1] + 1 };
        let col = file.text[start as usize..offset as usize].chars().count();
        Some((&file.path, line + 1, col + 1))
    }

    pub fn location(&self, at: u32) -> String {
        match self.position(at) {
            Some((path, line, _)) => format!("{}:{line}", path.display()),
            None => "unknown".into(),
        }
    }

    pub fn source_after(&self, at: u32) -> &str {
        let index = self.files.partition_point(|file| file.base <= at);
        match index.checked_sub(1).map(|index| &self.files[index]) {
            Some(file) => &file.text[(at - file.base) as usize..],
            None => "",
        }
    }

    pub fn cause(&self, mut at: u32, mut mark: u32) -> u32 {
        while mark != 0 {
            let (_, expansion) = self.marks.parents[mark as usize - 1];
            let expansion = &self.expansions[expansion as usize];
            at = expansion.at;
            mark = expansion.call_mark;
        }
        at
    }

    fn home(&self, mut mark: u32) -> Option<(ModuleId, u32, u32)> {
        while mark != 0 {
            let (parent, id) = self.marks.parents[mark as usize - 1];
            let expansion = &self.expansions[id as usize];
            let data = &self.macros[expansion.id as usize];
            if data.opaque && data.builtin.is_none() {
                return Some((data.module, parent, id + 1));
            }
            mark = if parent != 0 {
                parent
            } else {
                expansion.call_mark
            };
        }
        None
    }

    pub fn key(&self, name: Name) -> Name {
        Name {
            text: name.text,
            mark: self.home(name.mark).map_or(0, |(_, _, key)| key),
        }
    }

    pub fn panic_edition(&self, mut mark: u32, krate: CrateId) -> u16 {
        while mark != 0 {
            let (_, expansion) = self.marks.parents[mark as usize - 1];
            let expansion = &self.expansions[expansion as usize];
            if !self.macros[expansion.id as usize].edition_panic {
                return self.crates[expansion.krate as usize].edition;
            }
            mark = expansion.call_mark;
        }
        self.crates[krate as usize].edition
    }

    pub fn edition_at(&self, mark: u32, krate: CrateId) -> u16 {
        let krate = match mark {
            0 => krate,
            _ => self.expansions[self.marks.parents[mark as usize - 1].1 as usize].krate,
        };
        self.crates[krate as usize].edition
    }

    pub fn builtin_name(&self, id: MacroId) -> Option<Symbol> {
        self.macros[id as usize].builtin
    }

    pub fn macro_name(&self, id: MacroId) -> &str {
        self.interner.text(self.macros[id as usize].name)
    }

    pub fn defined_between(&self, mut scope: ScopeId, start: ScopeId) -> Vec<MacroId> {
        let mut found = Vec::new();
        while scope != start {
            match self.scopes[scope as usize] {
                Scope::Macro(parent, _, id) => {
                    found.push(id);
                    scope = parent;
                }
                Scope::Pending(slot) => match self.slots[slot] {
                    Some(end) => scope = end,
                    None => break,
                },
                Scope::Root => break,
            }
        }
        found.reverse();
        found
    }

    pub fn defer(&mut self) -> (usize, ScopeId) {
        self.slots.push(None);
        self.scopes.push(Scope::Pending(self.slots.len() - 1));
        (self.slots.len() - 1, self.scopes.len() as ScopeId - 1)
    }

    pub fn end_deferred(&mut self, slot: usize, end: ScopeId) {
        self.slots[slot] = Some(end);
    }

    pub fn place(&self, at: u32) -> Place {
        let dir = self
            .position(at)
            .and_then(|(path, ..)| path.parent())
            .unwrap_or(FilePath::new(""))
            .to_path_buf();
        Place {
            file_dir: dir.clone(),
            own_dir: dir,
            inline: true,
        }
    }

    pub fn environment(&self, krate: CrateId, key: &str) -> Option<&String> {
        self.crates[krate as usize].env.get(key)
    }

    pub fn recursion_limit(&self, krate: CrateId) -> u32 {
        self.crates[krate as usize].recursion_limit
    }

    pub fn problem(&mut self, at: u32, message: impl Into<String>) {
        self.problems.push(Problem {
            at,
            message: message.into(),
        });
    }

    fn read_input(&mut self, krate: CrateId, path: &FilePath) -> std::io::Result<Vec<u8>> {
        let bytes = std::fs::read(path)?;
        let hash = Some(input_hash(&bytes));
        self.crates[krate as usize].inputs.insert(path.into(), hash);
        if let Some(inputs) = &mut self.late_inputs {
            inputs.insert(path.into(), hash);
        }
        Ok(bytes)
    }

    pub fn open_file(&mut self, krate: CrateId, path: &FilePath, at: u32) -> Option<BufferId> {
        if self.crates[krate as usize].inputs.contains_key(path) {
            self.included.insert(path.into());
        }
        let mut text = match self
            .read_input(krate, path)
            .and_then(|v| String::from_utf8(v).map_err(std::io::Error::other))
        {
            Ok(text) if text.contains("\r\n") => text.replace("\r\n", "\n"),
            Ok(text) => text,
            Err(error) => {
                self.problem(at, format!("can't read {}: {error}", path.display()));
                return None;
            }
        };
        if let Some((file, source)) = &self.source_override
            && file == path
        {
            text = (*source).to_owned();
        }
        let base = self
            .files
            .last()
            .map_or(1, |file| file.base + file.text.len() as u32 + 1);
        let found = tokens(&text, &mut self.interner);
        self.files.push(File {
            buffer: self.buffers.len() as BufferId,
            krate,
            base,
            path: path.into(),
            text,
            newlines: Default::default(),
        });
        match found {
            Ok(mut tokens) => {
                for token in &mut tokens {
                    token.start += base;
                }
                Some(self.buffer(tokens))
            }
            Err(Error { at, message }) => {
                self.problem(base + at, message);
                None
            }
        }
    }

    pub fn buffer(&mut self, tokens: Vec<Token>) -> BufferId {
        self.buffers.push(tokens.into());
        self.buffers.len() as u32 - 1
    }

    pub fn load(
        &mut self,
        options: &Options,
        target_cfg: &[String],
        externs: &[(String, CrateId, bool)],
    ) -> CrateId {
        let krate = self.crates.len() as CrateId;
        let name = self.interner.intern(&options.name);
        let module = self.module(None, krate, name, None);
        let mut cfg = Cfg::new();
        for line in target_cfg.iter().chain(&options.cfg) {
            let (key, value) = match line.split_once('=') {
                Some((key, value)) => (key, Some(value.trim_matches('"'))),
                None => (line.as_str(), None),
            };
            let value = value.map(|value| self.interner.intern(value));
            cfg.insert((self.interner.intern(key), value));
        }
        if options.test {
            cfg.insert((word::TEST, None));
        }
        if options.crate_types.iter().any(|kind| kind == "proc-macro") {
            cfg.insert((word::PROC_MACRO, None));
        }
        let mut in_prelude = HashMap::new();
        let mut outside_prelude = HashMap::new();
        for (name, id, prelude) in externs {
            let name = self.interner.intern(name);
            if *prelude {
                in_prelude.insert(name, *id);
            } else {
                outside_prelude.insert(name, *id);
            }
        }
        self.crates.push(Crate {
            inputs: HashMap::new(),
            name,
            edition: options.edition,
            root: module,
            externs: in_prelude,
            outside_prelude,
            loaded: Vec::new(),
            env: options.env.clone(),
            cfg,
            recursion_limit: 128,
            prelude: None,
            features: HashSet::new(),
            macro_prelude: HashMap::new(),
        });
        let root = options.root.as_path();
        let edition = options.edition;
        let Some(buffer) = self.open_file(krate, root, 0) else {
            return krate;
        };
        let tokens = self.buffers[buffer as usize].clone();
        let (attrs, items) = match Parser::new(&tokens).file() {
            Ok(file) => file,
            Err(error) => {
                self.problem(error.at, error.message);
                return krate;
            }
        };
        let Some(metas) = self.metas(krate, &tokens, &attrs) else {
            return krate;
        };
        let has = |word| {
            metas
                .iter()
                .any(|meta| tokens[meta.start as usize].symbol == word)
        };
        let limit = metas
            .iter()
            .map(|meta| &tokens[meta.start as usize..meta.end as usize])
            .find(|meta| meta[0].symbol == word::RECURSION_LIMIT)
            .and_then(|meta| self.string(meta.last())?.parse().ok());
        if let Some(limit) = limit {
            self.crates[krate as usize].recursion_limit = limit;
        }
        let enabled: Vec<Symbol> = metas
            .iter()
            .map(|meta| &tokens[meta.start as usize..meta.end as usize])
            .filter(|meta| self.interner.text(meta[0].symbol) == "feature")
            .flat_map(|meta| meta[1..].iter().map(|token| token.symbol))
            .collect();
        self.crates[krate as usize].features.extend(enabled);
        let implied: &[Symbol] = if has(word::NO_CORE) {
            &[]
        } else if options.no_std || has(word::NO_STD) {
            &[word::CORE]
        } else {
            &[word::CORE, word::STD]
        };
        let data = &mut self.crates[krate as usize];
        for name in implied {
            if let Some(&id) = data.outside_prelude.get(name) {
                data.externs.entry(*name).or_insert(id);
            }
        }
        if let Some(base) = implied.last()
            && let Some(&base) = data.externs.get(base)
        {
            self.use_macros(krate, base);
            let edition = self.interner.intern(&format!("rust_{edition}"));
            let path = [word::PRELUDE, edition];
            let mut module = Some(self.crates[base as usize].root);
            for part in path {
                module = module.and_then(|module| {
                    match self.modules[module as usize]
                        .names
                        .get(&(Space::Types, Name::plain(part)))
                    {
                        Some(Entry {
                            res: Res::Module(module),
                            ..
                        }) => Some(*module),
                        _ => None,
                    }
                });
            }
            self.crates[krate as usize].prelude = module;
        }
        let dir = root.parent().unwrap_or(FilePath::new("")).to_path_buf();
        let place = Place {
            file_dir: dir.clone(),
            own_dir: dir,
            inline: false,
        };
        self.collect(items, buffer, module, 0, &place, 0);
        self.settle();
        krate
    }

    fn use_macros(&mut self, krate: CrateId, from: CrateId) {
        let root = self.crates[from as usize].root as usize;
        let found: Vec<_> = self.modules[root]
            .names
            .iter()
            .filter_map(|(&(space, name), entry)| match entry.res {
                Res::Macro(id) if space == Space::Macros && entry.reach == Reach::Public => {
                    Some((name.text, id))
                }
                _ => None,
            })
            .collect();
        self.crates[krate as usize].macro_prelude.extend(found);
    }

    fn module(
        &mut self,
        parent: Option<ModuleId>,
        krate: CrateId,
        name: Symbol,
        item: Option<ItemId>,
    ) -> ModuleId {
        self.modules.push(Module {
            parent,
            krate,
            name,
            item,
            is_block: false,
            names: HashMap::new(),
            unnamed_traits: Vec::new(),
            importers: Vec::new(),
        });
        self.modules.len() as ModuleId - 1
    }

    pub fn block_module(&mut self, parent: ModuleId) -> ModuleId {
        let krate = self.modules[parent as usize].krate;
        let id = self.module(Some(parent), krate, word::EMPTY, None);
        self.modules[id as usize].is_block = true;
        id
    }

    pub fn normal(&self, mut module: ModuleId) -> ModuleId {
        while self.modules[module as usize].is_block {
            module = self.modules[module as usize].parent.unwrap();
        }
        module
    }

    fn learn_lang(&mut self, tokens: &[Token], metas: &[Range], res: Res) {
        for meta in metas {
            let meta = &tokens[meta.start as usize..meta.end as usize];
            if meta[0].symbol == word::LANG
                && let Some(name) = self.string(meta.last())
            {
                let name = self.interner.intern(&name);
                self.lang.insert(name, res);
            } else if meta[0].symbol == word::PANIC_HANDLER {
                self.lang.insert(word::PANIC_IMPL, res);
            }
        }
    }

    pub fn string(&self, token: Option<&Token>) -> Option<String> {
        token
            .filter(|token| token.kind == Kind::Str)
            .and_then(|token| unquote(self.interner.text(token.symbol)))
    }

    pub fn holds(&mut self, krate: CrateId, tokens: &[Token]) -> Result<bool, Error> {
        let fail = |token: Option<&Token>| {
            Err(Error {
                at: token.or(tokens.first()).map_or(0, |token| token.start),
                message: "this is not a condition cfg understands",
            })
        };
        let Some(first) = tokens.first() else {
            return fail(None);
        };
        if first.kind == Kind::Open(0) {
            return self.holds(krate, &tokens[1..tokens.len() - 1]);
        }
        if !matches!(first.kind, Kind::Ident | Kind::RawIdent) {
            return fail(Some(first));
        }
        match tokens.get(1).map(|token| token.kind) {
            None if first.symbol == word::TRUE => Ok(true),
            None if first.symbol == word::FALSE => Ok(false),
            None => Ok(self.crates[krate as usize]
                .cfg
                .contains(&(first.symbol, None))),
            Some(Kind::Punct(b'=')) => {
                let value = tokens
                    .iter()
                    .skip(2)
                    .find(|token| token.kind != Kind::Open(0));
                let Some(value) = self.string(value) else {
                    return fail(tokens.get(2));
                };
                let value = self.interner.intern(&value);
                Ok(self.crates[krate as usize]
                    .cfg
                    .contains(&(first.symbol, Some(value))))
            }
            Some(Kind::Open(b'(')) => {
                let inner = &tokens[2..tokens.len() - 1];
                if first.symbol == word::VERSION {
                    return Ok(true);
                }
                let mut results = Vec::new();
                let mut at = 0;
                while at < inner.len() {
                    let end = comma(inner, at);
                    let part = &inner[at..end];
                    results.push(if first.symbol == word::TARGET {
                        let mut full = part.to_vec();
                        let key = format!("target_{}", self.interner.text(full[0].symbol));
                        full[0].symbol = self.interner.intern(&key);
                        self.holds(krate, &full)?
                    } else {
                        self.holds(krate, part)?
                    });
                    at = end + 1;
                }
                match first.symbol {
                    word::ALL | word::TARGET => Ok(results.iter().all(|&result| result)),
                    word::ANY => Ok(results.iter().any(|&result| result)),
                    word::NOT if results.len() == 1 => Ok(!results[0]),
                    _ => fail(Some(first)),
                }
            }
            _ => fail(tokens.get(1)),
        }
    }

    pub fn metas(
        &mut self,
        krate: CrateId,
        tokens: &[Token],
        attrs: &[Attr],
    ) -> Option<Vec<Range>> {
        let mut found = Vec::new();
        let mut waiting: Vec<Range> = attrs
            .iter()
            .rev()
            .filter(|attr| tokens[attr.tokens.start as usize].kind == Kind::Punct(b'#'))
            .map(|attr| Range {
                start: attr.tokens.start + 2 + attr.inner as u32,
                end: attr.tokens.end - 1,
            })
            .collect();
        while let Some(Range { start, end }) = waiting.pop() {
            let meta = &tokens[start as usize..end as usize];
            let Some(first) = meta.first() else {
                continue;
            };
            let opened = meta.get(1).map(|token| token.kind) == Some(Kind::Open(b'('));
            if first.kind == Kind::Open(0) {
                waiting.push(Range {
                    start: start + 1,
                    end: end - 1,
                });
            } else if first.symbol == word::UNSAFE && opened {
                waiting.push(Range {
                    start: start + 2,
                    end: end - 1,
                });
            } else if opened && matches!(first.symbol, word::CFG | word::CFG_ATTR) {
                let inner = &meta[2..meta.len() - 1];
                let split = comma(inner, 0);
                let holds = match self.holds(krate, &inner[..split]) {
                    Ok(holds) => holds,
                    Err(error) => {
                        self.problem(error.at, error.message);
                        return None;
                    }
                };
                if first.symbol == word::CFG {
                    if !holds {
                        return None;
                    }
                    continue;
                }
                if !holds {
                    continue;
                }
                let mut parts = Vec::new();
                let mut at = split + 1;
                while at < inner.len() {
                    let part = comma(inner, at);
                    parts.push(Range {
                        start: start + 2 + at as u32,
                        end: start + 2 + part as u32,
                    });
                    at = part + 1;
                }
                waiting.extend(parts.into_iter().rev());
            } else {
                found.push(Range { start, end });
            }
        }
        Some(found)
    }

    pub fn reach(&mut self, module: ModuleId, vis: &Vis) -> Reach {
        match vis {
            Vis::Public => Reach::Public,
            Vis::Private => Reach::Within(module),
            Vis::In(path) => {
                let names: Vec<_> = path.segments.iter().map(|segment| segment.name).collect();
                match self.walk(module, path.global, &names, Space::Types, true) {
                    Ok(Entry {
                        res: Res::Module(module),
                        ..
                    }) => Reach::Within(module),
                    _ => Reach::Within(module),
                }
            }
        }
    }

    pub fn is_within(&self, mut module: ModuleId, ancestor: ModuleId) -> bool {
        while module != ancestor {
            match self.modules[module as usize].parent {
                Some(parent) => module = parent,
                None => return false,
            }
        }
        true
    }

    pub fn sees(&self, module: ModuleId, reach: Reach) -> bool {
        match reach {
            Reach::Public => true,
            Reach::Within(ancestor) => self.is_within(module, ancestor),
        }
    }

    fn narrower(&self, left: Reach, right: Reach) -> Reach {
        match (left, right) {
            (Reach::Public, other) | (other, Reach::Public) => other,
            (Reach::Within(inner), Reach::Within(outer)) if self.is_within(inner, outer) => left,
            _ => right,
        }
    }

    fn define(&mut self, module: ModuleId, space: Space, name: Name, entry: Entry) -> bool {
        let mut entry = entry;
        if let Some(old) = self.modules[module as usize].names.get(&(space, name)) {
            match (old.glob, entry.glob) {
                (None, Some(_)) => return false,
                (None, None) => {
                    if old.res == entry.res && old.reach == entry.reach {
                        return false;
                    }
                }
                (Some(_), None) => {}
                (Some(from), Some(other)) => {
                    if old.res == entry.res {
                        let wider = self.narrower(old.reach, entry.reach) != entry.reach;
                        if old.ambiguous || !wider {
                            return false;
                        }
                    } else if from != other {
                        if old.ambiguous {
                            return false;
                        }
                        entry = Entry {
                            ambiguous: true,
                            ..*old
                        };
                    }
                }
            }
        }
        self.modules[module as usize]
            .names
            .insert((space, name), entry);
        for (importer, reach) in self.modules[module as usize].importers.clone() {
            self.define_glob(importer, module, space, name, entry, reach);
        }
        true
    }

    fn add_unnamed_trait(&mut self, module: ModuleId, id: ItemId, reach: Reach) {
        let known = &self.modules[module as usize].unnamed_traits;
        if known
            .iter()
            .any(|&(other, old)| other == id && self.narrower(old, reach) == reach)
        {
            return;
        }
        let data = &mut self.modules[module as usize];
        data.unnamed_traits.push((id, reach));
        for (importer, limit) in data.importers.clone() {
            if self.sees(importer, reach) {
                self.add_unnamed_trait(importer, id, self.narrower(limit, reach));
            }
        }
    }

    pub fn traits_in_scope(&self, module: ModuleId) -> Vec<ItemId> {
        let prelude = self.crates[self.modules[module as usize].krate as usize].prelude;
        let mut places = vec![module];
        while self.modules[*places.last().unwrap() as usize].is_block {
            places.push(
                self.modules[*places.last().unwrap() as usize]
                    .parent
                    .unwrap(),
            );
        }
        places.extend(prelude);
        let mut found = Vec::new();
        for place in places {
            let place = &self.modules[place as usize];
            for ((space, _), entry) in &place.names {
                if *space == Space::Types
                    && self.is_trait(entry.res)
                    && self.sees(module, entry.reach)
                {
                    found.extend(match entry.res {
                        Res::Module(id) => self.modules[id as usize].item,
                        Res::Item(id) => Some(id),
                        _ => None,
                    });
                }
            }
            for &(id, reach) in &place.unnamed_traits {
                if self.sees(module, reach) {
                    found.push(id);
                }
            }
        }
        found.sort_unstable();
        found.dedup();
        found
    }

    fn define_glob(
        &mut self,
        importer: ModuleId,
        from: ModuleId,
        space: Space,
        name: Name,
        entry: Entry,
        reach: Reach,
    ) -> bool {
        if name.text == word::UNDERSCORE || !self.sees(importer, entry.reach) {
            return false;
        }
        let entry = Entry {
            reach: self.narrower(reach, entry.reach),
            glob: Some(from),
            ..entry
        };
        self.define(importer, space, name, entry)
    }

    fn declare(&mut self, module: ModuleId, space: Space, name: Name, res: Res, reach: Reach) {
        let name = self.key(name);
        let entry = Entry {
            res,
            reach,
            glob: None,
            ambiguous: false,
        };
        self.define(module, space, name, entry);
    }

    pub fn collect(
        &mut self,
        items: Vec<Item>,
        buffer: BufferId,
        module: ModuleId,
        mut scope: ScopeId,
        place: &Place,
        depth: u32,
    ) -> ScopeId {
        let krate = self.modules[module as usize].krate;
        let tokens = self.buffers[buffer as usize].clone();
        for mut item in items {
            let Some(metas) = self.metas(krate, &tokens, &item.attrs) else {
                continue;
            };
            let meta = |word| {
                metas
                    .iter()
                    .map(|meta| &tokens[meta.start as usize..meta.end as usize])
                    .find(|meta| {
                        meta[0].symbol == word
                            && !meta
                                .get(1)
                                .is_some_and(|token| token.kind == Kind::Punct(b':'))
                    })
            };
            if (meta(word::TEST).is_some() || meta(word::BENCH).is_some())
                && !self.crates[krate as usize]
                    .cfg
                    .contains(&(word::TEST, None))
            {
                continue;
            }
            let at = tokens[item.at as usize].start;
            let name = item.name.text;
            let id = self.items.len() as ItemId;
            let reach = self.reach(module, &item.vis);
            match &mut item.kind {
                ItemKind::Use(tree) => {
                    let prelude = meta(word::PRELUDE_IMPORT).is_some();
                    let mut trees = vec![(&*tree, Vec::<Name>::new(), false)];
                    while let Some((tree, mut path, global)) = trees.pop() {
                        path.extend(&tree.prefix);
                        let global = global || tree.global;
                        let kind = match &tree.kind {
                            UseKind::Group(group) => {
                                trees.extend(group.iter().map(|tree| (tree, path.clone(), global)));
                                continue;
                            }
                            UseKind::Glob if prelude => ImportKind::Prelude,
                            UseKind::Glob => ImportKind::Glob,
                            UseKind::Single(alias) => {
                                let mut name = *path.last().unwrap();
                                if name.text == word::SELF && path.len() > 1 {
                                    name = path[path.len() - 2];
                                }
                                ImportKind::Single(self.key(alias.unwrap_or(name)))
                            }
                        };
                        self.imports.push(Import {
                            module,
                            scope,
                            buffer,
                            at,
                            global,
                            path,
                            kind,
                            reach,
                            found: false,
                            problem: None,
                        });
                    }
                    continue;
                }
                ItemKind::ExternCrate(target) => {
                    let found = if target.text == word::SELF {
                        Some(krate)
                    } else {
                        let data = &self.crates[krate as usize];
                        let outside = data.outside_prelude.get(&target.text);
                        data.externs.get(&target.text).or(outside).copied()
                    };
                    let Some(found) = found else {
                        let text = self.interner.text(target.text);
                        let message = format!("no crate named {text} was given to the compiler");
                        self.problem(at, message);
                        continue;
                    };
                    self.crates[krate as usize].loaded.push(found);
                    let root = self.crates[found as usize].root;
                    if meta(word::MACRO_USE).is_some() {
                        self.use_macros(krate, found);
                    }
                    if name != word::UNDERSCORE {
                        self.declare(module, Space::Types, item.name, Res::Module(root), reach);
                        if module == self.crates[krate as usize].root {
                            self.crates[krate as usize].externs.insert(name, found);
                        }
                    }
                    continue;
                }
                ItemKind::Mod(inner) => {
                    let child = self.module(Some(module), krate, name, None);
                    self.declare(module, Space::Types, item.name, Res::Module(child), reach);
                    let path = meta(word::PATH)
                        .and_then(|meta| meta.iter().find(|token| token.kind == Kind::Str));
                    let path = self.string(path);
                    let macro_use = meta(word::MACRO_USE).is_some();
                    let end = if let Some(inner) = inner.take() {
                        let base = match path {
                            Some(path) if place.inline => place.own_dir.join(path),
                            Some(path) => place.file_dir.join(path),
                            None => place.own_dir.join(self.interner.text(name)),
                        };
                        let place = Place {
                            file_dir: place.file_dir.clone(),
                            own_dir: base,
                            inline: true,
                        };
                        self.collect(inner, buffer, child, scope, &place, depth)
                    } else {
                        self.file_module(child, scope, place, path, at, depth)
                    };
                    if macro_use {
                        scope = end;
                    }
                    continue;
                }
                ItemKind::MacroRules(body) => {
                    let builtin = meta(word::RUSTC_BUILTIN_MACRO).map(|meta| {
                        meta.get(2)
                            .filter(|token| token.kind == Kind::Ident)
                            .map_or(name, |token| token.symbol)
                    });
                    let root = self.crates[krate as usize].root;
                    let local_inner = meta(word::MACRO_EXPORT).is_some_and(|meta| {
                        meta.iter()
                            .any(|token| token.symbol == word::LOCAL_INNER_MACROS)
                    });
                    let reach = if meta(word::MACRO_EXPORT).is_some() {
                        Reach::Public
                    } else {
                        Reach::Within(root)
                    };
                    let new = self.macros.len() as MacroId;
                    self.macros.push(MacroData {
                        name,
                        krate,
                        module,
                        opaque: false,
                        edition_panic: meta(word::ALLOW_INTERNAL_UNSTABLE).is_some_and(|meta| {
                            meta.iter().any(|token| token.symbol == word::EDITION_PANIC)
                        }),
                        buffer,
                        params: None,
                        body: *body,
                        reach,
                        local_inner,
                        builtin,
                        rules: None,
                    });
                    self.scopes.push(Scope::Macro(scope, name, new));
                    scope = self.scopes.len() as ScopeId - 1;
                    if reach == Reach::Public {
                        self.declare(root, Space::Macros, item.name, Res::Macro(new), reach);
                    }
                    continue;
                }
                ItemKind::MacroDef(params, body) => {
                    let builtin = meta(word::RUSTC_BUILTIN_MACRO).map(|_| name);
                    let new = self.macros.len() as MacroId;
                    self.macros.push(MacroData {
                        name,
                        krate,
                        module,
                        opaque: meta(word::RUSTC_MACRO_TRANSPARENCY).is_none(),
                        edition_panic: meta(word::ALLOW_INTERNAL_UNSTABLE).is_some_and(|meta| {
                            meta.iter().any(|token| token.symbol == word::EDITION_PANIC)
                        }),
                        buffer,
                        params: *params,
                        body: *body,
                        reach,
                        local_inner: false,
                        builtin,
                        rules: None,
                    });
                    self.declare(module, Space::Macros, item.name, Res::Macro(new), reach);
                    continue;
                }
                ItemKind::Macro(call) => {
                    let mut path = call.path.segments.iter().map(|part| part.name).collect();
                    self.anchor(&mut path);
                    let call = Call {
                        path,
                        global: call.path.global,
                        body: call.body,
                        buffer,
                        at,
                        module,
                        scope,
                        slot: self.slots.len(),
                        place: place.clone(),
                        depth,
                        owner: None,
                    };
                    self.slots.push(None);
                    self.scopes.push(Scope::Pending(call.slot));
                    let pending = self.scopes.len() as ScopeId - 1;
                    scope = pending;
                    match self.textual(call.global, &call.path, call.scope) {
                        Ok(Some(id)) => self.expand(call, id),
                        _ => self.calls.push(call),
                    }
                    continue;
                }
                ItemKind::Extern(_, inner) => {
                    let inner = std::mem::take(inner);
                    self.push(item, metas, buffer, module, scope, None);
                    self.members(inner, buffer, module, scope, place, depth, id);
                    continue;
                }
                ItemKind::Impl(data) => {
                    let inner = std::mem::take(&mut data.items);
                    self.push(item, metas, buffer, module, scope, None);
                    self.members(inner, buffer, module, scope, place, depth, id);
                    continue;
                }
                ItemKind::Trait(data) => {
                    let inner = std::mem::take(&mut data.items);
                    let child = self.module(Some(module), krate, name, Some(id));
                    self.declare(module, Space::Types, item.name, Res::Module(child), reach);
                    self.push(item, metas, buffer, module, scope, None);
                    self.items[id as usize].inner = Some(child);
                    self.members(inner, buffer, module, scope, place, depth, id);
                    continue;
                }
                ItemKind::Fn(_) | ItemKind::Static { .. } => {
                    self.declare(module, Space::Values, item.name, Res::Item(id), reach);
                    let exported = if let Some(derive) = meta(word::PROC_MACRO_DERIVE) {
                        derive.get(2).map(|token| token.symbol)
                    } else if meta(word::PROC_MACRO)
                        .or(meta(word::PROC_MACRO_ATTRIBUTE))
                        .is_some()
                    {
                        Some(name)
                    } else {
                        None
                    };
                    if let Some(name) = exported {
                        let new = self.macros.len() as MacroId;
                        self.macros.push(MacroData {
                            name,
                            krate,
                            module,
                            opaque: false,
                            edition_panic: false,
                            buffer,
                            params: None,
                            body: Range { start: 0, end: 0 },
                            reach: Reach::Public,
                            local_inner: false,
                            builtin: Some(word::PROC_MACRO),
                            rules: None,
                        });
                        let root = self.crates[krate as usize].root;
                        self.declare(
                            root,
                            Space::Macros,
                            Name::plain(name),
                            Res::Macro(new),
                            Reach::Public,
                        );
                    }
                }
                ItemKind::Const { .. } => {
                    if name != word::UNDERSCORE {
                        self.declare(module, Space::Values, item.name, Res::Item(id), reach);
                    }
                }
                ItemKind::TypeAlias { .. } | ItemKind::Union(..) | ItemKind::TraitAlias(..) => {
                    self.declare(module, Space::Types, item.name, Res::Item(id), reach);
                }
                ItemKind::Struct(_, fields) => {
                    self.declare(module, Space::Types, item.name, Res::Item(id), reach);
                    let ctor = match fields {
                        Fields::Named(_) => None,
                        Fields::Unit => Some(reach),
                        Fields::Tuple(fields) => {
                            let mut narrowest = reach;
                            for field in fields.iter() {
                                if self.metas(krate, &tokens, &field.attrs).is_some() {
                                    let field = self.reach(module, &field.vis);
                                    narrowest = self.narrower(narrowest, field);
                                }
                            }
                            Some(narrowest)
                        }
                    };
                    if let Some(reach) = ctor {
                        self.declare(module, Space::Values, item.name, Res::Ctor(id), reach);
                    }
                }
                ItemKind::Enum(_, variants) => {
                    let child = self.module(Some(module), krate, name, Some(id));
                    self.declare(module, Space::Types, item.name, Res::Module(child), reach);
                    let mut kept = Vec::new();
                    variants.retain(|variant| {
                        let metas = self.metas(krate, &tokens, &variant.attrs);
                        let holds = metas.is_some();
                        kept.extend(metas);
                        holds
                    });
                    for (index, (variant, metas)) in variants.iter().zip(kept).enumerate() {
                        let res = Res::Variant(id, index as u32);
                        self.learn_lang(&tokens, &metas, res);
                        for space in [Space::Types, Space::Values] {
                            self.declare(child, space, variant.name, res, reach);
                        }
                    }
                }
            }
            if let ItemKind::Struct(..) | ItemKind::Enum(..) | ItemKind::Union(..) = item.kind {
                self.find_derives(&tokens, &metas, id, place);
            }
            let inner = match item.kind {
                ItemKind::Enum(..) => Some(self.modules.len() as ModuleId - 1),
                _ => None,
            };
            self.push(item, metas, buffer, module, scope, None);
            self.items[id as usize].inner = inner;
        }
        scope
    }

    fn push(
        &mut self,
        item: Item,
        metas: Vec<Range>,
        buffer: BufferId,
        module: ModuleId,
        scope: ScopeId,
        parent: Option<ItemId>,
    ) {
        let id = self.items.len() as ItemId;
        let tokens = self.buffers[buffer as usize].clone();
        self.learn_lang(&tokens, &metas, Res::Item(id));
        if let Some(parent) = parent {
            self.items[parent as usize].members.push(id);
        }
        self.items.push(ItemData {
            item: Rc::new(item),
            metas,
            buffer,
            module,
            scope,
            parent,
            members: Vec::new(),
            inner: None,
        });
    }

    #[allow(clippy::too_many_arguments)]
    fn members(
        &mut self,
        items: Vec<Item>,
        buffer: BufferId,
        module: ModuleId,
        scope: ScopeId,
        place: &Place,
        depth: u32,
        owner: ItemId,
    ) {
        let krate = self.modules[module as usize].krate;
        let tokens = self.buffers[buffer as usize].clone();
        let container = self.items[owner as usize].item.clone();
        for item in items {
            let Some(metas) = self.metas(krate, &tokens, &item.attrs) else {
                continue;
            };
            let at = tokens[item.at as usize].start;
            let space = match &item.kind {
                ItemKind::Fn(_) | ItemKind::Static { .. } | ItemKind::Const { .. } => Space::Values,
                ItemKind::TypeAlias { .. } => Space::Types,
                ItemKind::Macro(call) => {
                    let mut path = call.path.segments.iter().map(|part| part.name).collect();
                    self.anchor(&mut path);
                    let call = Call {
                        path,
                        global: call.path.global,
                        body: call.body,
                        buffer,
                        at,
                        module,
                        scope,
                        slot: self.slots.len(),
                        place: place.clone(),
                        depth,
                        owner: Some(owner),
                    };
                    self.slots.push(None);
                    match self.textual(call.global, &call.path, call.scope) {
                        Ok(Some(id)) => self.expand(call, id),
                        _ => self.calls.push(call),
                    }
                    continue;
                }
                _ => {
                    self.problem(at, "this item can't be here");
                    continue;
                }
            };
            let res = Res::Item(self.items.len() as ItemId);
            match container.kind {
                ItemKind::Extern(..) => {
                    let reach = self.reach(module, &item.vis);
                    self.declare(module, space, item.name, res, reach);
                }
                ItemKind::Trait(_) => {
                    let inside = self.items[owner as usize].inner.unwrap();
                    self.declare(inside, space, item.name, res, Reach::Public)
                }
                _ => {}
            }
            self.push(item, metas, buffer, module, scope, Some(owner));
        }
    }

    fn find_derives(&mut self, tokens: &[Token], metas: &[Range], item: ItemId, place: &Place) {
        for meta in metas {
            let meta = &tokens[meta.start as usize..meta.end as usize];
            let Some(open) = meta.iter().position(|t| t.kind == Kind::Open(b'(')) else {
                continue;
            };
            if open == 0
                || open + 1 >= meta.len()
                || ![word::DERIVE, word::DERIVE_CONST].contains(&meta[open - 1].symbol)
            {
                continue;
            }
            let list = &meta[open + 1..meta.len() - 1];
            let mut at = 0;
            while at < list.len() {
                let end = comma(list, at);
                let path = &list[at..end];
                let names = path.iter().filter(|token| token.symbol != word::EMPTY);
                if let Some(first) = path.first() {
                    self.derives.push(Derive {
                        item,
                        path: names.map(Token::name).collect(),
                        global: first.kind == Kind::Punct(b':'),
                        at: first.start,
                        place: place.clone(),
                    });
                }
                at = end + 1;
            }
        }
    }

    fn derive(&mut self) {
        let derives = std::mem::take(&mut self.derives);
        let mut found = Vec::new();
        for derive in derives {
            let module = self.items[derive.item as usize].module;
            let target = match self.textual(
                derive.global,
                &derive.path,
                self.items[derive.item as usize].scope,
            ) {
                Ok(Some(id)) => Some(id),
                _ => match self.path(module, derive.global, &derive.path, Space::Macros) {
                    Ok(Entry {
                        res: Res::Macro(id),
                        ..
                    }) => Some(id),
                    _ => None,
                },
            };
            let kind = target.and_then(|id| self.macros[id as usize].builtin);
            match (target, kind) {
                (Some(id), Some(kind)) => found.push((derive, id, kind)),
                _ => self.problem(derive.at, "nothing derivable with this name is in scope"),
            }
        }
        for at in 0..found.len() {
            let (ref derive, id, kind) = found[at];
            let item = derive.item;
            let along = |kind| {
                let mut all = found.iter();
                all.any(|other| other.0.item == item && other.2 == kind)
            };
            let with_copy = along(word::COPY_TRAIT);
            let with_ord = along(word::ORD_TRAIT);
            if kind == word::PROC_MACRO {
                let data = &self.macros[id as usize];
                if self.interner.text(self.crates[data.krate as usize].name) != "bytemuck_derive"
                    || self.interner.text(data.name) != "AnyBitPattern"
                {
                    continue;
                }
            }
            let data = &self.items[item as usize];
            let (module, buffer) = (data.module, data.buffer);
            let krate = self.modules[module as usize].krate;
            let input = self.buffers[buffer as usize].clone();
            let ast = data.item.clone();
            let expansion = self.expansion(id, derive.at, 0);
            let mark = self.marks.apply(0, expansion);
            let output = super::derive::derive(
                self, krate, kind, &ast, &input, mark, with_copy, with_ord, derive.at,
            );
            let parsed = output.and_then(|output| {
                let buffer = self.buffer(output);
                let tokens = self.buffers[buffer as usize].clone();
                Parser::new(&tokens)
                    .file()
                    .map(|(_, items)| (buffer, items))
            });
            match parsed {
                Ok((buffer, items)) => {
                    let scope = self.items[item as usize].scope;
                    self.collect(items, buffer, module, scope, &found[at].0.place, 0);
                }
                Err(error) => self.problem(error.at.max(1), error.message),
            }
        }
    }

    pub fn expansion(&mut self, id: MacroId, at: u32, call_mark: u32) -> u32 {
        let data = &self.macros[id as usize];
        self.expansions.push(Expansion {
            id,
            at,
            krate: data.krate,
            call_mark,
            local_inner: data.local_inner,
        });
        self.expansions.len() as u32 - 1
    }

    fn file_module(
        &mut self,
        module: ModuleId,
        scope: ScopeId,
        place: &Place,
        path: Option<String>,
        at: u32,
        depth: u32,
    ) -> ScopeId {
        let name = self
            .interner
            .text(self.modules[module as usize].name)
            .to_string();
        let krate = self.modules[module as usize].krate;
        let (file, owns) = match path {
            Some(path) if place.inline => (place.own_dir.join(path), true),
            Some(path) => (place.file_dir.join(path), true),
            None => {
                let flat = place.own_dir.join(format!("{name}.rs"));
                let nested = place.own_dir.join(&name).join("mod.rs");
                if !flat.is_file() && nested.is_file() {
                    if let Some(inputs) = &mut self.late_inputs {
                        inputs.insert(flat.clone(), None);
                    }
                    self.crates[krate as usize].inputs.insert(flat, None);
                    (nested, true)
                } else {
                    (flat, false)
                }
            }
        };
        let Some(buffer) = self.open_file(krate, &file, at) else {
            return scope;
        };
        let tokens = self.buffers[buffer as usize].clone();
        let (attrs, items) = match Parser::new(&tokens).file() {
            Ok(file) => file,
            Err(error) => {
                self.problem(error.at, error.message);
                return scope;
            }
        };
        if self.metas(krate, &tokens, &attrs).is_none() {
            return scope;
        }
        let file_dir = file.parent().unwrap_or(FilePath::new("")).to_path_buf();
        let place = Place {
            own_dir: if owns {
                file_dir.clone()
            } else {
                file_dir.join(name)
            },
            file_dir,
            inline: false,
        };
        self.collect(items, buffer, module, scope, &place, depth)
    }

    pub fn anchor(&self, path: &mut Vec<Name>) {
        let mark = path[0].mark;
        if path.len() == 1 && mark != 0 {
            let (_, expansion) = self.marks.parents[mark as usize - 1];
            if self.expansions[expansion as usize].local_inner {
                let text = word::DOLLAR_CRATE;
                path.insert(0, Name { text, mark });
            }
        }
    }

    pub fn textual(
        &self,
        global: bool,
        path: &[Name],
        mut scope: ScopeId,
    ) -> Result<Option<MacroId>, Miss> {
        if global || path.len() != 1 {
            return Ok(None);
        }
        loop {
            match self.scopes[scope as usize] {
                Scope::Root => return Ok(None),
                Scope::Macro(_, name, id) if name == path[0].text => return Ok(Some(id)),
                Scope::Macro(parent, ..) => scope = parent,
                Scope::Pending(slot) => match self.slots[slot] {
                    Some(end) => scope = end,
                    None => return Err(Miss::Later),
                },
            }
        }
    }

    fn origin(&self, name: Name, module: ModuleId) -> CrateId {
        let mut mark = name.mark;
        let mut krate = self.modules[module as usize].krate;
        while mark != 0 {
            let (parent, expansion) = self.marks.parents[mark as usize - 1];
            krate = self.expansions[expansion as usize].krate;
            mark = parent;
        }
        krate
    }

    pub fn path(
        &self,
        module: ModuleId,
        global: bool,
        names: &[Name],
        space: Space,
    ) -> Result<Entry, Miss> {
        self.walk(module, global, names, space, false)
    }

    pub fn partial(
        &self,
        module: ModuleId,
        global: bool,
        names: &[Name],
        space: Space,
    ) -> Result<(Res, usize), Miss> {
        let mut best = None;
        for used in 1..=names.len() {
            let whole = used == names.len();
            let space = if whole { space } else { Space::Types };
            match self.path(module, global, &names[..used], space) {
                Ok(entry) => match entry.res {
                    Res::Module(inside) if !whole => {
                        let is_type = self.modules[inside as usize].item.is_some();
                        best = is_type.then_some((entry.res, used));
                    }
                    res => return Ok((res, used)),
                },
                Err(miss) => return best.ok_or(miss),
            }
        }
        Err(Miss::Later)
    }

    fn walk(
        &self,
        module: ModuleId,
        global: bool,
        names: &[Name],
        space: Space,
        import: bool,
    ) -> Result<Entry, Miss> {
        let here = |module: ModuleId| Entry {
            res: Res::Module(module),
            reach: Reach::Public,
            glob: None,
            ambiguous: false,
        };
        let first = names[0];
        let module = match first.text {
            word::CRATE | word::SELF | word::SUPER => {
                self.home(first.mark).map_or(module, |(home, ..)| home)
            }
            _ => module,
        };
        let krate = &self.crates[self.modules[module as usize].krate as usize];
        let mut at = 1;
        let mut found = match first.text {
            _ if global => match krate.externs.get(&first.text) {
                Some(&found) => here(self.crates[found as usize].root),
                None if krate.edition == 2015 => {
                    self.member(module, krate.root, first, Space::Types)?
                }
                None => return Err(Miss::Never("there is no crate with this name")),
            },
            word::CRATE => here(krate.root),
            word::DOLLAR_CRATE => here(self.crates[self.origin(first, module) as usize].root),
            word::SELF => here(self.normal(module)),
            word::SUPER => {
                at = 0;
                here(self.normal(module))
            }
            _ => {
                let space = if names.len() == 1 {
                    space
                } else {
                    Space::Types
                };
                self.lexical(module, first, space, import)?
            }
        };
        while at < names.len() {
            let Res::Module(inside) = found.res else {
                return Err(Miss::Never("this is not a module"));
            };
            let name = names[at];
            found = if name.text == word::SUPER {
                match self.modules[inside as usize].parent {
                    Some(parent) => here(parent),
                    None => return Err(Miss::Never("the crate root has no parent")),
                }
            } else if name.text == word::SELF {
                found
            } else {
                let space = if at + 1 == names.len() {
                    space
                } else {
                    Space::Types
                };
                self.member(module, inside, name, space)?
            };
            at += 1;
        }
        Ok(found)
    }

    pub fn member(
        &self,
        from: ModuleId,
        inside: ModuleId,
        name: Name,
        space: Space,
    ) -> Result<Entry, Miss> {
        let (home, _, mark) = self.home(name.mark).unwrap_or((from, 0, 0));
        let inside = &self.modules[inside as usize];
        let name = Name { mark, ..name };
        let mut found = inside.names.get(&(space, name));
        if found.is_none() && mark != 0 && !inside.is_block {
            found = inside.names.get(&(space, Name::plain(name.text)));
        }
        match found {
            Some(entry) if !self.sees(from, entry.reach) && !self.sees(home, entry.reach) => {
                Err(Miss::Never("this is private"))
            }
            Some(entry) if entry.ambiguous => {
                Err(Miss::Never("two glob imports bring in this name"))
            }
            Some(entry) => Ok(*entry),
            None => Err(Miss::Later),
        }
    }

    pub fn lexical(
        &self,
        mut module: ModuleId,
        mut name: Name,
        space: Space,
        import: bool,
    ) -> Result<Entry, Miss> {
        loop {
            while self.modules[module as usize].is_block {
                match self.member(module, module, name, space) {
                    Err(Miss::Later) if self.fallback => {}
                    other => return other,
                }
                module = self.modules[module as usize].parent.unwrap();
            }
            let Some((home, mark, _)) = self.home(name.mark) else {
                break;
            };
            match self.member(module, module, name, space) {
                Err(Miss::Later) => {}
                other => return other,
            }
            module = home;
            name.mark = mark;
        }
        let krate = &self.crates[self.modules[module as usize].krate as usize];
        let start = if import && krate.edition == 2015 && space != Space::Macros {
            krate.root
        } else {
            module
        };
        match self.member(module, start, name, space) {
            Err(Miss::Later) if self.fallback => {}
            other => return other,
        }
        let found = |res| {
            Ok(Entry {
                res,
                reach: Reach::Public,
                glob: None,
                ambiguous: false,
            })
        };
        if space == Space::Types
            && let Some(&other) = krate.externs.get(&name.text)
        {
            return found(Res::Module(self.crates[other as usize].root));
        }
        if space == Space::Macros
            && let Some(&id) = krate.macro_prelude.get(&name.text)
        {
            return found(Res::Macro(id));
        }
        if let Some(prelude) = krate.prelude
            && let Ok(entry) = self.member(module, prelude, name, space)
        {
            return Ok(entry);
        }
        if space == Space::Types && (word::BOOL..=word::USIZE).contains(&name.text) {
            return found(Res::Primitive(name.text));
        }
        Err(Miss::Never("nothing with this name is in scope"))
    }

    pub fn advance(&mut self) {
        loop {
            self.fallback = false;
            while self.step() {}
            self.fallback = true;
            if !self.step() {
                break;
            }
        }
    }

    pub fn settle(&mut self) {
        self.advance();
        while !self.derives.is_empty() {
            self.derive();
            self.advance();
        }
        for import in std::mem::take(&mut self.imports) {
            if import.found {
                continue;
            }
            let path: Vec<_> = import
                .path
                .iter()
                .map(|name| self.interner.text(name.text))
                .collect();
            let reason = import
                .problem
                .unwrap_or("nothing with this name is in that module");
            self.problem(import.at, format!("use {}: {reason}", path.join("::")));
        }
        for call in std::mem::take(&mut self.calls) {
            let path: Vec<_> = call
                .path
                .iter()
                .map(|name| self.interner.text(name.text))
                .collect();
            self.problem(call.at, format!("no macro named {}", path.join("::")));
        }
    }

    fn step(&mut self) -> bool {
        let mut changed = false;
        for index in 0..self.imports.len() {
            changed |= self.import(index);
        }
        for call in std::mem::take(&mut self.calls) {
            let id = match self.textual(call.global, &call.path, call.scope) {
                Ok(Some(id)) => Some(id),
                Err(_) if !self.fallback => None,
                _ => match self.path(call.module, call.global, &call.path, Space::Macros) {
                    Ok(Entry {
                        res: Res::Macro(id),
                        ..
                    }) => Some(id),
                    _ => None,
                },
            };
            match id {
                Some(id) => {
                    self.expand(call, id);
                    changed = true;
                }
                None => self.calls.push(call),
            }
        }
        changed
    }

    fn import(&mut self, index: usize) -> bool {
        let Import {
            module,
            scope,
            global,
            ref path,
            kind,
            reach,
            found,
            ..
        } = self.imports[index];
        let path = path.clone();
        let ImportKind::Single(alias) = kind else {
            if found {
                return false;
            }
            let from = if path.is_empty() {
                let krate = self.modules[module as usize].krate;
                Ok(self.crates[krate as usize].root)
            } else {
                match self.walk(module, global, &path, Space::Types, true) {
                    Ok(Entry {
                        res: Res::Module(from),
                        ..
                    }) => Ok(from),
                    Ok(_) => Err("this is not a module"),
                    Err(Miss::Never(problem)) => Err(problem),
                    Err(Miss::Later) => return false,
                }
            };
            let from = match from {
                Ok(from) => from,
                Err(problem) => {
                    self.imports[index].problem = Some(problem);
                    return false;
                }
            };
            self.imports[index].found = true;
            if kind == ImportKind::Prelude {
                let krate = self.modules[module as usize].krate;
                self.crates[krate as usize].prelude = Some(from);
                return true;
            }
            self.modules[from as usize].importers.push((module, reach));
            let names: Vec<_> = self.modules[from as usize]
                .names
                .iter()
                .map(|(&key, &entry)| (key, entry))
                .collect();
            for ((space, name), entry) in names {
                self.define_glob(module, from, space, name, entry, reach);
            }
            for (id, limit) in self.modules[from as usize].unnamed_traits.clone() {
                if self.sees(module, limit) {
                    self.add_unnamed_trait(module, id, self.narrower(reach, limit));
                }
            }
            return true;
        };
        let mut changed = false;
        for space in SPACES {
            if path.last().unwrap().text == word::SELF && space != Space::Types {
                continue;
            }
            let textual = match space {
                Space::Macros => self.textual(global, &path, scope),
                _ => Ok(None),
            };
            let target = match textual {
                Ok(Some(id)) => Ok((Res::Macro(id), self.macros[id as usize].reach)),
                Err(_) if !self.fallback => continue,
                _ => self
                    .walk(module, global, &path, space, true)
                    .map(|entry| (entry.res, entry.reach)),
            };
            match target {
                Ok((res, wanted)) => {
                    let entry = Entry {
                        res,
                        reach: self.narrower(reach, wanted),
                        glob: None,
                        ambiguous: false,
                    };
                    self.imports[index].found = true;
                    if alias.text != word::UNDERSCORE {
                        let old = self.modules[module as usize].names.get(&(space, alias));
                        if old.is_none_or(|old| old.glob.is_some()) {
                            changed |= self.define(module, space, alias, entry);
                        }
                    } else {
                        changed |= !found;
                        if let Res::Module(id) = res
                            && self.is_trait(res)
                            && let Some(id) = self.modules[id as usize].item
                        {
                            self.add_unnamed_trait(module, id, entry.reach);
                        }
                    }
                }
                Err(Miss::Never(problem)) => self.imports[index].problem = Some(problem),
                Err(Miss::Later) => {}
            }
        }
        changed
    }

    fn expand(&mut self, mut call: Call, id: MacroId) {
        self.slots[call.slot] = Some(call.scope);
        let krate = self.modules[call.module as usize].krate;
        if call.depth > self.crates[krate as usize].recursion_limit {
            self.problem(call.at, "this macro keeps expanding into itself");
            return;
        }
        let source = self.buffers[call.buffer as usize].clone();
        let input = &source[call.body.start as usize..call.body.end as usize];
        let output = match self.macros[id as usize].builtin {
            Some(builtin) => self.builtin(builtin, krate, input, &mut call),
            None => {
                let mark = call.path.last().unwrap().mark;
                self.apply(id, input, call.at, mark)
            }
        };
        let parsed = output.and_then(|output| {
            let buffer = self.buffer(output);
            let tokens = self.buffers[buffer as usize].clone();
            Parser::new(&tokens)
                .file()
                .map(|(_, items)| (buffer, items))
        });
        match parsed {
            Ok((buffer, items)) if call.owner.is_some() => self.members(
                items,
                buffer,
                call.module,
                call.scope,
                &call.place,
                call.depth + 1,
                call.owner.unwrap(),
            ),
            Ok((buffer, items)) => {
                let end = self.collect(
                    items,
                    buffer,
                    call.module,
                    call.scope,
                    &call.place,
                    call.depth + 1,
                );
                self.slots[call.slot] = Some(end);
            }
            Err(error) => {
                let name = self.interner.text(self.macros[id as usize].name);
                let message = format!("{} (while expanding {name})", error.message);
                self.problem(error.at.max(1), message);
            }
        }
    }

    pub fn apply(
        &mut self,
        id: MacroId,
        input: &[Token],
        at: u32,
        call_mark: u32,
    ) -> Result<Vec<Token>, Error> {
        let rules = self.rules(id)?;
        let expansion = self.expansion(id, at, call_mark);
        let data = &self.macros[id as usize];
        let at = Token {
            kind: Kind::Ident,
            joint: false,
            symbol: data.name,
            start: at,
            mark: 0,
        };
        let edition = self.crates[data.krate as usize].edition;
        rules.expand(
            input,
            at,
            edition,
            expansion,
            &mut self.interner,
            &mut self.marks,
        )
    }

    pub fn constant_text(&mut self, input: &[Token], site: Site) -> Result<String, Error> {
        let fail = |at: u32, message| Err(Error { at, message });
        let Some(first) = input.first() else {
            return fail(site.at, "expected a string here");
        };
        if first.kind == Kind::Open(0) {
            return self.constant_text(&input[1..group_end(input, 0) - 1], site);
        }
        if first.kind == Kind::Punct(b'-') && input.len() > 1 {
            return Ok(format!("-{}", self.constant_text(&input[1..], site)?));
        }
        let mut path = Vec::new();
        let mut at = 0;
        let global = first.kind == Kind::Punct(b':');
        while let Some(token) = input.get(at) {
            match token.kind {
                Kind::Ident | Kind::RawIdent => path.push(token.name()),
                Kind::Punct(b':') => {}
                _ => break,
            }
            at += 1;
        }
        if path.is_empty() {
            let text = self.interner.text(first.symbol);
            return match first.kind {
                Kind::Str | Kind::Char => unquote(text),
                Kind::Int | Kind::Float => number(text).map(|(value, _)| match value {
                    Number::Int(value) => value.to_string(),
                    Number::Float(text) => text,
                }),
                _ => None,
            }
            .map_or_else(|| fail(first.start, "expected a string here"), Ok);
        }
        if input.get(at).map(|token| token.kind) != Some(Kind::Punct(b'!')) || at + 1 >= input.len()
        {
            if path.len() == 1 && matches!(first.symbol, word::TRUE | word::FALSE) {
                return Ok(self.interner.text(first.symbol).into());
            }
            return fail(first.start, "expected a string here");
        }
        self.anchor(&mut path);
        let found = match self.textual(global, &path, site.scope) {
            Ok(Some(id)) => Some(id),
            _ => match self.path(site.module, global, &path, Space::Macros) {
                Ok(Entry {
                    res: Res::Macro(id),
                    ..
                }) => Some(id),
                _ => None,
            },
        };
        let Some(id) = found else {
            return fail(first.start, "no macro with this name");
        };
        let inner = &input[at + 2..group_end(input, at + 1) - 1];
        match self.macros[id as usize].builtin {
            Some(word::CFG_SELECT) => {
                let krate = self.modules[site.module as usize].krate;
                let output = self.select(krate, inner, first.start)?;
                self.constant_text(&output, site)
            }
            None => {
                let output = self.apply(id, inner, first.start, input[at - 1].mark)?;
                self.constant_text(&output, site)
            }
            Some(builtin) => {
                let at = first.start;
                match self.builtin_text(builtin, inner, Site { at, ..site }, first.mark) {
                    Some(text) => text,
                    None => fail(at, "this macro can't be used as a string"),
                }
            }
        }
    }

    pub fn builtin_text(
        &mut self,
        builtin: Symbol,
        input: &[Token],
        site: Site,
        mark: u32,
    ) -> Option<Result<String, Error>> {
        let fail = |message| {
            let at = site.at;
            Err(Error { at, message })
        };
        let krate = self.modules[site.module as usize].krate;
        let cause = self.cause(site.at, mark);
        Some(match builtin {
            word::CONCAT => {
                let mut text = String::new();
                let mut at = 0;
                while at < input.len() {
                    let end = comma(input, at);
                    match self.constant_text(&input[at..end], site) {
                        Ok(part) => text += &part,
                        Err(error) => return Some(Err(error)),
                    }
                    at = end + 1;
                }
                Ok(text)
            }
            word::ENV => match self.constant_text(&input[..comma(input, 0)], site) {
                Ok(key) => match self.environment(krate, &key) {
                    Some(value) => Ok(value.clone()),
                    None => fail("this environment variable isn't set"),
                },
                Err(error) => Err(error),
            },
            word::CFG => self
                .holds(krate, &input[..comma(input, 0)])
                .map(|holds| holds.to_string()),
            word::STRINGIFY => Ok(self.stringify(input)),
            word::LINE | word::COLUMN | word::FILE => match self.position(cause) {
                Some((path, line, column)) => Ok(match builtin {
                    word::LINE => line.to_string(),
                    word::COLUMN => column.to_string(),
                    _ => path.display().to_string(),
                }),
                None => fail("this isn't in a file"),
            },
            word::MODULE_PATH => {
                let mut names = Vec::new();
                let mut module = Some(self.normal(site.module));
                while let Some(id) = module {
                    let data = &self.modules[id as usize];
                    names.push(self.interner.text(data.name));
                    module = data.parent;
                }
                names.reverse();
                Ok(names.join("::"))
            }
            word::INCLUDE_STR => self.included_file(input, site, mark).and_then(|bytes| {
                String::from_utf8(bytes).or_else(|_| fail("this file isn't valid text"))
            }),
            _ => return None,
        })
    }

    pub fn beside(&mut self, input: &[Token], site: Site, mark: u32) -> Result<PathBuf, Error> {
        let path = self.constant_text(&input[..comma(input, 0)], site)?;
        let from = self.position(self.cause(site.at, mark));
        let dir = from.and_then(|(from, ..)| from.parent());
        Ok(dir.unwrap_or(FilePath::new("")).join(path))
    }

    pub fn included_file(
        &mut self,
        input: &[Token],
        site: Site,
        mark: u32,
    ) -> Result<Vec<u8>, Error> {
        let path = self.beside(input, site, mark)?;
        self.included.insert(path.clone());
        self.read_input(self.modules[site.module as usize].krate, &path)
            .or(Err(Error {
                at: site.at,
                message: "can't read the file this includes",
            }))
    }

    pub fn quote(
        &mut self,
        id: MacroId,
        at: u32,
        call_mark: u32,
        text: &str,
    ) -> Result<Vec<Token>, Error> {
        let expansion = self.expansion(id, at, call_mark);
        let mark = self.marks.apply(0, expansion);
        let mut output = tokens(text, &mut self.interner)?;
        for token in &mut output {
            token.start = at;
            token.mark = mark;
            if token.symbol == word::DERIVE_CRATE {
                token.symbol = word::DOLLAR_CRATE;
            }
        }
        Ok(output)
    }

    fn rules(&mut self, id: MacroId) -> Result<Rc<Macro>, Error> {
        let data = &self.macros[id as usize];
        if let Some(rules) = &data.rules {
            return Ok(rules.clone());
        }
        let tokens = self.buffers[data.buffer as usize].clone();
        let slice = |range: Range| &tokens[range.start as usize..range.end as usize];
        let params = data.params.map(slice);
        let rules = Rc::new(Macro::new(slice(data.body), params, &mut self.interner)?);
        self.macros[id as usize].rules = Some(rules.clone());
        Ok(rules)
    }

    pub fn select(
        &mut self,
        krate: CrateId,
        input: &[Token],
        call_at: u32,
    ) -> Result<Vec<Token>, Error> {
        let mut at = 0;
        while at < input.len() {
            let mut arrow = at;
            while arrow < input.len()
                && !(input[arrow].kind == Kind::Punct(b'=')
                    && input[arrow].joint
                    && input[arrow + 1].kind == Kind::Punct(b'>'))
            {
                arrow = unit_end(input, arrow);
            }
            if arrow + 2 >= input.len() {
                break;
            }
            let body = arrow + 2;
            let braces = input[body].kind == Kind::Open(b'{');
            let end = if braces {
                group_end(input, body)
            } else {
                let mut parser = Parser::new(&input[body..]);
                parser.expr()?;
                body + parser.position()
            };
            let chosen =
                input[at].symbol == word::UNDERSCORE || self.holds(krate, &input[at..arrow])?;
            if chosen && braces {
                return Ok(input[body + 1..end - 1].to_vec());
            }
            if chosen {
                return Ok(input[body..end].to_vec());
            }
            let comma = input.get(end).map(|token| token.kind) == Some(Kind::Punct(b','));
            at = end + comma as usize;
        }
        Err(Error {
            at: call_at,
            message: "no condition in this cfg_select holds",
        })
    }

    fn builtin(
        &mut self,
        builtin: Symbol,
        krate: CrateId,
        input: &[Token],
        call: &mut Call,
    ) -> Result<Vec<Token>, Error> {
        let site = Site {
            module: call.module,
            scope: call.scope,
            at: call.at,
        };
        match builtin {
            word::CFG_SELECT => self.select(krate, input, call.at),
            word::COMPILE_ERROR => {
                let text = self.constant_text(input, site)?;
                self.problem(call.at, text);
                Ok(Vec::new())
            }
            word::INCLUDE => {
                let path = self.constant_text(input, site)?;
                let path = call.place.file_dir.join(path);
                let Some(buffer) = self.open_file(krate, &path, call.at) else {
                    return Ok(Vec::new());
                };
                let dir = path.parent().unwrap_or(FilePath::new("")).to_path_buf();
                call.place = Place {
                    file_dir: dir.clone(),
                    own_dir: dir,
                    inline: false,
                };
                Ok(self.buffers[buffer as usize].to_vec())
            }
            word::GLOBAL_ASM => {
                self.assemblies.push(Assembly {
                    module: call.module,
                    scope: call.scope,
                    tokens: input.into(),
                });
                Ok(Vec::new())
            }
            _ => Err(Error {
                at: call.at,
                message: "this built in macro can't be used as an item",
            }),
        }
    }
}

pub fn comma(tokens: &[Token], mut at: usize) -> usize {
    while at < tokens.len() && tokens[at].kind != Kind::Punct(b',') {
        at = unit_end(tokens, at);
    }
    at
}

#[cfg(test)]
mod tests {
    use super::super::build::{Made, build_item, build_signature};
    use super::super::check::{Index, Typed, check_body, check_signature};
    use super::super::mir::{self, Verifier};
    use super::super::solve::{Solver, check_impls};
    use super::super::ty::{Flags, FnItem, Set, Ty, TyKind, strip};
    use super::*;
    use crate::compiler::collect::{ParamKind, Types};
    use crate::compiler::elaborate;
    use crate::compiler::hir;
    use crate::compiler::layout::show;
    use crate::compiler::program::Program;
    use std::collections::BTreeSet;
    use std::ffi::OsString;
    use std::process::Command;
    use std::time::{Duration, Instant};

    fn rustc(args: &[&str]) -> String {
        let output = Command::new("rustc").args(args).output().unwrap();
        String::from_utf8(output.stdout).unwrap()
    }

    fn cfg() -> Vec<String> {
        let output = Command::new("rustc")
            .args(["--print", "cfg"])
            .env("RUSTC_BOOTSTRAP", "1")
            .output()
            .unwrap();
        let text = String::from_utf8(output.stdout).unwrap();
        text.lines().map(String::from).collect()
    }

    fn is_derived(session: &Session, data: &ItemData) -> bool {
        let tokens = &session.buffers[data.buffer as usize];
        data.item.attrs.iter().any(|attr| {
            tokens[attr.tokens.start as usize..attr.tokens.end as usize]
                .iter()
                .any(|token| session.interner.text(token.symbol) == "automatically_derived")
        })
    }

    fn record(
        solver: &mut Solver,
        item: ItemId,
        made: Made,
        lowering: &mut HashMap<String, (usize, Vec<String>)>,
        mirs: &mut HashMap<CrateId, String>,
        blocks: &mut usize,
    ) {
        let env = solver.env(item);
        let mut found = made.problems;
        let elaborated = std::env::var_os("RUSHC_DROPS").is_some();
        let mut bodies = made.bodies;
        for body in &mut bodies {
            if elaborated {
                elaborate::drops(solver, env, body);
            }
            let body = &*body;
            *blocks += body.blocks.len();
            if std::env::var_os("RUSHC_MIR").is_some() {
                *mirs.entry(solver.types.crate_of(item)).or_default() += &list_mir(solver, body);
            }
            let mut verifier = Verifier {
                solver: &mut *solver,
                env,
                body,
                problems: Vec::new(),
            };
            verifier.run();
            let list = verifier.problems.into_iter();
            found.extend(list.map(|text| (body.vars[0].span, text)));
        }
        if std::env::var_os("RUSHC_SHOW").is_some() {
            for body in &bodies {
                println!("{}", body.show(solver));
            }
        }
        for (span, text) in found {
            let shape: String = text.chars().filter(|c| !c.is_ascii_digit()).collect();
            let shape = shape.chars().take(48).collect();
            let entry = lowering.entry(shape).or_insert_with(|| (0, Vec::new()));
            entry.0 += 1;
            if entry.1.len() < 5 {
                let place = solver.types.session.location(span.at);
                entry.1.push(format!("{place}: {text}"));
            }
        }
    }

    fn listing(session: &Session, krate: CrateId) -> HashMap<String, usize> {
        let mut found = HashMap::new();
        for data in &session.items {
            if session.modules[data.module as usize].krate != krate {
                continue;
            }
            let parent = data
                .parent
                .map(|parent| &session.items[parent as usize].item.kind);
            if parent.is_some_and(|kind| !matches!(kind, ItemKind::Extern(..)))
                || matches!(data.item.kind, ItemKind::Extern(..))
            {
                continue;
            }
            if is_derived(session, data) {
                continue;
            }
            let kind = match &data.item.kind {
                ItemKind::Fn(_) => "fn",
                ItemKind::Static { .. } => "static",
                ItemKind::Const { .. } => "const",
                ItemKind::TypeAlias { .. } => "type",
                ItemKind::Struct(..) => "struct",
                ItemKind::Union(..) => "union",
                ItemKind::Enum(..) => "enum",
                ItemKind::Trait(_) => "trait",
                ItemKind::TraitAlias(..) => "trait alias",
                ItemKind::Impl(_) => "impl",
                _ => "other",
            };
            let mut path = vec![session.interner.text(data.item.name.text)];
            let mut module = Some(data.module);
            while let Some(id) = module {
                path.push(session.interner.text(session.modules[id as usize].name));
                module = session.modules[id as usize].parent;
            }
            path.reverse();
            *found
                .entry(format!("{kind} {}", path.join("::")))
                .or_default() += 1;
        }
        found
    }

    fn res_text(session: &Session, res: Res) -> String {
        let text = |symbol| session.interner.text(symbol);
        let (mut module, mut path) = match res {
            Res::Primitive(name) => return format!("prim {}", text(name)),
            Res::Module(module) => (Some(module), Vec::new()),
            Res::Macro(id) => return format!("macro {}", session.macro_name(id)),
            Res::Item(id) | Res::Ctor(id) | Res::Variant(id, _) => {
                let mut path = Vec::new();
                if let Res::Variant(_, index) = res
                    && let ItemKind::Enum(_, variants) = &session.items[id as usize].item.kind
                {
                    path.push(text(variants[index as usize].name.text));
                }
                let data = &session.items[id as usize];
                path.push(text(data.item.name.text));
                if let Some(parent) = data.parent
                    && let ItemKind::Trait(_) = session.items[parent as usize].item.kind
                {
                    path.push(text(session.items[parent as usize].item.name.text));
                }
                (Some(data.module), path)
            }
        };
        while let Some(id) = module {
            let data = &session.modules[id as usize];
            if !data.is_block {
                path.push(text(data.name));
            }
            module = data.parent;
        }
        path.reverse();
        path.join("::")
    }

    fn list_mir(solver: &Solver, mir: &mir::Body) -> String {
        use mir::{End, Operand, Source, Stmt, Value};
        let types = &solver.types;
        let kind = match mir.source {
            Source::Item(item) if matches!(types.kind(item), ItemKind::Fn(_)) => "fn",
            Source::Item(_) => "const",
            Source::Closure(_) => "closure",
            _ => "anon",
        };
        let span = mir.vars[0].span;
        let place = match types.session.position(span.at) {
            Some((file, line, column)) => format!("{}:{line}:{column}", file.display()),
            None => "unknown".into(),
        };
        let mut counts = [0; 12];
        let mut calls = Vec::new();
        for block in &mir.blocks {
            for (stmt, _) in &block.stmts {
                match stmt {
                    Stmt::Live(_) => counts[0] += 1,
                    Stmt::Dead(_) => counts[1] += 1,
                    Stmt::Assign(_, value) => {
                        counts[2] += 1;
                        let plain = match value {
                            Value::Ref(mir::Borrow::Shared, from)
                                if matches!(from.parts.last(), Some(mir::Part::Deref)) =>
                            {
                                let mut from = from.clone();
                                from.parts.pop();
                                let ty = from.ty(solver, &mir.vars);
                                ty.is_some_and(|ty| matches!(ty.kind(), TyKind::Ref(..)))
                            }
                            _ => false,
                        };
                        counts[10] += usize::from(matches!(value, Value::Ref(..)) && !plain);
                        counts[11] += usize::from(matches!(value, Value::Cast(..)));
                    }
                }
            }
            match &block.end {
                End::Call(call) => {
                    counts[3] += 1;
                    let name = match &call.func {
                        Operand::Const(func) => match func.ty.kind() {
                            TyKind::FnDef(FnItem::Fn(item), _) => {
                                types.session.interner.text(types.name(*item))
                            }
                            _ => "other",
                        },
                        _ => "pointer",
                    };
                    calls.push(format!("{name}/{}", call.args.len()));
                }
                End::Drop { .. } => counts[4] += 1,
                End::Assert { .. } => counts[5] += 1,
                End::Switch { cases, .. } => {
                    counts[6] += 1;
                    counts[7] += cases.len();
                }
                End::Asm(_) => counts[8] += 1,
                End::Return => counts[9] += 1,
                _ => {}
            }
        }
        calls.sort();
        let counts: Vec<String> = counts.iter().map(usize::to_string).collect();
        format!(
            "{place}\t{kind}\t{}\t{}\n",
            counts.join(" "),
            calls.join(" ")
        )
    }

    fn list_layouts(session: &mut Session, names: &[(CrateId, OsString)], folder: &FilePath) {
        let start = Instant::now();
        let solver = Solver::new(session);
        let mut program = Program::new(solver, names[0].0);
        let mut faults: HashMap<String, usize> = HashMap::new();
        for (krate, name) in names {
            program.krate = *krate;
            program.solver.enter(*krate, true);
            let count = program.solver.types.session.items.len() as ItemId;
            let mut found = BTreeSet::new();
            let mut seen = Set::default();
            for item in 0..count {
                let types = &mut program.solver.types;
                if types.crate_of(item) != *krate {
                    continue;
                }
                let params = types.params(item);
                if params
                    .iter()
                    .any(|param| !matches!(param.kind, ParamKind::Lifetime))
                {
                    continue;
                }
                let mut list = match types.kind(item) {
                    ItemKind::Struct(..) | ItemKind::Enum(..) | ItemKind::Union(..) => {
                        vec![strip(types.type_of(item))]
                    }
                    _ => Vec::new(),
                };
                if let Some(body) = program.body(mir::Source::Item(item)) {
                    list.extend(body.vars.iter().map(|var| var.ty));
                }
                for ty in list {
                    let ty = program.normal(ty);
                    if !seen.insert(ty) {
                        continue;
                    }
                    let made = match program.layout(ty) {
                        Ok(layout) => show::text(&layout),
                        Err(fault) => {
                            *faults.entry(format!("{fault:?}")).or_default() += 1;
                            format!("{fault:?}")
                        }
                    };
                    let ty = program.solver.types.show(ty, &[]);
                    found.insert(format!("{ty}\t{made}\n"));
                }
            }
            let text: String = found.into_iter().collect();
            std::fs::write(folder.join(name), text).unwrap();
        }
        println!("layouts in {:?}, {faults:?}", start.elapsed());
    }

    fn list_body(solver: &mut Solver, item: ItemId, body: &hir::Body, typed: &Typed) -> String {
        use crate::compiler::capture::{Hold, Part};
        use crate::compiler::check::{AdjustKind, Named};
        use crate::compiler::hir::*;
        let names = solver.types.params(item);
        let types = &solver.types;
        let mut out = String::new();
        let place = |span: Span| match types.session.position(span.at) {
            Some((file, line, column)) => format!("{}:{line}:{column}", file.display()),
            None => "unknown".into(),
        };
        let show = |ty: Ty| types.show(ty, &names);
        let text = |symbol| types.session.interner.text(symbol);
        for (id, expr) in body.tree.exprs.iter().enumerate() {
            let id = id as ExprId;
            let Some(ty) = typed.exprs[id as usize] else {
                continue;
            };
            let mut more = String::new();
            if let Some((item, args)) = typed.callees.get(&id) {
                more = format!(
                    " => {}{}",
                    types.path_text(*item),
                    types.show_args(args, &names)
                );
            }
            let word = match &expr.kind {
                ExprKind::Lit(_) => "lit",
                ExprKind::Path(_) => {
                    let (named, args) = &typed.values[&id];
                    let args = types.show_args(args, &names);
                    match named {
                        Named::Local(_) => more += " local",
                        Named::Fn(item)
                        | Named::Const(item)
                        | Named::Static(item)
                        | Named::Ctor(FnItem::Fn(item) | FnItem::Struct(item)) => {
                            more = format!(" => {}{args}", types.path_text(*item));
                        }
                        Named::Ctor(FnItem::Variant(item, index)) => {
                            let ItemKind::Enum(_, variants) = types.kind(*item) else {
                                unreachable!()
                            };
                            let name = text(variants[*index as usize].name.text);
                            more = format!(" => {}::{name}{args}", types.path_text(*item));
                        }
                        Named::Param(index) => {
                            more = format!(" => param {}", text(names[*index as usize].name));
                        }
                        Named::Error => more += " error",
                    }
                    "path"
                }
                ExprKind::Unary(..) => "unary",
                ExprKind::Binary(..) => "binary",
                ExprKind::Assign(..) => "assign",
                ExprKind::AssignOp(..) => "assignop",
                ExprKind::Cast(..) => {
                    if typed.coerced_casts.contains(&id) {
                        more += " coerced";
                    }
                    "cast"
                }
                ExprKind::Ascribe(..) => "ascribe",
                ExprKind::Call(..) => "call",
                ExprKind::Method(..) => "method",
                ExprKind::Field(..) => {
                    for index in typed.fields.get(&id).into_iter().flatten() {
                        more += &format!(" .{index}");
                    }
                    "field"
                }
                ExprKind::Index(..) => "index",
                ExprKind::Ref(..) => "ref",
                ExprKind::RawRef(..) => "raw",
                ExprKind::Tuple(_) => "tuple",
                ExprKind::Array(_) => "array",
                ExprKind::Repeat(..) => "repeat",
                ExprKind::Struct(..) => {
                    if let (Named::Ctor(FnItem::Variant(item, index)), args) = &typed.values[&id]
                        && let ItemKind::Enum(_, variants) = types.kind(*item)
                    {
                        let name = text(variants[*index as usize].name.text);
                        let args = types.show_args(args, &names);
                        more = format!(" => {}::{name}{args}", types.path_text(*item));
                    }
                    "struct"
                }
                ExprKind::Block(_) => "block",
                ExprKind::Const(_) => "const",
                ExprKind::If(..) => "if",
                ExprKind::Let(..) => "let",
                ExprKind::Loop(..) => "loop",
                ExprKind::Match(..) => "match",
                ExprKind::Closure(_) => {
                    let closure = typed.closures[&id];
                    let data = &solver.closures[closure as usize];
                    more += &format!(" {:?} ", data.kind.unwrap());
                    more += &types.show_sig(&data.sig, &names);
                    for capture in typed.captures.get(&closure).into_iter().flatten() {
                        more += " [";
                        more += text(body.tree.locals[capture.local as usize].name);
                        for (part, _) in &capture.parts {
                            more += &match part {
                                Part::Deref => ".*".into(),
                                Part::Field(index, variant) => format!(".{index}:{variant}"),
                                Part::Index => ".[]".into(),
                                Part::Subslice => ".[..]".into(),
                            };
                        }
                        let hold = match capture.hold {
                            Hold::Shared => "shared",
                            Hold::Unique => "unique",
                            Hold::Mutable => "mutable",
                            Hold::Value => "value",
                        };
                        let ty = capture.parts.last().map_or(capture.base, |part| part.1);
                        more += &format!(" {hold} {}]", show(ty));
                    }
                    "closure"
                }
                ExprKind::Return(_) => "return",
                ExprKind::Break(..) => "break",
                ExprKind::Continue(_) => "continue",
                ExprKind::Yield(_) => "yield",
                ExprKind::Become(_) => "become",
                ExprKind::Use(_) => "use",
                ExprKind::Offset(..) => "offset",
                ExprKind::WrapBinder(..) | ExprKind::UnwrapBinder(..) => "binder",
                ExprKind::Asm(_) => "asm",
                _ => continue,
            };
            out += &format!("{}\t{word} {}{more}", place(expr.span), show(ty));
            for adjust in typed.adjusts.get(&id).into_iter().flatten() {
                let kind = match adjust.kind {
                    AdjustKind::Overloaded(true) => "overloadedmut".into(),
                    AdjustKind::Overloaded(false) => "overloaded".into(),
                    AdjustKind::Ref(true) => "refmut".into(),
                    AdjustKind::Ref(false) => "ref".into(),
                    AdjustKind::Raw(true) => "rawmut".into(),
                    AdjustKind::Raw(false) => "raw".into(),
                    kind => format!("{kind:?}").to_lowercase(),
                };
                out += &format!(" | {kind} {}", show(adjust.ty));
            }
            out.push('\n');
        }
        for (id, pat) in body.tree.pats.iter().enumerate() {
            let id = id as PatId;
            let Some(mut ty) = typed.pats[id as usize] else {
                continue;
            };
            let mut span = pat.span;
            let mut more = String::new();
            let word = match &pat.kind {
                PatKind::Bind(mode, local, _) => {
                    let data = &body.tree.locals[*local as usize];
                    span = data.span;
                    ty = typed.locals[*local as usize].unwrap_or(ty);
                    more += match typed.modes.get(&id).unwrap_or(mode) {
                        BindMode::Move => "",
                        BindMode::Ref => " by ref",
                        BindMode::RefMut => " by refmut",
                    };
                    "bind"
                }
                _ => "pat",
            };
            for ty in typed.peels.get(&id).into_iter().flatten() {
                more += &format!(" | {}", show(*ty));
            }
            out += &format!("{}\t{word} {}{more}\n", place(span), show(ty));
        }
        out
    }

    fn list_paths(
        session: &Session,
        tree: &hir::Tree,
        generics: &hir::Generics,
        more: &[&hir::Path],
    ) -> String {
        use crate::compiler::hir::*;
        fn bounds<'a>(list: &'a [Bound], found: &mut Vec<&'a Path>) {
            for bound in list {
                if let Bound::Trait(bound) = bound {
                    path(&bound.path, found);
                }
            }
        }
        fn args<'a>(list: &'a Option<Box<Args>>, found: &mut Vec<&'a Path>) {
            for constraint in list.iter().flat_map(|args| &args.constraints) {
                if let ConstraintKind::Bounds(list) = &constraint.kind {
                    bounds(list, found);
                }
                args(&constraint.args, found);
            }
        }
        fn path<'a>(path: &'a Path, found: &mut Vec<&'a Path>) {
            found.push(path);
            for segment in &path.segments {
                args(&segment.args, found);
            }
        }
        let mut found = Vec::new();
        more.iter().for_each(|more| path(more, &mut found));
        for clause in &generics.clauses {
            if let Clause::Type { bounds: list, .. } = clause {
                bounds(list, &mut found);
            }
        }
        for ty in &tree.types {
            match &ty.kind {
                TypeKind::Path(one) => path(one, &mut found),
                TypeKind::Opaque(list) | TypeKind::Dyn(list, _) => bounds(list, &mut found),
                _ => {}
            }
        }
        for pat in &tree.pats {
            if let PatKind::Path(one) | PatKind::TupleStruct(one, ..) | PatKind::Struct(one, ..) =
                &pat.kind
            {
                path(one, &mut found);
            }
        }
        for expr in &tree.exprs {
            match &expr.kind {
                ExprKind::Path(one) | ExprKind::Struct(one, ..) => path(one, &mut found),
                ExprKind::Method(_, segment, _) => args(&segment.args, &mut found),
                _ => {}
            }
        }
        let mut out = String::new();
        for path in found {
            let name = path.segments.first().map(|segment| segment.name);
            let text = match path.target {
                Target::Def(res) => res_text(session, res),
                Target::SelfType(_) | Target::SelfCtor(_) => "Self".into(),
                Target::Param(_) if name == Some(word::SELF_TYPE) => "Self".into(),
                Target::Param(_) => format!("param {}", session.interner.text(name.unwrap())),
                Target::Local(local) => {
                    match session.position(tree.locals[local as usize].span.at) {
                        Some((_, line, column)) => format!("local {column}:{line}"),
                        None => "local".into(),
                    }
                }
                Target::Qualified => continue,
                Target::Error => "error".into(),
            };
            match session.position(path.span.at) {
                Some((file, line, column)) => {
                    out += &format!("{}:{line}:{column}\t{text}\n", file.display())
                }
                None => out += &format!("unknown\t{text}\n"),
            }
        }
        out
    }

    fn compare(
        session: &mut Session,
        krate: CrateId,
        options: &Options,
        cfg: &[String],
        externs: &[(String, CrateId, bool)],
    ) -> (usize, usize) {
        let ours = listing(session, krate);
        let krate = session.load(options, cfg, externs);
        let problems = std::mem::take(&mut session.problems);
        for problem in problems.iter().take(3) {
            println!(
                "  expanded: {}: {}",
                session.location(problem.at),
                problem.message
            );
        }
        let theirs = listing(session, krate);
        let mut names: Vec<_> = ours.keys().chain(theirs.keys()).collect();
        names.sort();
        names.dedup();
        let total = theirs.values().sum();
        let mut wrong = 0;
        for key in names {
            let count = |list: &HashMap<String, usize>| list.get(key).copied().unwrap_or(0);
            let (left, right) = (count(&ours), count(&theirs));
            if left != right {
                wrong += left.abs_diff(right);
                println!("  differs {key}: ours {left}, rustc {right}");
            }
        }
        if wrong > 0 {
            println!(
                "{}: {total} items from rustc, {wrong} differences",
                options.name
            );
        }
        (total, wrong)
    }

    fn on_big_stack(work: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(work)
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn strings() {
        assert_eq!(unquote(r#""a\n\x41\u{1F600}\"""#).unwrap(), "a\nA😀\"");
        assert_eq!(unquote("r#\"a\\\"b\"#").unwrap(), "a\\\"b");
        assert_eq!(unquote("\"a\\\n   b\"").unwrap(), "ab");
    }

    #[test]
    #[ignore = "resolves core and alloc from the installed rust-src"]
    fn standard_library() {
        on_big_stack(|| {
            let sysroot = PathBuf::from(rustc(&["--print", "sysroot"]).trim());
            let library = sysroot.join("lib/rustlib/src/rust/library");
            let mut session = Session::new();
            let cfg = cfg();
            let mut externs = Vec::new();
            for name in ["core", "alloc"] {
                let mut options = Options {
                    name: name.into(),
                    root: library.join(name).join("src/lib.rs"),
                    edition: 2024,
                    ..Options::default()
                };
                let start = Instant::now();
                let (items, modules) = (session.items.len(), session.modules.len());
                let krate = session.load(&options, &cfg, &externs);
                println!(
                    "{name}: {:?}, {} items, {} modules, {} macro calls so far, {} problems",
                    start.elapsed(),
                    session.items.len() - items,
                    session.modules.len() - modules,
                    session.expansions.len(),
                    session.problems.len()
                );
                for problem in std::mem::take(&mut session.problems).iter().take(40) {
                    let place = session.location(problem.at);
                    let place = place.rsplit_once("library").map_or(&*place, |(_, end)| end);
                    println!("  {place}: {}", problem.message);
                }
                externs.push((name.into(), krate, true));
                let Some(expanded) = std::env::var_os("RUSHC_EXPANDED") else {
                    continue;
                };
                options.root = PathBuf::from(expanded).join(name).with_extension("rs");
                compare(&mut session, krate, &options, &cfg, &externs);
            }
        });
    }

    #[test]
    #[ignore = "resolves every crate cargo built, from the calls saved in RUSHC_CALLS"]
    fn recorded_calls() {
        on_big_stack(|| {
            let cfg = cfg();
            let mut session = Session::new();
            let mut built: HashMap<String, CrateId> = HashMap::new();
            let stem = |path: &FilePath| {
                let stem = path.file_stem().unwrap().to_string_lossy();
                stem.strip_prefix("lib").unwrap_or(&stem).to_string()
            };
            let folder = std::env::var_os("RUSHC_CALLS").unwrap();
            let mut calls: Vec<_> = std::fs::read_dir(folder)
                .unwrap()
                .map(|entry| entry.unwrap().path())
                .collect();
            calls.sort_by_cached_key(|call| {
                let text = std::fs::read_to_string(call).unwrap();
                let library = text.contains("force-unstable-if-unmarked");
                (!library || text.contains("build_script"), call.clone())
            });
            let start = Instant::now();
            let mut names = Vec::new();
            let (mut clean, mut lost, mut total, mut wrong) = (0, 0, 0, 0);
            for call in &calls {
                let text = std::fs::read_to_string(call).unwrap();
                let lines = |key: &'static str| {
                    text.lines()
                        .filter_map(move |line| line.split_once('\t'))
                        .filter(move |line| line.0 == key)
                        .map(|line| line.1.to_string())
                };
                let mut options = Options::parse(lines("arg")).unwrap();
                if options.root == FilePath::new("-") {
                    continue;
                }
                options.root = PathBuf::from(lines("cwd").next().unwrap()).join(&options.root);
                options.env = lines("env")
                    .filter_map(|line| {
                        let (key, value) = line.split_once('=')?;
                        Some((key.to_string(), value.to_string()))
                    })
                    .collect();
                let mut externs = Vec::new();
                for known in ["core", "alloc", "std", "proc_macro"] {
                    if let Some(&id) = built.get(known) {
                        externs.push((known.to_string(), id, false));
                    }
                }
                for wanted in &options.externs {
                    let id = match &wanted.path {
                        Some(path) => built.get(&stem(path)),
                        None => built.get(&wanted.name),
                    };
                    match id {
                        Some(&id) => externs.push((wanted.name.clone(), id, wanted.in_prelude)),
                        None => println!("{}: {} isn't loaded", options.name, wanted.name),
                    }
                }
                let began = Instant::now();
                let krate = session.load(&options, &cfg, &externs);
                if began.elapsed().as_millis() > 100 {
                    println!("{}: took {:?}", options.name, began.elapsed());
                }
                let suffix = options
                    .codegen
                    .iter()
                    .find_map(|value| value.strip_prefix("extra-filename="))
                    .unwrap_or_default();
                built.insert(format!("{}{suffix}", options.name), krate);
                names.push((krate, call.file_name().unwrap().to_owned()));
                if ["core", "alloc", "std", "proc_macro"].contains(&options.name.as_str()) {
                    built.insert(options.name.clone(), krate);
                }
                if let Some(expanded) = std::env::var_os("RUSHC_EXPANDED") {
                    let problems = std::mem::take(&mut session.problems);
                    let file = call.with_extension("rs");
                    options.root = PathBuf::from(expanded).join(file.file_name().unwrap());
                    let (items, different) = compare(&mut session, krate, &options, &cfg, &externs);
                    total += items;
                    wrong += different;
                    session.problems = problems;
                }
                let problems = std::mem::take(&mut session.problems);
                clean += problems.is_empty() as usize;
                lost += problems.len();
                if !problems.is_empty() {
                    println!("{}: {} problems", options.name, problems.len());
                }
                for problem in problems.iter().take(6) {
                    println!("  {}: {}", session.location(problem.at), problem.message);
                }
            }
            println!(
                "{} crates in {:?}, {clean} without problems, {lost} problems, {} items, {} modules, {} macro calls",
                calls.len(),
                start.elapsed(),
                session.items.len(),
                session.modules.len(),
                session.expansions.len()
            );
            println!("{total} items from rustc, {wrong} differences");
            let start = Instant::now();
            let (mut index, mut bodies, mut exprs) = (0, 0, 0);
            let checked = std::env::var("RUSHC_CHECK").ok();
            let mut kept = Vec::new();
            let folder = std::env::var_os("RUSHC_PATHS").map(PathBuf::from);
            let mut lists: HashMap<CrateId, String> = HashMap::new();
            while index < session.items.len() {
                let signature = session.signature(index as ItemId);
                let data = &session.items[index];
                let krate = session.modules[data.module as usize].krate;
                let parent = data.parent.map(|parent| &session.items[parent as usize]);
                let listed = folder.is_some()
                    && ![Some(data), parent]
                        .into_iter()
                        .flatten()
                        .any(|data| is_derived(&session, data));
                if listed {
                    let mut more = Vec::new();
                    match &signature.kind {
                        hir::SignatureKind::Impl(Some(path), _) => more.push(path),
                        hir::SignatureKind::Trait(bounds)
                        | hir::SignatureKind::Alias(bounds, _) => {
                            for bound in bounds {
                                if let hir::Bound::Trait(bound) = bound {
                                    more.push(&bound.path);
                                }
                            }
                        }
                        _ => {}
                    }
                    let text = list_paths(&session, &signature.tree, &signature.generics, &more);
                    *lists.entry(krate).or_default() += &text;
                }
                if let Some(body) = session.body(index as ItemId) {
                    bodies += 1;
                    exprs += body.tree.exprs.len();
                    if listed {
                        let text = list_paths(&session, &body.tree, &Default::default(), &[]);
                        *lists.entry(krate).or_default() += &text;
                    }
                    if checked.is_some() {
                        kept.push((index as ItemId, body));
                    }
                }
                index += 1;
            }
            if let Some(folder) = &folder {
                for (krate, name) in &names {
                    let text = lists.remove(krate).unwrap_or_default();
                    std::fs::write(folder.join(name), text).unwrap();
                }
            }
            for index in 0..session.assemblies.len() {
                session.assembly(index);
            }
            if let Some(folder) = std::env::var_os("RUSHC_TYPES").map(PathBuf::from) {
                let start = Instant::now();
                let mut lists: HashMap<CrateId, String> = HashMap::new();
                let mut types = Types::new(&mut session);
                let mut index = 0;
                while index < types.session.items.len() {
                    let module = types.session.items[index].module;
                    let krate = types.session.modules[module as usize].krate;
                    let place = types.item_place(index as ItemId);
                    let list = lists.entry(krate).or_default();
                    for line in types.item_text(index as ItemId) {
                        *list += &format!("{place}\t{line}\n");
                    }
                    index += 1;
                }
                println!("types of {index} items in {:?}", start.elapsed());
                for (krate, name) in &names {
                    let text = lists.remove(krate).unwrap_or_default();
                    std::fs::write(folder.join(name), text).unwrap();
                }
            }
            if std::env::var_os("RUSHC_SOLVE").is_some() {
                let start = Instant::now();
                let mut solver = Solver::new(&mut session);
                println!("impls listed in {:?}", start.elapsed());
                check_impls(&mut solver);
            }
            if let Some(folder) = std::env::var_os("RUSHC_LAYOUTS").map(PathBuf::from) {
                list_layouts(&mut session, &names, &folder);
            }
            if let Some(checked) = &checked {
                let limit = std::env::var("RUSHC_LIMIT").map_or(usize::MAX, |n| n.parse().unwrap());
                let start = Instant::now();
                let mut solver = Solver::new(&mut session);
                solver.index();
                let mut index = Index::new(&mut solver);
                println!("methods listed in {:?}", start.elapsed());
                let mut last = CrateId::MAX;
                let (mut done, mut broken, mut skipped) = (0, 0, 0);
                let (mut built, mut blocks) = (0, 0);
                let mir_to = std::env::var_os("RUSHC_MIR").map(PathBuf::from);
                let mut mirs: HashMap<CrateId, String> = HashMap::new();
                let mut files: HashMap<CrateId, PathBuf> = HashMap::new();
                let mut building = Duration::ZERO;
                let mut lowering: HashMap<String, (usize, Vec<String>)> = HashMap::new();
                let mut slow: Vec<(Duration, ItemId)> = Vec::new();
                let mut tally: [(usize, Vec<String>); 4] = Default::default();
                let types_to = std::env::var_os("RUSHC_BODIES").map(PathBuf::from);
                let mut lists: HashMap<CrateId, String> = HashMap::new();
                for (item, body) in &kept {
                    let krate = solver.types.crate_of(*item);
                    let name = solver.types.session.crates[krate as usize].name;
                    let name = solver.types.session.interner.text(name);
                    if (checked != "1" && !checked.split(',').any(|wanted| wanted == name))
                        || done >= limit
                    {
                        skipped += 1;
                        continue;
                    }
                    if krate != last {
                        solver.enter_crate(krate);
                        last = krate;
                    }
                    let before = solver.types.session.problems.len();
                    let begun = Instant::now();
                    let run = std::panic::AssertUnwindSafe(|| {
                        check_body(&mut solver, &mut index, *item, body)
                    });
                    match std::panic::catch_unwind(run) {
                        Err(_) => println!("  panicked in {}", solver.types.item_place(*item)),
                        Ok(typed) => {
                            let begun = Instant::now();
                            let run = std::panic::AssertUnwindSafe(|| {
                                build_item(&mut solver, &index, *item, body, &typed, true)
                            });
                            match std::panic::catch_unwind(run) {
                                Err(_) => {
                                    println!("  mir panicked in {}", solver.types.item_place(*item))
                                }
                                Ok(made) => {
                                    building += begun.elapsed();
                                    built += made.bodies.len();
                                    record(
                                        &mut solver,
                                        *item,
                                        made,
                                        &mut lowering,
                                        &mut mirs,
                                        &mut blocks,
                                    );
                                }
                            }
                            let data = &solver.types.session.items[*item as usize];
                            let parent = data
                                .parent
                                .map(|parent| &solver.types.session.items[parent as usize]);
                            if types_to.is_some()
                                && !parent
                                    .is_some_and(|parent| is_derived(solver.types.session, parent))
                            {
                                *lists.entry(krate).or_default() +=
                                    &list_body(&mut solver, *item, body, &typed);
                            }
                            for (ty, expr) in typed.exprs.iter().zip(&body.tree.exprs) {
                                let kind = match ty {
                                    None => 0,
                                    Some(ty) if ty.has(Flags::ERROR) => 1,
                                    Some(ty) if ty.has(Flags::INFER) => 2,
                                    _ => 3,
                                };
                                tally[kind].0 += 1;
                                if kind < 3 && tally[kind].1.len() < 12 {
                                    let place = solver.types.session.location(expr.span.at);
                                    let mut text = format!("{:?}", expr.kind);
                                    text.truncate(60);
                                    tally[kind].1.push(format!("{place}: {text}"));
                                }
                            }
                        }
                    }
                    slow.push((begun.elapsed(), *item));
                    done += 1;
                    broken += usize::from(solver.types.session.problems.len() > before);
                }
                for (krate, name) in &names {
                    if let (Some(folder), Some(text)) = (&mir_to, mirs.remove(krate)) {
                        std::fs::write(folder.join(name), text).unwrap();
                        files.insert(*krate, folder.join(name));
                    }
                    if let (Some(folder), Some(text)) = (&types_to, lists.remove(krate)) {
                        std::fs::write(folder.join(name), text).unwrap();
                    }
                }
                println!(
                    "checked {done} bodies in {:?}, {broken} with problems, {skipped} skipped",
                    start.elapsed()
                );
                for (name, (count, list)) in ["untyped", "error", "unresolved", "typed"]
                    .iter()
                    .zip(&tally)
                {
                    println!("{name}: {count} expressions");
                    for line in list {
                        println!("      {line}");
                    }
                }
                slow.sort();
                for (time, item) in slow.iter().rev().take(5) {
                    println!("  {time:?} {}", solver.types.item_place(*item));
                }
                let start = Instant::now();
                let mut last = CrateId::MAX;
                let mut done = 0;
                for item in 0..solver.types.session.items.len() as ItemId {
                    let krate = solver.types.crate_of(item);
                    let name = solver.types.session.crates[krate as usize].name;
                    let name = solver.types.session.interner.text(name);
                    if checked != "1" && !checked.split(',').any(|wanted| wanted == name) {
                        continue;
                    }
                    if krate != last {
                        solver.enter_crate(krate);
                        last = krate;
                    }
                    if let Some(typed) = check_signature(&mut solver, &mut index, item) {
                        done += 1;
                        let made = build_signature(&mut solver, &index, item, &typed);
                        built += made.bodies.len();
                        record(
                            &mut solver,
                            item,
                            made,
                            &mut lowering,
                            &mut mirs,
                            &mut blocks,
                        );
                    }
                }
                println!("checked constants of {done} items in {:?}", start.elapsed());
                println!("built {built} MIR bodies with {blocks} blocks in {building:?}");
                let mut lowering: Vec<_> = lowering.into_values().collect();
                lowering.sort_by_key(|kind| std::cmp::Reverse(kind.0));
                for (count, list) in lowering.iter().take(40) {
                    println!("  {count} MIR problems:");
                    for line in list {
                        println!("      {line}");
                    }
                }
                for (krate, text) in mirs {
                    if let Some(path) = files.get(&krate) {
                        let before = std::fs::read_to_string(path).unwrap();
                        std::fs::write(path, before + &text).unwrap();
                    }
                }
            }
            let mut kinds: HashMap<String, (usize, u32)> = HashMap::new();
            for problem in &session.problems {
                let shape = problem.message.split('`').step_by(2).collect::<Vec<_>>();
                let shape = match checked {
                    Some(_) => shape.join("_"),
                    None => problem.message.clone(),
                };
                kinds.entry(shape).or_insert((0, problem.at)).0 += 1;
            }
            println!(
                "{bodies} bodies, {exprs} expressions, {} assembly blocks in {:?}, {} problems",
                session.assemblies.len(),
                start.elapsed(),
                session.problems.len()
            );
            let mut kinds: Vec<_> = kinds.into_iter().collect();
            kinds.sort_by_key(|kind| std::cmp::Reverse(kind.1.0));
            for (message, (count, at)) in kinds.iter().take(60) {
                println!("  {count} {}: {message}", session.location(*at));
                if checked.is_some() {
                    let same = |problem: &&Problem| {
                        problem
                            .message
                            .split('`')
                            .step_by(2)
                            .collect::<Vec<_>>()
                            .join("_")
                            == *message
                    };
                    let list: Vec<_> = session.problems.iter().filter(same).collect();
                    for problem in list.iter().step_by(list.len().div_ceil(5)) {
                        let text: String = problem.message.chars().take(300).collect();
                        println!("      {}: {text}", session.location(problem.at));
                    }
                }
            }
        });
    }
}
