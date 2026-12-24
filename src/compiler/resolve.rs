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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Space {
    Types,
    Values,
    Macros,
}

const SPACES: [Space; 3] = [Space::Types, Space::Values, Space::Macros];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Res {
    Module(ModuleId),
    Item(ItemId),
    Ctor(ItemId),
    Variant(ItemId, u32),
    Macro(MacroId),
    Primitive(Symbol),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reach {
    Public,
    Within(ModuleId),
}

#[derive(Clone, Copy, Debug)]
pub struct Entry {
    pub res: Res,
    pub reach: Reach,
    glob: Option<ModuleId>,
    ambiguous: bool,
}

pub struct Module {
    pub parent: Option<ModuleId>,
    pub krate: CrateId,
    pub name: Symbol,
    pub item: Option<ItemId>,
    pub is_block: bool,
    pub names: HashMap<(Space, Symbol), Entry>,
    importers: Vec<(ModuleId, Reach)>,
}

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
    rules: Option<Rc<Macro>>,
}

pub struct Crate {
    pub name: Symbol,
    pub edition: u16,
    pub root: ModuleId,
    pub externs: HashMap<Symbol, CrateId>,
    outside_prelude: HashMap<Symbol, CrateId>,
    env: HashMap<String, String>,
    cfg: Cfg,
    recursion_limit: u32,
    prelude: Option<ModuleId>,
    macro_prelude: HashMap<Symbol, MacroId>,
}

pub type Cfg = HashSet<(Symbol, Option<Symbol>)>;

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
    Single(Symbol),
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

pub struct Expansion {
    pub id: MacroId,
    pub krate: CrateId,
    pub call_mark: u32,
    local_inner: bool,
}

struct File {
    base: u32,
    path: PathBuf,
    text: String,
}

#[derive(Debug)]
pub struct Problem {
    pub at: u32,
    pub message: String,
}

pub enum Miss {
    Later,
    Never(&'static str),
}

#[derive(Default)]
pub struct Session {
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
    imports: Vec<Import>,
    calls: Vec<Call>,
    derives: Vec<Derive>,
    pub lang: HashMap<Symbol, Res>,
    pub problems: Vec<Problem>,
    fallback: bool,
}

pub fn unquote(literal: &str) -> Option<String> {
    let literal = literal.trim_start_matches(['b', 'c']);
    if let Some(raw) = literal.strip_prefix('r') {
        let raw = raw.trim_matches('#');
        return Some(raw.strip_prefix('"')?.strip_suffix('"')?.into());
    }
    let mut text = String::new();
    let mut chars = literal
        .strip_prefix('"')?
        .strip_suffix('"')?
        .chars()
        .peekable();
    while let Some(next) = chars.next() {
        if next != '\\' {
            text.push(next);
            continue;
        }
        match chars.next()? {
            'n' => text.push('\n'),
            'r' => text.push('\r'),
            't' => text.push('\t'),
            '0' => text.push('\0'),
            'x' => {
                let digits: String = [chars.next()?, chars.next()?].iter().collect();
                text.push(u8::from_str_radix(&digits, 16).ok()? as char);
            }
            'u' => {
                let digits: String = chars
                    .by_ref()
                    .skip(1)
                    .take_while(|&next| next != '}')
                    .filter(|&next| next != '_')
                    .collect();
                text.push(char::from_u32(u32::from_str_radix(&digits, 16).ok()?)?);
            }
            '\n' | '\r' => while chars.next_if(|next| next.is_ascii_whitespace()).is_some() {},
            other => text.push(other),
        }
    }
    Some(text)
}

impl Session {
    pub fn new() -> Self {
        Session {
            scopes: vec![Scope::Root],
            ..Default::default()
        }
    }

    pub fn location(&self, at: u32) -> String {
        let index = self.files.partition_point(|file| file.base <= at);
        let Some(file) = index.checked_sub(1).map(|index| &self.files[index]) else {
            return "unknown".into();
        };
        let line = file.text[..(at - file.base) as usize].matches('\n').count() + 1;
        format!("{}:{line}", file.path.display())
    }

    pub fn problem(&mut self, at: u32, message: impl Into<String>) {
        self.problems.push(Problem {
            at,
            message: message.into(),
        });
    }

    fn open_file(&mut self, path: &FilePath, at: u32) -> Option<BufferId> {
        let text = match std::fs::read_to_string(path) {
            Ok(text) => text,
            Err(error) => {
                self.problem(at, format!("can't read {}: {error}", path.display()));
                return None;
            }
        };
        let base = self
            .files
            .last()
            .map_or(1, |file| file.base + file.text.len() as u32 + 1);
        let found = tokens(&text, &mut self.interner);
        self.files.push(File {
            base,
            path: path.into(),
            text,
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
            name,
            edition: options.edition,
            root: module,
            externs: in_prelude,
            outside_prelude,
            env: options.env.clone(),
            cfg,
            recursion_limit: 128,
            prelude: None,
            macro_prelude: HashMap::new(),
        });
        let root = options.root.as_path();
        let edition = options.edition;
        let Some(buffer) = self.open_file(root, 0) else {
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
        let implied: &[Symbol] = if has(word::NO_CORE) {
            &[]
        } else if has(word::NO_STD) {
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
                        .get(&(Space::Types, part))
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
                    Some((name, id))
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

    fn reach(&mut self, module: ModuleId, vis: &Vis) -> Reach {
        match vis {
            Vis::Public => Reach::Public,
            Vis::Private => Reach::Within(module),
            Vis::In(path) => {
                let names: Vec<_> = path.segments.iter().map(|segment| segment.name).collect();
                match self.path(module, path.global, &names, Space::Types) {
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

    fn sees(&self, module: ModuleId, reach: Reach) -> bool {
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

    fn define(&mut self, module: ModuleId, space: Space, name: Symbol, entry: Entry) -> bool {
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

    fn define_glob(
        &mut self,
        importer: ModuleId,
        from: ModuleId,
        space: Space,
        name: Symbol,
        entry: Entry,
        reach: Reach,
    ) -> bool {
        if name == word::UNDERSCORE || !self.sees(importer, entry.reach) {
            return false;
        }
        let entry = Entry {
            reach: self.narrower(reach, entry.reach),
            glob: Some(from),
            ..entry
        };
        self.define(importer, space, name, entry)
    }

    fn declare(&mut self, module: ModuleId, space: Space, name: Symbol, res: Res, reach: Reach) {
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
                                let mut name = path.last().unwrap().text;
                                if name == word::SELF && path.len() > 1 {
                                    name = path[path.len() - 2].text;
                                }
                                ImportKind::Single(alias.map_or(name, |alias| alias.text))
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
                    let root = self.crates[found as usize].root;
                    if meta(word::MACRO_USE).is_some() {
                        self.use_macros(krate, found);
                    }
                    if name != word::UNDERSCORE {
                        self.declare(module, Space::Types, name, Res::Module(root), reach);
                        if module == self.crates[krate as usize].root {
                            self.crates[krate as usize].externs.insert(name, found);
                        }
                    }
                    continue;
                }
                ItemKind::Mod(inner) => {
                    let child = self.module(Some(module), krate, name, None);
                    self.declare(module, Space::Types, name, Res::Module(child), reach);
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
                        self.declare(root, Space::Macros, name, Res::Macro(new), reach);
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
                    self.declare(module, Space::Macros, name, Res::Macro(new), reach);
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
                    self.declare(module, Space::Types, name, Res::Module(child), reach);
                    self.push(item, metas, buffer, module, scope, None);
                    self.items[id as usize].inner = Some(child);
                    self.members(inner, buffer, module, scope, place, depth, id);
                    continue;
                }
                ItemKind::Fn(_) | ItemKind::Static { .. } => {
                    self.declare(module, Space::Values, name, Res::Item(id), reach);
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
                        self.declare(root, Space::Macros, name, Res::Macro(new), Reach::Public);
                    }
                }
                ItemKind::Const { .. } => {
                    if name != word::UNDERSCORE {
                        self.declare(module, Space::Values, name, Res::Item(id), reach);
                    }
                }
                ItemKind::TypeAlias { .. } | ItemKind::Union(..) | ItemKind::TraitAlias(..) => {
                    self.declare(module, Space::Types, name, Res::Item(id), reach);
                }
                ItemKind::Struct(_, fields) => {
                    self.declare(module, Space::Types, name, Res::Item(id), reach);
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
                        self.declare(module, Space::Values, name, Res::Ctor(id), reach);
                    }
                }
                ItemKind::Enum(_, variants) => {
                    let child = self.module(Some(module), krate, name, Some(id));
                    self.declare(module, Space::Types, name, Res::Module(child), reach);
                    for (index, variant) in variants.iter().enumerate() {
                        let Some(metas) = self.metas(krate, &tokens, &variant.attrs) else {
                            continue;
                        };
                        let res = Res::Variant(id, index as u32);
                        self.learn_lang(&tokens, &metas, res);
                        for space in [Space::Types, Space::Values] {
                            self.declare(child, space, variant.name.text, res, reach);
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
                    self.declare(module, space, item.name.text, res, reach);
                }
                ItemKind::Trait(_) => {
                    let inside = self.items[owner as usize].inner.unwrap();
                    self.declare(inside, space, item.name.text, res, Reach::Public)
                }
                _ => {}
            }
            self.push(item, metas, buffer, module, scope, Some(owner));
        }
    }

    fn find_derives(&mut self, tokens: &[Token], metas: &[Range], item: ItemId, place: &Place) {
        for meta in metas {
            let meta = &tokens[meta.start as usize..meta.end as usize];
            if meta.len() < 3 || meta[0].symbol != word::DERIVE {
                continue;
            }
            let list = &meta[2..meta.len() - 1];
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
            let with_copy = found
                .iter()
                .any(|other| other.0.item == item && other.2 == word::COPY_TRAIT);
            if kind == word::PROC_MACRO {
                continue;
            }
            let data = &self.items[item as usize];
            let (module, buffer) = (data.module, data.buffer);
            let krate = self.modules[module as usize].krate;
            let input = self.buffers[buffer as usize].clone();
            let ast = data.item.clone();
            let expansion = self.expansion(id, 0);
            let mark = self.marks.apply(0, expansion);
            let output =
                super::derive::derive(self, krate, kind, &ast, &input, mark, with_copy, derive.at);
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

    pub fn expansion(&mut self, id: MacroId, call_mark: u32) -> u32 {
        let data = &self.macros[id as usize];
        self.expansions.push(Expansion {
            id,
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
        let (file, owns) = match path {
            Some(path) if place.inline => (place.own_dir.join(path), true),
            Some(path) => (place.file_dir.join(path), true),
            None => {
                let flat = place.own_dir.join(format!("{name}.rs"));
                let nested = place.own_dir.join(&name).join("mod.rs");
                if !flat.is_file() && nested.is_file() {
                    (nested, true)
                } else {
                    (flat, false)
                }
            }
        };
        let Some(buffer) = self.open_file(&file, at) else {
            return scope;
        };
        let krate = self.modules[module as usize].krate;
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
        let here = |module: ModuleId| Entry {
            res: Res::Module(module),
            reach: Reach::Public,
            glob: None,
            ambiguous: false,
        };
        let krate = &self.crates[self.modules[module as usize].krate as usize];
        let mut at = 1;
        let first = names[0];
        let mut found = match first.text {
            _ if global => match krate.externs.get(&first.text) {
                Some(&found) => here(self.crates[found as usize].root),
                None if krate.edition == 2015 => {
                    self.member(module, krate.root, first.text, Space::Types)?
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
                self.lexical(module, first.text, space)?
            }
        };
        while at < names.len() {
            let Res::Module(inside) = found.res else {
                return Err(Miss::Never("this is not a module"));
            };
            let name = names[at].text;
            found = if name == word::SUPER {
                match self.modules[inside as usize].parent {
                    Some(parent) => here(parent),
                    None => return Err(Miss::Never("the crate root has no parent")),
                }
            } else if name == word::SELF {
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

    fn member(
        &self,
        from: ModuleId,
        inside: ModuleId,
        name: Symbol,
        space: Space,
    ) -> Result<Entry, Miss> {
        match self.modules[inside as usize].names.get(&(space, name)) {
            Some(entry) if !self.sees(from, entry.reach) => Err(Miss::Never("this is private")),
            Some(entry) if entry.ambiguous => {
                Err(Miss::Never("two glob imports bring in this name"))
            }
            Some(entry) => Ok(*entry),
            None => Err(Miss::Later),
        }
    }

    pub fn lexical(&self, mut module: ModuleId, name: Symbol, space: Space) -> Result<Entry, Miss> {
        while self.modules[module as usize].is_block {
            match self.member(module, module, name, space) {
                Err(Miss::Later) if self.fallback => {}
                other => return other,
            }
            module = self.modules[module as usize].parent.unwrap();
        }
        let krate = &self.crates[self.modules[module as usize].krate as usize];
        let start = if krate.edition == 2015 && space != Space::Macros {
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
            && let Some(&other) = krate.externs.get(&name)
        {
            return found(Res::Module(self.crates[other as usize].root));
        }
        if space == Space::Macros
            && let Some(&id) = krate.macro_prelude.get(&name)
        {
            return found(Res::Macro(id));
        }
        if let Some(prelude) = krate.prelude
            && let Ok(entry) = self.member(module, prelude, name, space)
        {
            return Ok(entry);
        }
        if space == Space::Types && (word::BOOL..=word::USIZE).contains(&name) {
            return found(Res::Primitive(name));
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
                match self.path(module, global, &path, Space::Types) {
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
                    .path(module, global, &path, space)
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
                    if alias != word::UNDERSCORE {
                        let old = self.modules[module as usize].names.get(&(space, alias));
                        if old.is_none_or(|old| old.glob.is_some()) {
                            changed |= self.define(module, space, alias, entry);
                        }
                    } else {
                        changed |= !found;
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
        let expansion = self.expansion(id, call_mark);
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

    fn constant_text(&mut self, input: &[Token], call: &Call) -> Result<String, Error> {
        let fail = |at: u32, message| Err(Error { at, message });
        let Some(first) = input.first() else {
            return fail(call.at, "expected a string here");
        };
        if first.kind == Kind::Open(0) {
            return self.constant_text(&input[1..group_end(input, 0) - 1], call);
        }
        let mut path = Vec::new();
        let mut at = 0;
        let global = first.kind == Kind::Punct(b':');
        while let Some(token) = input.get(at) {
            match token.kind {
                Kind::Ident | Kind::RawIdent => path.push(Name {
                    text: token.symbol,
                    mark: token.mark,
                }),
                Kind::Punct(b':') => {}
                _ => break,
            }
            at += 1;
        }
        if path.is_empty() {
            let text = self.interner.text(first.symbol);
            return match first.kind {
                Kind::Str => unquote(text),
                Kind::Char => unquote(&format!("\"{}\"", text.trim_matches('\''))),
                Kind::Int | Kind::Float => Some(text.replace('_', "")),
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
        let found = match self.textual(global, &path, call.scope) {
            Ok(Some(id)) => Some(id),
            _ => match self.path(call.module, global, &path, Space::Macros) {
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
            None => {
                let output = self.apply(id, inner, first.start, input[at - 1].mark)?;
                self.constant_text(&output, call)
            }
            Some(word::CONCAT) => {
                let mut text = String::new();
                let mut at = 0;
                while at < inner.len() {
                    let end = comma(inner, at);
                    text += &self.constant_text(&inner[at..end], call)?;
                    at = end + 1;
                }
                Ok(text)
            }
            Some(word::ENV) => {
                let key = self.constant_text(&inner[..comma(inner, 0)], call)?;
                let krate = self.modules[call.module as usize].krate;
                match self.crates[krate as usize].env.get(&key) {
                    Some(value) => Ok(value.clone()),
                    None => fail(first.start, "this environment variable isn't set"),
                }
            }
            Some(_) => fail(first.start, "this macro can't be used as a string here yet"),
        }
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

    fn builtin(
        &mut self,
        builtin: Symbol,
        krate: CrateId,
        input: &[Token],
        call: &mut Call,
    ) -> Result<Vec<Token>, Error> {
        match builtin {
            word::CFG_SELECT => {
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
                        comma(input, body)
                    };
                    let chosen = input[at].symbol == word::UNDERSCORE
                        || self.holds(krate, &input[at..arrow])?;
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
                    at: call.at,
                    message: "no condition in this cfg_select holds",
                })
            }
            word::COMPILE_ERROR => {
                let text = self.constant_text(input, call)?;
                self.problem(call.at, text);
                Ok(Vec::new())
            }
            word::INCLUDE => {
                let path = self.constant_text(input, call)?;
                let path = call.place.file_dir.join(path);
                let Some(buffer) = self.open_file(&path, call.at) else {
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
            word::GLOBAL_ASM => Ok(Vec::new()),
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
    use super::*;
    use std::process::Command;
    use std::time::Instant;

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
            let tokens = &session.buffers[data.buffer as usize];
            if data.item.attrs.iter().any(|attr| {
                tokens[attr.tokens.start as usize..attr.tokens.end as usize]
                    .iter()
                    .any(|token| session.interner.text(token.symbol) == "automatically_derived")
            }) {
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
        });
    }
}
