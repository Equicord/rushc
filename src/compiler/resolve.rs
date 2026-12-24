use super::ast::*;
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
type ScopeId = u32;
type BufferId = u32;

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
    pub names: HashMap<(Space, Symbol), Entry>,
    importers: Vec<(ModuleId, Reach)>,
}

pub struct ItemData {
    pub item: Item,
    pub buffer: BufferId,
    pub module: ModuleId,
    pub scope: ScopeId,
}

struct MacroData {
    name: Symbol,
    krate: CrateId,
    buffer: BufferId,
    params: Option<Range>,
    body: Range,
    reach: Reach,
    builtin: Option<Symbol>,
    rules: Option<Rc<Macro>>,
}

pub struct Crate {
    pub name: Symbol,
    pub edition: u16,
    pub root: ModuleId,
    pub externs: HashMap<Symbol, CrateId>,
    cfg: Cfg,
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
struct Place {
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
}

struct Expansion {
    krate: CrateId,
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
    marks: Marks,
    files: Vec<File>,
    buffers: Vec<Rc<[Token]>>,
    expansions: Vec<Expansion>,
    pub crates: Vec<Crate>,
    pub modules: Vec<Module>,
    pub items: Vec<ItemData>,
    macros: Vec<MacroData>,
    scopes: Vec<Scope>,
    slots: Vec<Option<ScopeId>>,
    imports: Vec<Import>,
    calls: Vec<Call>,
    pub problems: Vec<Problem>,
    fallback: bool,
}

const DEPTH_LIMIT: u32 = 128;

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

    fn problem(&mut self, at: u32, message: impl Into<String>) {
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

    fn buffer(&mut self, tokens: Vec<Token>) -> BufferId {
        self.buffers.push(tokens.into());
        self.buffers.len() as u32 - 1
    }

    pub fn load(
        &mut self,
        name: &str,
        root: &FilePath,
        edition: u16,
        cfg: Cfg,
        externs: HashMap<Symbol, CrateId>,
    ) -> CrateId {
        let krate = self.crates.len() as CrateId;
        let name = self.interner.intern(name);
        let module = self.module(None, krate, name, None);
        self.crates.push(Crate {
            name,
            edition,
            root: module,
            externs,
            cfg,
            prelude: None,
            macro_prelude: HashMap::new(),
        });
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
        let base = if has(word::NO_CORE) {
            None
        } else if has(word::NO_STD) {
            Some((word::CORE, "core"))
        } else {
            Some((word::STD, "std"))
        };
        if let Some((base, _)) = base
            && let Some(&base) = self.crates[krate as usize].externs.get(&base)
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
            names: HashMap::new(),
            importers: Vec::new(),
        });
        self.modules.len() as ModuleId - 1
    }

    fn string(&self, token: Option<&Token>) -> Option<String> {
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

    fn collect(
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
                        let externs = &self.crates[krate as usize].externs;
                        externs.get(&target.text).copied()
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
                    let reach = if meta(word::MACRO_EXPORT).is_some() {
                        Reach::Public
                    } else {
                        Reach::Within(root)
                    };
                    let new = self.macros.len() as MacroId;
                    self.macros.push(MacroData {
                        name,
                        krate,
                        buffer,
                        params: None,
                        body: *body,
                        reach,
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
                        buffer,
                        params: *params,
                        body: *body,
                        reach,
                        builtin,
                        rules: None,
                    });
                    self.declare(module, Space::Macros, name, Res::Macro(new), reach);
                    continue;
                }
                ItemKind::Macro(call) => {
                    let call = Call {
                        path: call.path.segments.iter().map(|part| part.name).collect(),
                        global: call.path.global,
                        body: call.body,
                        buffer,
                        at,
                        module,
                        scope,
                        slot: self.slots.len(),
                        place: place.clone(),
                        depth,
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
                    for foreign in std::mem::take(inner) {
                        if self.metas(krate, &tokens, &foreign.attrs).is_none() {
                            continue;
                        }
                        let space = match foreign.kind {
                            ItemKind::Fn(_) | ItemKind::Static { .. } => Space::Values,
                            ItemKind::GlobalType { .. } => Space::Types,
                            _ => {
                                let at = tokens[foreign.at as usize].start;
                                self.problem(at, "this can't be in an extern block yet");
                                continue;
                            }
                        };
                        let id = self.items.len() as ItemId;
                        let reach = self.reach(module, &foreign.vis);
                        self.declare(module, space, foreign.name.text, Res::Item(id), reach);
                        self.items.push(ItemData {
                            item: foreign,
                            buffer,
                            module,
                            scope,
                        });
                    }
                    continue;
                }
                ItemKind::Impl(_) => {}
                ItemKind::Fn(_) | ItemKind::Static { .. } => {
                    self.declare(module, Space::Values, name, Res::Item(id), reach);
                }
                ItemKind::Const { .. } => {
                    if name != word::UNDERSCORE {
                        self.declare(module, Space::Values, name, Res::Item(id), reach);
                    }
                }
                ItemKind::GlobalType { .. } | ItemKind::Union(..) | ItemKind::TraitAlias(..) => {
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
                        if self.metas(krate, &tokens, &variant.attrs).is_none() {
                            continue;
                        }
                        let res = Res::Variant(id, index as u32);
                        for space in [Space::Types, Space::Values] {
                            self.declare(child, space, variant.name.text, res, reach);
                        }
                    }
                }
                ItemKind::Trait(_) => {
                    let child = self.module(Some(module), krate, name, Some(id));
                    self.declare(module, Space::Types, name, Res::Module(child), reach);
                }
            }
            self.items.push(ItemData {
                item,
                buffer,
                module,
                scope,
            });
        }
        scope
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

    fn textual(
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
            word::SELF => here(module),
            word::SUPER => {
                at = 0;
                here(module)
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

    fn lexical(&self, module: ModuleId, name: Symbol, space: Space) -> Result<Entry, Miss> {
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

    fn settle(&mut self) {
        loop {
            self.fallback = false;
            while self.step() {}
            self.fallback = true;
            if !self.step() {
                break;
            }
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

    fn expand(&mut self, call: Call, id: MacroId) {
        self.slots[call.slot] = Some(call.scope);
        if call.depth > DEPTH_LIMIT {
            self.problem(call.at, "this macro keeps expanding into itself");
            return;
        }
        let source = self.buffers[call.buffer as usize].clone();
        let input = &source[call.body.start as usize..call.body.end as usize];
        let krate = self.modules[call.module as usize].krate;
        let output = match self.macros[id as usize].builtin {
            Some(builtin) => self.builtin(builtin, krate, input, &call),
            None => self.rules(id).and_then(|rules| {
                let expansion = self.expansions.len() as u32;
                let data = &self.macros[id as usize];
                self.expansions.push(Expansion { krate: data.krate });
                let at = Token {
                    kind: Kind::Ident,
                    joint: false,
                    symbol: data.name,
                    start: call.at,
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
            }),
        };
        let parsed = output.and_then(|output| {
            let buffer = self.buffer(output);
            let tokens = self.buffers[buffer as usize].clone();
            Parser::new(&tokens)
                .file()
                .map(|(_, items)| (buffer, items))
        });
        match parsed {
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
        call: &Call,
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
                let text = self.string(input.first()).unwrap_or_default();
                self.problem(call.at, text);
                Ok(Vec::new())
            }
            word::INCLUDE => {
                let Some(path) = self.string(input.first()) else {
                    return Err(Error {
                        at: call.at,
                        message: "include needs a plain string for now",
                    });
                };
                match self.open_file(&call.place.file_dir.join(path), call.at) {
                    Some(buffer) => Ok(self.buffers[buffer as usize].to_vec()),
                    None => Ok(Vec::new()),
                }
            }
            word::GLOBAL_ASM => Ok(Vec::new()),
            _ => Err(Error {
                at: call.at,
                message: "this built in macro can't be used as an item",
            }),
        }
    }
}

fn comma(tokens: &[Token], mut at: usize) -> usize {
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

    fn cfg(session: &mut Session, extra: &[&str]) -> Cfg {
        let output = Command::new("rustc")
            .args(["--print", "cfg"])
            .env("RUSTC_BOOTSTRAP", "1")
            .output()
            .unwrap();
        String::from_utf8(output.stdout)
            .unwrap()
            .lines()
            .chain(extra.iter().copied())
            .map(|line| match line.split_once('=') {
                Some((key, value)) => {
                    let value = session.interner.intern(value.trim_matches('"'));
                    (session.interner.intern(key), Some(value))
                }
                None => (session.interner.intern(line), None),
            })
            .collect()
    }

    fn listing(session: &Session, krate: CrateId) -> HashMap<String, usize> {
        let mut found = HashMap::new();
        for data in &session.items {
            if session.modules[data.module as usize].krate != krate {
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
                ItemKind::GlobalType { .. } => "type",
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
            let mut externs = HashMap::new();
            for name in ["core", "alloc"] {
                let cfg = cfg(&mut session, &[]);
                let root = library.join(name).join("src/lib.rs");
                let start = Instant::now();
                let (items, modules) = (session.items.len(), session.modules.len());
                let krate = session.load(name, &root, 2024, cfg, externs.clone());
                externs.insert(session.interner.intern(name), krate);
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
                let Some(expanded) = std::env::var_os("RUSHC_EXPANDED") else {
                    continue;
                };
                let ours = listing(&session, krate);
                let expanded = PathBuf::from(expanded).join(name).with_extension("rs");
                let mut plain = externs.clone();
                plain.remove(&session.interner.intern(name));
                let cfg = self::cfg(&mut session, &[]);
                let krate = session.load(name, &expanded, 2024, cfg, plain);
                let problems = std::mem::take(&mut session.problems);
                for problem in problems.iter().take(10) {
                    println!(
                        "  expanded: {}: {}",
                        session.location(problem.at),
                        problem.message
                    );
                }
                let theirs = listing(&session, krate);
                let mut names: Vec<_> = ours.keys().chain(theirs.keys()).collect();
                names.sort();
                names.dedup();
                let total: usize = theirs.values().sum();
                let mut wrong = 0;
                for key in names {
                    let count = |list: &HashMap<String, usize>| list.get(key).copied().unwrap_or(0);
                    let (left, right) = (count(&ours), count(&theirs));
                    if left != right {
                        wrong += left.abs_diff(right);
                        println!("  differs {key}: ours {left}, rustc {right}");
                    }
                }
                println!("{name}: {total} items from rustc, {wrong} differences");
            }
        });
    }
}
