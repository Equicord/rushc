use super::ast::{self, Constness, Fields, ItemKind, Polarity};
use super::expand::Formatted;
use super::hir::*;
use super::lexer::{Error, Kind};
use super::parser::Parser;
use super::resolve::{
    BufferId, CrateId, ItemId, MacroId, Miss, ModuleId, Number, Res, ScopeId, Session, Site, Space,
    number, unescape,
};
use super::token::{Name, Symbol, Token, word};
use std::borrow::Cow;
use std::collections::HashMap;
use std::mem::{replace, take};
use std::rc::Rc;

#[derive(Clone)]
pub enum Rib {
    Local(Name, LocalId),
    Macro(MacroId),
    Module(ModuleId),
    Param(Name, u32, Space),
    Binder(Vec<Name>),
    Label(Name, ExprId),
    Closure,
}

#[derive(Clone)]
pub struct Text {
    pub tokens: Rc<[Token]>,
    pub buffer: Option<BufferId>,
    pub depth: u32,
}

#[derive(Clone, Copy)]
pub struct Builtin {
    pub name: Symbol,
    pub id: MacroId,
    pub span: Span,
}

pub struct Lower<'a> {
    pub session: &'a mut Session,
    owner: Option<ItemId>,
    pub krate: CrateId,
    base: ModuleId,
    pub module: ModuleId,
    pub scope: ScopeId,
    pub text: Text,
    pub tree: Tree,
    ribs: Vec<Rib>,
    loops: Vec<ExprId>,
    tries: Vec<ExprId>,
    bound: Vec<(Name, LocalId)>,
    known: Vec<(Name, LocalId)>,
    generics: Generics,
    in_params: bool,
    pub formats: HashMap<ExprId, Formatted>,
}

struct Piece<'s> {
    kind: PieceKind<'s>,
    text: Text,
    scope: ScopeId,
}

enum PieceKind<'s> {
    Stmt(Cow<'s, ast::Stmt>),
    Call(Cow<'s, ast::Stmt>, usize),
    Item(ScopeId),
}

fn bare(mut expr: &ast::Expr) -> &ast::Expr {
    while let ast::ExprKind::Attributed(_, inner) | ast::ExprKind::Paren(inner) = &*expr.kind {
        expr = inner;
    }
    expr
}

fn generics_of(item: &ast::Item) -> Option<&ast::Generics> {
    match &item.kind {
        ItemKind::Const { generics, .. }
        | ItemKind::TypeAlias { generics, .. }
        | ItemKind::Enum(generics, _)
        | ItemKind::Struct(generics, _)
        | ItemKind::Union(generics, _)
        | ItemKind::TraitAlias(generics, _) => Some(generics),
        ItemKind::Fn(data) => Some(&data.generics),
        ItemKind::Trait(data) => Some(&data.generics),
        ItemKind::Impl(data) => Some(&data.generics),
        _ => None,
    }
}

impl Session {
    pub fn signature(&mut self, id: ItemId) -> Signature {
        let item = self.items[id as usize].item.clone();
        let mut lower = Lower::new(self, id);
        let kind = lower.signature(&item);
        Signature {
            tree: lower.tree,
            generics: lower.generics,
            kind,
        }
    }

    pub fn body(&mut self, id: ItemId) -> Option<Rc<Body>> {
        if let Some(found) = self.bodies.get(&id) {
            return found.clone();
        }
        let before = (self.items.len(), self.assemblies.len());
        let made = self.lower_body(id).map(Rc::new);
        if before != (self.items.len(), self.assemblies.len()) {
            self.body_items.insert(id);
        }
        self.bodies.insert(id, made.clone());
        made
    }

    fn lower_body(&mut self, id: ItemId) -> Option<Body> {
        let item = self.items[id as usize].item.clone();
        let mut lower = Lower::new(self, id);
        let mut params = Vec::new();
        let value = match &item.kind {
            ItemKind::Const {
                value: Some(value), ..
            }
            | ItemKind::Static {
                value: Some(value), ..
            } => lower.expr(value),
            ItemKind::Fn(data) => {
                let body = data.body.as_ref()?;
                if let Some(receiver) = &data.receiver {
                    let span = lower.span(receiver.at);
                    let local = lower.local(receiver.name.text, receiver.mutable, span);
                    lower.ribs.push(Rib::Local(receiver.name, local));
                    params.push(lower.add_pat(PatKind::Bind(BindMode::Move, local, None), span));
                }
                for param in &data.params {
                    if !lower.keeps(&param.attrs) {
                        continue;
                    }
                    params.push(match &param.pat {
                        Some(pat) => lower.binding_pat(pat),
                        None => {
                            let span = lower.span(param.ty.at);
                            lower.add_pat(PatKind::Wild, span)
                        }
                    });
                }
                let block = lower.block_expr(body);
                let span = lower.span(body.at);
                match (data.is_async, data.is_gen) {
                    (false, false) => block,
                    (is_async, true) => {
                        let kind = BlockKind::Gen {
                            moves: true,
                            is_async,
                        };
                        lower.add(ExprKind::Coroutine(kind, block), span)
                    }
                    (true, false) => {
                        let kind = BlockKind::Async { moves: true };
                        lower.add(ExprKind::Coroutine(kind, block), span)
                    }
                }
            }
            _ => return None,
        };
        Some(Body {
            tree: lower.tree,
            params,
            value,
        })
    }

    pub fn assembly(&mut self, index: usize) -> Body {
        let data = &self.assemblies[index];
        let (module, scope, tokens) = (data.module, data.scope, data.tokens.clone());
        let mut lower = Lower::start(self, module, scope, tokens.clone(), None);
        let span = lower.span(0);
        let kind = lower
            .assembly(AsmKind::Global, &mut Parser::new(&tokens))
            .unwrap_or_else(|error| {
                lower.session.problem(error.at.max(span.at), error.message);
                ExprKind::Error
            });
        Body {
            value: lower.add(kind, span),
            tree: lower.tree,
            params: Vec::new(),
        }
    }

    pub fn is_trait(&self, res: Res) -> bool {
        let item = match res {
            Res::Module(module) => self.modules[module as usize].item,
            Res::Item(item) => Some(item),
            _ => None,
        };
        item.is_some_and(|item| {
            matches!(
                self.items[item as usize].item.kind,
                ItemKind::Trait(_) | ItemKind::TraitAlias(..)
            )
        })
    }
}

impl<'a> Lower<'a> {
    fn start(
        session: &'a mut Session,
        module: ModuleId,
        scope: ScopeId,
        tokens: Rc<[Token]>,
        buffer: Option<BufferId>,
    ) -> Self {
        let krate = session.modules[module as usize].krate;
        Lower {
            session,
            owner: None,
            krate,
            base: module,
            module,
            scope,
            text: Text {
                tokens,
                buffer,
                depth: 0,
            },
            tree: Tree::default(),
            ribs: Vec::new(),
            loops: Vec::new(),
            tries: Vec::new(),
            bound: Vec::new(),
            known: Vec::new(),
            generics: Generics::default(),
            in_params: false,
            formats: HashMap::new(),
        }
    }

    fn new(session: &'a mut Session, owner: ItemId) -> Self {
        let data = &session.items[owner as usize];
        let (module, scope, buffer, parent) = (data.module, data.scope, data.buffer, data.parent);
        let item = data.item.clone();
        let tokens = session.buffers[buffer as usize].clone();
        let mut lower = Lower::start(session, module, scope, tokens, Some(buffer));
        lower.owner = Some(owner);
        let mut next = 0;
        if let Some(parent) = parent {
            let data = &lower.session.items[parent as usize];
            let (outer, buffer) = (data.item.clone(), data.buffer);
            let tokens = lower.session.buffers[buffer as usize].clone();
            next = matches!(outer.kind, ItemKind::Trait(_)) as u32;
            if let Some(generics) = generics_of(&outer) {
                next = lower.declare_params(generics, &tokens, next);
            }
            lower.generics.parent = Some(parent);
        }
        if let ItemKind::Trait(_) | ItemKind::TraitAlias(..) = item.kind {
            next += 1;
            lower.generics.params.push(GenericParam {
                name: word::SELF_TYPE,
                kind: GenericKind::Type {
                    default: None,
                    synthetic: false,
                },
                span: Span::default(),
            });
        } else {
            lower.generics.first = next;
        }
        if let Some(generics) = generics_of(&item) {
            let tokens = lower.text.tokens.clone();
            lower.declare_params(generics, &tokens, next);
        }
        lower
    }

    fn declare_params(&mut self, generics: &ast::Generics, tokens: &[Token], mut next: u32) -> u32 {
        for param in &generics.params {
            if self
                .session
                .metas(self.krate, tokens, &param.attrs)
                .is_none()
            {
                continue;
            }
            let space = match param.kind {
                ast::GenericKind::Const(..) => Space::Values,
                _ => Space::Types,
            };
            self.ribs.push(Rib::Param(param.name, next, space));
            next += 1;
        }
        next
    }

    pub fn span(&self, at: u32) -> Span {
        let token = self.text.tokens.get(at as usize);
        token.map_or(Span::default(), |token| Span {
            at: token.start,
            mark: token.mark,
        })
    }

    pub fn add(&mut self, kind: ExprKind, span: Span) -> ExprId {
        self.tree.exprs.push(Expr { kind, span });
        self.tree.exprs.len() as ExprId - 1
    }

    pub fn add_pat(&mut self, kind: PatKind, span: Span) -> PatId {
        self.tree.pats.push(Pat { kind, span });
        self.tree.pats.len() as PatId - 1
    }

    pub fn add_type(&mut self, kind: TypeKind, span: Span) -> TypeId {
        self.tree.types.push(Type { kind, span });
        self.tree.types.len() as TypeId - 1
    }

    pub fn local(&mut self, name: Symbol, mutable: bool, span: Span) -> LocalId {
        self.tree.locals.push(Local {
            name,
            mutable,
            span,
        });
        self.tree.locals.len() as LocalId - 1
    }

    pub fn keeps(&mut self, attrs: &[ast::Attr]) -> bool {
        attrs.is_empty() || {
            let tokens = self.text.tokens.clone();
            self.session.metas(self.krate, &tokens, attrs).is_some()
        }
    }

    fn kept<'e>(&mut self, exprs: &'e [ast::Expr]) -> Vec<&'e ast::Expr> {
        let mut kept = Vec::with_capacity(exprs.len());
        for expr in exprs {
            match &*expr.kind {
                ast::ExprKind::Attributed(attrs, _) if !self.keeps(attrs) => {}
                _ => kept.push(expr),
            }
        }
        kept
    }

    fn exprs(&mut self, exprs: &[ast::Expr]) -> Vec<ExprId> {
        exprs
            .iter()
            .filter_map(|expr| self.optional_expr(expr))
            .collect()
    }

    fn optional_expr(&mut self, expr: &ast::Expr) -> Option<ExprId> {
        match &*expr.kind {
            ast::ExprKind::Attributed(attrs, _) if !self.keeps(attrs) => None,
            ast::ExprKind::Macro(call) => self
                .expand(call, |lower, builtin, parser| {
                    if let Some(builtin) = builtin {
                        return lower.builtin(builtin, parser).map(Some);
                    }
                    let expr = parser.whole_expr()?;
                    Ok(lower.optional_expr(&expr))
                })
                .unwrap_or_else(|| {
                    let span = self.span(expr.at);
                    Some(self.add(ExprKind::Error, span))
                }),
            _ => Some(self.expr(expr)),
        }
    }

    pub fn within<T>(
        &mut self,
        tokens: Vec<Token>,
        work: impl FnOnce(&mut Self, &mut Parser) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let tokens: Rc<[Token]> = tokens.into();
        let text = Text {
            tokens: tokens.clone(),
            buffer: None,
            depth: self.text.depth,
        };
        let outer = replace(&mut self.text, text);
        let result = work(self, &mut Parser::new(&tokens));
        self.text = outer;
        result
    }

    fn signature(&mut self, item: &ast::Item) -> SignatureKind {
        if let Some(generics) = generics_of(item) {
            self.own_generics(generics);
        }
        match &item.kind {
            ItemKind::Fn(data) => {
                self.in_params = true;
                let mut params = Vec::new();
                if let Some(receiver) = &data.receiver {
                    let span = self.span(receiver.at);
                    params.push(match (&receiver.ty, receiver.reference) {
                        (Some(ty), _) => self.ty(ty),
                        (None, None) => self.self_type(span),
                        (None, Some(lifetime)) => {
                            let lifetime = self.lifetime_or_infer(lifetime, span);
                            let inner = self.self_type(span);
                            let mutable = receiver.mutable;
                            let ty = self.add_type(TypeKind::Ref(lifetime, mutable, inner), span);
                            if receiver.pinned {
                                self.pinned(ty, span)
                            } else {
                                ty
                            }
                        }
                    });
                }
                for param in &data.params {
                    if self.keeps(&param.attrs) {
                        params.push(self.ty(&param.ty));
                    }
                }
                self.in_params = false;
                SignatureKind::Fn {
                    params,
                    output: data.output.as_ref().map(|output| self.ty(output)),
                    has_self: data.receiver.is_some(),
                    variadic: data.variadic,
                }
            }
            ItemKind::Static { ty, .. } => SignatureKind::Value(self.ty(ty)),
            ItemKind::Const { ty, .. } => SignatureKind::Value(match ty {
                Some(ty) => self.ty(ty),
                None => {
                    let span = self.span(item.at);
                    self.add_type(TypeKind::Infer, span)
                }
            }),
            ItemKind::TypeAlias { bounds, ty, .. } => {
                let bounds = self.bounds(bounds);
                SignatureKind::Alias(bounds, ty.as_ref().map(|ty| self.ty(ty)))
            }
            ItemKind::Struct(_, fields) => SignatureKind::Struct(self.fields(fields)),
            ItemKind::Union(_, fields) => SignatureKind::Union(self.fields(fields)),
            ItemKind::Enum(_, variants) => SignatureKind::Enum(
                variants
                    .iter()
                    .map(|variant| Variant {
                        name: variant.name.text,
                        fields: self.fields(&variant.fields),
                        value: variant.value.as_ref().map(|value| self.expr(value)),
                    })
                    .collect(),
            ),
            ItemKind::Trait(data) => SignatureKind::Trait(self.bounds(&data.bounds)),
            ItemKind::TraitAlias(_, bounds) => SignatureKind::Trait(self.bounds(bounds)),
            ItemKind::Impl(data) => {
                let of_trait = data
                    .of_trait
                    .as_ref()
                    .map(|path| self.path(path, Space::Types));
                SignatureKind::Impl(of_trait, self.ty(&data.ty))
            }
            _ => SignatureKind::None,
        }
    }

    fn fields(&mut self, fields: &Fields) -> Vec<Field> {
        let (list, named) = match fields {
            Fields::Unit => return Vec::new(),
            Fields::Tuple(list) => (list, false),
            Fields::Named(list) => (list, true),
        };
        let mut found = Vec::new();
        for field in list {
            if !self.keeps(&field.attrs) {
                continue;
            }
            let name = if named {
                field.name.text
            } else {
                self.session.interner.intern(&found.len().to_string())
            };
            found.push(Field {
                name,
                reach: self.session.reach(self.module, &field.vis),
                ty: self.ty(&field.ty),
                default: field.default.as_ref().map(|value| self.expr(value)),
            });
        }
        found
    }

    fn own_generics(&mut self, generics: &ast::Generics) {
        let mut index = self.generics.first + self.generics.params.len() as u32;
        for param in &generics.params {
            if !self.keeps(&param.attrs) {
                continue;
            }
            let span = self.span(param.span.start);
            let kind = match &param.kind {
                ast::GenericKind::Lifetime(bounds) => {
                    let bounds = self.outlives(bounds, span);
                    if !bounds.is_empty() {
                        let clause = Clause::Lifetime(Lifetime::Param(index), bounds);
                        self.generics.clauses.push(clause);
                    }
                    GenericKind::Lifetime
                }
                ast::GenericKind::Type(bounds, default) => {
                    if !bounds.is_empty() {
                        let ty = self.param_type(param.name.text, index, span);
                        let bounds = self.bounds(bounds);
                        self.generics.clauses.push(Clause::Type {
                            lifetimes: 0,
                            ty,
                            bounds,
                        });
                    }
                    GenericKind::Type {
                        default: default.as_ref().map(|ty| self.ty(ty)),
                        synthetic: false,
                    }
                }
                ast::GenericKind::Const(ty, default) => GenericKind::Const {
                    ty: self.ty(ty),
                    default: default.as_ref().map(|value| self.expr(value)),
                },
            };
            self.generics.params.push(GenericParam {
                name: param.name.text,
                kind,
                span,
            });
            index += 1;
        }
        for clause in &generics.clauses {
            let clause = match clause {
                ast::Clause::Lifetime(name, bounds) => {
                    let span = self.span(generics.clause_span.start);
                    Clause::Lifetime(self.lifetime(*name, span), self.outlives(bounds, span))
                }
                ast::Clause::Type(lifetimes, ty, bounds) => {
                    self.bind_lifetimes(lifetimes);
                    let clause = Clause::Type {
                        lifetimes: lifetimes.len() as u32,
                        ty: self.ty(ty),
                        bounds: self.bounds(bounds),
                    };
                    self.ribs.pop();
                    clause
                }
            };
            self.generics.clauses.push(clause);
        }
    }

    fn outlives(&mut self, bounds: &[ast::Bound], span: Span) -> Vec<Lifetime> {
        let mut found = Vec::new();
        for bound in bounds {
            match bound {
                ast::Bound::Lifetime(name) => found.push(self.lifetime(*name, span)),
                _ => self
                    .session
                    .problem(span.at, "a lifetime can only outlive other lifetimes"),
            }
        }
        found
    }

    fn bind_lifetimes(&mut self, lifetimes: &[ast::GenericParam]) {
        let names = lifetimes.iter().map(|param| param.name).collect();
        self.ribs.push(Rib::Binder(names));
    }

    fn param_type(&mut self, name: Symbol, index: u32, span: Span) -> TypeId {
        let path = Path {
            target: Target::Param(index),
            qself: None,
            segments: vec![Segment { name, args: None }],
            resolved: 1,
            span,
        };
        self.add_type(TypeKind::Path(path), span)
    }

    fn self_type(&mut self, span: Span) -> TypeId {
        let target = self.self_target().unwrap_or_else(|| {
            self.session.problem(span.at, "there is no Self here");
            Target::Error
        });
        let path = Path {
            target,
            qself: None,
            segments: vec![Segment {
                name: word::SELF_TYPE,
                args: None,
            }],
            resolved: 1,
            span,
        };
        self.add_type(TypeKind::Path(path), span)
    }

    fn self_target(&self) -> Option<Target> {
        let owner = self.owner?;
        let parent = self.session.items[owner as usize].parent;
        for item in [Some(owner), parent].into_iter().flatten() {
            match self.session.items[item as usize].item.kind {
                ItemKind::Trait(_) | ItemKind::TraitAlias(..) => return Some(Target::Param(0)),
                ItemKind::Impl(_)
                | ItemKind::Struct(..)
                | ItemKind::Enum(..)
                | ItemKind::Union(..) => return Some(Target::SelfType(item)),
                _ => {}
            }
        }
        None
    }

    fn lifetime(&mut self, name: Name, span: Span) -> Lifetime {
        if name.text == word::STATIC_LIFETIME {
            return Lifetime::Static;
        }
        if name.text == word::ANONYMOUS_LIFETIME {
            return Lifetime::Infer;
        }
        let mut depth = 0;
        for rib in self.ribs.iter().rev() {
            match rib {
                Rib::Binder(names) => {
                    if let Some(index) = names.iter().position(|other| other.text == name.text) {
                        return Lifetime::Bound(depth, index as u32);
                    }
                    depth += 1;
                }
                Rib::Param(other, index, _) if other.text == name.text => {
                    return Lifetime::Param(*index);
                }
                _ => {}
            }
        }
        let text = self.session.interner.text(name.text);
        let message = format!("no lifetime named {text} is declared here");
        self.session.problem(span.at, message);
        Lifetime::Infer
    }

    fn lifetime_or_infer(&mut self, name: Option<Name>, span: Span) -> Lifetime {
        name.map_or(Lifetime::Infer, |name| self.lifetime(name, span))
    }

    fn resolve(&self, global: bool, names: &[Name], space: Space) -> Result<(Target, usize), Miss> {
        let mut first = names[0];
        let single = names.len() == 1;
        if first.text == word::SELF_TYPE && !global {
            let target = self
                .self_target()
                .ok_or(Miss::Never("there is no Self here"))?;
            return Ok(match target {
                Target::SelfType(item) if single && space == Space::Values => {
                    (Target::SelfCtor(item), 1)
                }
                target => (target, 1),
            });
        }
        let first_space = if single { space } else { Space::Types };
        let is_root = matches!(first.text, word::CRATE | word::DOLLAR_CRATE | word::SUPER)
            || first.text == word::SELF && !single;
        let mut module = self.module;
        if !global && !is_root {
            let key = self.session.key(first);
            let mut found_in = None;
            for rib in self.ribs.iter().rev() {
                match *rib {
                    Rib::Local(name, local) if first_space == Space::Values => {
                        if name == first {
                            return Ok((Target::Local(local), 1));
                        }
                    }
                    Rib::Macro(id) if first.mark != 0 => {
                        let (parent, expansion) =
                            self.session.marks.parents[first.mark as usize - 1];
                        if self.session.expansions[expansion as usize].id == id {
                            first.mark = parent;
                        }
                    }
                    Rib::Module(block) => {
                        let names_here = &self.session.modules[block as usize].names;
                        if names_here.contains_key(&(first_space, key)) {
                            found_in = Some(block);
                            break;
                        }
                    }
                    Rib::Param(name, index, param_space)
                        if param_space == first_space
                            && name.text == first.text
                            && self.session.key(name) == key =>
                    {
                        return Ok((Target::Param(index), 1));
                    }
                    _ => {}
                }
            }
            module = found_in.unwrap_or(self.base);
        }
        let found = match self.session.partial(module, global, names, space) {
            Ok((Res::Module(id), _)) if self.session.modules[id as usize].item.is_none() => {
                Err(Miss::Never("this is a module"))
            }
            found => found,
        };
        match found {
            Ok((res, used)) => Ok((Target::Def(res), used)),
            Err(_)
                if (!single || space == Space::Types)
                    && !global
                    && (word::BOOL..=word::USIZE).contains(&first.text) =>
            {
                Ok((Target::Def(Res::Primitive(first.text)), 1))
            }
            Err(miss) => Err(miss),
        }
    }

    pub fn path(&mut self, path: &ast::Path, space: Space) -> Path {
        let span = self.span(path.at);
        let names: Vec<_> = path.segments.iter().map(|segment| segment.name).collect();
        let found = match &path.qself {
            Some(qself) if qself.trait_segments == 0 => Ok((Target::Qualified, 0)),
            Some(qself) => self.resolve(path.global, &names[..qself.trait_segments], Space::Types),
            None => self.resolve(path.global, &names, space),
        };
        let (target, resolved) = found.unwrap_or_else(|miss| {
            self.missing(&names, miss, span);
            (Target::Error, names.len())
        });
        Path {
            target,
            qself: path.qself.as_ref().map(|qself| self.ty(&qself.ty)),
            segments: path
                .segments
                .iter()
                .map(|segment| self.segment(segment))
                .collect(),
            resolved,
            span,
        }
    }

    fn missing(&mut self, names: &[Name], miss: Miss, span: Span) {
        let path: Vec<_> = names
            .iter()
            .map(|name| self.session.interner.text(name.text))
            .collect();
        let reason = match miss {
            Miss::Later => "nothing with this name is there",
            Miss::Never(reason) => reason,
        };
        let message = format!("{}: {reason}", path.join("::"));
        self.session.problem(span.at, message);
    }

    fn segment(&mut self, segment: &ast::Segment) -> Segment {
        Segment {
            name: segment.name.text,
            args: segment
                .args
                .as_ref()
                .map(|args| Box::new(self.args(args, segment.at))),
        }
    }

    fn args(&mut self, args: &ast::Args, at: u32) -> Args {
        let span = self.span(at);
        let mut found = Args::default();
        match args {
            ast::Args::Angle(args) => {
                for arg in args {
                    match arg {
                        ast::Arg::Lifetime(name) => {
                            let lifetime = self.lifetime(*name, span);
                            found.args.push(Arg::Lifetime(lifetime));
                        }
                        ast::Arg::Type(ty) => {
                            let arg = self.type_arg(ty);
                            found.args.push(arg);
                        }
                        ast::Arg::Const(value) => {
                            let value = self.constant_expr(value);
                            found.args.push(Arg::Const(value));
                        }
                        ast::Arg::Equals(segment, term) => {
                            let Segment { name, args } = self.segment(segment);
                            let kind = match term {
                                ast::Term::Type(ty) => match self.type_arg(ty) {
                                    Arg::Const(value) => ConstraintKind::Const(value),
                                    Arg::Type(ty) => ConstraintKind::Type(ty),
                                    Arg::Lifetime(_) => unreachable!(),
                                },
                                ast::Term::Const(value) => {
                                    ConstraintKind::Const(self.constant_expr(value))
                                }
                            };
                            found.constraints.push(Constraint { name, args, kind });
                        }
                        ast::Arg::Bound(segment, bounds) => {
                            let Segment { name, args } = self.segment(segment);
                            let kind = ConstraintKind::Bounds(self.bounds(bounds));
                            found.constraints.push(Constraint { name, args, kind });
                        }
                    }
                }
            }
            ast::Args::Paren(inputs, output) => {
                let inputs = inputs.iter().map(|ty| self.ty(ty)).collect();
                let output = match output {
                    Some(output) => self.ty(output),
                    None => self.add_type(TypeKind::Tuple(Vec::new()), span),
                };
                let inputs = self.add_type(TypeKind::Tuple(inputs), span);
                found.args.push(Arg::Type(inputs));
                found.constraints.push(Constraint {
                    name: word::OUTPUT,
                    args: None,
                    kind: ConstraintKind::Type(output),
                });
                found.parenthesized = true;
            }
            ast::Args::ReturnTypeNotation => self
                .session
                .problem(span.at, "naming a method's return type isn't supported yet"),
        }
        found
    }

    fn type_arg(&mut self, ty: &ast::Type) -> Arg {
        if let ast::TypeKind::Path(path) = &*ty.kind
            && path.qself.is_none()
            && path.segments.len() == 1
            && path.segments[0].args.is_none()
        {
            let names = [path.segments[0].name];
            if self.resolve(path.global, &names, Space::Types).is_err()
                && self.resolve(path.global, &names, Space::Values).is_ok()
            {
                let path = self.path(path, Space::Values);
                let span = path.span;
                return Arg::Const(self.add(ExprKind::Path(path), span));
            }
        }
        Arg::Type(self.ty(ty))
    }

    pub fn constant_expr(&mut self, value: &ast::Expr) -> ExprId {
        self.apart(|lower| lower.expr(value))
    }

    pub fn site(&self, at: u32) -> Site {
        Site {
            module: self.module,
            scope: self.scope,
            at,
        }
    }

    fn bounds(&mut self, bounds: &[ast::Bound]) -> Vec<Bound> {
        let mut found = Vec::new();
        for bound in bounds {
            found.push(match bound {
                ast::Bound::Lifetime(name) => {
                    Bound::Lifetime(self.lifetime(*name, Span::default()))
                }
                ast::Bound::Use(names) => Bound::Use(names.iter().map(|name| name.text).collect()),
                ast::Bound::Trait(bound) => {
                    self.bind_lifetimes(&bound.lifetimes);
                    let path = self.path(&bound.path, Space::Types);
                    self.ribs.pop();
                    if bound.is_async {
                        let message = "async trait bounds aren't supported yet";
                        self.session.problem(path.span.at, message);
                    }
                    Bound::Trait(TraitBound {
                        lifetimes: bound.lifetimes.len() as u32,
                        constness: bound.constness,
                        polarity: bound.polarity,
                        path,
                    })
                }
            });
        }
        found
    }

    fn dynamic(&mut self, mut bounds: Vec<Bound>) -> TypeKind {
        let mut lifetime = Lifetime::ObjectDefault;
        bounds.retain(|bound| match bound {
            Bound::Lifetime(found) => {
                lifetime = *found;
                false
            }
            _ => true,
        });
        TypeKind::Dyn(bounds, lifetime)
    }

    fn pinned(&mut self, ty: TypeId, span: Span) -> TypeId {
        let mut path = self.lang(word::PIN, None, span);
        path.segments[0].args = Some(Box::new(Args {
            args: vec![Arg::Type(ty)],
            ..Args::default()
        }));
        self.add_type(TypeKind::Path(path), span)
    }

    pub fn ty(&mut self, ty: &ast::Type) -> TypeId {
        let span = self.span(ty.at);
        let kind = match &*ty.kind {
            ast::TypeKind::Path(path) => {
                let path = self.path(path, Space::Types);
                match path.target {
                    Target::Def(res)
                        if path.qself.is_none()
                            && path.resolved == path.segments.len()
                            && self.session.is_trait(res) =>
                    {
                        if self.session.panic_edition(span.mark, self.krate) >= 2021 {
                            let message = "a trait used as a type needs dyn in front of it";
                            self.session.problem(span.at, message);
                        }
                        self.dynamic(vec![Bound::Trait(TraitBound {
                            lifetimes: 0,
                            constness: Constness::No,
                            polarity: Polarity::Positive,
                            path,
                        })])
                    }
                    _ => TypeKind::Path(path),
                }
            }
            ast::TypeKind::Ref(lifetime, mutable, inner) => TypeKind::Ref(
                self.lifetime_or_infer(*lifetime, span),
                *mutable,
                self.ty(inner),
            ),
            ast::TypeKind::PinRef(lifetime, mutable, inner) => {
                let lifetime = self.lifetime_or_infer(*lifetime, span);
                let inner = self.ty(inner);
                let ty = self.add_type(TypeKind::Ref(lifetime, *mutable, inner), span);
                return self.pinned(ty, span);
            }
            ast::TypeKind::Ptr(mutable, inner) => TypeKind::Ptr(*mutable, self.ty(inner)),
            ast::TypeKind::Slice(inner) => TypeKind::Slice(self.ty(inner)),
            ast::TypeKind::Array(inner, count) => {
                TypeKind::Array(self.ty(inner), self.constant_expr(count))
            }
            ast::TypeKind::Tuple(parts) => {
                TypeKind::Tuple(parts.iter().map(|part| self.ty(part)).collect())
            }
            ast::TypeKind::Fn(data) => {
                self.bind_lifetimes(&data.lifetimes);
                let kind = TypeKind::Fn(Box::new(FnPtr {
                    lifetimes: data.lifetimes.len() as u32,
                    is_unsafe: data.is_unsafe,
                    abi: data.abi,
                    params: data.params.iter().map(|param| self.ty(param)).collect(),
                    variadic: data.variadic,
                    output: data.output.as_ref().map(|output| self.ty(output)),
                }));
                self.ribs.pop();
                kind
            }
            ast::TypeKind::Impl(bounds) if self.in_params => {
                let bounds = self.bounds(bounds);
                let index = self.generics.first + self.generics.params.len() as u32;
                self.generics.params.push(GenericParam {
                    name: word::IMPL,
                    kind: GenericKind::Type {
                        default: None,
                        synthetic: true,
                    },
                    span,
                });
                let ty = self.param_type(word::IMPL, index, span);
                self.generics.clauses.push(Clause::Type {
                    lifetimes: 0,
                    ty,
                    bounds,
                });
                return ty;
            }
            ast::TypeKind::Impl(bounds) => TypeKind::Opaque(self.bounds(bounds)),
            ast::TypeKind::Dyn(bounds) => {
                let bounds = self.bounds(bounds);
                self.dynamic(bounds)
            }
            ast::TypeKind::Never => TypeKind::Never,
            ast::TypeKind::Infer => TypeKind::Infer,
            ast::TypeKind::SelfValue => {
                self.session.problem(span.at, "self isn't a type");
                TypeKind::Error
            }
            ast::TypeKind::UnsafeBinder(lifetimes, inner) => {
                self.bind_lifetimes(lifetimes);
                let inner = self.ty(inner);
                self.ribs.pop();
                TypeKind::UnsafeBinder(lifetimes.len() as u32, inner)
            }
            ast::TypeKind::Macro(call) => {
                let result = self.expand(call, |lower, builtin, parser| {
                    if builtin.is_some_and(|builtin| builtin.name == word::PATTERN_TYPE) {
                        let (ty, pat) = parser.pattern_type()?;
                        let ty = lower.ty(&ty);
                        let kind = match pat {
                            Some(pat) => TypeKind::Pattern(ty, lower.pat(&pat)),
                            None => TypeKind::NotNull(ty),
                        };
                        return Ok(lower.add_type(kind, span));
                    }
                    let ty = parser.ty()?;
                    parser.finish()?;
                    Ok(lower.ty(&ty))
                });
                match result {
                    Some(ty) => return ty,
                    None => TypeKind::Error,
                }
            }
        };
        self.add_type(kind, span)
    }

    pub fn binding_pat(&mut self, pat: &ast::Pat) -> PatId {
        let outer = take(&mut self.bound);
        let known = take(&mut self.known);
        let id = self.pat(pat);
        self.known = known;
        for (name, local) in replace(&mut self.bound, outer) {
            self.ribs.push(Rib::Local(name, local));
        }
        id
    }

    fn bind(&mut self, name: Name, mutable: bool, span: Span) -> LocalId {
        if self.bound.iter().any(|&(other, _)| other == name) {
            let text = self.session.interner.text(name.text);
            let message = format!("{text} is bound more than once in this pattern");
            self.session.problem(span.at, message);
        }
        let known = self.known.iter().find(|&&(other, _)| other == name);
        let local = match known {
            Some(&(_, local)) => local,
            None => self.local(name.text, mutable, span),
        };
        self.bound.push((name, local));
        local
    }

    fn is_constant(&self, res: Res) -> bool {
        match res {
            Res::Item(item) => matches!(
                self.session.items[item as usize].item.kind,
                ItemKind::Const { .. } | ItemKind::Static { .. }
            ),
            Res::Ctor(item) => matches!(
                self.session.items[item as usize].item.kind,
                ItemKind::Struct(_, Fields::Unit)
            ),
            Res::Variant(item, index) => match &self.session.items[item as usize].item.kind {
                ItemKind::Enum(_, variants) => {
                    matches!(variants[index as usize].fields, Fields::Unit)
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn pats(&mut self, pats: &[ast::Pat]) -> (Vec<PatId>, Option<usize>) {
        let mut rest = None;
        let mut found = Vec::new();
        for pat in pats {
            if !matches!(*pat.kind, ast::PatKind::Rest) {
                found.push(self.pat(pat));
            } else if rest.replace(found.len()).is_some() {
                let span = self.span(pat.at);
                self.session
                    .problem(span.at, "only one .. can be in this pattern");
            }
        }
        (found, rest)
    }

    pub fn pat(&mut self, pat: &ast::Pat) -> PatId {
        let span = self.span(pat.at);
        let kind = match &*pat.kind {
            ast::PatKind::Wild => PatKind::Wild,
            ast::PatKind::Rest => PatKind::Rest,
            ast::PatKind::Never => PatKind::Never,
            ast::PatKind::Bind {
                by_ref,
                mutable,
                ref_mutable,
                name,
                sub,
            } => {
                if !by_ref
                    && !mutable
                    && sub.is_none()
                    && let Ok((target @ Target::Def(res), _)) =
                        self.resolve(false, &[*name], Space::Values)
                    && self.is_constant(res)
                {
                    PatKind::Path(Path {
                        target,
                        qself: None,
                        segments: vec![Segment {
                            name: name.text,
                            args: None,
                        }],
                        resolved: 1,
                        span,
                    })
                } else {
                    let mode = match (by_ref, ref_mutable) {
                        (false, _) => BindMode::Move,
                        (true, false) => BindMode::Ref,
                        (true, true) => BindMode::RefMut,
                    };
                    let local = self.bind(*name, *mutable, span);
                    PatKind::Bind(mode, local, sub.as_ref().map(|sub| self.pat(sub)))
                }
            }
            ast::PatKind::Expr(value) => match &*bare(value).kind {
                ast::ExprKind::Path(path) => PatKind::Path(self.path(path, Space::Values)),
                ast::ExprKind::Lit(..)
                | ast::ExprKind::Unary(ast::Unary::Neg, _)
                | ast::ExprKind::Block(_, BlockKind::Const, _)
                | ast::ExprKind::Macro(_) => PatKind::Value(self.expr(value)),
                _ => {
                    self.session
                        .problem(span.at, "this can't be used as a pattern");
                    PatKind::Error
                }
            },
            ast::PatKind::Range(start, end, inclusive) => PatKind::Range(
                start.as_ref().map(|start| self.expr(start)),
                end.as_ref().map(|end| self.expr(end)),
                *inclusive,
            ),
            ast::PatKind::Path(path) => PatKind::Path(self.path(path, Space::Values)),
            ast::PatKind::TupleStruct(path, pats) => {
                let path = self.path(path, Space::Values);
                let (pats, rest) = self.pats(pats);
                PatKind::TupleStruct(path, pats, rest)
            }
            ast::PatKind::Struct(path, fields, rest) => {
                let path = self.path(path, Space::Types);
                let mut found = Vec::new();
                for field in fields {
                    if self.keeps(&field.attrs) {
                        found.push((field.name.text, self.pat(&field.pat)));
                    }
                }
                PatKind::Struct(path, found, *rest)
            }
            ast::PatKind::Tuple(pats) => {
                let (pats, rest) = self.pats(pats);
                PatKind::Tuple(pats, rest)
            }
            ast::PatKind::Slice(pats) => {
                let (mut before, mut middle, mut after) = (Vec::new(), None, Vec::new());
                for pat in pats {
                    let is_rest = match &*pat.kind {
                        ast::PatKind::Rest => true,
                        ast::PatKind::Bind { sub: Some(sub), .. } => {
                            matches!(*sub.kind, ast::PatKind::Rest)
                        }
                        _ => false,
                    };
                    let id = self.pat(pat);
                    if is_rest {
                        if middle.replace(id).is_some() {
                            self.session
                                .problem(span.at, "only one .. can be in this pattern");
                        }
                    } else if middle.is_none() {
                        before.push(id);
                    } else {
                        after.push(id);
                    }
                }
                PatKind::Slice(before, middle, after)
            }
            ast::PatKind::Ref(mutable, inner) => PatKind::Ref(*mutable, self.pat(inner)),
            ast::PatKind::Box(inner) => PatKind::Box(self.pat(inner)),
            ast::PatKind::Deref(inner) => PatKind::Deref(self.pat(inner)),
            ast::PatKind::Or(options) => {
                let start = self.bound.len();
                let known = self.known.len();
                let mut found = vec![self.pat(&options[0])];
                let first = self.bound.split_off(start);
                self.known.extend(&first);
                for option in &options[1..] {
                    found.push(self.pat(option));
                    let names = self.bound.split_off(start);
                    let same = names.len() == first.len()
                        && names
                            .iter()
                            .all(|(name, _)| first.iter().any(|(other, _)| other == name));
                    if !same {
                        let span = self.span(option.at);
                        let message = "every side of this | has to bind the same names";
                        self.session.problem(span.at, message);
                    }
                }
                self.known.truncate(known);
                self.bound.extend(first);
                PatKind::Or(found)
            }
            ast::PatKind::Guard(inner, guard) => {
                let inner = self.pat(inner);
                let ribs = self.ribs.len();
                for &(name, local) in &self.bound {
                    self.ribs.push(Rib::Local(name, local));
                }
                let guard = self.condition(guard);
                self.ribs.truncate(ribs);
                PatKind::Guard(inner, guard)
            }
            ast::PatKind::Macro(call) => {
                let result = self.expand(call, |lower, builtin, parser| {
                    if let Some(builtin) = builtin {
                        let value = lower.builtin(builtin, parser)?;
                        return Ok(lower.add_pat(PatKind::Value(value), span));
                    }
                    let pat = parser.pat()?;
                    parser.finish()?;
                    Ok(lower.pat(&pat))
                });
                match result {
                    Some(pat) => return pat,
                    None => PatKind::Error,
                }
            }
        };
        self.add_pat(kind, span)
    }

    pub fn lang(&mut self, name: Symbol, member: Option<Symbol>, span: Span) -> Path {
        let target = match self.session.lang.get(&name) {
            Some(&res) => Target::Def(res),
            None => {
                let text = self.session.interner.text(name);
                let message = format!("the language item {text} isn't defined");
                self.session.problem(span.at, message);
                Target::Error
            }
        };
        Path {
            target,
            qself: None,
            segments: [Some(name), member]
                .into_iter()
                .flatten()
                .map(|name| Segment { name, args: None })
                .collect(),
            resolved: 1,
            span,
        }
    }

    pub fn call(
        &mut self,
        lang: Symbol,
        member: Option<Symbol>,
        args: Vec<ExprId>,
        span: Span,
    ) -> ExprId {
        let path = self.lang(lang, member, span);
        let callee = self.add(ExprKind::Path(path), span);
        self.add(ExprKind::Call(callee, args), span)
    }

    pub fn local_expr(&mut self, local: LocalId, span: Span) -> ExprId {
        let path = Path {
            target: Target::Local(local),
            qself: None,
            segments: vec![Segment {
                name: self.tree.locals[local as usize].name,
                args: None,
            }],
            resolved: 1,
            span,
        };
        self.add(ExprKind::Path(path), span)
    }

    pub fn bind_pat(&mut self, local: LocalId, span: Span) -> PatId {
        self.add_pat(PatKind::Bind(BindMode::Move, local, None), span)
    }

    pub fn literal(&mut self, kind: Kind, symbol: Symbol, span: Span) -> Lit {
        let text = self.session.interner.text(symbol);
        let found = match kind {
            Kind::Ident => Some(Lit::Bool(symbol == word::TRUE)),
            Kind::Int | Kind::Float => number(text).map(|(value, suffix)| {
                let suffix = self.session.interner.intern(&suffix);
                match value {
                    Number::Int(value) => Lit::Int(value, suffix),
                    Number::Float(digits) => {
                        Lit::Float(self.session.interner.intern(&digits), suffix)
                    }
                }
            }),
            Kind::Str => unescape(text)
                .and_then(|bytes| String::from_utf8(bytes).ok())
                .map(|text| Lit::Str(self.session.interner.intern(&text))),
            Kind::ByteStr => unescape(text).map(|bytes| Lit::Bytes(bytes.into())),
            Kind::CStr => unescape(text).map(|bytes| Lit::CStr(bytes.into())),
            Kind::Char => unescape(text)
                .and_then(|bytes| String::from_utf8(bytes).ok()?.chars().next())
                .map(Lit::Char),
            Kind::Byte => unescape(text)
                .and_then(|bytes| bytes.first().copied())
                .map(Lit::Byte),
            _ => None,
        };
        found.unwrap_or_else(|| {
            self.session.problem(span.at, "this literal isn't valid");
            Lit::Bool(false)
        })
    }

    pub fn block_expr(&mut self, block: &ast::Block) -> ExprId {
        let span = self.span(block.at);
        let block = self.block(&block.stmts, false, false);
        self.add(ExprKind::Block(block), span)
    }

    pub fn apart<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
        let ribs = self.ribs.len();
        self.ribs.push(Rib::Closure);
        let loops = take(&mut self.loops);
        let tries = take(&mut self.tries);
        let result = work(self);
        self.loops = loops;
        self.tries = tries;
        self.ribs.truncate(ribs);
        result
    }

    fn looped(
        &mut self,
        label: Option<Name>,
        source: LoopSource,
        span: Span,
        work: impl FnOnce(&mut Self, ExprId) -> ExprId,
    ) -> ExprId {
        let id = self.add(ExprKind::Error, span);
        let ribs = self.ribs.len();
        if let Some(label) = label {
            self.ribs.push(Rib::Label(label, id));
        }
        self.loops.push(id);
        let body = work(self, id);
        self.loops.pop();
        self.ribs.truncate(ribs);
        self.tree.exprs[id as usize].kind = ExprKind::Loop(body, source);
        id
    }

    fn jump(&mut self, label: Option<Name>, span: Span) -> Option<ExprId> {
        let Some(mut label) = label else {
            let target = self.loops.last().copied();
            if target.is_none() {
                self.session
                    .problem(span.at, "there is no loop around this");
            }
            return target;
        };
        for rib in self.ribs.iter().rev() {
            match *rib {
                Rib::Label(name, id) if name == label => return Some(id),
                Rib::Macro(id) if label.mark != 0 => {
                    let (parent, expansion) = self.session.marks.parents[label.mark as usize - 1];
                    if self.session.expansions[expansion as usize].id == id {
                        label.mark = parent;
                    }
                }
                Rib::Closure => break,
                _ => {}
            }
        }
        let text = self.session.interner.text(label.text);
        let message = format!("nothing around this is labelled {text}");
        self.session.problem(span.at, message);
        None
    }

    fn leave(&mut self, wrapper: Symbol, value: ExprId, span: Span) -> ExprKind {
        match self.tries.last() {
            Some(&target) => {
                let wrapper = if wrapper == word::FROM_RESIDUAL {
                    word::INTO_TRY_TYPE
                } else {
                    wrapper
                };
                let value = self.call(wrapper, None, vec![value], span);
                ExprKind::Break(target, Some(value))
            }
            None => ExprKind::Return(Some(self.call(wrapper, None, vec![value], span))),
        }
    }

    pub fn condition(&mut self, expr: &ast::Expr) -> ExprId {
        let span = self.span(expr.at);
        let kind = match &*expr.kind {
            ast::ExprKind::Let(pat, value) => {
                let value = self.expr(value);
                ExprKind::Let(self.binding_pat(pat), value)
            }
            ast::ExprKind::Binary(Binary::And, left, right) => {
                ExprKind::Binary(Binary::And, self.condition(left), self.condition(right))
            }
            _ => return self.expr(expr),
        };
        self.add(kind, span)
    }

    pub fn expr(&mut self, expr: &ast::Expr) -> ExprId {
        let span = self.span(expr.at);
        let kind = match &*expr.kind {
            ast::ExprKind::Lit(kind, symbol) => ExprKind::Lit(self.literal(*kind, *symbol, span)),
            ast::ExprKind::Path(path) => ExprKind::Path(self.path(path, Space::Values)),
            ast::ExprKind::Unary(op, value) => ExprKind::Unary(*op, self.expr(value)),
            ast::ExprKind::Binary(op, left, right) => {
                ExprKind::Binary(*op, self.expr(left), self.expr(right))
            }
            ast::ExprKind::Assign(place, value) => return self.assign(place, value, span),
            ast::ExprKind::AssignOp(op, place, value) => {
                ExprKind::AssignOp(*op, self.expr(place), self.expr(value))
            }
            ast::ExprKind::Cast(value, ty) => ExprKind::Cast(self.expr(value), self.ty(ty)),
            ast::ExprKind::Call(callee, args) => {
                let callee = self.expr(callee);
                let args = self.exprs(args);
                let mut places = Vec::new();
                if let ExprKind::Path(path) = &self.tree.exprs[callee as usize].kind
                    && let Target::Def(Res::Item(item)) = path.target
                    && path.qself.is_none()
                    && path.segments.last().unwrap().args.is_none()
                {
                    let data = &self.session.items[item as usize];
                    let tokens = &self.session.buffers[data.buffer as usize];
                    let text = |at: u32| self.session.interner.text(tokens[at as usize].symbol);
                    if let Some(meta) = data
                        .metas
                        .iter()
                        .find(|meta| text(meta.start) == "rustc_legacy_const_generics")
                    {
                        places.extend(
                            (meta.start..meta.end).filter_map(|at| text(at).parse::<usize>().ok()),
                        );
                    }
                }
                let (consts, args): (Vec<_>, Vec<_>) = args
                    .into_iter()
                    .enumerate()
                    .partition(|(index, _)| places.contains(index));
                if !consts.is_empty()
                    && let ExprKind::Path(path) = &mut self.tree.exprs[callee as usize].kind
                {
                    path.segments.last_mut().unwrap().args = Some(Box::new(Args {
                        args: consts.into_iter().map(|(_, arg)| Arg::Const(arg)).collect(),
                        ..Args::default()
                    }));
                }
                ExprKind::Call(callee, args.into_iter().map(|(_, arg)| arg).collect())
            }
            ast::ExprKind::MethodCall(receiver, segment, args) => {
                ExprKind::Method(self.expr(receiver), self.segment(segment), self.exprs(args))
            }
            ast::ExprKind::Field(value, name) => {
                let mut value = self.expr(value);
                let text = self.session.interner.text(name.text);
                if !text.contains('.') {
                    ExprKind::Field(value, name.text)
                } else {
                    let parts: Vec<_> = text.split('.').map(String::from).collect();
                    for part in parts.iter().filter(|part| !part.is_empty()) {
                        let name = self.session.interner.intern(part);
                        value = self.add(ExprKind::Field(value, name), span);
                    }
                    return value;
                }
            }
            ast::ExprKind::Index(value, index) => {
                ExprKind::Index(self.expr(value), self.expr(index))
            }
            ast::ExprKind::Range(start, end, inclusive) => {
                let start = start.as_ref().map(|start| self.expr(start));
                let end = end.as_ref().map(|end| self.expr(end));
                let (name, fields) = match (start, end, inclusive) {
                    (Some(start), Some(end), true) => {
                        return self.call(word::RANGE_INCLUSIVE_NEW, None, vec![start, end], span);
                    }
                    (Some(start), Some(end), false) => {
                        (word::RANGE, vec![(word::START, start), (word::END, end)])
                    }
                    (Some(start), None, _) => (word::RANGE_FROM, vec![(word::START, start)]),
                    (None, Some(end), false) => (word::RANGE_TO, vec![(word::END, end)]),
                    (None, Some(end), true) => (word::RANGE_TO_INCLUSIVE, vec![(word::END, end)]),
                    (None, None, _) => (word::RANGE_FULL, Vec::new()),
                };
                if end.is_none() && *inclusive {
                    self.session.problem(span.at, "..= needs an end");
                }
                ExprKind::Struct(self.lang(name, None, span), fields, Rest::None)
            }
            ast::ExprKind::Ref(mutable, value) => ExprKind::Ref(*mutable, self.expr(value)),
            ast::ExprKind::RawRef(mutable, value) => ExprKind::RawRef(*mutable, self.expr(value)),
            ast::ExprKind::PinRef(..) => {
                self.session
                    .problem(span.at, "&pin expressions aren't supported yet");
                ExprKind::Error
            }
            ast::ExprKind::Paren(inner) => {
                let id = self.expr(inner);
                let inner = &mut self.tree.exprs[id as usize].span;
                if inner.mark == span.mark {
                    *inner = span;
                }
                return id;
            }
            ast::ExprKind::Attributed(_, inner) => return self.expr(inner),
            ast::ExprKind::Tuple(parts) => ExprKind::Tuple(self.exprs(parts)),
            ast::ExprKind::Array(parts) => ExprKind::Array(self.exprs(parts)),
            ast::ExprKind::Repeat(value, count) => {
                ExprKind::Repeat(self.expr(value), self.constant_expr(count))
            }
            ast::ExprKind::Struct(path, fields, rest) => {
                let path = self.path(path, Space::Types);
                let mut found = Vec::new();
                for field in fields {
                    if !self.keeps(&field.attrs) {
                        continue;
                    }
                    let value = match &field.value {
                        Some(value) => self.expr(value),
                        None => self.name_expr(field.name, span),
                    };
                    found.push((field.name.text, value));
                }
                let rest = match rest {
                    ast::Rest::None => Rest::None,
                    ast::Rest::Defaults => Rest::Defaults,
                    ast::Rest::Base(base) => Rest::Base(self.expr(base)),
                };
                ExprKind::Struct(path, found, rest)
            }
            ast::ExprKind::Block(label, kind, block) => match kind {
                BlockKind::Plain | BlockKind::Unsafe => {
                    let id = self.add(ExprKind::Error, span);
                    let ribs = self.ribs.len();
                    if let Some(label) = label {
                        self.ribs.push(Rib::Label(*label, id));
                    }
                    let is_unsafe = *kind == BlockKind::Unsafe;
                    let block = self.block(&block.stmts, is_unsafe, label.is_some());
                    self.ribs.truncate(ribs);
                    self.tree.exprs[id as usize].kind = ExprKind::Block(block);
                    return id;
                }
                BlockKind::Const => ExprKind::Const(self.apart(|lower| lower.block_expr(block))),
                BlockKind::Async { .. } | BlockKind::Gen { .. } => {
                    ExprKind::Coroutine(*kind, self.apart(|lower| lower.block_expr(block)))
                }
                BlockKind::Try => {
                    let id = self.add(ExprKind::Error, span);
                    self.tries.push(id);
                    let mut block = self.block(&block.stmts, false, true);
                    self.tries.pop();
                    let tail = match block.tail {
                        Some(tail) => tail,
                        None => self.add(ExprKind::Tuple(Vec::new()), span),
                    };
                    block.tail = Some(self.call(word::FROM_OUTPUT, None, vec![tail], span));
                    self.tree.exprs[id as usize].kind = ExprKind::Block(block);
                    return id;
                }
            },
            ast::ExprKind::If(condition, then, otherwise) => {
                let ribs = self.ribs.len();
                let condition = self.condition(condition);
                let then = self.block_expr(then);
                self.ribs.truncate(ribs);
                let otherwise = otherwise.as_ref().map(|otherwise| self.expr(otherwise));
                ExprKind::If(condition, then, otherwise)
            }
            ast::ExprKind::Let(..) => {
                let message = "let can only be used in the condition of if, while or a match arm";
                self.session.problem(span.at, message);
                ExprKind::Error
            }
            ast::ExprKind::While(label, condition, body) => {
                return self.looped(*label, LoopSource::While, span, |lower, id| {
                    let condition = lower.condition(condition);
                    let then = lower.block_expr(body);
                    let stop = lower.add(ExprKind::Break(id, None), span);
                    lower.add(ExprKind::If(condition, then, Some(stop)), span)
                });
            }
            ast::ExprKind::Loop(label, body) => {
                return self.looped(*label, LoopSource::Loop, span, |lower, _| {
                    lower.block_expr(body)
                });
            }
            ast::ExprKind::For(label, pat, iter, body) => {
                let iter = self.expr(iter);
                let iter = self.call(word::INTO_ITER, None, vec![iter], span);
                let local = self.local(word::INTO_ITER, true, span);
                let body = self.looped(*label, LoopSource::For, span, |lower, id| {
                    let place = lower.local_expr(local, span);
                    let place = lower.add(ExprKind::Ref(true, place), span);
                    let next = lower.call(word::NEXT, None, vec![place], span);
                    let none = PatKind::Path(lower.lang(word::NONE, None, span));
                    let done = Arm {
                        pat: lower.add_pat(none, span),
                        guard: None,
                        body: Some(lower.add(ExprKind::Break(id, None), span)),
                    };
                    let some = lower.lang(word::SOME, None, span);
                    let pat = lower.binding_pat(pat);
                    let more = Arm {
                        pat: lower.add_pat(PatKind::TupleStruct(some, vec![pat], None), span),
                        guard: None,
                        body: Some(lower.block_expr(body)),
                    };
                    lower.add(
                        ExprKind::Match(next, vec![done, more], MatchSource::For),
                        span,
                    )
                });
                let arm = Arm {
                    pat: self.bind_pat(local, span),
                    guard: None,
                    body: Some(body),
                };
                ExprKind::Match(iter, vec![arm], MatchSource::For)
            }
            ast::ExprKind::Match(value, arms) => {
                let value = self.expr(value);
                let mut found = Vec::new();
                for arm in arms {
                    if !self.keeps(&arm.attrs) {
                        continue;
                    }
                    let ribs = self.ribs.len();
                    found.push(Arm {
                        pat: self.binding_pat(&arm.pat),
                        guard: arm.guard.as_ref().map(|guard| self.condition(guard)),
                        body: arm.body.as_ref().map(|body| self.expr(body)),
                    });
                    self.ribs.truncate(ribs);
                }
                ExprKind::Match(value, found, MatchSource::Match)
            }
            ast::ExprKind::Closure(closure) => {
                let closure = self.apart(|lower| {
                    lower.bind_lifetimes(&closure.lifetimes);
                    let mut params = Vec::new();
                    for (attrs, pat, ty) in &closure.params {
                        if lower.keeps(attrs) {
                            let ty = ty.as_ref().map(|ty| lower.ty(ty));
                            params.push((lower.binding_pat(pat), ty));
                        }
                    }
                    Closure {
                        lifetimes: closure.lifetimes.len() as u32,
                        is_static: closure.is_static,
                        is_async: closure.is_async,
                        is_gen: closure.is_gen,
                        moves: closure.moves,
                        params,
                        output: closure.output.as_ref().map(|output| lower.ty(output)),
                        body: lower.expr(&closure.body),
                    }
                });
                ExprKind::Closure(Box::new(closure))
            }
            ast::ExprKind::Return(value) => {
                ExprKind::Return(value.as_ref().map(|value| self.expr(value)))
            }
            ast::ExprKind::Break(label, value) => {
                let value = value.as_ref().map(|value| self.expr(value));
                match self.jump(*label, span) {
                    Some(target) => ExprKind::Break(target, value),
                    None => ExprKind::Error,
                }
            }
            ast::ExprKind::Continue(label) => match self.jump(*label, span) {
                Some(target) => ExprKind::Continue(target),
                None => ExprKind::Error,
            },
            ast::ExprKind::Yield(value) => {
                ExprKind::Yield(value.as_ref().map(|value| self.expr(value)))
            }
            ast::ExprKind::Yeet(value) => {
                let value = match value {
                    Some(value) => self.expr(value),
                    None => self.add(ExprKind::Tuple(Vec::new()), span),
                };
                self.leave(word::FROM_YEET, value, span)
            }
            ast::ExprKind::Become(value) => ExprKind::Become(self.expr(value)),
            ast::ExprKind::Try(value) => {
                let value = self.expr(value);
                let value = self.call(word::BRANCH, None, vec![value], span);
                let arms = [word::CONTINUE_VARIANT, word::BREAK_VARIANT].map(|variant| {
                    let local = self.local(variant, false, span);
                    let inner = self.bind_pat(local, span);
                    let path = self.lang(variant, None, span);
                    let pat = self.add_pat(PatKind::TupleStruct(path, vec![inner], None), span);
                    let mut body = self.local_expr(local, span);
                    if variant == word::BREAK_VARIANT {
                        let kind = self.leave(word::FROM_RESIDUAL, body, span);
                        body = self.add(kind, span);
                    }
                    Arm {
                        pat,
                        guard: None,
                        body: Some(body),
                    }
                });
                ExprKind::Match(value, arms.into(), MatchSource::Try)
            }
            ast::ExprKind::Await(value) => ExprKind::Await(self.expr(value)),
            ast::ExprKind::Use(value) => ExprKind::Use(self.expr(value)),
            ast::ExprKind::Underscore => ExprKind::Infer,
            ast::ExprKind::Macro(_) => match self.optional_expr(expr) {
                Some(id) => return id,
                None => {
                    let message = "an expression can't be left out here";
                    self.session.problem(span.at, message);
                    ExprKind::Error
                }
            },
            ast::ExprKind::Builtin(name, body) => {
                let range = body.start as usize..body.end as usize;
                let tokens = self.text.tokens[range].to_vec();
                let name = *name;
                let result = self.within(tokens, |lower, parser| lower.special(name, parser, span));
                result.unwrap_or_else(|error| {
                    self.session.problem(error.at.max(span.at), error.message);
                    ExprKind::Error
                })
            }
        };
        self.add(kind, span)
    }

    pub fn name_expr(&mut self, name: Name, span: Span) -> ExprId {
        let target = match self.resolve(false, &[name], Space::Values) {
            Ok((target, _)) => target,
            Err(miss) => {
                self.missing(&[name], miss, span);
                Target::Error
            }
        };
        let path = Path {
            target,
            qself: None,
            segments: vec![Segment {
                name: name.text,
                args: None,
            }],
            resolved: 1,
            span,
        };
        self.add(ExprKind::Path(path), span)
    }

    fn is_pattern(&self, path: &ast::Path, unit: bool) -> bool {
        let names: Vec<_> = path.segments.iter().map(|segment| segment.name).collect();
        path.qself.is_none()
            && match self.resolve(path.global, &names, Space::Values) {
                Ok((Target::Def(res @ (Res::Ctor(_) | Res::Variant(..))), _)) => {
                    self.is_constant(res) == unit
                }
                Ok((Target::SelfCtor(_), _)) => !unit,
                _ => false,
            }
    }

    fn assign(&mut self, place: &ast::Expr, value: &ast::Expr, span: Span) -> ExprId {
        let destructures = match &*bare(place).kind {
            ast::ExprKind::Tuple(_)
            | ast::ExprKind::Array(_)
            | ast::ExprKind::Struct(..)
            | ast::ExprKind::Underscore => true,
            ast::ExprKind::Path(path) => self.is_pattern(path, true),
            ast::ExprKind::Call(callee, _) => match &*callee.kind {
                ast::ExprKind::Path(path) => self.is_pattern(path, false),
                _ => false,
            },
            _ => false,
        };
        if !destructures {
            let place = self.expr(place);
            let value = self.expr(value);
            return self.add(ExprKind::Assign(place, value), span);
        }
        let value = self.expr(value);
        let mut stmts = Vec::new();
        let pat = self.assigned(place, &mut stmts);
        let binding = Stmt::Let(Let {
            is_super: false,
            pat,
            ty: None,
            init: Some(value),
            otherwise: None,
        });
        stmts.insert(0, binding);
        let block = Block {
            is_unsafe: false,
            is_target: false,
            module: self.module,
            stmts,
            tail: None,
        };
        self.add(ExprKind::Block(block), span)
    }

    fn assigned_list(
        &mut self,
        places: &[ast::Expr],
        stmts: &mut Vec<Stmt>,
    ) -> (Vec<PatId>, Option<usize>) {
        let mut rest = None;
        let mut found = Vec::new();
        for place in self.kept(places) {
            if let ast::ExprKind::Range(None, None, false) = *place.kind {
                rest = Some(found.len());
            } else {
                found.push(self.assigned(place, stmts));
            }
        }
        (found, rest)
    }

    fn assigned(&mut self, place: &ast::Expr, stmts: &mut Vec<Stmt>) -> PatId {
        let place = bare(place);
        let span = self.span(place.at);
        let kind = match &*place.kind {
            ast::ExprKind::Underscore => PatKind::Wild,
            ast::ExprKind::Tuple(parts) => {
                let (pats, rest) = self.assigned_list(parts, stmts);
                PatKind::Tuple(pats, rest)
            }
            ast::ExprKind::Array(parts) => {
                let (mut before, rest) = self.assigned_list(parts, stmts);
                let after = rest.map_or(Vec::new(), |rest| before.split_off(rest));
                let middle = rest.map(|_| self.add_pat(PatKind::Rest, span));
                PatKind::Slice(before, middle, after)
            }
            ast::ExprKind::Struct(path, fields, rest) => {
                let path = self.path(path, Space::Types);
                let mut found = Vec::new();
                for field in fields {
                    if !self.keeps(&field.attrs) {
                        continue;
                    }
                    let pat = match &field.value {
                        Some(value) => self.assigned(value, stmts),
                        None => {
                            let place = self.name_expr(field.name, span);
                            self.assigned_place(place, stmts, span)
                        }
                    };
                    found.push((field.name.text, pat));
                }
                if let ast::Rest::Base(_) = rest {
                    let message = "a base value can't be on the left of an assignment";
                    self.session.problem(span.at, message);
                }
                PatKind::Struct(path, found, !matches!(rest, ast::Rest::None))
            }
            ast::ExprKind::Path(path) if self.is_pattern(path, true) => {
                PatKind::Path(self.path(path, Space::Values))
            }
            ast::ExprKind::Call(callee, args) => match &*callee.kind {
                ast::ExprKind::Path(path) if self.is_pattern(path, false) => {
                    let path = self.path(path, Space::Values);
                    let (pats, rest) = self.assigned_list(args, stmts);
                    PatKind::TupleStruct(path, pats, rest)
                }
                _ => {
                    let place = self.expr(place);
                    return self.assigned_place(place, stmts, span);
                }
            },
            _ => {
                let place = self.expr(place);
                return self.assigned_place(place, stmts, span);
            }
        };
        self.add_pat(kind, span)
    }

    fn assigned_place(&mut self, place: ExprId, stmts: &mut Vec<Stmt>, span: Span) -> PatId {
        let local = self.local(word::EMPTY, false, span);
        let value = self.local_expr(local, span);
        let assign = self.add(ExprKind::Assign(place, value), span);
        stmts.push(Stmt::Semi(assign));
        self.bind_pat(local, span)
    }

    fn find_macro(&mut self, path: &ast::Path) -> Option<MacroId> {
        let mut names: Vec<_> = path.segments.iter().map(|segment| segment.name).collect();
        self.session.anchor(&mut names);
        if let Ok(Some(id)) = self.session.textual(path.global, &names, self.scope) {
            return Some(id);
        }
        match self
            .session
            .path(self.module, path.global, &names, Space::Macros)
        {
            Ok(entry) => match entry.res {
                Res::Macro(id) => return Some(id),
                _ => self.missing(&names, Miss::Later, self.span(path.at)),
            },
            Err(miss) => self.missing(&names, miss, self.span(path.at)),
        }
        None
    }

    fn expand<T>(
        &mut self,
        call: &ast::MacroCall,
        work: impl FnOnce(&mut Self, Option<Builtin>, &mut Parser) -> Result<T, Error>,
    ) -> Option<T> {
        let id = self.find_macro(&call.path)?;
        self.expand_as(id, call, work)
    }

    fn expand_as<T>(
        &mut self,
        id: MacroId,
        call: &ast::MacroCall,
        work: impl FnOnce(&mut Self, Option<Builtin>, &mut Parser) -> Result<T, Error>,
    ) -> Option<T> {
        let span = self.span(call.path.at);
        if self.text.depth > self.session.recursion_limit(self.krate) {
            let message = "this macro keeps expanding into itself";
            self.session.problem(span.at, message);
            return None;
        }
        let input = self.text.tokens[call.body.start as usize..call.body.end as usize].to_vec();
        let mark = call.path.segments.last().unwrap().name.mark;
        let mut builtin = self.session.builtin_name(id);
        let output = match builtin {
            None => self.session.apply(id, &input, span.at, mark),
            Some(word::CFG_SELECT) => {
                builtin = None;
                self.session.select(self.krate, &input, span.at)
            }
            Some(word::INCLUDE) => {
                builtin = None;
                self.included(input, span.at, mark)
            }
            Some(word::CORE_PANIC | word::STD_PANIC | word::UNREACHABLE) => {
                let name = if builtin == Some(word::UNREACHABLE) {
                    "unreachable"
                } else {
                    "panic"
                };
                let edition = match self.session.panic_edition(mark, self.krate) {
                    2021.. => 2021,
                    _ => 2015,
                };
                builtin = None;
                let text = format!("__derive_crate::panic::{name}_{edition}!");
                self.session
                    .quote(id, span.at, mark, &text)
                    .map(|mut output| {
                        self.wrap(&mut output, &input, span);
                        output
                    })
            }
            Some(_) => Ok(input),
        };
        let builtin = builtin.map(|name| Builtin {
            name,
            id,
            span: Span { at: span.at, mark },
        });
        self.text.depth += 1;
        let result = output
            .and_then(|output| self.within(output, |lower, parser| work(lower, builtin, parser)));
        self.text.depth -= 1;
        result
            .map_err(|error| {
                let name = self.session.macro_name(id);
                let message = format!("{} (while expanding {name})", error.message);
                self.session.problem(error.at.max(1), message);
            })
            .ok()
    }

    fn gather<'s>(
        &mut self,
        stmts: impl ExactSizeIterator<Item = Cow<'s, ast::Stmt>>,
        expanded: bool,
        pieces: &mut Vec<Piece<'s>>,
        opened: &mut bool,
    ) {
        let last = stmts.len().wrapping_sub(1);
        for (index, stmt) in stmts.enumerate() {
            let attrs = match &*stmt {
                ast::Stmt::Let(data) => &data.attrs[..],
                ast::Stmt::Expr(expr) | ast::Stmt::Semi(expr) => match &*expr.kind {
                    ast::ExprKind::Attributed(attrs, _) => &attrs[..],
                    _ => &[],
                },
                ast::Stmt::Item(_) => &[],
            };
            if !self.keeps(attrs) {
                continue;
            }
            let is_call = match &*stmt {
                ast::Stmt::Semi(expr) => match &*expr.kind {
                    ast::ExprKind::Attributed(_, inner) => {
                        matches!(*inner.kind, ast::ExprKind::Macro(_))
                    }
                    kind => matches!(kind, ast::ExprKind::Macro(_)),
                },
                ast::Stmt::Expr(expr) => {
                    let inner = match &*expr.kind {
                        ast::ExprKind::Attributed(_, inner) => inner,
                        _ => expr,
                    };
                    match &*inner.kind {
                        ast::ExprKind::Macro(call) => {
                            call.delimiter == b'{' || expanded && index == last
                        }
                        _ => false,
                    }
                }
                _ => false,
            };
            let kind = if is_call {
                let (slot, scope) = self.session.defer();
                pieces.push(Piece {
                    kind: PieceKind::Call(stmt, slot),
                    text: self.text.clone(),
                    scope: replace(&mut self.scope, scope),
                });
                continue;
            } else if let ast::Stmt::Item(_) = &*stmt {
                let ast::Stmt::Item(item) = stmt.into_owned() else {
                    unreachable!()
                };
                if !*opened && !matches!(item.kind, ItemKind::MacroRules(_)) {
                    *opened = true;
                    self.module = self.session.block_module(self.module);
                    self.ribs.push(Rib::Module(self.module));
                }
                let buffer = match self.text.buffer {
                    Some(buffer) => buffer,
                    None => {
                        self.session.buffers.push(self.text.tokens.clone());
                        self.session.buffers.len() as BufferId - 1
                    }
                };
                self.text.buffer = Some(buffer);
                let place = self.session.place(self.span(item.at).at);
                let scope = self.session.collect(
                    vec![*item],
                    buffer,
                    self.module,
                    self.scope,
                    &place,
                    self.text.depth,
                );
                PieceKind::Item(replace(&mut self.scope, scope))
            } else {
                PieceKind::Stmt(stmt)
            };
            pieces.push(Piece {
                kind,
                text: self.text.clone(),
                scope: self.scope,
            });
        }
    }

    pub fn block(&mut self, stmts: &[ast::Stmt], is_unsafe: bool, is_target: bool) -> Block {
        let ribs = self.ribs.len();
        let (module, scope, text) = (self.module, self.scope, self.text.clone());
        let mut pieces = Vec::new();
        let mut opened = false;
        let borrowed = stmts.iter().map(Cow::Borrowed);
        self.gather(borrowed, false, &mut pieces, &mut opened);
        if opened {
            self.session.advance();
        }
        let mut at = 0;
        while at < pieces.len() {
            let PieceKind::Call(stmt, slot) = &pieces[at].kind else {
                at += 1;
                continue;
            };
            let slot = *slot;
            let (ast::Stmt::Expr(expr) | ast::Stmt::Semi(expr)) = &**stmt else {
                unreachable!()
            };
            let ast::ExprKind::Macro(call) = &*bare(expr).kind else {
                unreachable!()
            };
            let has_semi = matches!(**stmt, ast::Stmt::Semi(_));
            self.text = pieces[at].text.clone();
            self.scope = pieces[at].scope;
            self.session.end_deferred(slot, self.scope);
            let Some(id) = self.find_macro(&call.path) else {
                pieces.remove(at);
                continue;
            };
            let builtin = self.session.builtin_name(id);
            if builtin.is_some_and(|name| !matches!(name, word::CFG_SELECT | word::INCLUDE)) {
                let PieceKind::Call(stmt, _) =
                    replace(&mut pieces[at].kind, PieceKind::Item(self.scope))
                else {
                    unreachable!()
                };
                pieces[at].kind = PieceKind::Stmt(stmt);
                at += 1;
                continue;
            }
            let mut inner = Vec::new();
            self.expand_as(id, call, |lower, _, parser| {
                let mut stmts = parser.stmts()?;
                parser.finish()?;
                if has_semi && let Some(ast::Stmt::Expr(_)) = stmts.last() {
                    let Some(ast::Stmt::Expr(expr)) = stmts.pop() else {
                        unreachable!()
                    };
                    stmts.push(ast::Stmt::Semi(expr));
                }
                let stmts = stmts.into_iter().map(Cow::Owned);
                lower.gather(stmts, true, &mut inner, &mut opened);
                Ok(())
            });
            self.session.end_deferred(slot, self.scope);
            pieces.splice(at..=at, inner);
            if opened {
                self.session.advance();
            }
        }
        if opened {
            self.session.settle();
        }
        let mut found = Vec::new();
        let mut tail = None;
        let last = pieces.len().saturating_sub(1);
        for (index, piece) in pieces.into_iter().enumerate() {
            self.text = piece.text;
            self.scope = piece.scope;
            let stmt = match &piece.kind {
                PieceKind::Item(before) => {
                    for id in self.session.defined_between(self.scope, *before) {
                        self.ribs.push(Rib::Macro(id));
                    }
                    continue;
                }
                PieceKind::Stmt(stmt) | PieceKind::Call(stmt, _) => stmt,
            };
            match &**stmt {
                ast::Stmt::Let(data) => {
                    let init = data.init.as_ref().map(|init| self.expr(init));
                    let otherwise = data.otherwise.as_ref().map(|block| self.block_expr(block));
                    found.push(Stmt::Let(Let {
                        is_super: data.is_super,
                        ty: data.ty.as_ref().map(|ty| self.ty(ty)),
                        pat: self.binding_pat(&data.pat),
                        init,
                        otherwise,
                    }));
                }
                ast::Stmt::Expr(expr) if index == last => tail = self.optional_expr(expr),
                ast::Stmt::Expr(expr) => found.extend(self.optional_expr(expr).map(Stmt::Expr)),
                ast::Stmt::Semi(expr) => found.push(Stmt::Semi(self.expr(expr))),
                ast::Stmt::Item(_) => {}
            }
        }
        self.ribs.truncate(ribs);
        let inner = replace(&mut self.module, module);
        self.scope = scope;
        self.text = text;
        Block {
            is_unsafe,
            is_target,
            module: inner,
            stmts: found,
            tail,
        }
    }
}
