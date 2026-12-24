use super::ast::{Binary, Unary};
use super::hir::*;
use super::resolve::{CrateId, Res, Session};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    Args,
    Expr(ExprId),
    Stmt(ExprId, u32),
    Rest(ExprId, u32),
    Then(ExprId),
    Arm(ExprId, u32),
    Guard(ExprId, u32),
}

#[derive(Default)]
pub struct Regions {
    pub temps: Vec<Option<Option<Scope>>>,
    pub vars: Vec<Option<Scope>>,
    pub ends: Vec<bool>,
    supers: Vec<(ExprId, Option<Scope>)>,
}

#[derive(Clone, Copy)]
struct Around {
    temp: Option<Scope>,
    var: Option<Scope>,
}

pub struct Walker<'a> {
    pub tree: &'a Tree,
    pub session: &'a Session,
    pub krate: CrateId,
    pub made: &'a mut Regions,
}

fn binds_by_ref(tree: &Tree, id: PatId) -> bool {
    let any = |list: &[PatId]| list.iter().any(|pat| binds_by_ref(tree, *pat));
    match &tree.pats[id as usize].kind {
        PatKind::Bind(mode, _, _) => *mode != BindMode::Move,
        PatKind::TupleStruct(_, pats, _) | PatKind::Tuple(pats, _) | PatKind::Or(pats) => any(pats),
        PatKind::Struct(_, fields, _) => fields.iter().any(|field| binds_by_ref(tree, field.1)),
        PatKind::Slice(before, middle, after) => {
            any(before) || any(after) || middle.is_some_and(|pat| binds_by_ref(tree, pat))
        }
        PatKind::Box(inner) | PatKind::Deref(inner) | PatKind::Guard(inner, _) => {
            binds_by_ref(tree, *inner)
        }
        _ => false,
    }
}

impl Walker<'_> {
    pub fn body(&mut self, params: &[PatId], value: ExprId, is_const: bool) {
        self.made.temps.resize(self.tree.exprs.len(), None);
        self.made.ends.resize(self.tree.exprs.len(), false);
        self.made.vars.resize(self.tree.locals.len(), None);
        let around = Around {
            temp: Some(Scope::Args),
            var: Some(Scope::Args),
        };
        for pat in params {
            self.pat(*pat, around);
        }
        if is_const {
            self.extend_borrowed(value, None);
        }
        self.end(value);
        self.expr(value, around);
    }

    fn end(&mut self, id: ExprId) {
        self.made.ends[id as usize] = true;
    }

    fn at_least_2024(&self, span: Span) -> bool {
        self.session.edition_at(span.mark, self.krate) >= 2024
    }

    fn extend(&mut self, mut id: ExprId, scope: Option<Scope>) {
        loop {
            self.made.temps[id as usize] = Some(scope);
            id = match &self.tree.exprs[id as usize].kind {
                ExprKind::Ref(_, inner)
                | ExprKind::RawRef(_, inner)
                | ExprKind::Unary(Unary::Deref, inner)
                | ExprKind::Field(inner, _)
                | ExprKind::Index(inner, _) => *inner,
                _ => return,
            };
        }
    }

    fn extend_borrowed(&mut self, id: ExprId, scope: Option<Scope>) {
        match &self.tree.exprs[id as usize].kind {
            ExprKind::Ref(_, inner) | ExprKind::RawRef(_, inner) => {
                self.extend_borrowed(*inner, scope);
                self.extend(*inner, scope);
            }
            ExprKind::Struct(_, fields, _) => {
                for field in fields {
                    self.extend_borrowed(field.1, scope);
                }
            }
            ExprKind::Array(list) | ExprKind::Tuple(list) => {
                for item in list {
                    self.extend_borrowed(*item, scope);
                }
            }
            ExprKind::Cast(inner, _) => self.extend_borrowed(*inner, scope),
            ExprKind::Block(block) => {
                if block
                    .stmts
                    .iter()
                    .any(|stmt| matches!(stmt, Stmt::Let(stmt) if stmt.is_super))
                {
                    self.made.supers.push((id, scope));
                }
                if let Some(tail) = block.tail {
                    self.extend_borrowed(tail, scope);
                }
            }
            ExprKind::If(_, then, otherwise) => {
                self.extend_borrowed(*then, scope);
                if let Some(otherwise) = otherwise {
                    self.extend_borrowed(*otherwise, scope);
                }
            }
            ExprKind::Match(_, arms, _) => {
                for arm in arms {
                    if let Some(body) = arm.body {
                        self.extend_borrowed(body, scope);
                    }
                }
            }
            ExprKind::Call(callee, args) => {
                if let ExprKind::Path(path) = &self.tree.exprs[*callee as usize].kind
                    && let Target::Def(Res::Ctor(_) | Res::Variant(..)) | Target::SelfCtor(_) =
                        path.target
                    && path.resolved == path.segments.len()
                {
                    for arg in args {
                        self.extend_borrowed(*arg, scope);
                    }
                }
            }
            _ => {}
        }
    }

    fn pat(&mut self, id: PatId, around: Around) {
        match &self.tree.pats[id as usize].kind {
            PatKind::Bind(_, local, inner) => {
                self.made.vars[*local as usize] = around.var;
                if let Some(inner) = inner {
                    self.pat(*inner, around);
                }
            }
            PatKind::TupleStruct(_, pats, _) | PatKind::Tuple(pats, _) | PatKind::Or(pats) => {
                for pat in pats {
                    self.pat(*pat, around);
                }
            }
            PatKind::Struct(_, fields, _) => {
                for field in fields {
                    self.pat(field.1, around);
                }
            }
            PatKind::Slice(before, middle, after) => {
                for pat in before.iter().chain(middle).chain(after) {
                    self.pat(*pat, around);
                }
            }
            PatKind::Ref(_, inner) | PatKind::Box(inner) | PatKind::Deref(inner) => {
                self.pat(*inner, around);
            }
            PatKind::Guard(inner, cond) => {
                self.pat(*inner, around);
                self.expr(*cond, around);
            }
            _ => {}
        }
    }

    fn is_chain(&self, id: ExprId) -> bool {
        matches!(
            self.tree.exprs[id as usize].kind,
            ExprKind::Let(..) | ExprKind::Binary(Binary::And | Binary::Or, ..)
        )
    }

    fn let_stmt(&mut self, stmt: &Let, around: Around, extends: bool) {
        self.pat(stmt.pat, around);
        let Some(init) = stmt.init else {
            return;
        };
        if extends {
            self.extend_borrowed(init, around.var);
            if binds_by_ref(self.tree, stmt.pat) {
                self.extend(init, around.var);
            }
        }
        self.expr(init, around);
    }

    fn expr(&mut self, id: ExprId, mut around: Around) {
        if self.made.ends[id as usize] {
            around.temp = Some(Scope::Expr(id));
        }
        self.made.temps[id as usize].get_or_insert(around.temp);
        let tree = self.tree;
        let span = tree.exprs[id as usize].span;
        match &tree.exprs[id as usize].kind {
            ExprKind::Lit(_)
            | ExprKind::Path(_)
            | ExprKind::Continue(_)
            | ExprKind::Offset(..)
            | ExprKind::Infer
            | ExprKind::Error => {}
            ExprKind::Drop(inner) => {
                self.end(*inner);
                self.expr(*inner, around);
            }
            ExprKind::Unary(_, inner)
            | ExprKind::Cast(inner, _)
            | ExprKind::Ascribe(inner, _)
            | ExprKind::Field(inner, _)
            | ExprKind::Ref(_, inner)
            | ExprKind::RawRef(_, inner)
            | ExprKind::Repeat(inner, _)
            | ExprKind::Become(inner)
            | ExprKind::Await(inner)
            | ExprKind::Use(inner)
            | ExprKind::WrapBinder(inner, _)
            | ExprKind::UnwrapBinder(inner, _) => self.expr(*inner, around),
            ExprKind::Return(inner) | ExprKind::Break(_, inner) | ExprKind::Yield(inner) => {
                if let Some(inner) = inner {
                    self.expr(*inner, around);
                }
            }
            ExprKind::Binary(op, left, right) => {
                if matches!(op, Binary::And | Binary::Or) {
                    if !self.is_chain(*left) {
                        self.end(*left);
                    }
                    if !matches!(tree.exprs[*right as usize].kind, ExprKind::Let(..)) {
                        self.end(*right);
                    }
                }
                self.expr(*left, around);
                self.expr(*right, around);
            }
            ExprKind::Assign(left, right)
            | ExprKind::AssignOp(_, left, right)
            | ExprKind::Index(left, right) => {
                self.expr(*left, around);
                self.expr(*right, around);
            }
            ExprKind::Call(callee, args) => {
                self.expr(*callee, around);
                for arg in args {
                    self.expr(*arg, around);
                }
            }
            ExprKind::Method(callee, _, args) => {
                self.expr(*callee, around);
                for arg in args {
                    self.expr(*arg, around);
                }
            }
            ExprKind::Tuple(list) | ExprKind::Array(list) => {
                for item in list {
                    self.expr(*item, around);
                }
            }
            ExprKind::Struct(_, fields, rest) => {
                for field in fields {
                    self.expr(field.1, around);
                }
                if let Rest::Base(base) = rest {
                    self.expr(*base, around);
                }
            }
            ExprKind::Const(inner) => self.body(&[], *inner, true),
            ExprKind::Coroutine(_, inner) => self.body(&[], *inner, false),
            ExprKind::Closure(data) => {
                let params: Vec<PatId> = data.params.iter().map(|param| param.0).collect();
                self.body(&params, data.body, false);
            }
            ExprKind::Block(block) => {
                let extended = self
                    .made
                    .supers
                    .iter()
                    .find(|known| known.0 == id)
                    .map(|known| known.1);
                let outside = around.temp;
                for (index, stmt) in block.stmts.iter().enumerate() {
                    let index = index as u32;
                    match stmt {
                        Stmt::Expr(inner) | Stmt::Semi(inner) => {
                            let temp = Some(Scope::Stmt(id, index));
                            self.expr(*inner, Around { temp, ..around });
                        }
                        Stmt::Let(stmt) if stmt.is_super => {
                            let var = extended.unwrap_or(outside);
                            self.let_stmt(stmt, Around { var, ..around }, extended.is_some());
                        }
                        Stmt::Let(stmt) => {
                            if let Some(otherwise) = stmt.otherwise {
                                self.end(otherwise);
                                self.expr(otherwise, around);
                            }
                            around.var = Some(Scope::Rest(id, index));
                            let temp = Some(Scope::Stmt(id, index));
                            self.let_stmt(stmt, Around { temp, ..around }, true);
                        }
                    }
                }
                if let Some(tail) = block.tail {
                    if self.at_least_2024(span) {
                        self.end(tail);
                    }
                    self.expr(tail, around);
                }
            }
            ExprKind::If(cond, then, otherwise) => {
                let mut inside = around;
                inside.var = Some(Scope::Then(id));
                if self.at_least_2024(span) {
                    inside.temp = inside.var;
                }
                if !self.is_chain(*cond) {
                    self.end(*cond);
                }
                self.end(*then);
                self.expr(*cond, inside);
                self.expr(*then, inside);
                if let Some(otherwise) = otherwise {
                    self.end(*otherwise);
                    self.expr(*otherwise, around);
                }
            }
            ExprKind::Let(pat, init) => {
                self.pat(*pat, around);
                self.expr(*init, around);
            }
            ExprKind::Loop(body, _) => {
                self.end(*body);
                self.expr(*body, around);
            }
            ExprKind::Match(value, arms, _) => {
                self.expr(*value, around);
                for (index, arm) in arms.iter().enumerate() {
                    let index = index as u32;
                    let scope = Some(Scope::Arm(id, index));
                    let mut inside = Around {
                        temp: scope,
                        var: scope,
                    };
                    self.pat(arm.pat, inside);
                    if let Some(guard) = arm.guard {
                        let scope = Some(Scope::Guard(id, index));
                        inside = Around {
                            temp: scope,
                            var: scope,
                        };
                        if !self.is_chain(guard) {
                            self.end(guard);
                        }
                        self.expr(guard, inside);
                    }
                    if let Some(body) = arm.body {
                        self.end(body);
                        self.expr(body, inside);
                    }
                }
            }
            ExprKind::Asm(asm) => {
                for (_, operand) in &asm.operands {
                    match operand {
                        Operand::In(_, inner) | Operand::InOut(_, _, inner) => {
                            self.expr(*inner, around)
                        }
                        Operand::Out(_, _, inner) => {
                            if let Some(inner) = inner {
                                self.expr(*inner, around);
                            }
                        }
                        Operand::Split(_, _, inner, output) => {
                            self.expr(*inner, around);
                            if let Some(output) = output {
                                self.expr(*output, around);
                            }
                        }
                        Operand::Const(inner) | Operand::Sym(inner) => self.body(&[], *inner, true),
                        Operand::Label(inner) => {
                            self.end(*inner);
                            self.expr(*inner, around);
                        }
                    }
                }
            }
        }
    }
}
