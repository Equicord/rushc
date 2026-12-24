use super::hir::{AsmKind, ExprId, Reg, Span};
use super::resolve::ItemId;
use super::solve::{EnvId, Solver};
use super::token::Symbol;
use super::ty::{AnonId, Args, ClosureId, Const, FnItem, Int, Sig, Ty, TyKind, subst};
use std::fmt::Write;
use std::sync::Arc;

pub type VarId = u32;
pub type BlockId = u32;

pub const RETURN: VarId = 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Source {
    Item(ItemId),
    Closure(ClosureId),
    Anon(AnonId),
    Inline(ItemId, ExprId),
    Default(ItemId, u32),
    Discriminant(ItemId, u32),
    Drop(Ty),
    Constructor(FnItem),
}

#[derive(Clone, Debug)]
pub struct Body {
    pub source: Source,
    pub vars: Vec<Var>,
    pub args: u32,
    pub blocks: Vec<Block>,
}

#[derive(Clone, Copy, Debug)]
pub struct Var {
    pub ty: Ty,
    pub name: Option<Symbol>,
    pub mutable: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<(Stmt, Span)>,
    pub end: End,
    pub span: Span,
    pub cleanup: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    pub var: VarId,
    pub parts: Vec<Part>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Part {
    Deref,
    Field(u32, Ty),
    Downcast(u32),
    Index(VarId),
    At { offset: u64, from_end: bool },
    Subslice { from: u64, to: u64, from_end: bool },
}

#[derive(Clone, Debug)]
pub enum Operand {
    Copy(Place),
    Move(Place),
    Const(Constant),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Constant {
    pub ty: Ty,
    pub kind: Literal,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Literal {
    Zero,
    Scalar(u128),
    Str(Symbol),
    Bytes(Arc<[u8]>),
    CStr(Arc<[u8]>),
    Const(Const),
    Static(ItemId),
    Body(Source, Args),
    Promoted(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Borrow {
    Shared,
    Unique,
    TwoPhase,
    Mutable,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cast {
    As,
    Unsize,
    Reify,
    Closure,
    Unsafe,
    MutToConst,
    Transmute,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OneOp {
    Not,
    Neg,
    Metadata,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Shape {
    Array(Ty),
    Tuple,
    Adt(ItemId, u32, Args, Option<u32>),
    Closure(ClosureId, Args),
    Coroutine(ClosureId, Args),
}

#[derive(Clone, Debug)]
pub enum Value {
    Use(Operand),
    Repeat(Operand, Const),
    Ref(Borrow, Place),
    Raw(bool, Place),
    ThreadLocal(ItemId),
    Cast(Cast, Operand, Ty),
    Binary(Op, Operand, Operand),
    Checked(Op, Operand, Operand),
    Unary(OneOp, Operand),
    Variant(Place),
    Discriminant(Place),
    Offset(Ty, Vec<(u32, u32)>),
    Make(Shape, Vec<Operand>),
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Assign(Place, Value),
    Live(VarId),
    Dead(VarId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unwind {
    Continue,
    Terminate,
    To(BlockId),
}

#[derive(Clone, Debug)]
pub enum Failure {
    Bounds { len: Operand, index: Operand },
    Overflow(Op),
    NegOverflow,
    DivideByZero,
    RemainderByZero,
}

#[derive(Clone, Debug)]
pub enum AsmOperand {
    In(Reg, Operand),
    Out(Reg, bool, Option<Place>),
    InOut(Reg, bool, Operand, Option<Place>),
    Const(Constant),
    Fn(Constant),
    Static(ItemId),
    Label(BlockId),
}

#[derive(Clone, Debug)]
pub struct Asm {
    pub kind: AsmKind,
    pub template: Vec<String>,
    pub operands: Vec<(Option<Symbol>, AsmOperand)>,
    pub options: Vec<Symbol>,
    pub clobbers: Vec<String>,
    pub next: Option<BlockId>,
    pub unwind: Unwind,
}

#[derive(Clone, Debug)]
pub struct Call {
    pub func: Operand,
    pub args: Vec<Operand>,
    pub dest: Place,
    pub next: Option<BlockId>,
    pub unwind: Unwind,
}

#[derive(Clone, Debug)]
pub enum End {
    Open,
    Goto(BlockId),
    Switch {
        value: Operand,
        cases: Vec<(u128, BlockId)>,
        otherwise: BlockId,
    },
    Return,
    Unreachable,
    Resume,
    Drop {
        place: Place,
        next: BlockId,
        unwind: Unwind,
    },
    Call(Box<Call>),
    Assert {
        cond: Operand,
        expected: bool,
        failure: Box<Failure>,
        next: BlockId,
        unwind: Unwind,
    },
    Asm(Box<Asm>),
}

impl Place {
    pub fn var(var: VarId) -> Place {
        Place {
            var,
            parts: Vec::new(),
        }
    }

    pub fn with(mut self, part: Part) -> Place {
        self.parts.push(part);
        self
    }

    pub fn ty(&self, solver: &Solver, vars: &[Var]) -> Option<Ty> {
        let mut ty = vars[self.var as usize].ty;
        for part in &self.parts {
            ty = part.after(solver, ty)?;
        }
        Some(ty)
    }
}

impl Part {
    pub fn after(&self, solver: &Solver, ty: Ty) -> Option<Ty> {
        Some(match (self, ty.kind()) {
            (Part::Deref, TyKind::Ref(_, inner, _) | TyKind::Ptr(inner, _)) => *inner,
            (Part::Deref, TyKind::Adt(item, args)) if *item == solver.lang.owned_box => {
                args[0].ty()
            }
            (Part::Field(_, field), _) => *field,
            (Part::Downcast(_), TyKind::Adt(..)) => ty,
            (Part::Index(_) | Part::At { .. }, TyKind::Array(inner, _) | TyKind::Slice(inner)) => {
                *inner
            }
            (Part::Subslice { from_end: true, .. }, TyKind::Slice(_)) => ty,
            (Part::Subslice { from, to, from_end }, TyKind::Array(inner, count)) => {
                let end = match from_end {
                    true => (count.as_bits()? as u64).checked_sub(*to)?,
                    false => *to,
                };
                Ty::new(TyKind::Array(*inner, Const::usize(end.checked_sub(*from)?)))
            }
            _ => return None,
        })
    }
}

impl Constant {
    pub fn zero(ty: Ty) -> Constant {
        Constant {
            ty,
            kind: Literal::Zero,
        }
    }

    pub fn scalar(ty: Ty, bits: u128) -> Constant {
        Constant {
            ty,
            kind: Literal::Scalar(bits),
        }
    }

    pub fn konst(ty: Ty, value: Const) -> Constant {
        let kind = match value.as_bits() {
            Some(bits) => Literal::Scalar(bits),
            None => Literal::Const(value),
        };
        Constant { ty, kind }
    }

    pub fn bits(&self) -> Option<u128> {
        match self.kind {
            Literal::Scalar(bits) => Some(bits),
            _ => None,
        }
    }
}

impl Operand {
    pub fn ty(&self, solver: &Solver, vars: &[Var]) -> Option<Ty> {
        match self {
            Operand::Copy(place) | Operand::Move(place) => place.ty(solver, vars),
            Operand::Const(constant) => Some(constant.ty),
        }
    }
}

impl Value {
    pub fn operands(&self, visit: &mut dyn FnMut(&Operand)) {
        match self {
            Value::Use(operand)
            | Value::Repeat(operand, _)
            | Value::Cast(_, operand, _)
            | Value::Unary(_, operand) => visit(operand),
            Value::Binary(_, left, right) | Value::Checked(_, left, right) => {
                visit(left);
                visit(right);
            }
            Value::Make(_, operands) => operands.iter().for_each(visit),
            Value::Ref(..)
            | Value::Raw(..)
            | Value::ThreadLocal(_)
            | Value::Variant(_)
            | Value::Discriminant(_)
            | Value::Offset(..) => {}
        }
    }
}

impl End {
    pub fn operands(&self, visit: &mut dyn FnMut(&Operand)) {
        match self {
            End::Switch { value, .. } => visit(value),
            End::Assert { cond, failure, .. } => {
                visit(cond);
                if let Failure::Bounds { len, index } = &**failure {
                    visit(len);
                    visit(index);
                }
            }
            End::Call(call) => {
                visit(&call.func);
                call.args.iter().for_each(visit);
            }
            End::Asm(asm) => {
                for (_, operand) in &asm.operands {
                    if let AsmOperand::In(_, value) | AsmOperand::InOut(_, _, value, _) = operand {
                        visit(value);
                    }
                }
            }
            End::Open
            | End::Goto(_)
            | End::Return
            | End::Unreachable
            | End::Resume
            | End::Drop { .. } => {}
        }
    }

    pub fn targets(&self, visit: &mut dyn FnMut(BlockId)) {
        let unwind = match self {
            End::Open | End::Return | End::Unreachable | End::Resume => return,
            End::Goto(next) => return visit(*next),
            End::Switch {
                cases, otherwise, ..
            } => {
                cases.iter().for_each(|case| visit(case.1));
                return visit(*otherwise);
            }
            End::Drop { next, unwind, .. } | End::Assert { next, unwind, .. } => {
                visit(*next);
                unwind
            }
            End::Call(call) => {
                call.next.into_iter().for_each(&mut *visit);
                &call.unwind
            }
            End::Asm(asm) => {
                asm.next.into_iter().for_each(&mut *visit);
                for operand in &asm.operands {
                    if let AsmOperand::Label(block) = operand.1 {
                        visit(block);
                    }
                }
                &asm.unwind
            }
        };
        if let Unwind::To(block) = unwind {
            visit(*block);
        }
    }

    pub fn targets_mut(&mut self, visit: &mut dyn FnMut(&mut BlockId)) {
        let unwind = match self {
            End::Open | End::Return | End::Unreachable | End::Resume => return,
            End::Goto(next) => return visit(next),
            End::Switch {
                cases, otherwise, ..
            } => {
                cases.iter_mut().for_each(|case| visit(&mut case.1));
                return visit(otherwise);
            }
            End::Drop { next, unwind, .. } | End::Assert { next, unwind, .. } => {
                visit(next);
                unwind
            }
            End::Call(call) => {
                call.next.iter_mut().for_each(&mut *visit);
                &mut call.unwind
            }
            End::Asm(asm) => {
                asm.next.iter_mut().for_each(&mut *visit);
                for operand in &mut asm.operands {
                    if let AsmOperand::Label(block) = &mut operand.1 {
                        visit(block);
                    }
                }
                &mut asm.unwind
            }
        };
        if let Unwind::To(block) = unwind {
            visit(block);
        }
    }

    pub fn unwind_mut(&mut self) -> Option<&mut Unwind> {
        match self {
            End::Drop { unwind, .. } | End::Assert { unwind, .. } => Some(unwind),
            End::Call(call) => Some(&mut call.unwind),
            End::Asm(asm) => Some(&mut asm.unwind),
            _ => None,
        }
    }
}

impl Body {
    pub fn new_block(&mut self, span: Span) -> BlockId {
        self.blocks.push(Block {
            stmts: Vec::new(),
            end: End::Open,
            span,
            cleanup: false,
        });
        self.blocks.len() as BlockId - 1
    }

    pub fn prune(&mut self) {
        for index in 0..self.blocks.len() {
            let mut end = std::mem::replace(&mut self.blocks[index].end, End::Open);
            end.targets_mut(&mut |target| {
                for _ in 0..self.blocks.len() {
                    let block = &self.blocks[*target as usize];
                    match block.end {
                        End::Goto(next) if block.stmts.is_empty() && next != *target => {
                            *target = next
                        }
                        _ => break,
                    }
                }
            });
            if let Some(unwind) = end.unwind_mut()
                && let Unwind::To(pad) = *unwind
                && let Block { stmts, end, .. } = &self.blocks[pad as usize]
                && stmts.is_empty()
                && matches!(end, End::Resume)
            {
                *unwind = Unwind::Continue;
            }
            self.blocks[index].end = end;
        }
        let mut order = vec![0];
        let mut places = vec![BlockId::MAX; self.blocks.len()];
        places[0] = 0;
        let mut index = 0;
        while index < order.len() {
            self.blocks[order[index] as usize].end.targets(&mut |next| {
                if places[next as usize] == BlockId::MAX {
                    places[next as usize] = order.len() as BlockId;
                    order.push(next);
                }
            });
            index += 1;
        }
        let mut old: Vec<Option<Block>> = std::mem::take(&mut self.blocks)
            .into_iter()
            .map(Some)
            .collect();
        self.blocks = order
            .iter()
            .map(|block| old[*block as usize].take().unwrap())
            .collect();
        for block in &mut self.blocks {
            block
                .end
                .targets_mut(&mut |next| *next = places[*next as usize]);
        }
    }

    pub fn show(&self, solver: &Solver) -> String {
        let mut out = String::new();
        let show = |ty: Ty| solver.types.show(ty, &[]);
        for (index, var) in self.vars.iter().enumerate() {
            let name = var
                .name
                .map_or("", |name| solver.types.session.interner.text(name));
            writeln!(out, "  _{index} {name}: {}", show(var.ty)).unwrap();
        }
        for (index, block) in self.blocks.iter().enumerate() {
            let mark = if block.cleanup { " cleanup" } else { "" };
            writeln!(out, "  b{index}{mark}:").unwrap();
            for (stmt, _) in &block.stmts {
                match stmt {
                    Stmt::Assign(place, value) => {
                        writeln!(
                            out,
                            "    {} = {}",
                            show_place(place),
                            show_value(solver, value)
                        )
                    }
                    Stmt::Live(var) => writeln!(out, "    live _{var}"),
                    Stmt::Dead(var) => writeln!(out, "    dead _{var}"),
                }
                .unwrap();
            }
            let text = match &block.end {
                End::Switch {
                    value,
                    cases,
                    otherwise,
                } => {
                    let cases: Vec<String> = cases
                        .iter()
                        .map(|(value, block)| format!("{value} b{block}"))
                        .collect();
                    let value = show_operand(solver, value);
                    format!("switch {value} [{}, else b{otherwise}]", cases.join(", "))
                }
                End::Drop {
                    place,
                    next,
                    unwind,
                } => format!("drop {} b{next} {unwind:?}", show_place(place)),
                End::Call(call) => {
                    let args: Vec<String> = call
                        .args
                        .iter()
                        .map(|arg| show_operand(solver, arg))
                        .collect();
                    format!(
                        "{} = {}({}) {:?} {:?}",
                        show_place(&call.dest),
                        show_operand(solver, &call.func),
                        args.join(", "),
                        call.next,
                        call.unwind
                    )
                }
                End::Assert {
                    cond,
                    expected,
                    next,
                    unwind,
                    ..
                } => {
                    let cond = show_operand(solver, cond);
                    format!("assert {cond} == {expected} b{next} {unwind:?}")
                }
                other => format!("{other:?}"),
            };
            writeln!(out, "    {text}").unwrap();
        }
        out
    }
}

pub fn show_place(place: &Place) -> String {
    let mut out = format!("_{}", place.var);
    for part in &place.parts {
        match part {
            Part::Deref => out = format!("(*{out})"),
            Part::Field(field, _) => out += &format!(".{field}"),
            Part::Downcast(variant) => out += &format!("#{variant}"),
            Part::Index(var) => out += &format!("[_{var}]"),
            Part::At { offset, from_end } => {
                out += &format!("[{}{offset}]", if *from_end { "-" } else { "" })
            }
            Part::Subslice { from, to, from_end } => {
                out += &format!("[{from}..{}{to}]", if *from_end { "-" } else { "" })
            }
        }
    }
    out
}

pub fn show_operand(solver: &Solver, operand: &Operand) -> String {
    match operand {
        Operand::Copy(place) => show_place(place),
        Operand::Move(place) => format!("move {}", show_place(place)),
        Operand::Const(constant) => {
            let ty = solver.types.show(constant.ty, &[]);
            match &constant.kind {
                Literal::Zero => ty,
                Literal::Str(text) => {
                    format!("{:?}", solver.types.session.interner.text(*text))
                }
                Literal::Scalar(bits) => format!("{bits}: {ty}"),
                other => format!("{other:?}: {ty}"),
            }
        }
    }
}

pub fn show_value(solver: &Solver, value: &Value) -> String {
    let show = |operand| show_operand(solver, operand);
    match value {
        Value::Use(operand) => show(operand),
        Value::Ref(borrow, place) => format!("&{borrow:?} {}", show_place(place)),
        Value::Raw(mutable, place) => format!("&raw {mutable} {}", show_place(place)),
        Value::Cast(cast, operand, ty) => {
            let ty = solver.types.show(*ty, &[]);
            format!("{} as {ty} ({cast:?})", show(operand))
        }
        Value::Binary(op, left, right) => format!("{op:?}({}, {})", show(left), show(right)),
        Value::Checked(op, left, right) => {
            format!("checked {op:?}({}, {})", show(left), show(right))
        }
        Value::Unary(op, operand) => format!("{op:?}({})", show(operand)),
        Value::Variant(place) => format!("variant({})", show_place(place)),
        Value::Discriminant(place) => format!("discriminant({})", show_place(place)),
        Value::Make(shape, operands) => {
            let operands: Vec<String> = operands.iter().map(show).collect();
            let name = match shape {
                Shape::Array(_) => "array".to_owned(),
                Shape::Tuple => "tuple".to_owned(),
                Shape::Adt(item, variant, ..) => {
                    format!("{}#{variant}", solver.types.path_text(*item))
                }
                Shape::Closure(id, _) => format!("closure {id}"),
                Shape::Coroutine(id, _) => format!("coroutine {id}"),
            };
            format!("{name}({})", operands.join(", "))
        }
        other => format!("{other:?}"),
    }
}

pub struct Verifier<'a, 's> {
    pub solver: &'a mut Solver<'s>,
    pub env: EnvId,
    pub body: &'a Body,
    pub problems: Vec<String>,
}

impl Verifier<'_, '_> {
    pub fn run(&mut self) {
        let body = self.body;
        for (index, block) in body.blocks.iter().enumerate() {
            for (stmt, _) in &block.stmts {
                let Stmt::Assign(place, value) = stmt else {
                    continue;
                };
                let left = place.ty(self.solver, &body.vars);
                match (left, self.value(value)) {
                    (Some(left), Some(right)) if self.same(left, right) => {}
                    (left, right) => {
                        let text = show_value(self.solver, value);
                        let text = format!("{} = {text}", show_place(place));
                        self.report(index, &text, left, right);
                    }
                }
            }
            block.end.targets(&mut |next| {
                if block.cleanup && !body.blocks[next as usize].cleanup {
                    self.problems.push(format!("b{index} leaves cleanup"));
                }
            });
            match &block.end {
                End::Open => self.problems.push(format!("b{index} has no end")),
                End::Switch { value, .. } => {
                    let ty = value.ty(self.solver, &body.vars);
                    if !ty.is_some_and(|ty| {
                        matches!(ty.kind(), TyKind::Bool | TyKind::Char | TyKind::Int(_))
                    }) {
                        self.report(index, "switch", ty, None);
                    }
                }
                End::Drop { place, .. } => {
                    if place.ty(self.solver, &body.vars).is_none() {
                        self.report(index, "drop", None, None);
                    }
                }
                End::Assert { cond, .. } => {
                    let ty = cond.ty(self.solver, &body.vars);
                    if ty != Some(Ty::BOOL()) {
                        self.report(index, "assert", ty, None);
                    }
                }
                End::Call(call) => self.call(index, call),
                _ => {}
            }
        }
    }

    fn call(&mut self, block: usize, call: &Call) {
        let vars = &self.body.vars;
        let ty = call.func.ty(self.solver, vars);
        let sig = match ty.map(Ty::kind) {
            Some(TyKind::FnDef(item, args)) => {
                let sig = self.solver.fn_item_sig(*item, *args);
                self.solver.normalize_closed(self.env, sig)
            }
            Some(TyKind::FnPtr(sig)) => *sig,
            _ => return self.report(block, "call", ty, None),
        };
        let inputs: Vec<Ty> = sig.inputs().collect();
        if inputs.len() > call.args.len() || inputs.len() < call.args.len() && !sig.variadic {
            let text = format!("call with {} args", call.args.len());
            self.report(block, &text, ty, None);
        }
        for (arg, want) in call.args.iter().zip(inputs) {
            let found = arg.ty(self.solver, vars);
            if !found.is_some_and(|found| self.same(found, want)) {
                self.report(block, "argument", found, Some(want));
            }
        }
        let dest = call.dest.ty(self.solver, vars);
        if !dest.is_some_and(|dest| self.same(dest, sig.output())) {
            self.report(block, "result", dest, Some(sig.output()));
        }
    }

    fn report(&mut self, block: usize, what: &str, left: Option<Ty>, right: Option<Ty>) {
        let show = |ty: Option<Ty>| match ty {
            Some(ty) => self.solver.types.show(ty, &[]),
            None => "nothing".to_owned(),
        };
        let mut what = what.to_owned();
        while what.len() > 200 {
            what.pop();
        }
        let text = format!("b{block} {what}: {} and {}", show(left), show(right));
        self.problems.push(text);
    }

    fn same(&mut self, left: Ty, right: Ty) -> bool {
        use super::ty::Flags;
        let loose = Flags::OPAQUE | Flags::ERROR | Flags::UNEVALUATED;
        if left == right || left.has(loose) || right.has(loose) {
            return true;
        }
        self.solver.normalize_closed(self.env, left)
            == self.solver.normalize_closed(self.env, right)
    }

    fn value(&mut self, value: &Value) -> Option<Ty> {
        let vars = &self.body.vars;
        let ty = |operand: &Operand| operand.ty(self.solver, vars);
        Some(match value {
            Value::Use(operand) => ty(operand)?,
            Value::Repeat(operand, count) => Ty::new(TyKind::Array(ty(operand)?, *count)),
            Value::Ref(borrow, place) => {
                Ty::reference(place.ty(self.solver, vars)?, *borrow != Borrow::Shared)
            }
            Value::Raw(mutable, place) => Ty::pointer(place.ty(self.solver, vars)?, *mutable),
            Value::ThreadLocal(_) => return Some(Ty::ERROR()),
            Value::Cast(_, operand, to) => {
                ty(operand)?;
                *to
            }
            Value::Binary(op, left, right) => {
                let (left, right) = (ty(left)?, ty(right)?);
                if !matches!(op, Op::Shl | Op::Shr) && !self.same(left, right) {
                    return None;
                }
                match op {
                    Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge => Ty::BOOL(),
                    _ => left,
                }
            }
            Value::Checked(_, left, right) => {
                let (left, right) = (ty(left)?, ty(right)?);
                if left != right {
                    return None;
                }
                Ty::tuple([left, Ty::BOOL()])
            }
            Value::Unary(OneOp::Metadata, operand) => match ty(operand)?.kind() {
                TyKind::Ref(_, inner, _) | TyKind::Ptr(inner, _) => match inner.kind() {
                    TyKind::Slice(_) | TyKind::Str => Ty::USIZE(),
                    _ => return None,
                },
                _ => return None,
            },
            Value::Unary(_, operand) => ty(operand)?,
            Value::Variant(place) => match place.ty(self.solver, vars)?.kind() {
                TyKind::Adt(..) => Ty::U32(),
                _ => return None,
            },
            Value::Discriminant(place) => match place.ty(self.solver, vars)?.kind() {
                TyKind::Adt(item, _) => self.solver.types.discriminant(*item),
                _ => return None,
            },
            Value::Offset(..) => Ty::USIZE(),
            Value::Make(shape, operands) => {
                let found: Option<Vec<Ty>> = operands.iter().map(ty).collect();
                let found = found?;
                let (made, wanted) = match shape {
                    Shape::Array(inner) => (
                        Ty::new(TyKind::Array(*inner, Const::usize(found.len() as u64))),
                        vec![*inner; found.len()],
                    ),
                    Shape::Tuple => (Ty::tuple(found.iter().copied()), found.clone()),
                    Shape::Adt(item, variant, args, field) => {
                        let fields = self.solver.fields(*item)[*variant as usize].clone();
                        let fields = match field {
                            Some(field) => vec![fields[*field as usize]],
                            None => fields.to_vec(),
                        };
                        let fields = fields.into_iter().map(|ty| subst(ty, args)).collect();
                        (Ty::new(TyKind::Adt(*item, *args)), fields)
                    }
                    Shape::Closure(id, args) => (
                        Ty::new(TyKind::Closure(*id, *args)),
                        self.solver.closures[*id as usize].captures.clone()?,
                    ),
                    Shape::Coroutine(id, args) => (
                        Ty::new(TyKind::Coroutine(*id, *args)),
                        self.solver.closures[*id as usize].captures.clone()?,
                    ),
                };
                if found.len() != wanted.len() {
                    return None;
                }
                for (left, right) in found.into_iter().zip(wanted) {
                    if !self.same(left, right) {
                        return None;
                    }
                }
                made
            }
        })
    }
}

pub fn fn_constant(item: ItemId, args: Args) -> Operand {
    Operand::Const(Constant::zero(Ty::new(TyKind::FnDef(
        FnItem::Fn(item),
        args,
    ))))
}

pub fn unsigned(int: Int) -> Int {
    match int {
        Int::I8 => Int::U8,
        Int::I16 => Int::U16,
        Int::I32 => Int::U32,
        Int::I64 => Int::U64,
        Int::I128 => Int::U128,
        Int::Isize => Int::Usize,
        other => other,
    }
}

pub fn callee_sig(solver: &mut Solver, env: EnvId, ty: Ty) -> Option<Sig> {
    match ty.kind() {
        TyKind::FnDef(item, args) => {
            let sig = solver.fn_item_sig(*item, *args);
            Some(solver.normalize_closed(env, sig))
        }
        TyKind::FnPtr(sig) => Some(*sig),
        _ => None,
    }
}
