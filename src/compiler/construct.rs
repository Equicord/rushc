use super::ast::{Binary, Unary};
use super::build::{Builder, Node, Spot};
use super::check::{AdjustKind, Named};
use super::hir::{self, ExprId, ExprKind, Lit, Rest};
use super::mir::*;
use super::region::Scope;
use super::scope::DropKind;
use super::solve::Answer;
use super::ty::{Const, Float, FnItem, Int, Ty, TyKind};

#[derive(Clone, Copy, PartialEq)]
enum Category {
    Place,
    Constant,
    Rvalue,
    Into,
}

pub fn mask(ty: Ty, bits: u128) -> u128 {
    match ty.kind() {
        TyKind::Int(int) if int.bits() < 128 => bits & ((1 << int.bits()) - 1),
        TyKind::Pattern(inner, _) => mask(*inner, bits),
        _ => bits,
    }
}

pub fn lowest(int: Int) -> u128 {
    if int.signed() {
        1 << (int.bits() - 1)
    } else {
        0
    }
}

impl Operand {
    pub fn copied(&self) -> Operand {
        match self {
            Operand::Move(place) => Operand::Copy(place.clone()),
            other => other.clone(),
        }
    }
}

impl<'t> Builder<'_, '_, 't> {
    fn before(&self, node: Node) -> Node {
        Node {
            steps: node.steps - 1,
            ..node
        }
    }

    fn category(&self, node: Node) -> Category {
        if node.steps > 0 {
            return match self.adjust(node).kind {
                AdjustKind::Deref | AdjustKind::Overloaded(_) => Category::Place,
                AdjustKind::Never | AdjustKind::Ref(_) | AdjustKind::Raw(_) => Category::Into,
                _ => Category::Rvalue,
            };
        }
        let has_callee = self.typed.callees.contains_key(&node.id);
        match self.kind(node.id) {
            ExprKind::Lit(_) | ExprKind::Const(_) => Category::Constant,
            ExprKind::Unary(Unary::Neg, inner)
                if !has_callee && matches!(self.kind(*inner), ExprKind::Lit(_)) =>
            {
                Category::Constant
            }
            ExprKind::Path(_) => match self.typed.values.get(&node.id) {
                Some((Named::Local(_) | Named::Static(_), _)) => Category::Place,
                Some((Named::Ctor(_), _)) => match self.ty_of(node).kind() {
                    TyKind::FnDef(..) => Category::Constant,
                    _ => Category::Into,
                },
                _ => Category::Constant,
            },
            ExprKind::Field(..)
            | ExprKind::Index(..)
            | ExprKind::Unary(Unary::Deref, _)
            | ExprKind::UnwrapBinder(..) => Category::Place,
            ExprKind::Ascribe(inner, _) => match self.category(self.node(*inner)) {
                Category::Place => Category::Place,
                _ => Category::Into,
            },
            ExprKind::Binary(Binary::And | Binary::Or, ..) => Category::Into,
            ExprKind::Unary(..) | ExprKind::Binary(..) if has_callee => Category::Into,
            ExprKind::Cast(..) if self.typed.coerced_casts.contains(&node.id) => Category::Into,
            ExprKind::Unary(..)
            | ExprKind::Binary(..)
            | ExprKind::Cast(..)
            | ExprKind::Tuple(_)
            | ExprKind::Array(_)
            | ExprKind::Repeat(..)
            | ExprKind::Closure(_)
            | ExprKind::Coroutine(..)
            | ExprKind::Offset(..) => Category::Rvalue,
            _ => Category::Into,
        }
    }

    pub fn into(&mut self, dest: &Place, node: Node) {
        if node.wrap {
            return self.scoped(node, |this, node| this.into(dest, node));
        }
        if node.steps > 0 {
            let inner = self.before(node);
            let borrow = match self.adjust(node).kind {
                AdjustKind::Never => {
                    let scope = self.top();
                    self.temp(inner, scope);
                    let is_call = inner.steps == 0
                        && matches!(
                            self.kind(node.id),
                            ExprKind::Call(..) | ExprKind::Method(..) | ExprKind::Asm(_)
                        );
                    if !is_call {
                        self.end(End::Unreachable);
                        self.at = self.block();
                    }
                    return;
                }
                AdjustKind::Ref(mutable) => Some(match mutable {
                    true => Borrow::TwoPhase,
                    false => Borrow::Shared,
                }),
                AdjustKind::Raw(_) => None,
                _ => return self.plain(dest, node),
            };
            let spot = self.place(inner);
            let place = self.resolved(&spot);
            let value = match (borrow, self.adjust(node).kind) {
                (Some(borrow), _) => Value::Ref(borrow, place),
                (None, kind) => Value::Raw(kind == AdjustKind::Raw(true), place),
            };
            return self.assign(dest.clone(), value);
        }
        if self.action(node) {
            let is_unit = matches!(
                self.kind(node.id),
                ExprKind::Assign(..) | ExprKind::AssignOp(..)
            );
            if is_unit {
                self.assign_unit(dest);
            }
            return;
        }
        if self.category(node) != Category::Into {
            return self.plain(dest, node);
        }
        let id = node.id;
        match self.kind(id) {
            ExprKind::Block(block) => self.block_into(id, block, dest),
            ExprKind::If(cond, then, otherwise) => {
                let (cond, then) = (self.node(*cond), self.node(*then));
                let depth = self.depth();
                let failure = self.within(Scope::Then(id), |this| {
                    this.if_then(depth, |this| {
                        this.condition(cond);
                        this.into(dest, then);
                    })
                });
                let join = self.block();
                self.goto(join);
                self.at = failure;
                match otherwise {
                    Some(otherwise) => {
                        let node = self.node(*otherwise);
                        self.into(dest, node);
                    }
                    None => self.assign_unit(dest),
                }
                self.goto(join);
                self.at = join;
            }
            ExprKind::Let(pat, init) => {
                let failure = self.if_then(self.depth(), |this| this.fallible_let(*pat, *init));
                let join = self.block();
                for (block, value) in [(self.at, 1), (failure, 0)] {
                    self.at = block;
                    let value = Constant::scalar(Ty::BOOL(), value);
                    self.assign(dest.clone(), Value::Use(Operand::Const(value)));
                    self.goto(join);
                }
                self.at = join;
            }
            ExprKind::Loop(body, _) => {
                let start = self.block();
                self.goto(start);
                self.at = start;
                let body = self.node(*body);
                self.breakable(Some(id), dest.clone(), Some(start), |this| {
                    let unit = Place::var(this.new_var(Ty::UNIT()));
                    this.into(&unit, body);
                    this.goto(start);
                });
            }
            ExprKind::Match(value, arms, _) => self.match_expr(id, *value, arms, dest),
            ExprKind::Binary(op @ (Binary::And | Binary::Or), left, right) => {
                let (left, right) = (self.node(*left), self.node(*right));
                let failure = self.if_then(self.depth(), |this| this.condition(left));
                let is_and = *op == Binary::And;
                let (short, more) = match is_and {
                    true => (failure, self.at),
                    false => (self.at, failure),
                };
                let join = self.block();
                self.at = short;
                let value = Constant::scalar(Ty::BOOL(), !is_and as u128);
                self.assign(dest.clone(), Value::Use(Operand::Const(value)));
                self.goto(join);
                self.at = more;
                self.into(dest, right);
                self.goto(join);
                self.at = join;
            }
            ExprKind::Call(callee, args) => self.call_expr(id, *callee, args, dest),
            ExprKind::Method(callee, _, args) => {
                let list: Vec<ExprId> = [*callee].into_iter().chain(args.iter().copied()).collect();
                self.call_method(id, &list, dest);
            }
            ExprKind::Unary(_, inner) => self.call_method(id, &[*inner], dest),
            ExprKind::Binary(_, left, right) | ExprKind::AssignOp(_, left, right) => {
                self.call_method(id, &[*left, *right], dest)
            }
            ExprKind::Path(_) => self.construct(id, &[], dest),
            ExprKind::Struct(_, fields, rest) => self.struct_expr(id, fields, rest, dest),
            ExprKind::Ref(mutable, inner) | ExprKind::RawRef(mutable, inner) => {
                let is_raw = matches!(self.kind(id), ExprKind::RawRef(..));
                let inner = self.node(*inner);
                let spot = self.place(inner);
                let place = self.resolved(&spot);
                let value = match (is_raw, *mutable) {
                    (true, mutable) => Value::Raw(mutable, place),
                    (false, true) => Value::Ref(Borrow::Mutable, place),
                    (false, false) => Value::Ref(Borrow::Shared, place),
                };
                self.assign(dest.clone(), value);
            }
            ExprKind::Cast(inner, _)
            | ExprKind::Ascribe(inner, _)
            | ExprKind::Use(inner)
            | ExprKind::Drop(inner) => {
                let inner = self.node(*inner);
                self.into(dest, inner);
            }
            ExprKind::Asm(asm) => self.asm(id, asm, dest),
            other => {
                let mut text = format!("{other:?}");
                text.truncate(text.find('(').unwrap_or(text.len()));
                self.problem(format!("{text} can't be lowered yet"));
            }
        }
    }

    fn plain(&mut self, dest: &Place, node: Node) {
        let value = match self.category(node) {
            Category::Constant => Value::Use(Operand::Const(self.constant(node))),
            Category::Place => {
                let spot = self.place(node);
                let place = self.resolved(&spot);
                Value::Use(self.consume(place, spot.ty))
            }
            _ => {
                let scope = self.top();
                self.rvalue(node, scope)
            }
        };
        self.assign(dest.clone(), value);
    }

    pub fn temp(&mut self, node: Node, scope: Option<Scope>) -> VarId {
        if node.wrap {
            return self.scoped(node, |this, node| this.temp(node, scope));
        }
        let ty = self.ty_of(node);
        let var = self.new_var(ty);
        let is_quiet = node.steps == 0
            && match self.kind(node.id) {
                ExprKind::Return(_) | ExprKind::Break(..) | ExprKind::Continue(_) => true,
                ExprKind::Block(block) => block.tail.is_none() && !block.is_target && ty.is_never(),
                _ => false,
            };
        if !is_quiet {
            self.push(Stmt::Live(var));
            self.schedule(scope, var, DropKind::Storage);
        }
        self.into(&Place::var(var), node);
        self.schedule(scope, var, DropKind::Value);
        var
    }

    pub fn operand(&mut self, node: Node, scope: Option<Scope>) -> Operand {
        if node.wrap {
            return self.scoped(node, |this, node| this.operand(node, scope));
        }
        let ty = self.ty_of(node);
        if self.category(node) == Category::Constant && !self.needs_drop(ty) {
            return Operand::Const(self.constant(node));
        }
        if node.steps == 0
            && let Some((Named::Local(local), _)) = self.typed.values.get(&node.id)
            && let Some(known) = self.vars.get(local).copied()
            && !self.body.vars[known.var as usize].mutable
            && !self.guarded.contains(local)
            && self.solver.is_copy(self.env, ty)
        {
            return Operand::Copy(Place::var(known.var));
        }
        Operand::Move(Place::var(self.temp(node, scope)))
    }

    fn operands(&mut self, list: &[ExprId]) -> Vec<Operand> {
        let scope = self.top();
        list.iter()
            .map(|id| {
                let node = self.node(*id);
                self.operand(node, scope)
            })
            .collect()
    }

    fn arguments(&mut self, list: &[ExprId]) -> Vec<Operand> {
        let scope = self.top();
        let mut made = Vec::with_capacity(list.len());
        for id in list {
            let node = self.node(*id);
            if node.steps == 0
                && !self.typed.callees.contains_key(id)
                && let ExprKind::Unary(Unary::Deref, inner) = self.kind(*id)
                && !self.is_sized(self.ty_of(node))
            {
                let inner = self.node(*inner);
                let var = self.temp(inner, scope);
                made.push(Operand::Move(Place::var(var).with(Part::Deref)));
                continue;
            }
            made.push(self.operand(node, scope));
        }
        made
    }

    fn is_sized(&mut self, ty: Ty) -> bool {
        match ty.kind() {
            TyKind::Str | TyKind::Slice(_) | TyKind::Dyn(..) => false,
            TyKind::Param(..) => {
                let goal = self.solver.trait_goal(self.solver.lang.sized, ty);
                self.solver.evaluate(self.env, goal, 0) == Answer::Yes
            }
            _ => true,
        }
    }

    pub fn place(&mut self, node: Node) -> Spot {
        if node.wrap {
            return self.scoped(node, |this, node| this.place(node));
        }
        let id = node.id;
        let ty = self.ty_of(node);
        let scope = match self.regions.temps[id as usize] {
            Some(scope) => scope,
            None => {
                self.problem("no scope was found for this expression".to_owned());
                self.top()
            }
        };
        if node.steps > 0 {
            match self.adjust(node).kind {
                AdjustKind::Deref => {
                    let spot = self.place(self.before(node));
                    return self.deref(spot);
                }
                AdjustKind::Overloaded(mutable) => {
                    let spot = self.place(self.before(node));
                    let place = self.resolved(&spot);
                    let borrow = match mutable {
                        true => Borrow::Mutable,
                        false => Borrow::Shared,
                    };
                    let source = Ty::reference(spot.ty, mutable);
                    let source = self.hold(source, Value::Ref(borrow, place));
                    let method = self.index.ops[if mutable { "deref_mut" } else { "deref" }].1;
                    let args = vec![Operand::Move(source)];
                    let func = fn_constant(method, super::ty::Args::of_types([spot.ty]));
                    return self.call_place(func, args, ty, mutable, scope);
                }
                _ => {}
            }
        } else {
            match self.kind(id) {
                ExprKind::Path(_) => match self.typed.values.get(&id) {
                    Some((Named::Local(local), _)) => return self.local(*local),
                    Some((Named::Static(item), _)) => {
                        let is_thread = self.solver.types.has_attribute(*item, "thread_local");
                        let pointer = Ty::pointer(ty, true);
                        let value = match is_thread {
                            true => Value::ThreadLocal(*item),
                            false => Value::Use(Operand::Const(Constant {
                                ty: pointer,
                                kind: Literal::Static(*item),
                            })),
                        };
                        let place = self.hold(pointer, value);
                        let spot = self.spot(place.var);
                        return self.deref(spot);
                    }
                    _ => {}
                },
                ExprKind::Field(inner, _) => {
                    let inner = self.node(*inner);
                    let mut spot = self.place(inner);
                    let field = self.typed.fields.get(&id).map_or(0, |list| list[0]);
                    spot.parts.push(Part::Field(field, ty));
                    spot.ty = ty;
                    return spot;
                }
                ExprKind::Index(base, index) => {
                    if let Some((method, args)) = self.typed.callees.get(&id) {
                        let mutable = self.ends_mutable(*base);
                        let operands = self.operands(&[*base, *index]);
                        let func = fn_constant(*method, *args);
                        return self.call_place(func, operands, ty, mutable, scope);
                    }
                    let (base, index) = (self.node(*base), self.node(*index));
                    let mut spot = self.place(base);
                    let place = self.resolved(&spot);
                    let index = match self.operand(index, scope) {
                        Operand::Copy(place) | Operand::Move(place) if place.parts.is_empty() => {
                            place.var
                        }
                        other => self.hold(Ty::USIZE(), Value::Use(other)).var,
                    };
                    let len = self.length(place, spot.ty);
                    let value = Operand::Copy(Place::var(index));
                    let fine = Value::Binary(Op::Lt, value.clone(), len.clone());
                    let fine = self.hold(Ty::BOOL(), fine);
                    self.assert(fine, true, Failure::Bounds { len, index: value });
                    spot.parts.push(Part::Index(index));
                    spot.ty = ty;
                    return spot;
                }
                ExprKind::Unary(Unary::Deref, inner) => {
                    if let Some((method, args)) = self.typed.callees.get(&id) {
                        let mutable = self.ends_mutable(*inner);
                        let operands = self.operands(&[*inner]);
                        let func = fn_constant(*method, *args);
                        return self.call_place(func, operands, ty, mutable, scope);
                    }
                    let inner = self.node(*inner);
                    let spot = self.place(inner);
                    return self.deref(spot);
                }
                ExprKind::Ascribe(inner, _) => {
                    let inner = self.node(*inner);
                    return self.place(inner);
                }
                _ => {}
            }
        }
        let var = self.temp(node, scope);
        self.spot(var)
    }

    fn ends_mutable(&self, id: ExprId) -> bool {
        matches!(self.ty_of(self.node(id)).kind(), TyKind::Ref(_, _, true))
    }

    fn call_place(
        &mut self,
        func: Operand,
        args: Vec<Operand>,
        ty: Ty,
        mutable: bool,
        scope: Option<Scope>,
    ) -> Spot {
        let var = self.new_var(Ty::reference(ty, mutable));
        self.push(Stmt::Live(var));
        self.schedule(scope, var, DropKind::Storage);
        self.call(&Place::var(var), func, args, false);
        let spot = self.spot(var);
        self.deref(spot)
    }

    pub fn length(&mut self, mut place: Place, ty: Ty) -> Operand {
        if let TyKind::Array(_, count) = ty.kind() {
            return Operand::Const(Constant::konst(Ty::USIZE(), *count));
        }
        let mut pointer = None;
        if place.parts.last() == Some(&Part::Deref) {
            place.parts.pop();
            let is_box = match place.ty(self.solver, &self.body.vars) {
                Some(ty) => matches!(ty.kind(), TyKind::Adt(..)),
                None => false,
            };
            if is_box {
                place.parts.push(Part::Deref);
            } else {
                pointer = Some(place.clone());
            }
        }
        let pointer = match pointer {
            Some(pointer) => pointer,
            None => self.hold(Ty::pointer(ty, false), Value::Raw(false, place)),
        };
        let value = Value::Unary(OneOp::Metadata, Operand::Copy(pointer));
        Operand::Copy(self.hold(Ty::USIZE(), value))
    }

    pub fn assert(&mut self, cond: Place, expected: bool, failure: Failure) {
        let next = self.block();
        self.end(End::Assert {
            cond: Operand::Move(cond),
            expected,
            failure: Box::new(failure),
            next,
            unwind: Unwind::Continue,
        });
        self.may_unwind(self.at);
        self.at = next;
    }

    pub fn call(&mut self, dest: &Place, func: Operand, args: Vec<Operand>, diverges: bool) {
        let next = self.block();
        let block = self.at;
        let moved = args.clone();
        self.end(End::Call(Box::new(Call {
            func,
            args,
            dest: dest.clone(),
            next: (!diverges).then_some(next),
            unwind: Unwind::Continue,
        })));
        self.may_unwind(block);
        self.note_moved(&moved);
        self.at = next;
    }

    fn call_method(&mut self, id: ExprId, list: &[ExprId], dest: &Place) {
        let Some((method, args)) = self.typed.callees.get(&id) else {
            return self.problem("this call has no known target".to_owned());
        };
        let operands = self.arguments(list);
        let diverges = self.typed.exprs[id as usize].is_some_and(Ty::is_never);
        self.call(dest, fn_constant(*method, *args), operands, diverges);
    }

    fn call_expr(&mut self, id: ExprId, callee: ExprId, args: &'t [ExprId], dest: &Place) {
        let diverges = self.typed.exprs[id as usize].is_some_and(Ty::is_never);
        let node = self.node(callee);
        let scope = self.top();
        if let Some((method, types)) = self.typed.callees.get(&id) {
            let func = self.operand(node, scope);
            let operands = self.operands(args);
            let types_of = args.iter().map(|arg| self.ty_of(self.node(*arg)));
            let ty = Ty::tuple(types_of);
            let var = self.new_var(ty);
            self.push(Stmt::Live(var));
            self.schedule(scope, var, DropKind::Storage);
            self.assign(Place::var(var), Value::Make(Shape::Tuple, operands));
            self.schedule(scope, var, DropKind::Value);
            let operands = vec![func, Operand::Move(Place::var(var))];
            return self.call(dest, fn_constant(*method, *types), operands, diverges);
        }
        let mut wrote = None;
        if node.steps == 0
            && let ExprKind::Path(_) = self.kind(callee)
            && let Some((named, _)) = self.typed.values.get(&callee)
        {
            match named {
                Named::Ctor(_) => return self.construct(callee, args, dest),
                Named::Fn(item) if self.solver.types.has_attribute(*item, "rustc_intrinsic") => {
                    let name = self.solver.types.name(*item);
                    wrote = match self.solver.types.session.interner.text(name) {
                        "write_via_move" => Some(false),
                        "write_box_via_move" => Some(true),
                        _ => None,
                    };
                }
                _ => {}
            }
        }
        if let (Some(is_box), &[pointer, value]) = (wrote, args) {
            let (pointer, value) = (self.node(pointer), self.node(value));
            let var = self.temp(pointer, scope);
            let spot = self.spot(var);
            let mut spot = self.deref(spot);
            if is_box {
                for field in [1, 0] {
                    let ty = self.field_ty(spot.ty, 0, field);
                    spot.parts.push(Part::Field(field, ty));
                    spot.ty = ty;
                }
            }
            let place = self.resolved(&spot);
            self.into(&place, value);
            if is_box {
                let value = Value::Use(Operand::Move(Place::var(var)));
                self.assign(dest.clone(), value);
            } else {
                self.assign_unit(dest);
            }
            return;
        }
        let func = self.operand(node, scope);
        let operands = self.arguments(args);
        self.call(dest, func, operands, diverges);
    }

    fn construct(&mut self, id: ExprId, args: &[ExprId], dest: &Place) {
        let ty = match self.typed.exprs[id as usize].map(Ty::kind) {
            Some(TyKind::FnDef(ctor, args)) => {
                let (FnItem::Struct(item) | FnItem::Variant(item, _) | FnItem::Fn(item)) = *ctor;
                Some((item, *args))
            }
            Some(TyKind::Adt(item, args)) => Some((*item, *args)),
            _ => None,
        };
        let (Some((item, types)), Some((Named::Ctor(ctor), _))) = (ty, self.typed.values.get(&id))
        else {
            return self.problem("this isn't a constructor".to_owned());
        };
        let variant = match ctor {
            FnItem::Variant(_, variant) => *variant,
            _ => 0,
        };
        let operands = self.operands(args);
        let shape = Shape::Adt(item, variant, types, None);
        self.assign(dest.clone(), Value::Make(shape, operands));
    }

    fn struct_expr(
        &mut self,
        id: ExprId,
        given: &'t [(super::token::Symbol, ExprId)],
        rest: &Rest,
        dest: &Place,
    ) {
        let ty = self.typed.exprs[id as usize].unwrap_or(Ty::ERROR());
        let TyKind::Adt(item, args) = ty.kind() else {
            return self.problem("this isn't a struct".to_owned());
        };
        let variant = match self.typed.values.get(&id) {
            Some((Named::Ctor(FnItem::Variant(_, variant)), _)) => *variant,
            _ => 0,
        };
        let list: Vec<ExprId> = given.iter().map(|field| field.1).collect();
        let places = self.typed.fields.get(&id).cloned().unwrap_or_default();
        let is_union = matches!(
            self.solver.types.kind(*item),
            super::ast::ItemKind::Union(..)
        );
        let operands = self.operands(&list);
        if is_union {
            let shape = Shape::Adt(*item, 0, *args, places.first().copied());
            return self.assign(dest.clone(), Value::Make(shape, operands));
        }
        let count = self.solver.fields(*item)[variant as usize].len();
        let mut all: Vec<Option<Operand>> = vec![None; count];
        for (place, operand) in places.into_iter().zip(operands) {
            all[place as usize] = Some(operand);
        }
        if let Rest::Base(base) = rest {
            let base = self.node(*base);
            let spot = self.place(base);
            for (index, slot) in all.iter_mut().enumerate() {
                if slot.is_some() {
                    continue;
                }
                let ty = self.field_ty(spot.ty, variant, index as u32);
                let mut field = spot.clone();
                field.parts.push(Part::Field(index as u32, ty));
                let place = self.resolved(&field);
                *slot = Some(self.consume(place, ty));
            }
        }
        let mut operands = Vec::with_capacity(count);
        for (index, slot) in all.into_iter().enumerate() {
            operands.push(match slot {
                Some(operand) => operand,
                None => Operand::Const(Constant {
                    ty: self.field_ty(ty, variant, index as u32),
                    kind: Literal::Body(Source::Default(*item, index as u32), *args),
                }),
            });
        }
        let shape = Shape::Adt(*item, variant, *args, None);
        self.assign(dest.clone(), Value::Make(shape, operands));
    }

    pub fn rvalue(&mut self, node: Node, scope: Option<Scope>) -> Value {
        if node.wrap {
            return self.scoped(node, |this, node| this.rvalue(node, scope));
        }
        let ty = self.ty_of(node);
        if self.category(node) != Category::Rvalue {
            return Value::Use(self.operand(node, scope));
        }
        if node.steps > 0 {
            let cast = match self.adjust(node).kind {
                AdjustKind::Unsize => Cast::Unsize,
                AdjustKind::Reify => Cast::Reify,
                AdjustKind::Closure => Cast::Closure,
                AdjustKind::Unsafe => Cast::Unsafe,
                _ => Cast::MutToConst,
            };
            let operand = self.operand(self.before(node), scope);
            return Value::Cast(cast, operand, ty);
        }
        match self.kind(node.id) {
            ExprKind::Unary(op, inner) => {
                let inner = self.node(*inner);
                let operand = self.operand(inner, scope);
                if *op == Unary::Not {
                    return Value::Unary(OneOp::Not, operand);
                }
                if let TyKind::Int(int) = ty.kind()
                    && self.checks
                    && int.signed()
                {
                    let lowest = Operand::Const(Constant::scalar(ty, lowest(*int)));
                    let bad = Value::Binary(Op::Eq, operand.copied(), lowest);
                    let bad = self.hold(Ty::BOOL(), bad);
                    self.assert(bad, false, Failure::NegOverflow);
                }
                Value::Unary(OneOp::Neg, operand)
            }
            ExprKind::Binary(op, left, right) => {
                let (left, right) = (self.node(*left), self.node(*right));
                let (left_ty, right_ty) = (self.ty_of(left), self.ty_of(right));
                let left = self.operand(left, scope);
                let right = self.operand(right, scope);
                self.binary(*op, left_ty, left, right_ty, right)
            }
            ExprKind::Cast(inner, _) => {
                let inner = self.node(*inner);
                let from = self.ty_of(inner);
                let mut operand = self.operand(inner, scope);
                if self.is_enum(from)
                    && let TyKind::Adt(item, _) = from.kind()
                {
                    let place = match operand {
                        Operand::Copy(place) | Operand::Move(place) => place,
                        Operand::Const(_) => self.hold(from, Value::Use(operand)),
                    };
                    let ty = self.solver.types.discriminant(*item);
                    operand = Operand::Move(self.hold(ty, Value::Discriminant(place)));
                }
                Value::Cast(Cast::As, operand, ty)
            }
            ExprKind::Tuple(list) => {
                let operands = self.operands_in(list, scope);
                Value::Make(Shape::Tuple, operands)
            }
            ExprKind::Array(list) => {
                let operands = self.operands_in(list, scope);
                let inner = match ty.kind() {
                    TyKind::Array(inner, _) => *inner,
                    _ => Ty::ERROR(),
                };
                Value::Make(Shape::Array(inner), operands)
            }
            ExprKind::Repeat(inner, _) => {
                let inner = self.node(*inner);
                let TyKind::Array(element, count) = ty.kind() else {
                    self.problem("this isn't an array".to_owned());
                    return Value::Make(Shape::Tuple, Vec::new());
                };
                if count.as_bits() != Some(0) {
                    return Value::Repeat(self.operand(inner, scope), *count);
                }
                if self.category(inner) != Category::Constant
                    && let Operand::Move(place) = self.operand(inner, scope)
                {
                    let next = self.block();
                    self.end(End::Drop {
                        place: place.clone(),
                        next,
                        unwind: Unwind::Continue,
                    });
                    self.may_unwind(self.at);
                    self.at = next;
                    self.note_moved(&[Operand::Move(place)]);
                }
                Value::Make(Shape::Array(*element), Vec::new())
            }
            ExprKind::Closure(_) | ExprKind::Coroutine(..) => {
                let id = self.typed.closures[&node.id];
                let operands = self.captured(id);
                let shape = match ty.kind() {
                    TyKind::Closure(id, args) => Shape::Closure(*id, *args),
                    TyKind::Coroutine(id, args) => Shape::Coroutine(*id, *args),
                    _ => {
                        self.problem("this isn't a closure".to_owned());
                        Shape::Tuple
                    }
                };
                Value::Make(shape, operands)
            }
            ExprKind::Offset(ty, _) => {
                let ty = self.typed.types.get(ty).copied().unwrap_or(Ty::ERROR());
                let found = self.typed.fields.get(&node.id).cloned().unwrap_or_default();
                let mut found = found.into_iter();
                let mut steps = Vec::new();
                let mut inside = ty;
                while let Some(first) = found.next() {
                    let (variant, field) = match self.is_enum(inside) {
                        true => (first, found.next().unwrap_or(0)),
                        false => (0, first),
                    };
                    steps.push((variant, field));
                    inside = self.field_ty(inside, variant, field);
                }
                Value::Offset(ty, steps)
            }
            _ => {
                self.problem("this value can't be lowered".to_owned());
                Value::Make(Shape::Tuple, Vec::new())
            }
        }
    }

    fn operands_in(&mut self, list: &[ExprId], scope: Option<Scope>) -> Vec<Operand> {
        list.iter()
            .map(|id| {
                let node = self.node(*id);
                self.operand(node, scope)
            })
            .collect()
    }

    pub fn binary(
        &mut self,
        op: Binary,
        ty: Ty,
        left: Operand,
        right_ty: Ty,
        right: Operand,
    ) -> Value {
        let op = match op {
            Binary::Add => Op::Add,
            Binary::Sub => Op::Sub,
            Binary::Mul => Op::Mul,
            Binary::Div => Op::Div,
            Binary::Rem => Op::Rem,
            Binary::BitAnd | Binary::And => Op::And,
            Binary::BitOr | Binary::Or => Op::Or,
            Binary::BitXor => Op::Xor,
            Binary::Shl => Op::Shl,
            Binary::Shr => Op::Shr,
            Binary::Eq => Op::Eq,
            Binary::Ne => Op::Ne,
            Binary::Lt => Op::Lt,
            Binary::Le => Op::Le,
            Binary::Gt => Op::Gt,
            Binary::Ge => Op::Ge,
        };
        let TyKind::Int(int) = ty.kind() else {
            return Value::Binary(op, left, right);
        };
        match op {
            Op::Add | Op::Sub | Op::Mul if self.checks => {
                let pair = Ty::tuple([ty, Ty::BOOL()]);
                let pair = self.hold(pair, Value::Checked(op, left, right));
                let failed = pair.clone().with(Part::Field(1, Ty::BOOL()));
                self.assert(failed, false, Failure::Overflow(op));
                Value::Use(Operand::Move(pair.with(Part::Field(0, ty))))
            }
            Op::Shl | Op::Shr if self.checks => {
                let mut amount = right.copied();
                let mut amount_ty = right_ty;
                if let TyKind::Int(by) = right_ty.kind()
                    && by.signed()
                {
                    amount_ty = Ty::int(unsigned(*by));
                    let value = Value::Cast(Cast::As, amount, amount_ty);
                    amount = Operand::Move(self.hold(amount_ty, value));
                }
                let bits = Constant::scalar(amount_ty, int.bits() as u128);
                let fine = Value::Binary(Op::Lt, amount, Operand::Const(bits));
                let fine = self.hold(Ty::BOOL(), fine);
                self.assert(fine, true, Failure::Overflow(op));
                Value::Binary(op, left, right)
            }
            Op::Div | Op::Rem => {
                let zero = Operand::Const(Constant::scalar(ty, 0));
                let is_zero = Value::Binary(Op::Eq, right.copied(), zero);
                let is_zero = self.hold(Ty::BOOL(), is_zero);
                let failure = match op {
                    Op::Div => Failure::DivideByZero,
                    _ => Failure::RemainderByZero,
                };
                self.assert(is_zero, false, failure);
                if int.signed() {
                    let ones = Operand::Const(Constant::scalar(ty, mask(ty, u128::MAX)));
                    let lowest = Operand::Const(Constant::scalar(ty, lowest(*int)));
                    let by_ones = Value::Binary(Op::Eq, right.copied(), ones);
                    let by_ones = self.hold(Ty::BOOL(), by_ones);
                    let is_lowest = Value::Binary(Op::Eq, left.copied(), lowest);
                    let is_lowest = self.hold(Ty::BOOL(), is_lowest);
                    let both =
                        Value::Binary(Op::And, Operand::Move(by_ones), Operand::Move(is_lowest));
                    let both = self.hold(Ty::BOOL(), both);
                    self.assert(both, false, Failure::Overflow(op));
                }
                Value::Binary(op, left, right)
            }
            _ => Value::Binary(op, left, right),
        }
    }

    pub fn constant(&mut self, node: Node) -> Constant {
        let ty = self.ty_of(node);
        match self.kind(node.id) {
            ExprKind::Lit(lit) => self.literal(lit, ty, false),
            ExprKind::Unary(_, inner) => match self.kind(*inner) {
                ExprKind::Lit(lit) => self.literal(lit, ty, true),
                _ => Constant::zero(Ty::ERROR()),
            },
            ExprKind::Const(inner) => self.inline_const(*inner),
            ExprKind::Path(_) => {
                let Some((named, args)) = self.typed.values.get(&node.id) else {
                    self.problem("this name wasn't checked".to_owned());
                    return Constant::zero(Ty::ERROR());
                };
                self.named(*named, *args, ty)
            }
            _ => {
                self.problem("this constant can't be lowered".to_owned());
                Constant::zero(Ty::ERROR())
            }
        }
    }

    pub fn named(&mut self, named: Named, args: super::ty::Args, ty: Ty) -> Constant {
        match named {
            Named::Const(item) => Constant {
                ty,
                kind: Literal::Body(Source::Item(item), args),
            },
            Named::Param(index) => {
                let value: Const = self.item_args()[index as usize].konst();
                Constant::konst(ty, value)
            }
            _ => Constant::zero(ty),
        }
    }

    pub fn literal(&mut self, lit: &Lit, ty: Ty, negative: bool) -> Constant {
        let sign = |bits: u128| match negative {
            true => bits.wrapping_neg(),
            false => bits,
        };
        let float = |float: Float, value: f64, text: Option<&str>| {
            let bits = match (float, text) {
                (Float::F32, Some(text)) => text.parse::<f32>().ok()?.to_bits() as u128,
                (Float::F32, None) => (value as f32).to_bits() as u128,
                (Float::F64, Some(text)) => text.parse::<f64>().ok()?.to_bits() as u128,
                (Float::F64, None) => value.to_bits() as u128,
                _ => return None,
            };
            Some(bits ^ (u128::from(negative) << (float.bits() - 1)))
        };
        let kind = match (lit, ty.kind()) {
            (Lit::Int(value, _), TyKind::Float(kind)) => {
                float(*kind, *value as f64, None).map(Literal::Scalar)
            }
            (Lit::Float(digits, _), TyKind::Float(kind)) => {
                let text = self.solver.types.session.interner.text(*digits);
                let text = text.replace('_', "");
                float(*kind, 0.0, Some(&text)).map(Literal::Scalar)
            }
            (Lit::Int(value, _), _) => Some(Literal::Scalar(mask(ty, sign(*value)))),
            (Lit::Byte(value), _) => Some(Literal::Scalar(*value as u128)),
            (Lit::Char(value), _) => Some(Literal::Scalar(*value as u128)),
            (Lit::Bool(value), _) => Some(Literal::Scalar(*value as u128)),
            (Lit::Str(text), _) => Some(Literal::Str(*text)),
            (Lit::Bytes(bytes), _) => Some(Literal::Bytes(bytes[..].into())),
            (Lit::CStr(bytes), _) => Some(Literal::CStr(bytes[..].into())),
            _ => None,
        };
        let Some(kind) = kind else {
            let ty = self.solver.types.show(ty, &[]);
            self.problem(format!("a literal of type {ty} isn't supported yet"));
            return Constant::scalar(Ty::ERROR(), 0);
        };
        Constant { ty, kind }
    }

    fn asm(&mut self, id: ExprId, asm: &'t hir::Asm, dest: &Place) {
        let diverges = self.typed.exprs[id as usize].is_some_and(Ty::is_never);
        let scope = self.top();
        let next = self.block();
        let mut operands = Vec::with_capacity(asm.operands.len());
        let mut labels = Vec::new();
        for (name, operand) in &asm.operands {
            let made = match operand {
                hir::Operand::In(reg, value) => {
                    let value = self.node(*value);
                    AsmOperand::In(reg.clone(), self.operand(value, scope))
                }
                hir::Operand::Out(reg, late, value) => {
                    let place = value.map(|value| self.asm_place(value));
                    AsmOperand::Out(reg.clone(), *late, place)
                }
                hir::Operand::InOut(reg, late, value) => {
                    let place = self.asm_place(*value);
                    let value = Operand::Copy(place.clone());
                    AsmOperand::InOut(reg.clone(), *late, value, Some(place))
                }
                hir::Operand::Split(reg, late, value, output) => {
                    let value = self.node(*value);
                    let value = self.operand(value, scope);
                    let place = output.map(|output| self.asm_place(output));
                    AsmOperand::InOut(reg.clone(), *late, value, place)
                }
                hir::Operand::Const(value) => AsmOperand::Const(self.inline_const(*value)),
                hir::Operand::Sym(value) => match self.typed.values.get(value) {
                    Some((Named::Static(item), _)) => AsmOperand::Static(*item),
                    _ => {
                        let ty = self.typed.exprs[*value as usize].unwrap_or(Ty::ERROR());
                        AsmOperand::Fn(Constant::zero(ty))
                    }
                },
                hir::Operand::Label(value) => {
                    let block = self.block();
                    labels.push((block, *value));
                    AsmOperand::Label(block)
                }
            };
            operands.push((*name, made));
        }
        let start = self.at;
        for (block, value) in &labels {
            self.at = *block;
            let unit = Place::var(self.new_var(Ty::UNIT()));
            let value = self.node(*value);
            self.into(&unit, value);
            self.goto(next);
        }
        self.at = start;
        if !diverges {
            self.assign_unit(dest);
        }
        let unwinds = asm
            .options
            .iter()
            .any(|option| self.solver.types.session.interner.text(*option) == "may_unwind");
        let falls = !asm
            .options
            .iter()
            .any(|option| self.solver.types.session.interner.text(*option) == "noreturn");
        self.end(End::Asm(Box::new(Asm {
            kind: asm.kind,
            template: asm.template.clone(),
            operands,
            options: asm.options.clone(),
            clobbers: asm.clobbers.clone(),
            next: (falls && asm.kind == hir::AsmKind::Inline).then_some(next),
            unwind: Unwind::Continue,
        })));
        if unwinds {
            self.may_unwind(start);
        }
        self.at = next;
    }

    fn asm_place(&mut self, id: ExprId) -> Place {
        let node = self.node(id);
        let spot = self.place(node);
        self.resolved(&spot)
    }
}
