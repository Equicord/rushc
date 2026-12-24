use super::ast::ItemKind;
use super::build::{Made, build_item, build_signature};
use super::check::{Index, Typed, check_body, check_signature};
use super::collect::Origin;
use super::elaborate;
use super::hir::SignatureKind;
use super::layout::Layout;
use super::mir::{
    Body, Cast, End, Literal, OneOp, Op, Operand, Part, RETURN, Shape, Source, Stmt, Value,
};
use super::resolve::{CrateId, ItemId, Problem};
use super::solve::{Found, Solver};
use super::ty::{
    Arg, Args, Const, ConstDef, ConstKind, Flags, FnItem, Fold, Folder, Map, Set, Ty, TyKind,
    Value as ConstValue, strip, subst,
};
use std::mem::take;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq)]
pub enum Fault {
    TooBig,
    Unsized,
    Generic,
    Invalid(&'static str),
    Missing(&'static str),
}

pub struct Program<'s> {
    pub solver: Solver<'s>,
    pub index: Index,
    pub krate: CrateId,
    pub checked: Set<CrateId>,
    bodies: Map<Source, Rc<Body>>,
    ready: Map<Source, Rc<Body>>,
    built: Set<(ItemId, bool)>,
    pub layouts: Map<Ty, Result<Rc<Layout>, Fault>>,
    pub unsized_tails: Map<ItemId, bool>,
    pub tags: Map<ItemId, Rc<[u128]>>,
    values: Map<(Source, Args), Result<Const, Fault>>,
}

const UNEVALUATED: Fault = Fault::Missing("constant evaluation");

#[derive(Clone, Copy)]
enum Local {
    Bits(u128),
    Checked(u128, bool),
    Variant(ItemId, u32),
    Text(Const),
}

impl Local {
    fn bits(self) -> Result<u128, Fault> {
        match self {
            Local::Bits(bits) => Ok(bits),
            _ => Err(UNEVALUATED),
        }
    }

    fn from_const(value: Const) -> Result<Local, Fault> {
        match value.kind() {
            ConstKind::Value(_, ConstValue::Str(_)) => Ok(Local::Text(value)),
            _ => value.as_bits().map(Local::Bits).ok_or(UNEVALUATED),
        }
    }
}

fn width(ty: Ty) -> Result<u32, Fault> {
    match ty.kind() {
        TyKind::Int(int) => Ok(int.bits()),
        TyKind::Bool => Ok(1),
        TyKind::Char => Ok(32),
        _ => Err(UNEVALUATED),
    }
}

fn extend(ty: Ty, bits: u128) -> Result<u128, Fault> {
    let shift = 128 - width(ty)?;
    let high = bits << shift;
    Ok(if matches!(ty.kind(), TyKind::Int(int) if int.signed()) {
        ((high as i128) >> shift) as u128
    } else {
        high >> shift
    })
}

fn binary(op: Op, ty: Ty, left: u128, right: u128) -> Result<(u128, bool), Fault> {
    let bits = width(ty)?;
    let mask = u128::MAX >> (128 - bits);
    let signed = matches!(ty.kind(), TyKind::Int(int) if int.signed());
    let a = extend(ty, left)? as i128;
    let b = extend(ty, right)? as i128;
    let invalid = Fault::Invalid("invalid constant arithmetic");
    let (value, overflow) = match op {
        Op::Add | Op::Sub | Op::Mul if signed => {
            let (value, overflow) = match op {
                Op::Add => a.overflowing_add(b),
                Op::Sub => a.overflowing_sub(b),
                _ => a.overflowing_mul(b),
            };
            (value as u128, overflow)
        }
        Op::Add => left.overflowing_add(right),
        Op::Sub => left.overflowing_sub(right),
        Op::Mul => left.overflowing_mul(right),
        Op::Div | Op::Rem if signed && a == (i128::MIN >> (128 - bits)) && b == -1 => {
            return Err(invalid);
        }
        Op::Div if signed => (a.checked_div(b).ok_or(invalid)? as u128, false),
        Op::Rem if signed => (a.checked_rem(b).ok_or(invalid)? as u128, false),
        Op::Div => (left.checked_div(right).ok_or(invalid)?, false),
        Op::Rem => (left.checked_rem(right).ok_or(invalid)?, false),
        Op::And => return Ok((left & right, false)),
        Op::Or => return Ok((left | right, false)),
        Op::Xor => return Ok((left ^ right, false)),
        Op::Shl | Op::Shr => {
            let shift = right % bits as u128;
            let value = match op {
                Op::Shl => left << shift,
                _ if signed => (a >> shift) as u128,
                _ => left >> shift,
            };
            return Ok((value & mask, right >= bits as u128));
        }
        _ => {
            let order = if signed { a.cmp(&b) } else { left.cmp(&right) };
            let yes = match op {
                Op::Eq => order.is_eq(),
                Op::Ne => order.is_ne(),
                Op::Lt => order.is_lt(),
                Op::Le => order.is_le(),
                Op::Gt => order.is_gt(),
                Op::Ge => order.is_ge(),
                _ => unreachable!(),
            };
            return Ok((yes as u128, false));
        }
    };
    Ok((value & mask, overflow || extend(ty, value)? != value))
}

#[test]
fn integer_constants() {
    use super::ty::Int;

    let signed = Ty::int(Int::I8);
    let unsigned = Ty::int(Int::U8);
    assert_eq!(binary(Op::Add, signed, 127, 1), Ok((128, true)));
    assert_eq!(binary(Op::Add, signed, 255, 1), Ok((0, false)));
    assert_eq!(binary(Op::Add, unsigned, 255, 1), Ok((0, true)));
    assert_eq!(binary(Op::Sub, signed, 128, 1), Ok((127, true)));
    assert_eq!(binary(Op::Mul, signed, 192, 2), Ok((128, false)));
    assert_eq!(binary(Op::Shr, signed, 128, 1), Ok((192, false)));
    assert_eq!(binary(Op::Shr, unsigned, 128, 1), Ok((64, false)));
    assert_eq!(binary(Op::Shl, unsigned, 1, 8), Ok((1, true)));
    assert_eq!(binary(Op::Lt, signed, 255, 0), Ok((1, false)));
    assert!(binary(Op::Div, signed, 128, 255).is_err());
    assert!(binary(Op::Rem, unsigned, 1, 0).is_err());
    assert!(binary(Op::Div, Ty::int(Int::I128), 1 << 127, u128::MAX).is_err());
}

struct Values<'a, 's> {
    program: &'a mut Program<'s>,
}

impl Folder for Values<'_, '_> {
    fn ty(&mut self, ty: Ty) -> Ty {
        match ty.has(Flags::UNEVALUATED) {
            true => ty.fold_parts(self),
            false => ty,
        }
    }

    fn konst(&mut self, value: Const) -> Const {
        if !value.has(Flags::UNEVALUATED) {
            return value;
        }
        let value = value.fold_parts(self);
        self.program.value(value).unwrap_or(value)
    }
}

impl<'s> Program<'s> {
    pub fn new(mut solver: Solver<'s>, krate: CrateId) -> Program<'s> {
        solver.index();
        let index = Index::new(&mut solver);
        solver.enter(krate, true);
        Program {
            solver,
            index,
            krate,
            checked: Set::default(),
            bodies: Map::default(),
            ready: Map::default(),
            built: Set::default(),
            layouts: Map::default(),
            unsized_tails: Map::default(),
            tags: Map::default(),
            values: Map::default(),
        }
    }

    pub fn normal<T: Fold + PartialEq>(&mut self, value: T) -> T {
        let mut value = value;
        loop {
            let flags = value.all_flags();
            if !flags.has(Flags::PROJECTION)
                && !flags.has(Flags::OPAQUE)
                && !flags.has(Flags::UNEVALUATED)
            {
                return value;
            }
            let made = self.solver.normalize_closed(0, value);
            let missing = take(&mut self.solver.missing);
            if !missing.is_empty() {
                for id in missing {
                    let types = &self.solver.types;
                    let owner = types.opaques[id as usize].owner;
                    let owners = match types.kind(owner) {
                        ItemKind::TypeAlias { .. } => (0..types.session.items.len() as ItemId)
                            .filter(|&item| types.crate_of(item) == types.crate_of(owner))
                            .filter(|&item| types.has_attribute(item, "define_opaque"))
                            .collect(),
                        _ => vec![owner],
                    };
                    for owner in owners {
                        self.build(owner, true);
                    }
                    self.solver.hidden.entry(id).or_insert(Ty::ERROR());
                }
                continue;
            }
            let made = made.fold(&mut Values { program: self });
            if made == value {
                return value;
            }
            value = made;
        }
    }

    pub fn captures(&mut self, ty: Ty) -> Vec<Ty> {
        let TyKind::Closure(id, args) = ty.kind() else {
            return Vec::new();
        };
        let list = self.solver.closures[*id as usize].captures.clone();
        let list = list.unwrap_or_default();
        list.into_iter()
            .map(|ty| self.normal(subst(ty, args)))
            .collect()
    }

    pub fn explicit_tags(&mut self, item: ItemId) -> Vec<bool> {
        match &self.solver.types.signature(item).kind {
            SignatureKind::Enum(variants) => variants
                .iter()
                .map(|variant| variant.value.is_some())
                .collect(),
            _ => Vec::new(),
        }
    }

    pub fn tag_value(&mut self, item: ItemId, variant: u32) -> Result<u128, Fault> {
        self.evaluate(Source::Discriminant(item, variant), Args::empty())?
            .as_bits()
            .ok_or(Fault::Missing("constant evaluation"))
    }

    pub fn bits(&mut self, value: Const) -> Result<u128, Fault> {
        self.value(value)?.as_bits().ok_or(Fault::Generic)
    }

    fn value(&mut self, value: Const) -> Result<Const, Fault> {
        let ConstKind::Unevaluated(def, args) = value.kind() else {
            return Ok(value);
        };
        if args.has(Flags::PARAM) || args.has(Flags::INFER) {
            return Err(Fault::Generic);
        }
        let source = match *def {
            ConstDef::Item(item) => Source::Item(item),
            ConstDef::Anon(id) => Source::Anon(id),
        };
        self.evaluate(source, *args)
    }

    pub fn evaluate(&mut self, source: Source, args: Args) -> Result<Const, Fault> {
        let key = (source, args);
        if let Some(found) = self.values.get(&key) {
            return found.clone();
        }
        let (source, args) = match source {
            Source::Item(item) => match self.solver.find_member(item, args) {
                Found::Item(item, args) => (Source::Item(item), args),
                _ => return Err(Fault::Generic),
            },
            _ => key,
        };
        let body = self.body(source).ok_or(UNEVALUATED)?;
        self.values
            .insert(key, Err(Fault::Invalid("recursive constant")));
        let made = self.eval_body(&body, args, &[], 0);
        self.values.insert(key, made.clone());
        made
    }

    fn eval_body(
        &mut self,
        body: &Body,
        args: Args,
        inputs: &[Local],
        depth: usize,
    ) -> Result<Const, Fault> {
        if inputs.len() != body.args as usize || depth >= 128 {
            return Err(UNEVALUATED);
        }
        let mut locals = vec![None; body.vars.len()];
        for (slot, input) in locals[1..].iter_mut().zip(inputs) {
            *slot = Some(*input);
        }
        let mut at = 0;
        let ty = |solver: &Solver, operand: &Operand| {
            operand
                .ty(solver, &body.vars)
                .map(|ty| subst(ty, &args))
                .ok_or(UNEVALUATED)
        };
        for _ in 0..body.blocks.len() {
            let block = &body.blocks[at as usize];
            for (stmt, _) in &block.stmts {
                let (place, value) = match stmt {
                    Stmt::Live(var) | Stmt::Dead(var) => {
                        locals[*var as usize] = None;
                        continue;
                    }
                    Stmt::Assign(place, value) if place.parts.is_empty() => (place, value),
                    _ => return Err(UNEVALUATED),
                };
                let result = match value {
                    Value::Use(value) => self.read_const(value, args, &locals)?,
                    Value::Ref(_, place) if matches!(&place.parts[..], [Part::Deref]) => {
                        let Some(text @ Local::Text(_)) = locals[place.var as usize] else {
                            return Err(UNEVALUATED);
                        };
                        text
                    }
                    Value::Make(Shape::Adt(item, variant, ..), fields) if fields.is_empty() => {
                        Local::Variant(*item, *variant)
                    }
                    Value::Discriminant(place) if place.parts.is_empty() => {
                        let Some(Local::Variant(item, variant)) = locals[place.var as usize] else {
                            return Err(UNEVALUATED);
                        };
                        Local::Bits(self.discriminants(item)?[variant as usize])
                    }
                    Value::Cast(Cast::As, value, to) => {
                        let bits = self.read_const(value, args, &locals)?.bits()?;
                        let mask = u128::MAX >> (128 - width(subst(*to, &args))?);
                        Local::Bits(extend(ty(&self.solver, value)?, bits)? & mask)
                    }
                    Value::Unary(op, value) => {
                        let bits = self.read_const(value, args, &locals)?.bits()?;
                        let width = width(ty(&self.solver, value)?)?;
                        let result = match op {
                            OneOp::Neg => bits.wrapping_neg(),
                            OneOp::Not => !bits,
                            _ => return Err(UNEVALUATED),
                        };
                        Local::Bits(result & (u128::MAX >> (128 - width)))
                    }
                    Value::Binary(op, left, right) | Value::Checked(op, left, right) => {
                        let t = ty(&self.solver, left)?;
                        let a = self.read_const(left, args, &locals)?.bits()?;
                        let b = self.read_const(right, args, &locals)?.bits()?;
                        let (bits, flag) = binary(*op, t, a, b)?;
                        if matches!(value, Value::Checked(..)) {
                            Local::Checked(bits, flag)
                        } else if flag {
                            return Err(Fault::Invalid("constant overflow"));
                        } else {
                            Local::Bits(bits)
                        }
                    }
                    _ => return Err(UNEVALUATED),
                };
                locals[place.var as usize] = Some(result);
            }
            at = match &block.end {
                End::Return => {
                    return match locals[RETURN as usize] {
                        Some(Local::Text(text)) => Ok(text),
                        Some(Local::Bits(bits)) => Ok(Const::scalar(
                            subst(body.vars[RETURN as usize].ty, &args),
                            bits,
                        )),
                        _ => Err(UNEVALUATED),
                    };
                }
                End::Goto(next) => *next,
                End::Assert {
                    cond,
                    expected,
                    next,
                    ..
                } => {
                    if self.read_const(cond, args, &locals)?.bits()? != *expected as u128 {
                        return Err(Fault::Invalid("constant assertion failed"));
                    }
                    *next
                }
                End::Switch {
                    value,
                    cases,
                    otherwise,
                } => {
                    let bits = self.read_const(value, args, &locals)?.bits()?;
                    cases
                        .iter()
                        .find(|(test, _)| *test == bits)
                        .map_or(*otherwise, |(_, next)| *next)
                }
                End::Call(call) if call.dest.parts.is_empty() => {
                    let TyKind::FnDef(FnItem::Fn(item), params) =
                        ty(&self.solver, &call.func)?.kind()
                    else {
                        return Err(UNEVALUATED);
                    };
                    let inputs = call
                        .args
                        .iter()
                        .map(|arg| self.read_const(arg, args, &locals))
                        .collect::<Result<Vec<_>, _>>()?;
                    let path = self.solver.types.path_text(*item);
                    let result = match (path.as_str(), inputs.as_slice()) {
                        (
                            "core::mem::size_of"
                            | "core::intrinsics::size_of"
                            | "core::mem::align_of"
                            | "core::intrinsics::align_of",
                            [],
                        ) => {
                            let [Arg::Ty(t)] = params.list() else {
                                return Err(UNEVALUATED);
                            };
                            let t = self.normal(*t);
                            let layout = self.layout(t)?;
                            if !layout.sized {
                                return Err(Fault::Unsized);
                            }
                            let bits = if path.ends_with("align_of") {
                                layout.align
                            } else {
                                layout.size
                            };
                            Local::Bits(bits as u128)
                        }
                        ("core::str::len", [Local::Text(text)]) => {
                            let ConstKind::Value(_, ConstValue::Str(bytes)) = text.kind() else {
                                return Err(UNEVALUATED);
                            };
                            Local::Bits(bytes.len() as u128)
                        }
                        (
                            "core::num::ilog"
                            | "core::num::ilog2"
                            | "core::num::ilog10"
                            | "core::num::div_ceil",
                            [Local::Bits(value), tail @ ..],
                        ) => {
                            let TyKind::Int(int) = ty(&self.solver, &call.args[0])?.kind() else {
                                return Err(UNEVALUATED);
                            };
                            if int.signed() && path.ends_with("div_ceil") {
                                return Err(UNEVALUATED);
                            }
                            let invalid = Fault::Invalid("invalid constant arithmetic");
                            if int.signed() && inputs.iter().any(|arg| matches!(arg, Local::Bits(n) if n >> (int.bits() - 1) != 0)) {
                                return Err(invalid);
                            }
                            match (path.as_str(), tail) {
                                ("core::num::div_ceil", [Local::Bits(divisor)])
                                    if *divisor != 0 =>
                                {
                                    Local::Bits(value.div_ceil(*divisor))
                                }
                                ("core::num::ilog", [Local::Bits(base)]) => {
                                    Local::Bits(value.checked_ilog(*base).ok_or(invalid)? as u128)
                                }
                                ("core::num::ilog2", []) => {
                                    Local::Bits(value.checked_ilog2().ok_or(invalid)? as u128)
                                }
                                ("core::num::ilog10", []) => {
                                    Local::Bits(value.checked_ilog10().ok_or(invalid)? as u128)
                                }
                                _ => return Err(UNEVALUATED),
                            }
                        }
                        _ => {
                            let Found::Item(item, params) = self.solver.find_member(*item, *params)
                            else {
                                return Err(UNEVALUATED);
                            };
                            if !matches!(self.solver.types.kind(item), ItemKind::Fn(f) if f.is_const)
                            {
                                return Err(UNEVALUATED);
                            }
                            let callee = self.body(Source::Item(item)).ok_or(UNEVALUATED)?;
                            Local::from_const(self.eval_body(
                                &callee,
                                params,
                                &inputs,
                                depth + 1,
                            )?)?
                        }
                    };
                    locals[call.dest.var as usize] = Some(result);
                    call.next.ok_or(UNEVALUATED)?
                }
                _ => return Err(UNEVALUATED),
            };
        }
        Err(UNEVALUATED)
    }

    fn read_const(
        &mut self,
        operand: &Operand,
        args: Args,
        locals: &[Option<Local>],
    ) -> Result<Local, Fault> {
        match operand {
            Operand::Const(value) => match value.kind {
                Literal::Scalar(bits) => Ok(Local::Bits(bits)),
                Literal::Str(symbol) => {
                    let bytes = self.solver.types.session.interner.text(symbol).as_bytes();
                    Ok(Local::Text(Const::new(ConstKind::Value(
                        value.ty,
                        ConstValue::Str(bytes.into()),
                    ))))
                }
                Literal::Const(value) => Local::from_const(self.value(subst(value, &args))?),
                Literal::Body(source, params) => {
                    Local::from_const(self.evaluate(source, subst(params, &args))?)
                }
                _ => Err(UNEVALUATED),
            },
            Operand::Copy(place) | Operand::Move(place) => {
                match (&place.parts[..], locals[place.var as usize]) {
                    ([], Some(value)) => Ok(value),
                    ([Part::Field(0, _)], Some(Local::Checked(bits, _))) => Ok(Local::Bits(bits)),
                    ([Part::Field(1, _)], Some(Local::Checked(_, flag))) => {
                        Ok(Local::Bits(flag as u128))
                    }
                    _ => Err(UNEVALUATED),
                }
            }
        }
    }

    fn owner(&self, source: Source) -> Option<(ItemId, bool)> {
        Some(match source {
            Source::Item(item) | Source::Inline(item, _) => (item, true),
            Source::Closure(id) => (self.solver.closures[id as usize].owner, true),
            Source::Anon(id) => {
                let data = self.solver.types.anons[id as usize];
                (data.owner, matches!(data.origin, Origin::Body))
            }
            Source::Default(item, _) | Source::Discriminant(item, _) => (item, false),
            Source::Drop(_) => return None,
        })
    }

    pub fn body(&mut self, source: Source) -> Option<Rc<Body>> {
        if let Some(found) = self.bodies.get(&source) {
            return Some(found.clone());
        }
        let (item, inner) = self.owner(source)?;
        self.build(item, inner);
        if let Source::Closure(_) = source
            && !self.bodies.contains_key(&source)
        {
            self.build(item, false);
        }
        self.bodies.get(&source).cloned()
    }

    pub fn ready(&mut self, source: Source) -> Option<Rc<Body>> {
        if let Some(found) = self.ready.get(&source) {
            return Some(found.clone());
        }
        let made = match source {
            Source::Drop(ty) => elaborate::glue(&mut self.solver, ty, Default::default()),
            _ => {
                let mut body = Body::clone(&*self.body(source)?);
                let (item, _) = self.owner(source)?;
                let env = self.solver.env(item);
                self.solver.enter_crate(self.solver.types.crate_of(item));
                elaborate::drops(&mut self.solver, env, &mut body);
                self.solver.enter(self.krate, true);
                body
            }
        };
        let made = Rc::new(made);
        self.ready.insert(source, made.clone());
        Some(made)
    }

    fn build(&mut self, item: ItemId, inner: bool) {
        if !self.built.insert((item, inner)) {
            return;
        }
        let krate = self.solver.types.crate_of(item);
        self.solver.enter_crate(krate);
        let made = if inner {
            let body = self.solver.types.session.body(item);
            self.solver.index();
            body.map(|body| {
                let typed = check_body(&mut self.solver, &mut self.index, item, &body);
                let checks = self.checked.contains(&krate);
                let made = build_item(&mut self.solver, &self.index, item, &body, &typed, checks);
                (typed, made)
            })
        } else {
            check_signature(&mut self.solver, &mut self.index, item).map(|typed| {
                let made = build_signature(&mut self.solver, &self.index, item, &typed);
                (typed, made)
            })
        };
        self.solver.enter(self.krate, true);
        if let Some((typed, made)) = made {
            self.keep(typed, made);
        }
    }

    fn keep(&mut self, typed: Typed, made: Made) {
        for (id, args, ty) in typed.opaques {
            let mut from = args.to_vec();
            for (index, arg) in args.iter().enumerate() {
                let at = match arg {
                    Arg::Ty(ty) => match ty.kind() {
                        TyKind::Param(at, _) => *at as usize,
                        _ => continue,
                    },
                    Arg::Const(value) => match value.kind() {
                        ConstKind::Param(at, _) => *at as usize,
                        _ => continue,
                    },
                    Arg::Region(_) => continue,
                };
                if at != index {
                    from.resize(from.len().max(at + 1), Arg::Ty(Ty::ERROR()));
                    let owner = self.solver.types.opaques[id as usize].owner;
                    from[at] = self.solver.types.identity(owner)[index];
                }
            }
            self.solver.hidden.insert(id, strip(subst(ty, &from)));
        }
        for (span, message) in made.problems {
            self.solver.types.session.problems.push(Problem {
                at: span.at,
                message,
            });
        }
        for body in made.bodies {
            self.bodies.insert(body.source, Rc::new(body));
        }
    }
}
