use super::ast::ItemKind;
use super::build::{Made, build_item, build_signature};
use super::check::{Index, Typed, check_body, check_signature};
use super::collect::Origin;
use super::elaborate;
use super::hir::SignatureKind;
use super::layout::{Encoding, Layout, Variants, mask};
use super::mir::{
    Body, Cast, End, Literal, OneOp, Op, Operand, Part, RETURN, Shape, Source, Stmt, Value,
};
use super::resolve::{CrateId, ItemId, Problem};
use super::solve::{Found, Solver};
use super::ty::{
    Arg, Args, Const, ConstDef, ConstKind, Flags, Float, FnItem, Fold, Folder, Map, Set, Ty,
    TyKind, Value as ConstValue, strip, subst,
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
    pub used_type_id: bool,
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
    Aggregate(Const),
    Text(Const),
}

impl Local {
    fn length(self, program: &mut Program) -> Result<usize, Fault> {
        let (Local::Text(value) | Local::Aggregate(value)) = self else {
            return Err(UNEVALUATED);
        };
        match value.kind() {
            ConstKind::Value(_, ConstValue::Str(bytes)) => Ok(bytes.len()),
            ConstKind::Value(_, ConstValue::Static(item)) => {
                let ty = program.solver.types.type_of(*item);
                let TyKind::Array(_, count) = *ty.kind() else {
                    return Err(UNEVALUATED);
                };
                Ok(program.bits(count)? as usize)
            }
            ConstKind::Value(_, ConstValue::Ref(inner))
                if let ConstKind::Value(_, ConstValue::Tree(_, fields)) = inner.kind() =>
            {
                Ok(fields.len())
            }
            _ => Err(UNEVALUATED),
        }
    }

    fn bits(self) -> Result<u128, Fault> {
        match self {
            Local::Bits(bits) => Ok(bits),
            _ => Err(UNEVALUATED),
        }
    }

    fn from_const(value: Const) -> Result<Local, Fault> {
        match value.kind() {
            ConstKind::Value(_, ConstValue::Str(_)) => Ok(Local::Text(value)),
            ConstKind::Value(
                _,
                ConstValue::Tree(..)
                | ConstValue::Ref(_)
                | ConstValue::Function(..)
                | ConstValue::Closure(..)
                | ConstValue::Static(_),
            ) => Ok(Local::Aggregate(value)),
            _ => value.as_bits().map(Local::Bits).ok_or(UNEVALUATED),
        }
    }

    fn constant(self, ty: Ty) -> Result<Const, Fault> {
        match self {
            Local::Bits(bits) => Ok(Const::scalar(ty, bits)),
            Local::Text(value) | Local::Aggregate(value) => Ok(value),
            Local::Checked(..) => Err(UNEVALUATED),
        }
    }
}

fn width(ty: Ty) -> Result<u32, Fault> {
    match ty.kind() {
        TyKind::Int(int) => Ok(int.bits()),
        TyKind::Bool => Ok(1),
        TyKind::Char => Ok(32),
        TyKind::Pattern(inner, _) => width(*inner),
        TyKind::Ptr(..) | TyKind::Ref(..) | TyKind::FnPtr(_) => Ok(64),
        _ => Err(UNEVALUATED),
    }
}

pub fn float_to_int(float: Float, bits: u128, int: super::ty::Int) -> Result<u128, Fault> {
    let value = match float {
        Float::F32 => f32::from_bits(bits as u32) as f64,
        Float::F64 => f64::from_bits(bits as u64),
        _ => return Err(UNEVALUATED),
    };
    let mask = u128::MAX >> (128 - int.bits());
    Ok(if int.signed() {
        let max = (mask >> 1) as i128;
        (value as i128).clamp(-max - 1, max) as u128 & mask
    } else {
        (value as u128).min(mask)
    })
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
    if let TyKind::Float(float) = ty.kind() {
        macro_rules! calculate {
            ($ty:ty) => {{
                let a = <$ty>::from_bits(left as _);
                let b = <$ty>::from_bits(right as _);
                let value = match op {
                    Op::Add => (a + b).to_bits() as u128,
                    Op::Sub => (a - b).to_bits() as u128,
                    Op::Mul => (a * b).to_bits() as u128,
                    Op::Div => (a / b).to_bits() as u128,
                    Op::Rem => (a % b).to_bits() as u128,
                    Op::Eq => (a == b) as u128,
                    Op::Ne => (a != b) as u128,
                    Op::Lt => (a < b) as u128,
                    Op::Gt => (a > b) as u128,
                    Op::Ge => (a >= b) as u128,
                    Op::Le => (a <= b) as u128,
                    _ => return Err(UNEVALUATED),
                };
                Ok((value, false))
            }};
        }
        return match float {
            Float::F32 => calculate!(f32),
            Float::F64 => calculate!(f64),
            _ => Err(UNEVALUATED),
        };
    }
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
            used_type_id: false,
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

    pub fn value(&mut self, value: Const) -> Result<Const, Fault> {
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
        let args = if args.has(Flags::PROJECTION) {
            self.solver.normalize_closed(0, args)
        } else {
            args
        };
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
        let body = self.ready(source).ok_or(UNEVALUATED)?;
        self.values
            .insert(key, Err(Fault::Invalid("recursive constant")));
        let made = self.eval_body(&body, args, &[], 0);
        self.values.insert(key, made.clone());
        made
    }

    pub fn tag(
        &mut self,
        layout: &Layout,
        item: ItemId,
        variant: u32,
    ) -> Result<Option<(u64, u64, u128)>, Fault> {
        let Variants::Many {
            tag,
            offset,
            encoding,
            ..
        } = layout.variants
        else {
            return Ok(None);
        };
        let bits = match encoding {
            Encoding::Direct => self.discriminants(item)?[variant as usize],
            Encoding::Niche {
                untagged,
                first,
                start,
                ..
            } => {
                if variant == untagged {
                    return Ok(None);
                }
                start.wrapping_add((variant - first) as u128)
            }
        };
        Ok(Some((offset, tag.size(), bits & mask(tag.size()))))
    }

    pub fn zero_valid(&mut self, ty: Ty) -> Result<bool, Fault> {
        use super::layout::Repr;
        let ty = self.normal(ty);
        let layout = self.layout(ty)?;
        if layout.uninhabited {
            return Ok(false);
        }
        match layout.repr {
            Repr::Scalar(s) | Repr::Vector(s, _) => return Ok(s.is_valid(0)),
            Repr::Pair(a, b, _) if !a.is_valid(0) || !b.is_valid(0) => return Ok(false),
            _ => {}
        }
        let fields = match *ty.kind() {
            TyKind::Array(element, count) => {
                return Ok(self.bits(count)? == 0 || self.zero_valid(element)?);
            }
            TyKind::Tuple(args) => args.types().collect::<Vec<_>>(),
            TyKind::Adt(item, args)
                if !matches!(self.solver.types.kind(item), ItemKind::Union(..)) =>
            {
                let Some(variant) = self.variant_for_bits(item, &layout, 0)? else {
                    return Ok(false);
                };
                self.solver.fields(item)[variant as usize]
                    .iter()
                    .map(|ty| subst(*ty, &args))
                    .collect()
            }
            _ => return Ok(true),
        };
        for field in fields {
            if !self.zero_valid(field)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn variant_for_bits(
        &mut self,
        item: ItemId,
        layout: &Layout,
        bits: u128,
    ) -> Result<Option<u32>, Fault> {
        Ok(match layout.variants {
            Variants::Single(index) => Some(index),
            Variants::Empty => None,
            Variants::Many {
                offset,
                tag,
                encoding,
                ..
            } => {
                let mask = mask(tag.size());
                let raw = bits
                    .checked_shr((offset * 8).try_into().unwrap_or(u32::MAX))
                    .unwrap_or(0)
                    & mask;
                match encoding {
                    Encoding::Direct => self
                        .discriminants(item)?
                        .iter()
                        .position(|v| v & mask == raw)
                        .map(|n| n as u32),
                    Encoding::Niche {
                        untagged,
                        start,
                        first,
                        last,
                    } => {
                        let n = raw.wrapping_sub(start) & mask;
                        Some(if n <= (last - first) as u128 {
                            first + n as u32
                        } else {
                            untagged
                        })
                    }
                }
            }
        })
    }

    fn unpack_bits(&mut self, ty: Ty, bits: u128) -> Result<Const, Fault> {
        let (variant, fields) = match *ty.kind() {
            TyKind::Adt(item, args) => {
                let layout = self.layout(ty)?;
                let variant = self
                    .variant_for_bits(item, &layout, bits)?
                    .ok_or(UNEVALUATED)?;
                let fields = self.solver.fields(item);
                let fields = fields
                    .get(variant as usize)
                    .ok_or(UNEVALUATED)?
                    .iter()
                    .map(|ty| self.normal(subst(*ty, &args)))
                    .collect::<Vec<_>>();
                (variant, fields)
            }
            TyKind::Tuple(args) => (0, args.types().collect()),
            TyKind::Array(element, count) => {
                let count = self.bits(count)?;
                if count > 1 << 20 {
                    return Err(Fault::TooBig);
                }
                (0, vec![element; count as usize])
            }
            _ => return Ok(Const::scalar(ty, bits)),
        };
        let layout = self.layout(ty)?;
        let mut values = Vec::with_capacity(fields.len());
        for (i, field) in fields.into_iter().enumerate() {
            let size = self.layout(field)?.size;
            let offset = layout.variant(variant).offset(i as u32);
            let value = if size == 0 || bits == 0 {
                0
            } else if offset + size <= 16 {
                (bits >> (offset * 8)) & mask(size)
            } else {
                return Err(UNEVALUATED);
            };
            values.push(self.unpack_bits(field, value)?);
        }
        Ok(Const::new(ConstKind::Value(
            ty,
            ConstValue::Tree(variant, values.into()),
        )))
    }

    fn pack_bits(&mut self, value: Const) -> Result<u128, Fault> {
        if let Some(bits) = value.as_bits() {
            return Ok(bits);
        }
        let ConstKind::Value(ty, ConstValue::Tree(variant, fields)) = value.kind() else {
            return Err(UNEVALUATED);
        };
        let ty = self.normal(*ty);
        let layout = self.layout(ty)?;
        if layout.size > 16 {
            return Err(UNEVALUATED);
        }
        let mut bits = 0;
        if let TyKind::Adt(item, _) = *ty.kind()
            && let Some((offset, _, tag)) = self.tag(&layout, item, *variant)?
        {
            bits = tag << (offset * 8);
        }
        for (index, field) in fields.iter().enumerate() {
            let offset = layout.variant(*variant).offset(index as u32);
            if offset < layout.size {
                bits |= self.pack_bits(*field)? << (offset * 8);
            }
        }
        Ok(bits)
    }

    fn transmute(&mut self, source: Local, from: Ty, to: Ty) -> Result<Local, Fault> {
        let from = self.normal(from);
        let to = self.normal(to);
        let size = self.layout(from)?.size;
        if size != self.layout(to)?.size {
            return Err(UNEVALUATED);
        }
        let value = source.constant(from)?;
        let ConstKind::Value(_, val) = value.kind() else {
            return Err(UNEVALUATED);
        };
        let bits = match val {
            ConstValue::Scalar(bits) => *bits,
            ConstValue::Tree(..) => self.pack_bits(value)?,
            _ => return Local::from_const(Const::new(ConstKind::Value(to, val.clone()))),
        };
        Local::from_const(self.unpack_bits(to, bits)?)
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
        let mut casts = Map::default();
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
        for _ in 0..body.blocks.len().max(2097152) {
            let block = &body.blocks[at as usize];
            for (stmt, _) in &block.stmts {
                let (place, value) = match stmt {
                    Stmt::Live(var) | Stmt::Dead(var) => {
                        locals[*var as usize] = None;
                        continue;
                    }
                    Stmt::Assign(place, value) => (place, value),
                };
                let dest_ty = subst(
                    place.ty(&self.solver, &body.vars).ok_or(UNEVALUATED)?,
                    &args,
                );
                let result = match value {
                    Value::Use(value) => self.read_const(value, args, &locals)?,
                    Value::Ref(_, p) | Value::Raw(_, p)
                        if matches!(&p.parts[..], [Part::Deref]) =>
                    {
                        locals[p.var as usize].ok_or(UNEVALUATED)?
                    }
                    Value::Ref(_, p) | Value::Raw(_, p) => {
                        let target = Operand::Copy(p.clone());
                        let val = self
                            .read_const(&target, args, &locals)?
                            .constant(ty(&self.solver, &target)?)?;
                        if let ConstKind::Value(_, ConstValue::Str(bytes)) = val.kind()
                            && matches!(dest_ty.kind(), TyKind::Ref(_,t,_)|TyKind::Ptr(t,_) if matches!(t.kind(), TyKind::Str|TyKind::Slice(_)))
                        {
                            Local::Text(Const::new(ConstKind::Value(
                                dest_ty,
                                ConstValue::Str(bytes.clone()),
                            )))
                        } else {
                            Local::Aggregate(Const::new(ConstKind::Value(
                                dest_ty,
                                ConstValue::Ref(val),
                            )))
                        }
                    }
                    Value::Cast(Cast::Closure, operand, to) => {
                        let from = ty(&self.solver, operand)?;
                        let TyKind::Closure(id, params) = *from.kind() else {
                            return Err(UNEVALUATED);
                        };
                        if !self.captures(from).is_empty() {
                            return Err(UNEVALUATED);
                        }
                        Local::Aggregate(Const::new(ConstKind::Value(
                            subst(*to, &args),
                            ConstValue::Closure(id, params),
                        )))
                    }
                    Value::Cast(Cast::Reify, operand, to) => {
                        let TyKind::FnDef(FnItem::Fn(item), params) =
                            *ty(&self.solver, operand)?.kind()
                        else {
                            return Err(UNEVALUATED);
                        };
                        let Found::Item(item, params) = self.solver.find_member(item, params)
                        else {
                            return Err(UNEVALUATED);
                        };
                        Local::Aggregate(Const::new(ConstKind::Value(
                            subst(*to, &args),
                            ConstValue::Function(item, params),
                        )))
                    }
                    Value::Cast(Cast::Unsize | Cast::MutToConst | Cast::Unsafe, operand, to) => {
                        let value = self
                            .read_const(operand, args, &locals)?
                            .constant(ty(&self.solver, operand)?)?;
                        let ConstKind::Value(_, data) = value.kind() else {
                            return Err(UNEVALUATED);
                        };
                        let to = subst(*to, &args);
                        let cast = casts
                            .entry((value, to))
                            .or_insert_with(|| Const::new(ConstKind::Value(to, data.clone())));
                        Local::from_const(*cast)?
                    }
                    Value::Repeat(operand, count) => {
                        let count = self.bits(subst(*count, &args))?;
                        let element = self
                            .read_const(operand, args, &locals)?
                            .constant(ty(&self.solver, operand)?)?;
                        if count > 1 << 20 {
                            return Err(Fault::TooBig);
                        }
                        Local::Aggregate(Const::new(ConstKind::Value(
                            dest_ty,
                            ConstValue::Tree(0, vec![element; count as usize].into()),
                        )))
                    }
                    Value::Make(shape, fields) => {
                        let variant = match shape {
                            Shape::Adt(_, index, _, _) => *index,
                            Shape::Tuple | Shape::Array(_) | Shape::Closure(..) => 0,
                            _ => return Err(UNEVALUATED),
                        };
                        let mut parts = Vec::with_capacity(fields.len());
                        for field in fields {
                            let value = self.read_const(field, args, &locals)?;
                            parts.push(value.constant(ty(&self.solver, field)?)?);
                        }
                        Local::Aggregate(Const::new(ConstKind::Value(
                            dest_ty,
                            ConstValue::Tree(variant, parts.into()),
                        )))
                    }
                    Value::Offset(base, path) => {
                        let mut current = self.normal(subst(*base, &args));
                        let mut offset = 0;
                        for &(variant, field) in path {
                            offset += self.layout(current)?.variant(variant).offset(field);
                            current = match *current.kind() {
                                TyKind::Adt(item, params) => {
                                    let fields = self.solver.fields(item);
                                    self.normal(subst(
                                        fields[variant as usize][field as usize],
                                        &params,
                                    ))
                                }
                                TyKind::Tuple(params) => params[field as usize].ty(),
                                _ => return Err(UNEVALUATED),
                            };
                        }
                        Local::Bits(offset as u128)
                    }
                    Value::Discriminant(place) | Value::Variant(place) => {
                        let Local::Aggregate(c) =
                            self.read_const(&Operand::Copy(place.clone()), args, &locals)?
                        else {
                            return Err(UNEVALUATED);
                        };
                        let ConstKind::Value(ty, ConstValue::Tree(variant, _)) = c.kind() else {
                            return Err(UNEVALUATED);
                        };
                        let TyKind::Adt(item, _) = ty.kind() else {
                            return Err(UNEVALUATED);
                        };
                        Local::Bits(if matches!(value, Value::Variant(_)) {
                            *variant as u128
                        } else {
                            self.discriminants(*item)?[*variant as usize]
                        })
                    }
                    Value::Cast(Cast::Transmute, value, to) => {
                        let from = ty(&self.solver, value)?;
                        let to = subst(*to, &args);
                        let source = self.read_const(value, args, &locals)?;
                        self.transmute(source, from, to)?
                    }
                    Value::Cast(Cast::As, value, to) => {
                        let from = ty(&self.solver, value)?;
                        let to = subst(*to, &args);
                        let source = self.read_const(value, args, &locals)?;
                        if matches!(to.kind(), TyKind::Ptr(..) | TyKind::FnPtr(_)) {
                            let value = source.constant(from)?;
                            let ConstKind::Value(_, val) = value.kind() else {
                                return Err(UNEVALUATED);
                            };
                            Local::from_const(Const::new(ConstKind::Value(to, val.clone())))?
                        } else if let TyKind::Float(float) = to.kind() {
                            let bits = source.bits()?;
                            let value = match *from.kind() {
                                TyKind::Float(Float::F32) => f32::from_bits(bits as u32) as f64,
                                TyKind::Float(Float::F64) => f64::from_bits(bits as u64),
                                TyKind::Int(i) if i.signed() => extend(from, bits)? as i128 as f64,
                                TyKind::Int(_) => bits as f64,
                                _ => return Err(UNEVALUATED),
                            };
                            Local::Bits(match float {
                                Float::F32 => (value as f32).to_bits() as u128,
                                Float::F64 => value.to_bits() as u128,
                                _ => return Err(UNEVALUATED),
                            })
                        } else if let (TyKind::Float(float), TyKind::Int(int)) =
                            (from.kind(), to.kind())
                        {
                            Local::Bits(float_to_int(*float, source.bits()?, *int)?)
                        } else {
                            let mask = u128::MAX >> (128 - width(to)?);
                            Local::Bits(extend(from, source.bits()?)? & mask)
                        }
                    }
                    Value::Unary(OneOp::Metadata, value) => {
                        let source = self.read_const(value, args, &locals)?;
                        Local::Bits(source.length(self)? as u128)
                    }
                    Value::Unary(op, value) => {
                        let bits = self.read_const(value, args, &locals)?.bits()?;
                        let t = ty(&self.solver, value)?;
                        let width = if let TyKind::Float(f) = t.kind() {
                            f.bits()
                        } else {
                            width(t)?
                        };
                        let result = match op {
                            OneOp::Neg if matches!(t.kind(), TyKind::Float(_)) => {
                                bits ^ (1 << (width - 1))
                            }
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
                let mut parents = Vec::new();
                let mut current = locals[place.var as usize];
                for part in &place.parts {
                    let index = match part {
                        Part::Index(i) => locals[*i as usize].ok_or(UNEVALUATED)?.bits()? as usize,
                        Part::At {
                            offset,
                            from_end: false,
                        } => *offset as usize,
                        Part::Field(i, _) => *i as usize,
                        _ => return Err(UNEVALUATED),
                    };
                    let Some(Local::Aggregate(aggregate)) = current else {
                        return Err(UNEVALUATED);
                    };
                    let ConstKind::Value(t, ConstValue::Tree(variant, fields)) = aggregate.kind()
                    else {
                        return Err(UNEVALUATED);
                    };
                    current = Some(Local::from_const(*fields.get(index).ok_or(UNEVALUATED)?)?);
                    parents.push((*t, *variant, fields, index));
                }
                let mut value = result;
                let mut t = dest_ty;
                for (outer, variant, fields, index) in parents.into_iter().rev() {
                    let mut updated = fields.clone();
                    updated[index] = value.constant(t)?;
                    value = Local::Aggregate(Const::new(ConstKind::Value(
                        outer,
                        ConstValue::Tree(variant, updated),
                    )));
                    t = outer;
                }
                locals[place.var as usize] = Some(value);
            }
            at = match &block.end {
                End::Return => {
                    return locals[RETURN as usize]
                        .ok_or(UNEVALUATED)?
                        .constant(subst(body.vars[RETURN as usize].ty, &args));
                }
                End::Goto(next) => *next,
                End::Drop { place, next, .. }
                    if place.parts.is_empty()
                        && !self
                            .solver
                            .needs_drop(0, subst(body.vars[place.var as usize].ty, &args)) =>
                {
                    *next
                }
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
                    let path = self.solver.types.path_text(*item);
                    if path == "core::intrinsics::const_eval_select" {
                        let [tuple, selected, _] = &call.args[..] else {
                            return Err(UNEVALUATED);
                        };
                        let TyKind::FnDef(FnItem::Fn(function), generic) =
                            *ty(&self.solver, selected)?.kind()
                        else {
                            return Err(UNEVALUATED);
                        };
                        let Local::Aggregate(tuple) = self.read_const(tuple, args, &locals)? else {
                            return Err(UNEVALUATED);
                        };
                        let ConstKind::Value(_, ConstValue::Tree(_, fields)) = tuple.kind() else {
                            return Err(UNEVALUATED);
                        };
                        let inputs = fields
                            .iter()
                            .copied()
                            .map(Local::from_const)
                            .collect::<Result<Vec<_>, _>>()?;
                        let body = self.ready(Source::Item(function)).ok_or(UNEVALUATED)?;
                        let result = self.eval_body(&body, generic, &inputs, depth + 1)?;
                        locals[call.dest.var as usize] = Some(Local::from_const(result)?);
                        at = call.next.ok_or(UNEVALUATED)?;
                        continue;
                    }
                    let inputs = call
                        .args
                        .iter()
                        .map(|arg| self.read_const(arg, args, &locals))
                        .collect::<Result<Vec<_>, _>>()?;
                    let result = match (path.as_str(), inputs.as_slice()) {
                        ("core::intrinsics::bswap", [Local::Bits(bits)]) => {
                            Local::Bits(bits.swap_bytes() >> (128 - width(params[0].ty())?))
                        }
                        ("core::intrinsics::size_of_val", [pointer]) => {
                            let t = self.normal(params[0].ty());
                            let size = match *t.kind() {
                                TyKind::Slice(elem) => {
                                    self.layout(elem)?.size * pointer.length(self)? as u64
                                }
                                TyKind::Str => pointer.length(self)? as u64,
                                _ if self.is_sized(t) => self.layout(t)?.size,
                                _ => return Err(UNEVALUATED),
                            };
                            Local::Bits(size as u128)
                        }
                        (
                            "core::intrinsics::offset",
                            [Local::Aggregate(ptr), Local::Bits(index)],
                        ) => {
                            let ConstKind::Value(ty, val) = ptr.kind() else {
                                return Err(UNEVALUATED);
                            };
                            let inner = match val {
                                ConstValue::Ref(inner) => *inner,
                                ConstValue::Static(item)
                                    if matches!(
                                        self.solver.types.kind(*item),
                                        ItemKind::Static { mutable: false, .. }
                                    ) =>
                                {
                                    self.evaluate(Source::Item(*item), Args::empty())?
                                }
                                _ => return Err(UNEVALUATED),
                            };
                            let ConstKind::Value(array, ConstValue::Tree(_, fields)) = inner.kind()
                            else {
                                return Err(UNEVALUATED);
                            };
                            let TyKind::Array(elem, _) = *array.kind() else {
                                return Err(UNEVALUATED);
                            };
                            let TyKind::Ptr(target, _) = *ty.kind() else {
                                return Err(UNEVALUATED);
                            };
                            if target != elem {
                                return Err(UNEVALUATED);
                            }
                            let element = *fields.get(*index as usize).ok_or(UNEVALUATED)?;
                            Local::Aggregate(Const::new(ConstKind::Value(
                                *ty,
                                ConstValue::Ref(element),
                            )))
                        }
                        (
                            "core::intrinsics::saturating_add" | "core::intrinsics::saturating_sub",
                            [Local::Bits(a), Local::Bits(b)],
                        ) => {
                            let ty = params[0].ty();
                            let add = path.ends_with("add");
                            let (v, overflow) =
                                binary(if add { Op::Add } else { Op::Sub }, ty, *a, *b)?;
                            let max = u128::MAX >> (128 - width(ty)?);
                            Local::Bits(if !overflow {
                                v
                            } else if matches!(ty.kind(), TyKind::Int(i) if i.signed()) {
                                if a > &(max >> 1) {
                                    (max >> 1) + 1
                                } else {
                                    max >> 1
                                }
                            } else if add {
                                max
                            } else {
                                0
                            })
                        }
                        (
                            "core::cmp::PartialEq::eq",
                            [Local::Aggregate(a), Local::Aggregate(b)],
                        ) if matches!(params[0].ty().kind(),TyKind::Adt(id,_) if self.solver.types.path_text(*id)=="core::any::TypeId") =>
                        {
                            let (
                                ConstKind::Value(_, ConstValue::Ref(a)),
                                ConstKind::Value(_, ConstValue::Ref(b)),
                            ) = (a.kind(), b.kind())
                            else {
                                return Err(UNEVALUATED);
                            };
                            Local::Bits((self.pack_bits(*a)? == self.pack_bits(*b)?) as u128)
                        }
                        (
                            "core::intrinsics::ctlz" | "core::intrinsics::ctlz_nonzero",
                            [Local::Bits(value)],
                        ) => Local::Bits(
                            (value.leading_zeros() - (128 - width(params[0].ty())?)) as u128,
                        ),
                        (
                            "core::intrinsics::wrapping_add"
                            | "core::intrinsics::wrapping_mul"
                            | "core::intrinsics::wrapping_sub",
                            [Local::Bits(a), Local::Bits(b)],
                        ) => {
                            let op = if path.ends_with("add") {
                                Op::Add
                            } else if path.ends_with("mul") {
                                Op::Mul
                            } else {
                                Op::Sub
                            };
                            Local::Bits(binary(op, params[0].ty(), *a, *b)?.0)
                        }
                        ("core::intrinsics::simd::simd_splat", [value]) => {
                            let ty = self.normal(params[0].ty());
                            let TyKind::Adt(item, generic) = *ty.kind() else {
                                return Err(UNEVALUATED);
                            };
                            let fields = self.solver.fields(item);
                            let array = self.normal(subst(fields[0][0], &generic));
                            let TyKind::Array(elem, count) = *array.kind() else {
                                return Err(UNEVALUATED);
                            };
                            let count = self.bits(count)?;
                            if count > 1 << 20 {
                                return Err(Fault::TooBig);
                            }
                            let elements = vec![value.constant(elem)?; count as usize];
                            let data = Const::new(ConstKind::Value(
                                array,
                                ConstValue::Tree(0, elements.into()),
                            ));
                            Local::Aggregate(Const::new(ConstKind::Value(
                                ty,
                                ConstValue::Tree(0, Box::new([data])),
                            )))
                        }
                        ("core::mem::zeroed", []) => {
                            let t = self.normal(params[0].ty());
                            if !self.zero_valid(t)? {
                                return Err(Fault::Invalid("invalid zero initialization"));
                            }
                            Local::from_const(self.unpack_bits(t, 0)?)?
                        }
                        ("core::intrinsics::bitreverse", [Local::Bits(bits)]) => {
                            Local::Bits(bits.reverse_bits() >> (128 - width(params[0].ty())?))
                        }
                        ("core::intrinsics::aggregate_raw_ptr", [pointer, _])
                            if self.layout(params[0].ty())?.size == 8 =>
                        {
                            *pointer
                        }
                        ("core::intrinsics::assert_zero_valid", []) => {
                            if !self.zero_valid(params[0].ty())? {
                                return Err(Fault::Invalid("invalid zero initialization"));
                            }
                            Local::Aggregate(Const::new(ConstKind::Value(
                                Ty::UNIT(),
                                ConstValue::Tree(0, Box::new([])),
                            )))
                        }
                        (
                            "core::intrinsics::type_id" | "core::intrinsics::reflection::type_id",
                            [],
                        ) => {
                            self.used_type_id = true;
                            let target = strip(self.normal(params[0].ty()));
                            let to = subst(body.vars[call.dest.var as usize].ty, &args);
                            Local::from_const(self.unpack_bits(to, target.id() as u128 + 1)?)?
                        }
                        (
                            "core::intrinsics::type_name"
                            | "core::intrinsics::reflection::type_name",
                            [],
                        ) => {
                            let target = self.normal(params[0].ty());
                            let name = self.solver.types.show(target, &[]);
                            let to = subst(body.vars[call.dest.var as usize].ty, &args);
                            Local::Text(Const::new(ConstKind::Value(
                                to,
                                ConstValue::Str(name.into_bytes().into()),
                            )))
                        }
                        ("core::intrinsics::ptr_metadata", [ptr]) => {
                            Local::Bits(ptr.length(self)? as u128)
                        }
                        ("core::intrinsics::needs_drop", []) => {
                            let ty = self.normal(params[0].ty());
                            Local::Bits(self.solver.needs_drop(0, ty) as u128)
                        }
                        (
                            "core::intrinsics::unchecked_shl" | "core::intrinsics::unchecked_shr",
                            [Local::Bits(a), Local::Bits(b)],
                        ) => {
                            let op = if path.ends_with("shl") {
                                Op::Shl
                            } else {
                                Op::Shr
                            };
                            let (value, overflow) =
                                binary(op, ty(&self.solver, &call.args[0])?, *a, *b)?;
                            if overflow {
                                return Err(Fault::Invalid("constant shift overflow"));
                            }
                            Local::Bits(value)
                        }
                        (
                            "core::intrinsics::unchecked_add"
                            | "core::intrinsics::unchecked_sub"
                            | "core::intrinsics::unchecked_mul",
                            [Local::Bits(a), Local::Bits(b)],
                        ) => {
                            let op = if path.ends_with("add") {
                                Op::Add
                            } else if path.ends_with("sub") {
                                Op::Sub
                            } else {
                                Op::Mul
                            };
                            let (value, overflow) =
                                binary(op, ty(&self.solver, &call.args[0])?, *a, *b)?;
                            if overflow {
                                return Err(Fault::Invalid("constant overflow"));
                            }
                            Local::Bits(value)
                        }
                        (
                            "core::intrinsics::transmute" | "core::intrinsics::transmute_unchecked",
                            [source],
                        ) => {
                            let from = ty(&self.solver, &call.args[0])?;
                            let to = subst(body.vars[call.dest.var as usize].ty, &args);
                            self.transmute(*source, from, to)?
                        }
                        ("core::intrinsics::ctpop", [Local::Bits(value)]) => {
                            Local::Bits(value.count_ones() as u128)
                        }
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
                        (
                            "core::ffi::c_str::as_ptr" | "core::slice::as_ptr",
                            [Local::Text(text)],
                        ) => {
                            let ConstKind::Value(_, ConstValue::Str(bytes)) = text.kind() else {
                                return Err(UNEVALUATED);
                            };
                            let to = subst(body.vars[call.dest.var as usize].ty, &args);
                            Local::Text(Const::new(ConstKind::Value(
                                to,
                                ConstValue::Str(bytes.clone()),
                            )))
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
                            let callee = self.ready(Source::Item(item)).ok_or(UNEVALUATED)?;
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
                Literal::Zero
                    if value.ty.is_unit() || matches!(value.ty.kind(), TyKind::FnDef(..)) =>
                {
                    Ok(Local::Aggregate(Const::new(ConstKind::Value(
                        subst(value.ty, &args),
                        ConstValue::Tree(0, Box::new([])),
                    ))))
                }
                Literal::Static(item) => Ok(Local::Aggregate(Const::new(ConstKind::Value(
                    subst(value.ty, &args),
                    ConstValue::Static(item),
                )))),
                Literal::Bytes(ref bytes) | Literal::CStr(ref bytes) => {
                    let mut data = bytes.to_vec();
                    if matches!(value.kind, Literal::CStr(_)) {
                        data.push(0);
                    }
                    Ok(Local::Text(Const::new(ConstKind::Value(
                        subst(value.ty, &args),
                        ConstValue::Str(data.into()),
                    ))))
                }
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
                    ([Part::Deref, rest @ ..], Some(Local::Text(text))) => {
                        let ConstKind::Value(ty, ConstValue::Str(bytes)) = text.kind() else {
                            return Err(UNEVALUATED);
                        };
                        let (TyKind::Ref(_, target, _) | TyKind::Ptr(target, _)) = *ty.kind()
                        else {
                            return Err(UNEVALUATED);
                        };
                        let elem = match *target.kind() {
                            TyKind::Array(elem, _) | TyKind::Slice(elem) => elem,
                            _ => return Err(UNEVALUATED),
                        };
                        match rest {
                            [] => {
                                let fields = bytes
                                    .iter()
                                    .map(|b| self.unpack_bits(elem, *b as u128))
                                    .collect::<Result<Vec<_>, _>>()?;
                                Ok(Local::Aggregate(Const::new(ConstKind::Value(
                                    target,
                                    ConstValue::Tree(0, fields.into()),
                                ))))
                            }
                            [Part::Subslice { from, to, from_end }] => {
                                let end = if *from_end {
                                    bytes.len().checked_sub(*to as usize).ok_or(UNEVALUATED)?
                                } else {
                                    *to as usize
                                };
                                let slice = bytes.get(*from as usize..end).ok_or(UNEVALUATED)?;
                                Ok(Local::Text(Const::new(ConstKind::Value(
                                    target,
                                    ConstValue::Str(slice.into()),
                                ))))
                            }
                            [part @ (Part::Index(_) | Part::At { .. })] => {
                                let i = match part {
                                    Part::Index(i) => {
                                        locals[*i as usize].ok_or(UNEVALUATED)?.bits()? as usize
                                    }
                                    Part::At {
                                        offset,
                                        from_end: true,
                                    } => bytes
                                        .len()
                                        .checked_sub(*offset as usize)
                                        .ok_or(UNEVALUATED)?,
                                    Part::At { offset, .. } => *offset as usize,
                                    _ => unreachable!(),
                                };
                                Local::from_const(
                                    self.unpack_bits(
                                        elem,
                                        *bytes.get(i).ok_or(UNEVALUATED)? as u128,
                                    )?,
                                )
                            }
                            _ => Err(UNEVALUATED),
                        }
                    }
                    (parts, Some(Local::Aggregate(mut aggregate))) => {
                        for part in parts {
                            if let (Part::Deref, ConstKind::Value(_, ConstValue::Str(_))) =
                                (part, aggregate.kind())
                            {
                                continue;
                            }
                            if let (Part::Deref, ConstKind::Value(_, ConstValue::Static(item))) =
                                (part, aggregate.kind())
                                && matches!(
                                    self.solver.types.kind(*item),
                                    ItemKind::Static {
                                        mutable: false,
                                        value: Some(_),
                                        ..
                                    }
                                )
                            {
                                aggregate = self.evaluate(Source::Item(*item), Args::empty())?;
                                continue;
                            }
                            if let (Part::Deref, ConstKind::Value(_, ConstValue::Ref(inner))) =
                                (part, aggregate.kind())
                            {
                                aggregate = *inner;
                                continue;
                            }
                            let ConstKind::Value(_, ConstValue::Tree(variant, fields)) =
                                aggregate.kind()
                            else {
                                return Err(UNEVALUATED);
                            };
                            let index = match part {
                                Part::Field(i, _) => *i as usize,
                                Part::Index(i) => {
                                    locals[*i as usize].ok_or(UNEVALUATED)?.bits()? as usize
                                }
                                Part::Downcast(i) if i == variant => continue,
                                Part::At {
                                    offset,
                                    from_end: false,
                                } => *offset as usize,
                                _ => return Err(UNEVALUATED),
                            };
                            aggregate = *fields.get(index).ok_or(UNEVALUATED)?;
                        }
                        Local::from_const(aggregate)
                    }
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
            Source::Drop(_) | Source::Constructor(_) => return None,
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
            self.index.update(&mut self.solver);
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
