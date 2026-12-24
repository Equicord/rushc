use super::build::{Builder, Node, Spot};
use super::check::Named;
use super::construct::{lowest, mask};
use super::hir::{Arm, BindMode, ExprId, ExprKind, Lit, LocalId, PatId, PatKind};
use super::mir::*;
use super::pattern;
use super::region::Scope;
use super::scope::DropKind;
use super::ty::{Args, FnItem, Ty, TyKind};
use std::mem::take;

#[derive(Clone, Debug, PartialEq)]
struct Range {
    low: Option<Constant>,
    high: Option<Constant>,
    inclusive: bool,
}

#[derive(Clone, Debug)]
enum Case {
    Variant(u32),
    Constant(Constant),
    Range(Range),
    Slice { len: u64, at_least: bool },
    Never,
    Or(Vec<Flat>),
}

#[derive(Clone, Debug)]
struct Pair {
    place: Option<Place>,
    ty: Ty,
    case: Case,
    inner: Vec<Pair>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Mode {
    Value,
    Borrow(Borrow),
}

#[derive(Clone, Debug)]
struct Binding {
    local: LocalId,
    source: Option<Place>,
    mode: Mode,
}

#[derive(Clone, Debug)]
enum Entry {
    One(Binding),
    FromOr,
}

#[derive(Clone, Debug, Default)]
struct Flat {
    pairs: Vec<Pair>,
    binds: Vec<Entry>,
    is_never: bool,
}

struct Candidate {
    flat: Flat,
    inner: Vec<Candidate>,
    has_guard: bool,
    start: Option<BlockId>,
    otherwise: Option<BlockId>,
}

struct Leaf {
    start: BlockId,
    otherwise: BlockId,
    binds: Vec<Binding>,
    is_never: bool,
}

enum Test {
    Variant,
    Int,
    Bool,
    Equal(Constant),
    Range(Range),
    Slice { len: u64, at_least: bool },
    Never,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Branch {
    Success,
    Failure,
    Value(u128),
}

type Buckets<'c> = Vec<(Branch, Vec<&'c mut Candidate>)>;

fn is_discrete(ty: Ty) -> bool {
    matches!(ty.kind(), TyKind::Int(_) | TyKind::Char)
}

fn rank(ty: Ty, bits: u128) -> u128 {
    match ty.kind() {
        TyKind::Int(int) => bits ^ lowest(*int),
        _ => bits,
    }
}

impl Range {
    fn bounds(&self, ty: Ty) -> Option<(u128, u128)> {
        let last = match ty.kind() {
            TyKind::Char => char::MAX as u128,
            TyKind::Int(_) => mask(ty, u128::MAX),
            _ => return None,
        };
        let low = match &self.low {
            Some(low) => rank(ty, low.bits()?),
            None => 0,
        };
        let high = match &self.high {
            Some(high) => rank(ty, high.bits()?).checked_sub(u128::from(!self.inclusive))?,
            None => last,
        };
        Some((low, high))
    }

    fn holds(&self, ty: Ty, bits: u128) -> Option<bool> {
        let (low, high) = self.bounds(ty)?;
        Some((low..=high).contains(&rank(ty, bits)))
    }
}

impl Candidate {
    fn new(mut flat: Flat, has_guard: bool) -> Candidate {
        flat.sort();
        Candidate {
            flat,
            inner: Vec::new(),
            has_guard,
            start: None,
            otherwise: None,
        }
    }

    fn starts_with_or(&self) -> bool {
        let first = self.flat.pairs.first();
        first.is_some_and(|pair| matches!(pair.case, Case::Or(_)))
    }

    fn leaves(&mut self, visit: &mut dyn FnMut(&mut Candidate)) {
        if self.inner.is_empty() {
            return visit(self);
        }
        for inner in &mut self.inner {
            inner.leaves(visit);
        }
    }

    fn collect<'c>(&'c self, parents: &mut Vec<&'c [Entry]>, made: &mut Vec<Leaf>) {
        parents.push(&self.flat.binds);
        for inner in &self.inner {
            inner.collect(parents, made);
        }
        if self.inner.is_empty() {
            let mut lists = parents.iter().copied().filter(|list| !list.is_empty());
            let mut binds = Vec::new();
            while let Some(list) = lists.next() {
                join(list, &mut lists, &mut binds);
            }
            made.push(Leaf {
                start: self.start.unwrap(),
                otherwise: self.otherwise.unwrap(),
                binds,
                is_never: self.flat.is_never,
            });
        }
        parents.pop();
    }
}

fn join(list: &[Entry], rest: &mut dyn Iterator<Item = &[Entry]>, made: &mut Vec<Binding>) {
    for entry in list {
        match entry {
            Entry::One(binding) => made.push(binding.clone()),
            Entry::FromOr => {
                if let Some(next) = rest.next() {
                    join(next, rest, made);
                }
            }
        }
    }
}

impl Flat {
    fn sort(&mut self) {
        self.pairs
            .sort_by_key(|pair| matches!(pair.case, Case::Or(_)));
    }
}

impl<'t> Builder<'_, '_, 't> {
    fn flatten(&mut self, pat: PatId, mut spot: Spot, flat: &mut Flat) {
        let span = self.tree.pats[pat as usize].span;
        for _ in 0..self.typed.peels.get(&pat).map_or(0, Vec::len) {
            spot = self.deref(spot);
        }
        let ty = spot.ty;
        let mut inner = Flat::default();
        let case = match &self.tree.pats[pat as usize].kind {
            PatKind::Wild | PatKind::Rest | PatKind::Error => return,
            PatKind::Never => {
                flat.is_never = true;
                Some(Case::Never)
            }
            PatKind::Bind(_, local, sub) => {
                if let Some(sub) = sub {
                    self.flatten(*sub, spot.clone(), flat);
                }
                let mode = match self.typed.modes.get(&pat) {
                    Some(BindMode::Ref) => Mode::Borrow(Borrow::Shared),
                    Some(BindMode::RefMut) => Mode::Borrow(Borrow::Mutable),
                    _ => Mode::Value,
                };
                let source = self.resolve(&spot);
                flat.binds.push(Entry::One(Binding {
                    local: *local,
                    source,
                    mode,
                }));
                return;
            }
            PatKind::Value(expr) => {
                let node = Node {
                    id: *expr,
                    steps: 0,
                    wrap: true,
                };
                if let ExprKind::Lit(Lit::Bytes(bytes)) = self.kind(*expr) {
                    return self.flatten_bytes(bytes, spot, flat);
                }
                let constant = self.constant(node);
                return self.flatten_constant(constant, spot, flat);
            }
            PatKind::Range(low, high, inclusive) => {
                let mut ends = [None, None];
                for (end, expr) in ends.iter_mut().zip([low, high]) {
                    if let Some(id) = *expr {
                        *end = Some(self.constant(Node {
                            id,
                            steps: 0,
                            wrap: true,
                        }));
                    }
                }
                let [low, high] = ends;
                let range = Range {
                    low,
                    high,
                    inclusive: *inclusive,
                };
                let is_full = is_discrete(ty)
                    && range.bounds(ty)
                        == Range {
                            low: None,
                            high: None,
                            inclusive: true,
                        }
                        .bounds(ty);
                (!is_full).then_some(Case::Range(range))
            }
            PatKind::Path(_) | PatKind::TupleStruct(..) | PatKind::Struct(..) => {
                let Some((named, args)) = self.typed.pat_values.get(&pat).copied() else {
                    return self.problem_at(span, "this pattern wasn't checked");
                };
                let variant = match named {
                    Named::Ctor(FnItem::Variant(_, variant)) => variant,
                    Named::Ctor(_) => 0,
                    _ => {
                        let constant = self.named(named, args, ty);
                        return self.flatten_constant(constant, spot, flat);
                    }
                };
                let TyKind::Adt(item, _) = ty.kind() else {
                    return self.problem_at(span, "this pattern isn't on a struct or an enum");
                };
                let fields = self.solver.fields(*item);
                let mut list = Vec::new();
                match &self.tree.pats[pat as usize].kind {
                    PatKind::TupleStruct(_, pats, rest) => {
                        let count = fields[variant as usize].len();
                        for (index, sub) in pats.iter().enumerate() {
                            let place = pattern::place(index, pats.len(), count, *rest);
                            list.push((place as u32, *sub));
                        }
                    }
                    PatKind::Struct(_, pats, _) => {
                        let places = self.typed.pat_fields.get(&pat);
                        for (place, sub) in places.into_iter().flatten().zip(pats) {
                            list.push((*place, sub.1));
                        }
                    }
                    _ => {}
                }
                let is_enum = self.is_enum(ty);
                for (place, sub) in list {
                    let mut field = spot.clone();
                    if is_enum {
                        field.parts.push(Part::Downcast(variant));
                    }
                    field.ty = self.field_ty(ty, variant, place);
                    field.parts.push(Part::Field(place, field.ty));
                    self.flatten(sub, field, &mut inner);
                }
                (is_enum && fields.len() > 1).then_some(Case::Variant(variant))
            }
            PatKind::Tuple(pats, rest) => {
                let TyKind::Tuple(types) = ty.kind() else {
                    return self.problem_at(span, "this pattern isn't on a tuple");
                };
                for (index, sub) in pats.iter().enumerate() {
                    let place = pattern::place(index, pats.len(), types.len(), *rest);
                    let mut field = spot.clone();
                    field.ty = types[place].ty();
                    field.parts.push(Part::Field(place as u32, field.ty));
                    self.flatten(*sub, field, &mut inner);
                }
                None
            }
            PatKind::Slice(before, middle, after) => {
                let (element, count) = match ty.kind() {
                    TyKind::Slice(element) => (*element, None),
                    TyKind::Array(element, count) => (*element, count.as_bits().map(|n| n as u64)),
                    _ => return self.problem_at(span, "this pattern isn't on an array"),
                };
                let (first, last) = (before.len() as u64, after.len() as u64);
                if count
                    .is_some_and(|n| n < first + last || (middle.is_none() && n != first + last))
                {
                    return self.problem_at(span, "array length does not match the pattern");
                }
                for (index, sub) in before.iter().enumerate() {
                    let mut place = spot.clone();
                    place.ty = element;
                    place.parts.push(Part::At {
                        offset: index as u64,
                        from_end: false,
                    });
                    self.flatten(*sub, place, &mut inner);
                }
                if let Some(middle) = middle {
                    let mut place = spot.clone();
                    place.parts.push(Part::Subslice {
                        from: first,
                        to: count.map_or(last, |count| count - last),
                        from_end: count.is_none(),
                    });
                    if count.is_some() {
                        let part = place.parts.last().unwrap();
                        place.ty = part.after(self.solver, ty).unwrap_or(Ty::ERROR());
                    }
                    self.flatten(*middle, place, &mut inner);
                }
                for (index, sub) in after.iter().rev().enumerate() {
                    let from_last = index as u64 + 1;
                    let mut place = spot.clone();
                    place.ty = element;
                    place.parts.push(Part::At {
                        offset: count.map_or(from_last, |count| count - from_last),
                        from_end: count.is_none(),
                    });
                    self.flatten(*sub, place, &mut inner);
                }
                let at_least = middle.is_some();
                let is_open = count.is_some() || (at_least && first + last == 0);
                (!is_open).then_some(Case::Slice {
                    len: first + last,
                    at_least,
                })
            }
            PatKind::Ref(_, sub) | PatKind::Box(sub) => {
                let spot = self.deref(spot.clone());
                self.flatten(*sub, spot, &mut inner);
                None
            }
            PatKind::Deref(sub) => {
                match ty.kind() {
                    TyKind::Adt(item, _) if *item == self.solver.lang.owned_box => {}
                    _ => return self.problem_at(span, "deref patterns aren't supported yet"),
                }
                let spot = self.deref(spot.clone());
                self.flatten(*sub, spot, &mut inner);
                None
            }
            PatKind::Guard(..) => {
                return self.problem_at(span, "guard patterns aren't supported yet");
            }
            PatKind::Or(pats) => {
                let mut list = Vec::with_capacity(pats.len());
                for sub in pats {
                    let mut made = Flat::default();
                    self.flatten(*sub, spot.clone(), &mut made);
                    list.push(made);
                }
                if !list[0].binds.is_empty() {
                    flat.binds.push(Entry::FromOr);
                }
                flat.is_never |= list.iter().all(|made| made.is_never);
                flat.pairs.push(Pair {
                    place: None,
                    ty,
                    case: Case::Or(list),
                    inner: Vec::new(),
                });
                return;
            }
        };
        flat.is_never |= inner.is_never;
        flat.binds.append(&mut inner.binds);
        match case {
            None => flat.pairs.append(&mut inner.pairs),
            Some(case) => {
                let place = Some(self.resolved(&spot));
                flat.pairs.push(Pair {
                    place,
                    ty,
                    case,
                    inner: inner.pairs,
                });
            }
        }
    }

    fn problem_at(&mut self, span: super::hir::Span, text: &str) {
        self.problems.push((span, text.to_owned()));
    }

    fn flatten_constant(&mut self, constant: Constant, mut spot: Spot, flat: &mut Flat) {
        if let TyKind::Ref(_, inner, _) = constant.ty.kind()
            && *inner == Ty::STR()
        {
            spot = self.deref(spot);
        } else if let TyKind::Adt(adt, _) = *constant.ty.kind()
            && let Literal::Body(Source::Item(item), _) = constant.kind
            && let Some(body) = self.solver.types.session.body(item)
            && let ExprKind::Call(ctor, fields) = &body.tree.exprs[body.value as usize].kind
            && let ExprKind::Path(path) = &body.tree.exprs[*ctor as usize].kind
            && path.target == super::hir::Target::Def(super::resolve::Res::Ctor(adt))
            && self.solver.fields(adt)[0].len() == fields.len()
            && fields
                .iter()
                .all(|&id| matches!(body.tree.exprs[id as usize].kind, ExprKind::Lit(_)))
        {
            for (i, &id) in fields.iter().enumerate() {
                let ExprKind::Lit(lit) = &body.tree.exprs[id as usize].kind else {
                    unreachable!()
                };
                let mut field = spot.clone();
                field.ty = self.field_ty(constant.ty, 0, i as u32);
                field.parts.push(Part::Field(i as u32, field.ty));
                let value = self.literal(lit, field.ty, false);
                self.flatten_constant(value, field, flat);
            }
            return;
        } else if matches!(constant.ty.kind(), TyKind::Tuple(_) | TyKind::Array(..)) {
            let ty = self.solver.types.show(constant.ty, &[]);
            self.problem(format!(
                "a constant pattern of type {ty} isn't supported yet"
            ));
        }
        let place = Some(self.resolved(&spot));
        flat.pairs.push(Pair {
            place,
            ty: spot.ty,
            case: Case::Constant(constant),
            inner: Vec::new(),
        });
    }

    fn flatten_bytes(&mut self, bytes: &[u8], mut spot: Spot, flat: &mut Flat) {
        if let TyKind::Ref(..) = spot.ty.kind() {
            spot = self.deref(spot);
        }
        let place = self.resolved(&spot);
        let mut inner = Vec::with_capacity(bytes.len());
        for (index, byte) in bytes.iter().enumerate() {
            inner.push(Pair {
                place: Some(place.clone().with(Part::At {
                    offset: index as u64,
                    from_end: false,
                })),
                ty: Ty::U8(),
                case: Case::Constant(Constant::scalar(Ty::U8(), *byte as u128)),
                inner: Vec::new(),
            });
        }
        match spot.ty.kind() {
            TyKind::Slice(_) => flat.pairs.push(Pair {
                place: Some(place),
                ty: spot.ty,
                case: Case::Slice {
                    len: bytes.len() as u64,
                    at_least: false,
                },
                inner,
            }),
            _ => flat.pairs.append(&mut inner),
        }
    }

    fn match_candidates(&mut self, mut start: BlockId, list: &mut [&mut Candidate]) -> BlockId {
        let mut done = 0;
        while done < list.len() {
            let rest = &mut list[done..];
            if rest[0].flat.pairs.is_empty() {
                let otherwise = self.block();
                rest[0].start = Some(start);
                rest[0].otherwise = Some(otherwise);
                start = otherwise;
                done += 1;
                continue;
            }
            let used;
            (start, used) = match rest.iter().any(|candidate| candidate.starts_with_or()) {
                true => self.expand(start, rest),
                false => self.test(start, rest),
            };
            assert!(used > 0, "a pattern didn't match its own test");
            done += used;
        }
        start
    }

    fn expand(&mut self, start: BlockId, list: &mut [&mut Candidate]) -> (BlockId, usize) {
        let until = list
            .iter()
            .position(|candidate| candidate.starts_with_or() && candidate.flat.pairs.len() > 1)
            .map_or(list.len(), |index| index + 1);
        let list = &mut list[..until];
        let mut all: Vec<&mut Candidate> = Vec::new();
        for candidate in list.iter_mut() {
            if !candidate.starts_with_or() {
                all.push(candidate);
                continue;
            }
            if let Case::Or(inner) = candidate.flat.pairs.remove(0).case {
                let has_guard = candidate.has_guard;
                candidate.inner = inner
                    .into_iter()
                    .map(|flat| Candidate::new(flat, has_guard))
                    .collect();
            }
            all.extend(&mut candidate.inner);
        }
        let rest = self.match_candidates(start, &mut all);
        for candidate in list.iter_mut() {
            if !candidate.inner.is_empty() {
                self.simplify(candidate);
            }
        }
        let last = list.last_mut().unwrap();
        let pairs = take(&mut last.flat.pairs);
        if !pairs.is_empty() && !last.inner.is_empty() {
            let mut last_otherwise = 0;
            last.leaves(&mut |leaf| last_otherwise = leaf.otherwise.unwrap());
            self.match_rest(last, &pairs, last_otherwise);
        } else if !pairs.is_empty() {
            let otherwise = last.otherwise.unwrap();
            self.match_rest(last, &pairs, otherwise);
        }
        (rest, until)
    }

    fn match_rest(&mut self, candidate: &mut Candidate, pairs: &[Pair], last: BlockId) {
        if !candidate.inner.is_empty() {
            for inner in &mut candidate.inner {
                self.match_rest(inner, pairs, last);
            }
            return;
        }
        candidate.flat.pairs = pairs.to_vec();
        let start = candidate.start.unwrap();
        let has_guard = candidate.has_guard;
        let failed = self.match_candidates(start, &mut [&mut *candidate]);
        let next = match has_guard {
            true => candidate.otherwise.unwrap(),
            false => last,
        };
        self.end_at(failed, End::Goto(next));
    }

    fn simplify(&mut self, candidate: &mut Candidate) {
        let is_trivial = !candidate.has_guard
            && candidate
                .inner
                .iter()
                .all(|inner| inner.inner.is_empty() && inner.flat.binds.is_empty());
        if is_trivial {
            let shared = self.block();
            for inner in take(&mut candidate.inner) {
                self.end_at(inner.start.unwrap(), End::Goto(shared));
                candidate.otherwise = inner.otherwise;
            }
            candidate.start = Some(shared);
            return;
        }
        let mut dead = Vec::new();
        candidate.inner.retain_mut(|inner| {
            if inner.flat.is_never {
                inner.leaves(&mut |leaf| dead.push(leaf.start.unwrap()));
            }
            !inner.flat.is_never
        });
        for block in dead {
            self.end_at(block, End::Unreachable);
        }
        if candidate.inner.is_empty() {
            let block = self.block();
            candidate.start = Some(block);
            candidate.otherwise = Some(block);
        }
    }

    fn test(&mut self, start: BlockId, list: &mut [&mut Candidate]) -> (BlockId, usize) {
        let first = &list[0].flat.pairs[0];
        let (place, ty) = (first.place.clone().unwrap(), first.ty);
        let test = match &first.case {
            Case::Variant(_) => Test::Variant,
            Case::Constant(constant) => match constant.bits() {
                Some(_) if ty == Ty::BOOL() => Test::Bool,
                Some(_) if is_discrete(ty) => Test::Int,
                _ => Test::Equal(constant.clone()),
            },
            Case::Range(range) => Test::Range(range.clone()),
            Case::Slice { len, at_least } => Test::Slice {
                len: *len,
                at_least: *at_least,
            },
            Case::Never => Test::Never,
            Case::Or(_) => unreachable!(),
        };
        let mut buckets: Buckets = Vec::new();
        let mut used = 0;
        for candidate in list.iter_mut() {
            let Some(index) = candidate
                .flat
                .pairs
                .iter()
                .position(|pair| pair.place.as_ref() == Some(&place))
            else {
                break;
            };
            let case = &candidate.flat.pairs[index].case;
            let Some((branch, is_done)) = choose(&test, &place, ty, case, &buckets) else {
                break;
            };
            if is_done {
                let pair = candidate.flat.pairs.remove(index);
                candidate.flat.pairs.extend(pair.inner);
                candidate.flat.sort();
            }
            match buckets.iter_mut().find(|bucket| bucket.0 == branch) {
                Some(bucket) => bucket.1.push(candidate),
                None => buckets.push((branch, vec![candidate])),
            }
            used += 1;
        }
        let rest = self.block();
        let mut targets = Vec::with_capacity(buckets.len());
        for (branch, mut list) in buckets {
            let block = self.block();
            targets.push((branch, block));
            let failed = self.match_candidates(block, &mut list);
            self.end_at(failed, End::Goto(rest));
        }
        self.at = start;
        self.run_test(test, place, ty, &targets, rest);
        (rest, used)
    }

    fn run_test(
        &mut self,
        test: Test,
        place: Place,
        ty: Ty,
        targets: &[(Branch, BlockId)],
        rest: BlockId,
    ) {
        let target = |branch: Branch| {
            let found = targets.iter().find(|target| target.0 == branch);
            found.map_or(rest, |target| target.1)
        };
        let (yes, no) = (target(Branch::Success), target(Branch::Failure));
        let constant = |constant: Constant| Operand::Const(constant);
        let cond = match test {
            Test::Variant | Test::Int => {
                let value = match test {
                    Test::Int => Operand::Copy(place),
                    _ => Operand::Move(self.hold(Ty::U32(), Value::Variant(place))),
                };
                let cases = targets
                    .iter()
                    .filter_map(|(branch, block)| match branch {
                        Branch::Value(bits) => Some((*bits, *block)),
                        _ => None,
                    })
                    .collect();
                return self.end(End::Switch {
                    value,
                    cases,
                    otherwise: no,
                });
            }
            Test::Never => return self.end(End::Unreachable),
            Test::Bool => Operand::Copy(place),
            Test::Equal(expected)
                if ty == Ty::STR() || matches!(ty.kind(), TyKind::Adt(..) | TyKind::Ref(..)) =>
            {
                let text = Ty::reference(ty, false);
                let actual = self.hold(text, Value::Ref(Borrow::Shared, place));
                let method = self.index.ops["eq"].1;
                let func = fn_constant(method, Args::of_types([ty, ty]));
                let result = Place::var(self.new_var(Ty::BOOL()));
                let rhs = if ty == Ty::STR() {
                    constant(expected)
                } else {
                    let value = self.hold(ty, Value::Use(constant(expected)));
                    Operand::Move(self.hold(text, Value::Ref(Borrow::Shared, value)))
                };
                let args = vec![Operand::Move(actual), rhs];
                self.call(&result, func, args, false);
                Operand::Move(result)
            }
            Test::Equal(expected) => {
                let value = Value::Binary(Op::Eq, constant(expected), Operand::Copy(place));
                Operand::Move(self.hold(Ty::BOOL(), value))
            }
            Test::Range(range) => {
                let op = match range.inclusive {
                    true => Op::Le,
                    false => Op::Lt,
                };
                let low = range
                    .low
                    .map(|low| Value::Binary(Op::Le, constant(low), Operand::Copy(place.clone())));
                let high = range
                    .high
                    .map(|high| Value::Binary(op, Operand::Copy(place), constant(high)));
                let mut tests = low.into_iter().chain(high).peekable();
                let mut last = constant(Constant::scalar(Ty::BOOL(), 1));
                while let Some(value) = tests.next() {
                    last = Operand::Move(self.hold(Ty::BOOL(), value));
                    if tests.peek().is_some() {
                        let next = self.block();
                        self.end(End::Switch {
                            value: last.clone(),
                            cases: vec![(0, no)],
                            otherwise: next,
                        });
                        self.at = next;
                    }
                }
                last
            }
            Test::Slice { len, at_least } => {
                let actual = self.length(place, ty);
                let op = match at_least {
                    true => Op::Ge,
                    false => Op::Eq,
                };
                let wanted = constant(Constant::scalar(Ty::USIZE(), len as u128));
                Operand::Move(self.hold(Ty::BOOL(), Value::Binary(op, actual, wanted)))
            }
        };
        self.end(End::Switch {
            value: cond,
            cases: vec![(0, no)],
            otherwise: yes,
        });
    }

    fn tree(&mut self, spot: Spot, pats: &[(PatId, bool)]) -> (Vec<Vec<Leaf>>, BlockId) {
        let mut candidates = Vec::with_capacity(pats.len());
        for (pat, has_guard) in pats {
            let mut flat = Flat::default();
            self.flatten(*pat, spot.clone(), &mut flat);
            candidates.push(Candidate::new(flat, *has_guard));
        }
        let mut list: Vec<&mut Candidate> = candidates.iter_mut().collect();
        let otherwise = self.match_candidates(self.at, &mut list);
        let mut made = Vec::with_capacity(candidates.len());
        for candidate in &candidates {
            let mut leaves = Vec::new();
            candidate.collect(&mut Vec::new(), &mut leaves);
            made.push(leaves);
        }
        (made, otherwise)
    }

    pub fn irrefutable(&mut self, pat: PatId, spot: Spot) {
        let (mut leaves, otherwise) = self.tree(spot, &[(pat, false)]);
        self.end_at(otherwise, End::Unreachable);
        self.bind(leaves.remove(0), None);
    }

    pub fn fallible_let(&mut self, pat: PatId, init: ExprId) {
        let init = self.node(init);
        let spot = self.place(init);
        let (mut leaves, otherwise) = self.tree(spot, &[(pat, false)]);
        self.break_else(otherwise);
        let mut found = Vec::new();
        self.bound(pat, &mut found);
        if found.iter().any(|local| !self.vars.contains_key(local)) {
            self.declare(pat, false);
        }
        self.bind(leaves.remove(0), None);
    }

    pub fn match_expr(&mut self, id: ExprId, value: ExprId, arms: &'t [Arm], dest: &Place) {
        let outside = self.depth();
        let value = self.node(value);
        let spot = self.place(value);
        let pats: Vec<(PatId, bool)> = arms
            .iter()
            .map(|arm| (arm.pat, arm.guard.is_some()))
            .collect();
        let (branches, otherwise) = self.tree(spot, &pats);
        self.end_at(otherwise, End::Unreachable);
        let join = self.block();
        for (index, (arm, leaves)) in arms.iter().zip(branches).enumerate() {
            let depth = self.depth();
            self.open(Scope::Arm(id, index as u32));
            if arm.guard.is_some() {
                self.open(Scope::Guard(id, index as u32));
            }
            self.declare(arm.pat, arm.guard.is_some());
            self.bind(leaves, arm.guard.map(|guard| (guard, outside)));
            match arm.body {
                Some(body) => {
                    let body = self.node(body);
                    self.into(dest, body);
                }
                None => {
                    self.end(End::Unreachable);
                    self.at = self.block();
                }
            }
            while self.depth() > depth {
                self.close();
            }
            self.goto(join);
        }
        self.at = join;
    }

    fn bind(&mut self, mut leaves: Vec<Leaf>, guard: Option<(ExprId, usize)>) {
        if leaves.len() == 1 {
            return self.bind_leaf(leaves.remove(0), guard, true);
        }
        let shared = self.block();
        for (index, leaf) in leaves.into_iter().enumerate().rev() {
            self.bind_leaf(leaf, guard, index == 0);
            self.goto(shared);
        }
        self.at = shared;
    }

    fn bind_leaf(&mut self, leaf: Leaf, guard: Option<(ExprId, usize)>, schedules: bool) {
        self.at = leaf.start;
        if leaf.is_never {
            self.end(End::Unreachable);
            self.at = self.block();
            return;
        }
        let Some((guard, outside)) = guard else {
            for binding in &leaf.binds {
                self.bind_one(binding, schedules);
            }
            return;
        };
        let before = self.guarded.len();
        for binding in &leaf.binds {
            let source = self.source(binding);
            let source = match binding.mode {
                Mode::Value => source,
                Mode::Borrow(borrow) => {
                    let var = Place::var(self.live(binding.local, false, true));
                    self.assign(var.clone(), Value::Ref(borrow, source));
                    var
                }
            };
            let var = self.live(binding.local, true, true);
            self.assign(Place::var(var), Value::Ref(Borrow::Shared, source));
            self.guarded.push(binding.local);
        }
        let guard = self.node(guard);
        let failed = self.if_then(outside, |this| this.condition(guard));
        self.guarded.truncate(before);
        if !schedules {
            self.forget_drops(outside);
        }
        self.end_at(failed, End::Goto(leaf.otherwise));
        for binding in &leaf.binds {
            if binding.mode == Mode::Value {
                self.bind_one(binding, schedules);
            }
        }
    }

    fn source(&mut self, binding: &Binding) -> Place {
        match &binding.source {
            Some(place) => place.clone(),
            None => {
                self.problem("a binding's value isn't captured by the closure".to_owned());
                Place::var(RETURN)
            }
        }
    }

    fn bind_one(&mut self, binding: &Binding, schedules: bool) {
        let source = self.source(binding);
        let var = self.live(binding.local, false, schedules);
        if schedules {
            let scope = self.regions.vars[binding.local as usize];
            self.schedule(scope, var, DropKind::Value);
        }
        let ty = self.body.vars[var as usize].ty;
        let value = match binding.mode {
            Mode::Value => Value::Use(self.consume(source, ty)),
            Mode::Borrow(borrow) => Value::Ref(borrow, source),
        };
        self.assign(Place::var(var), value);
    }
}

fn choose(
    test: &Test,
    place: &Place,
    ty: Ty,
    case: &Case,
    buckets: &Buckets,
) -> Option<(Branch, bool)> {
    match (test, case) {
        (Test::Variant, Case::Variant(variant)) => Some((Branch::Value(*variant as u128), true)),
        (Test::Int, Case::Constant(constant)) => {
            let bits = constant.bits()?;
            let failed = buckets.iter().find(|bucket| bucket.0 == Branch::Failure);
            let is_hidden = failed.is_some_and(|bucket| {
                bucket.1.iter().any(|earlier| {
                    earlier.flat.pairs.iter().any(|pair| match &pair.case {
                        Case::Range(range) if pair.place.as_ref() == Some(place) => {
                            range.holds(ty, bits) != Some(false)
                        }
                        _ => false,
                    })
                })
            });
            (!is_hidden).then_some((Branch::Value(bits), true))
        }
        (Test::Int, Case::Range(range)) => {
            let is_apart = buckets.iter().all(|bucket| match bucket.0 {
                Branch::Value(bits) => range.holds(ty, bits) == Some(false),
                _ => true,
            });
            is_apart.then_some((Branch::Failure, false))
        }
        (Test::Bool, Case::Constant(constant)) => match constant.bits()? {
            0 => Some((Branch::Failure, true)),
            _ => Some((Branch::Success, true)),
        },
        (
            Test::Slice { len, at_least },
            Case::Slice {
                len: wanted,
                at_least: is_open,
            },
        ) => match (len.cmp(wanted), *at_least, *is_open) {
            (std::cmp::Ordering::Equal, true, true) => Some((Branch::Success, true)),
            (std::cmp::Ordering::Equal, false, false) => Some((Branch::Success, true)),
            (std::cmp::Ordering::Equal, true, false) => Some((Branch::Success, false)),
            (std::cmp::Ordering::Less, true, _) => Some((Branch::Success, false)),
            (std::cmp::Ordering::Less, false, _) => Some((Branch::Failure, false)),
            (std::cmp::Ordering::Greater, _, false) => Some((Branch::Failure, false)),
            _ => None,
        },
        (Test::Range(range), Case::Range(other)) => {
            if range == other {
                return Some((Branch::Success, true));
            }
            let (low, high) = range.bounds(ty)?;
            let (other_low, other_high) = other.bounds(ty)?;
            (other_high < low || high < other_low).then_some((Branch::Failure, false))
        }
        (Test::Range(range), Case::Constant(constant)) => {
            (!range.holds(ty, constant.bits()?)?).then_some((Branch::Failure, false))
        }
        (Test::Equal(expected), Case::Constant(constant)) => {
            if expected == constant {
                return Some((Branch::Success, true));
            }
            matches!(
                (&expected.kind, &constant.kind),
                (Literal::Str(_), Literal::Str(_))
            )
            .then_some((Branch::Failure, false))
        }
        (Test::Never, Case::Never) => Some((Branch::Success, true)),
        _ => None,
    }
}
