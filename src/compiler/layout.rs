use super::ast::ItemKind;
use super::collect::int_named;
use super::program::{Fault, Program};
use super::resolve::ItemId;
use super::ty::{Args, Float, PatternRange, Ty, TyKind, subst};
use std::cmp::{Reverse, max, min};
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prim {
    Int(u8, bool),
    Float(Float),
    Pointer,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scalar {
    pub prim: Prim,
    pub start: u128,
    pub end: u128,
    pub partial: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Repr {
    Memory,
    Scalar(Scalar),
    Pair(Scalar, Scalar, u64),
    Vector(Scalar, u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Niche {
    pub offset: u64,
    pub prim: Prim,
    pub start: u128,
    pub end: u128,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Fields {
    None,
    Union,
    Array { stride: u64, count: u64 },
    At(Vec<u64>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Encoding {
    Direct,
    Niche {
        untagged: u32,
        first: u32,
        last: u32,
        start: u128,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum Variants {
    Empty,
    Single(u32),
    Many {
        tag: Scalar,
        offset: u64,
        encoding: Encoding,
        list: Vec<Layout>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
    pub repr: Repr,
    pub niche: Option<Niche>,
    pub sized: bool,
    pub uninhabited: bool,
    pub fields: Fields,
    pub order: Vec<u32>,
    pub variants: Variants,
    pub max_repr_align: Option<u64>,
    pub base_align: u64,
}

#[derive(Clone, Debug, Default)]
pub struct Options {
    pub c: bool,
    pub simd: bool,
    pub transparent: bool,
    pub linear: bool,
    pub int: Option<(u8, bool)>,
    pub align: Option<u64>,
    pub pack: Option<u64>,
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Sized,
    MaybeUnsized,
    Prefixed(u64, u64),
}

pub fn round_up(value: u64, align: u64) -> u64 {
    value.next_multiple_of(align)
}

pub fn mask(bytes: u64) -> u128 {
    u128::MAX >> (128 - bytes * 8)
}

pub fn sign_extend(value: u128, bytes: u64) -> i128 {
    let shift = 128 - bytes * 8;
    (value << shift) as i128 >> shift
}

impl Prim {
    pub fn size(self) -> u64 {
        match self {
            Prim::Int(bytes, _) => bytes.into(),
            Prim::Float(float) => u64::from(float.bits()) / 8,
            Prim::Pointer => 8,
        }
    }
}

impl Scalar {
    pub fn full(prim: Prim) -> Scalar {
        Scalar {
            prim,
            start: 0,
            end: mask(prim.size()),
            partial: false,
        }
    }

    pub fn partial(self) -> Scalar {
        Scalar {
            partial: true,
            ..Scalar::full(self.prim)
        }
    }

    pub fn size(self) -> u64 {
        self.prim.size()
    }

    fn niche(self, offset: u64) -> Option<Niche> {
        let niche = Niche {
            offset,
            prim: self.prim,
            start: self.start,
            end: self.end,
        };
        (!self.partial && niche.available() > 0).then_some(niche)
    }

    pub fn is_valid(self, bits: u128) -> bool {
        if self.start <= self.end {
            (self.start..=self.end).contains(&bits)
        } else {
            bits >= self.start || bits <= self.end
        }
    }
}

impl Repr {
    fn partial(self) -> Repr {
        match self {
            Repr::Memory => Repr::Memory,
            Repr::Scalar(scalar) => Repr::Scalar(scalar.partial()),
            Repr::Pair(a, b, offset) => Repr::Pair(a.partial(), b.partial(), offset),
            Repr::Vector(scalar, count) => Repr::Vector(scalar.partial(), count),
        }
    }
}

impl Niche {
    fn available(&self) -> u128 {
        let end = self.end.wrapping_add(1);
        self.start.wrapping_sub(end) & mask(self.prim.size())
    }

    fn reserve(&self, count: u128) -> Option<(u128, Scalar)> {
        let size = self.prim.size();
        let limit = mask(size);
        if count > self.available() {
            return None;
        }
        let start = self.start.wrapping_sub(count) & limit;
        let after = self.end.wrapping_add(1) & limit;
        let end = self.end.wrapping_add(count) & limit;
        let low = if count == 1 && (self.start, self.end) != (0, 1) {
            let up = sign_extend(after, size).unsigned_abs();
            let down = sign_extend(self.start.wrapping_sub(1) & limit, size).unsigned_abs();
            down <= up
        } else if self.start > self.end {
            false
        } else if self.start <= limit - self.end {
            count <= self.start
        } else {
            (1..=self.end).contains(&end)
        };
        let scalar = |start, end| Scalar {
            prim: self.prim,
            start,
            end,
            partial: false,
        };
        Some(match low {
            true => (start, scalar(start, self.end)),
            false => (after, scalar(self.start, end)),
        })
    }
}

fn smallest_range(tags: impl IntoIterator<Item = u128>, size: u64) -> (u128, u128) {
    let mut list: Vec<u128> = tags.into_iter().collect();
    list.sort_unstable();
    list.dedup();
    let (Some(&low), Some(&high)) = (list.first(), list.last()) else {
        return (0, 0);
    };
    let mut best = (low, high);
    let mut width = high - low;
    for pair in list.windows(2) {
        let around = pair[0].wrapping_sub(pair[1]) & mask(size);
        if around < width {
            width = around;
            best = (pair[1], pair[0]);
        }
    }
    best
}

fn fit_unsigned(value: u128) -> u8 {
    [1, 2, 4, 8]
        .into_iter()
        .find(|size| value <= mask(*size))
        .unwrap_or(16) as u8
}

fn fit_signed(value: i128) -> u8 {
    [1, 2, 4, 8]
        .into_iter()
        .find(|size| sign_extend(value as u128, *size) == value)
        .unwrap_or(16) as u8
}

impl Layout {
    pub fn unit() -> Layout {
        Layout {
            size: 0,
            align: 1,
            repr: Repr::Memory,
            niche: None,
            sized: true,
            uninhabited: false,
            fields: Fields::At(Vec::new()),
            order: Vec::new(),
            variants: Variants::Single(0),
            max_repr_align: None,
            base_align: 1,
        }
    }

    pub fn never() -> Layout {
        Layout {
            uninhabited: true,
            fields: Fields::None,
            variants: Variants::Empty,
            ..Layout::unit()
        }
    }

    pub fn scalar(scalar: Scalar) -> Layout {
        let size = scalar.size();
        Layout {
            size,
            align: size,
            base_align: size,
            repr: Repr::Scalar(scalar),
            niche: scalar.niche(0),
            fields: Fields::None,
            ..Layout::unit()
        }
    }

    pub fn pair(a: Scalar, b: Scalar) -> Layout {
        let offset = round_up(a.size(), b.size());
        let align = max(a.size(), b.size());
        let first = a.niche(0);
        let second = b.niche(offset);
        let niche = match (first, second) {
            (Some(a), Some(b)) if b.available() > a.available() => Some(b),
            (Some(a), _) => Some(a),
            (None, b) => b,
        };
        Layout {
            size: round_up(offset + b.size(), align),
            align,
            base_align: align,
            repr: Repr::Pair(a, b, offset),
            niche,
            fields: Fields::At(vec![0, offset]),
            order: vec![0, 1],
            ..Layout::unit()
        }
    }

    pub fn is_zst(&self) -> bool {
        self.sized && self.size == 0
    }

    pub fn is_thin_zst(&self) -> bool {
        self.is_zst() && self.align == 1
    }

    pub fn offset(&self, field: u32) -> u64 {
        match &self.fields {
            Fields::None | Fields::Union => 0,
            Fields::Array { stride, .. } => stride * u64::from(field),
            Fields::At(list) => list[field as usize],
        }
    }

    pub fn variant(&self, index: u32) -> &Layout {
        match &self.variants {
            Variants::Many { list, .. } => &list[index as usize],
            _ => self,
        }
    }
}

fn array(element: &Layout, count: Option<u64>) -> Result<Layout, Fault> {
    let total = count.unwrap_or(0);
    let size = element.size.checked_mul(total).filter(|size| *size < LIMIT);
    Ok(Layout {
        size: size.ok_or(Fault::TooBig)?,
        align: element.align,
        base_align: element.align,
        sized: count.is_some(),
        niche: element.niche.filter(|_| total != 0),
        uninhabited: element.uninhabited && total != 0,
        fields: Fields::Array {
            stride: element.size,
            count: total,
        },
        ..Layout::unit()
    })
}

const LIMIT: u64 = 1 << 61;

fn arrange(
    fields: &[Rc<Layout>],
    repr: &Options,
    kind: Kind,
    at_end: bool,
) -> Result<Layout, Fault> {
    let mut align = 1;
    let mut max_repr_align = repr.align;
    let mut order: Vec<u32> = (0..fields.len() as u32).collect();
    let end = fields.len() - usize::from(kind == Kind::MaybeUnsized);
    let fixed = repr.c || repr.simd || repr.linear || repr.int.is_some();
    let space = |field: &Layout| field.niche.map_or(0, |niche| niche.available());
    if !fixed && fields.len() > 1 {
        let body = &fields[..end];
        let highest = body.iter().map(|field| field.align).max().unwrap_or(1);
        let largest = body.iter().map(|field| space(field)).max().unwrap_or(0);
        let group = |field: &Layout| {
            if let Some(pack) = repr.pack {
                return min(field.align, pack);
            }
            let by_size = max(field.align, field.size).trailing_zeros();
            u64::from(if largest == 0 {
                by_size
            } else if !at_end {
                min(highest.trailing_zeros(), by_size)
            } else if space(field) == largest {
                field.align.trailing_zeros()
            } else {
                by_size
            })
        };
        if let Kind::Prefixed(..) = kind {
            order[..end].sort_by_key(|index| {
                let field = &fields[*index as usize];
                (group(field), space(field))
            });
        } else {
            order[..end].sort_by_key(|index| {
                let field = &fields[*index as usize];
                let room = space(field);
                let (room, place) = if at_end {
                    let place = field
                        .niche
                        .map_or(0, |niche| !(field.size - niche.prim.size() - niche.offset));
                    (room, place)
                } else {
                    (!room, field.niche.map_or(0, |niche| niche.offset))
                };
                (Reverse(group(field)), room, place)
            });
        }
    }
    let mut offsets = vec![0; fields.len()];
    let mut offset = 0;
    let mut niche = None;
    let mut best = 0;
    let mut sized = true;
    if let Kind::Prefixed(size, prefix) = kind {
        let prefix = min(prefix, repr.pack.unwrap_or(prefix));
        align = max(align, prefix);
        offset = round_up(size, prefix);
    }
    for index in &order {
        let field = &fields[*index as usize];
        if !sized || !field.sized && kind != Kind::MaybeUnsized {
            return Err(Fault::Unsized);
        }
        sized = field.sized;
        let field_align = min(field.align, repr.pack.unwrap_or(field.align));
        offset = round_up(offset, field_align);
        align = max(align, field_align);
        max_repr_align = max(max_repr_align, field.max_repr_align);
        offsets[*index as usize] = offset;
        if let Some(found) = field.niche {
            let room = found.available();
            if room > best || at_end && room == best {
                best = room;
                niche = Some(Niche {
                    offset: found.offset + offset,
                    ..found
                });
            }
        }
        offset += field.size;
        if offset >= LIMIT {
            return Err(Fault::TooBig);
        }
    }
    let mut base_align = align;
    align = max(align, repr.align.unwrap_or(1));
    let size = round_up(offset, align);
    let mut made = Repr::Memory;
    let mut filled = fields
        .iter()
        .enumerate()
        .filter(|(_, field)| !field.is_zst());
    let filled = [filled.next(), filled.next(), filled.next()];
    if sized && size > 0 {
        match filled {
            [Some((index, field)), None, None]
                if offsets[index] == 0 && align == field.align && size == field.size =>
            {
                match field.repr {
                    Repr::Scalar(_) | Repr::Vector(..) if repr.c || repr.simd => {}
                    found => made = found,
                }
            }
            [Some((a, first)), Some((b, second)), None] => {
                if let (Repr::Scalar(x), Repr::Scalar(y)) = (first.repr, second.repr) {
                    let (a, x, b, y) = if offsets[a] < offsets[b] {
                        (a, x, b, y)
                    } else {
                        (b, y, a, x)
                    };
                    let pair = Layout::pair(x, y);
                    if offsets[a] == 0
                        && offsets[b] == pair.offset(1)
                        && align == pair.align
                        && size == pair.size
                    {
                        made = pair.repr;
                    }
                }
            }
            _ => {}
        }
    }
    if repr.transparent {
        base_align = match filled {
            [Some((_, field)), None, None] => field.base_align,
            _ => align,
        };
    }
    Ok(Layout {
        size,
        align,
        repr: made,
        niche,
        sized,
        uninhabited: fields.iter().any(|field| field.uninhabited),
        fields: Fields::At(offsets),
        order,
        variants: Variants::Single(0),
        max_repr_align,
        base_align,
    })
}

fn structure(fields: &[Rc<Layout>], repr: &Options, kind: Kind) -> Result<Layout, Fault> {
    let made = arrange(fields, repr, kind, false)?;
    if kind != Kind::MaybeUnsized
        && fields.len() > 1
        && let Some(niche) = made.niche
    {
        let head = niche.offset;
        let tail = made.size - head - niche.prim.size();
        if head != 0 && tail > 0 {
            let other = arrange(fields, repr, kind, true)?;
            let room = other.niche.map_or(0, |niche| niche.offset);
            if room > head && room > tail {
                return Ok(other);
            }
        }
    }
    Ok(made)
}

fn union(fields: &[Rc<Layout>], repr: &Options) -> Result<Layout, Fault> {
    let mut align = 1;
    let mut size = 0;
    let mut max_repr_align = repr.align;
    let mut common = None;
    let mut same = !repr.c;
    for field in fields {
        if !field.sized {
            return Err(Fault::Unsized);
        }
        align = max(align, field.align);
        max_repr_align = max(max_repr_align, field.max_repr_align);
        size = max(size, field.size);
        if !field.is_zst() {
            let found = field.repr.partial();
            same &= *common.get_or_insert(found) == found;
        }
    }
    align = min(align, repr.pack.unwrap_or(align));
    let base_align = align;
    align = max(align, repr.align.unwrap_or(1));
    let made = match common.filter(|_| same).unwrap_or(Repr::Memory) {
        Repr::Scalar(scalar) if scalar.size() != align => Repr::Memory,
        Repr::Pair(a, b, _) if max(a.size(), b.size()) != align => Repr::Memory,
        Repr::Vector(scalar, _) if scalar.size() > align => Repr::Memory,
        found => found,
    };
    Ok(Layout {
        size: round_up(size, align),
        align,
        repr: made,
        fields: Fields::Union,
        max_repr_align,
        base_align,
        ..Layout::unit()
    })
}

fn absent(fields: &[Rc<Layout>]) -> bool {
    fields.iter().any(|field| field.uninhabited) && fields.iter().all(|field| field.is_thin_zst())
}

fn niched(variants: &[Vec<Rc<Layout>>], repr: &Options) -> Option<Layout> {
    if repr.c || repr.int.is_some() || variants.len() < 2 {
        return None;
    }
    let mut align = 1;
    let mut base_align = 1;
    let mut max_repr_align = repr.align;
    let mut list = Vec::with_capacity(variants.len());
    for fields in variants {
        let made = structure(fields, repr, Kind::Sized).ok()?;
        align = max(align, made.align);
        base_align = max(base_align, made.base_align);
        max_repr_align = max(max_repr_align, made.max_repr_align);
        list.push(made);
    }
    let (largest, _) = list.iter().enumerate().max_by_key(|(_, made)| made.size)?;
    let wants = |index: &usize| *index != largest && !absent(&variants[*index]);
    let first = (0..variants.len()).find(wants)?;
    let last = (0..variants.len()).rfind(wants)?;
    let niche = list[largest].niche?;
    let (start, scalar) = niche.reserve((last - first) as u128 + 1)?;
    let size = round_up(list[largest].size, align);
    for (index, made) in list.iter_mut().enumerate() {
        if index == largest {
            continue;
        }
        made.niche = None;
        if made.size <= niche.offset {
            continue;
        }
        let shift = round_up(niche.offset + niche.prim.size(), made.align);
        if shift + made.size > size {
            return None;
        }
        if let Fields::At(offsets) = &mut made.fields {
            offsets.iter_mut().for_each(|offset| *offset += shift);
        }
        if !made.uninhabited {
            made.repr = Repr::Memory;
        }
        made.size += shift;
    }
    let main = &list[largest];
    let alone = list
        .iter()
        .enumerate()
        .all(|(index, made)| index == largest || made.size == 0);
    let made = if size == main.size && align == main.align && alone {
        match main.repr {
            Repr::Scalar(_) => Repr::Scalar(scalar),
            Repr::Pair(_, b, offset) if niche.offset == 0 => {
                Repr::Pair(scalar, b.partial(), offset)
            }
            Repr::Pair(a, _, offset) => Repr::Pair(a.partial(), scalar, offset),
            _ => Repr::Memory,
        }
    } else {
        Repr::Memory
    };
    Some(Layout {
        size,
        align,
        repr: made,
        niche: scalar.niche(niche.offset),
        sized: true,
        uninhabited: list.iter().all(|made| made.uninhabited),
        fields: Fields::At(vec![niche.offset]),
        order: vec![0],
        variants: Variants::Many {
            tag: scalar,
            offset: niche.offset,
            encoding: Encoding::Niche {
                untagged: largest as u32,
                first: first as u32,
                last: last as u32,
                start,
            },
            list,
        },
        max_repr_align,
        base_align,
    })
}

fn tagged(variants: &[Vec<Rc<Layout>>], repr: &Options, values: &[u128]) -> Result<Layout, Fault> {
    let (tag_size, tag_signed) = repr.int.unwrap_or((8, true));
    let used: Vec<u128> = variants
        .iter()
        .zip(values)
        .filter(|(fields, _)| repr.c || fields.iter().all(|field| !field.uninhabited))
        .map(|(_, value)| *value)
        .collect();
    let mut low = 0;
    let mut high = 0;
    for value in &used {
        if tag_signed && sign_extend(*value, tag_size.into()) < 0 {
            low = min(low, sign_extend(*value, tag_size.into()));
        } else {
            high = max(high, *value);
        }
    }
    let (smallest, signed) = match repr.int {
        Some(found) => found,
        None => {
            let unsigned = fit_unsigned(max(low as u128, high));
            let signed = max(fit_signed(low), fit_signed(high as i128));
            let least = if repr.c { 4 } else { 1 };
            if unsigned <= signed {
                (max(unsigned, least), false)
            } else {
                (max(signed, least), true)
            }
        }
    };
    let smallest = u64::from(smallest);
    let mut align = 1;
    let mut base_align = 1;
    let mut max_repr_align = repr.align;
    let mut size = 0;
    let mut start = 256;
    let mut prefix = smallest;
    if repr.c {
        let fields = variants.iter().flatten();
        prefix = fields.fold(prefix, |found, field| max(found, field.align));
    }
    let mut list = Vec::with_capacity(variants.len());
    for fields in variants {
        let made = structure(fields, repr, Kind::Prefixed(smallest, prefix))?;
        let front = made.order.iter().map(|index| &fields[*index as usize]);
        if let Some(field) = front.into_iter().find(|field| !field.is_thin_zst()) {
            start = min(start, field.align);
        }
        size = max(size, made.size);
        align = max(align, made.align);
        base_align = max(base_align, made.base_align);
        max_repr_align = max(max_repr_align, made.max_repr_align);
        list.push(made);
    }
    size = round_up(size, align);
    let mut tag_bytes = smallest;
    if !repr.c && repr.int.is_none() && start <= 16 && start > smallest {
        tag_bytes = start;
        for made in &mut list {
            if let Fields::At(offsets) = &mut made.fields {
                for offset in offsets.iter_mut().filter(|offset| **offset <= smallest) {
                    *offset = tag_bytes;
                }
            }
            if made.size <= smallest {
                made.size = tag_bytes;
            }
        }
    }
    let (range_start, range_end) =
        smallest_range(used.iter().map(|value| value & mask(tag_bytes)), tag_bytes);
    let tag = Scalar {
        prim: Prim::Int(tag_bytes as u8, signed),
        start: range_start,
        end: range_end,
        partial: false,
    };
    let mut made = Repr::Memory;
    if tag_bytes == size {
        made = Repr::Scalar(tag);
    } else if let Some((prim, offset, whole)) = common_part(variants, &list) {
        let mut second = Scalar::full(prim);
        second.partial = !whole;
        let pair = Layout::pair(tag, second);
        if pair.offset(1) == offset && align == pair.align && size == pair.size {
            made = pair.repr;
        }
    }
    if made != Repr::Memory {
        for (variant, fields) in list.iter_mut().zip(variants) {
            if variant.repr == Repr::Memory && !fields.is_empty() {
                variant.repr = made;
                variant.size = max(variant.size, size);
            }
        }
    }
    Ok(Layout {
        size,
        align,
        repr: made,
        niche: tag.niche(0),
        sized: true,
        uninhabited: list.iter().all(|made| made.uninhabited),
        fields: Fields::At(vec![0]),
        order: vec![0],
        variants: Variants::Many {
            tag,
            offset: 0,
            encoding: Encoding::Direct,
            list,
        },
        max_repr_align,
        base_align,
    })
}

fn common_part(variants: &[Vec<Rc<Layout>>], list: &[Layout]) -> Option<(Prim, u64, bool)> {
    let mut common: Option<(Prim, u64)> = None;
    let mut whole = true;
    for (fields, made) in variants.iter().zip(list) {
        let mut filled = fields
            .iter()
            .enumerate()
            .filter(|(_, field)| !field.is_zst());
        let Some((index, field)) = filled.next() else {
            whole = false;
            continue;
        };
        let Repr::Scalar(scalar) = field.repr else {
            return None;
        };
        if filled.next().is_some() {
            return None;
        }
        whole &= !scalar.partial;
        let offset = made.offset(index as u32);
        common = Some(match common {
            None => (scalar.prim, offset),
            Some((_, old)) if old != offset => return None,
            Some((prim, _)) => {
                let made = match (prim, scalar.prim) {
                    (a, b) if a == b => a,
                    (Prim::Int(a, _), Prim::Int(b, _)) if a == b => prim,
                    (Prim::Pointer, Prim::Int(8, _)) | (Prim::Int(8, _), Prim::Pointer) => {
                        Prim::Pointer
                    }
                    _ => return None,
                };
                (made, offset)
            }
        });
    }
    common.map(|(prim, offset)| (prim, offset, whole))
}

fn enumeration(
    variants: &[Vec<Rc<Layout>>],
    repr: &Options,
    values: &[u128],
) -> Result<Layout, Fault> {
    if repr.pack.is_some() {
        return Err(Fault::Invalid("a packed enum"));
    }
    let niched = niched(variants, repr);
    let tagged = tagged(variants, repr, values)?;
    let room = |made: &Layout| made.niche.map_or(0, |niche| niche.available());
    Ok(match niched {
        Some(niched)
            if tagged.size > niched.size
                || tagged.size == niched.size && room(&tagged) < room(&niched) =>
        {
            niched
        }
        _ => tagged,
    })
}

impl Program<'_> {
    pub fn options(&mut self, item: ItemId) -> Options {
        let types = &self.solver.types;
        let words = types.attribute_words(item, "repr");
        let mut made = Options {
            linear: item == self.solver.lang.owned_box,
            ..Options::default()
        };
        let text: Vec<&str> = words
            .iter()
            .map(|word| types.session.interner.text(*word))
            .collect();
        for (at, word) in text.iter().enumerate() {
            let value = || {
                let digits = text.get(at + 2)?.replace('_', "");
                digits.parse::<u64>().ok()
            };
            match *word {
                "C" => made.c = true,
                "simd" => made.simd = true,
                "transparent" => made.transparent = true,
                "align" => made.align = max(made.align, value()),
                "packed" => {
                    let pack = value().unwrap_or(1);
                    made.pack = Some(made.pack.map_or(pack, |old| min(old, pack)));
                }
                _ => {
                    if let Some(int) = int_named(words[at]) {
                        made.int = Some(((int.bits() / 8) as u8, int.signed()));
                    }
                }
            }
        }
        made
    }

    pub fn is_sized(&mut self, ty: Ty) -> bool {
        match ty.kind() {
            TyKind::Str | TyKind::Slice(_) | TyKind::Dyn(..) | TyKind::Foreign(_) => false,
            TyKind::Adt(item, args) => {
                if !self.maybe_unsized(*item) {
                    return true;
                }
                let fields = self.solver.fields(*item);
                let Some(last) = fields[0].last() else {
                    return true;
                };
                let last = self.normal(subst(*last, args));
                self.is_sized(last)
            }
            TyKind::Tuple(args) => match args.types().next_back() {
                Some(last) => self.is_sized(last),
                None => true,
            },
            TyKind::Pattern(inner, _) => self.is_sized(*inner),
            _ => true,
        }
    }

    fn maybe_unsized(&mut self, item: ItemId) -> bool {
        if let Some(found) = self.unsized_tails.get(&item) {
            return *found;
        }
        let made = match self.solver.types.kind(item) {
            ItemKind::Struct(..) => {
                let fields = self.solver.fields(item);
                match fields[0].last() {
                    Some(last) => {
                        let env = self.solver.env(item);
                        let last = self.solver.normalize_closed(env, *last);
                        !self.solver.is_sized(env, last)
                    }
                    None => false,
                }
            }
            _ => false,
        };
        self.unsized_tails.insert(item, made);
        made
    }

    pub fn metadata(&mut self, pointee: Ty) -> Result<Option<Scalar>, Fault> {
        if self.is_sized(pointee) {
            return Ok(None);
        }
        let assoc = self.solver.lang.metadata_type;
        let ty = Ty::new(TyKind::Projection(assoc, Args::of_types([pointee])));
        let ty = self.normal(ty);
        let layout = self.layout(ty)?;
        match layout.repr {
            _ if layout.is_thin_zst() => Ok(None),
            Repr::Scalar(scalar) => Ok(Some(scalar)),
            _ => Err(Fault::Invalid("pointer metadata that is not a scalar")),
        }
    }

    pub fn layout(&mut self, ty: Ty) -> Result<Rc<Layout>, Fault> {
        if let Some(found) = self.layouts.get(&ty) {
            return found.clone();
        }
        let made = self.make_layout(ty).map(Rc::new);
        self.layouts.insert(ty, made.clone());
        made
    }

    fn make_layout(&mut self, ty: Ty) -> Result<Layout, Fault> {
        let whole = |prim| Layout::scalar(Scalar::full(prim));
        let pointer = |start| Scalar {
            start,
            ..Scalar::full(Prim::Pointer)
        };
        let plain = Options::default();
        Ok(match ty.kind() {
            TyKind::Bool => Layout::scalar(Scalar {
                end: 1,
                ..Scalar::full(Prim::Int(1, false))
            }),
            TyKind::Char => Layout::scalar(Scalar {
                end: 0x10ffff,
                ..Scalar::full(Prim::Int(4, false))
            }),
            TyKind::Int(int) => whole(Prim::Int((int.bits() / 8) as u8, int.signed())),
            TyKind::Float(float) => whole(Prim::Float(*float)),
            TyKind::FnPtr(_) => Layout::scalar(pointer(1)),
            TyKind::Never => Layout::never(),
            TyKind::Ref(_, pointee, _) | TyKind::Ptr(pointee, _) => {
                let data = pointer(matches!(ty.kind(), TyKind::Ref(..)) as u128);
                match self.metadata(*pointee)? {
                    None => Layout::scalar(data),
                    Some(extra) => Layout::pair(data, extra),
                }
            }
            TyKind::Array(element, count) => {
                let count = self.bits(*count)?;
                array(&*self.layout(*element)?, Some(count as u64))?
            }
            TyKind::Slice(element) => array(&*self.layout(*element)?, None)?,
            TyKind::Str => array(&whole(Prim::Int(1, false)), None)?,
            TyKind::FnDef(..) => Layout::unit(),
            TyKind::Dyn(..) | TyKind::Foreign(_) => Layout {
                sized: false,
                ..Layout::unit()
            },
            TyKind::Pattern(inner, range) => {
                let mut made = Layout::clone(&*self.layout(*inner)?);
                let (Repr::Scalar(scalar) | Repr::Pair(scalar, ..)) = &mut made.repr else {
                    return Err(Fault::Invalid("a pattern type that is not a scalar"));
                };
                match range {
                    PatternRange::NotNull => scalar.start = 1,
                    PatternRange::Ranges(list) => {
                        let mut ends = Vec::with_capacity(list.len());
                        for &[low, high, exclusive] in list.as_chunks::<3>().0 {
                            let start = self.bits(low.konst())?;
                            let end = self
                                .bits(high.konst())?
                                .wrapping_sub(self.bits(exclusive.konst())?);
                            ends.extend([start, end & mask(scalar.size())]);
                        }
                        (scalar.start, scalar.end) = match ends[..] {
                            [start, end] => (start, end),
                            [a, b, c, d] => {
                                if sign_extend(a, scalar.size()) < sign_extend(c, scalar.size()) {
                                    (c, b)
                                } else {
                                    (a, d)
                                }
                            }
                            _ => return Err(Fault::Invalid("a pattern type with these ranges")),
                        };
                    }
                }
                made.niche = Some(Niche {
                    offset: 0,
                    prim: scalar.prim,
                    start: scalar.start,
                    end: scalar.end,
                });
                made.fields = Fields::At(vec![0]);
                made.order = vec![0];
                made
            }
            TyKind::Tuple(list) => {
                let fields = self.layouts_of(list.types())?;
                let kind = match fields.is_empty() {
                    true => Kind::Sized,
                    false => Kind::MaybeUnsized,
                };
                structure(&fields, &plain, kind)?
            }
            TyKind::Closure(..) => {
                let fields = self.captures(ty);
                let fields = self.layouts_of(fields)?;
                structure(&fields, &plain, Kind::Sized)?
            }
            TyKind::Adt(item, args) => self.adt_layout(*item, *args)?,
            TyKind::UnsafeBinder(inner) => Layout::clone(&*self.layout(*inner)?),
            TyKind::Coroutine(..) => return Err(Fault::Missing("coroutines")),
            TyKind::Error | TyKind::Infer(_) => return Err(Fault::Invalid("an unknown type")),
            TyKind::Param(..) | TyKind::Projection(..) | TyKind::Opaque(..) => {
                return Err(Fault::Generic);
            }
        })
    }

    fn layouts_of(&mut self, list: impl IntoIterator<Item = Ty>) -> Result<Vec<Rc<Layout>>, Fault> {
        list.into_iter().map(|ty| self.layout(ty)).collect()
    }

    fn adt_layout(&mut self, item: ItemId, args: Args) -> Result<Layout, Fault> {
        let repr = self.options(item);
        let fields = self.solver.fields(item);
        let mut variants = Vec::with_capacity(fields.len());
        for list in fields.iter() {
            let mut made = Vec::with_capacity(list.len());
            for ty in list.iter() {
                let ty = self.normal(subst(*ty, &args));
                made.push(self.layout(ty)?);
            }
            variants.push(made);
        }
        if repr.simd {
            let ty = self.normal(subst(fields[0][0], &args));
            let TyKind::Array(element, count) = ty.kind() else {
                return Err(Fault::Invalid("a vector without an array"));
            };
            let count = self.bits(*count)? as u64;
            let element = self.layout(*element)?;
            let Repr::Scalar(scalar) = element.repr else {
                return Err(Fault::Invalid("a vector of something that is not a scalar"));
            };
            let size = element.size * count;
            let (made, align) = if repr.pack.is_some() && !count.is_power_of_two() {
                (Repr::Memory, 1 << size.trailing_zeros())
            } else {
                (Repr::Vector(scalar, count), size.next_power_of_two())
            };
            return Ok(Layout {
                size: round_up(size, align),
                align,
                repr: made,
                niche: element.niche,
                fields: Fields::At(vec![0]),
                order: vec![0],
                base_align: element.align,
                ..Layout::unit()
            });
        }
        match self.solver.types.kind(item) {
            ItemKind::Union(..) => union(&variants[0], &repr),
            ItemKind::Enum(..) => {
                let fixed = repr.c || repr.int.is_some();
                let mut present = (0..variants.len()).filter(|at| fixed || !absent(&variants[*at]));
                match (present.next(), present.next()) {
                    (None, _) => Ok(Layout::never()),
                    (Some(only), None) if !fixed => {
                        let mut made = structure(&variants[only], &repr, Kind::Sized)?;
                        made.variants = Variants::Single(only as u32);
                        Ok(made)
                    }
                    _ => {
                        let values = self.discriminants(item)?;
                        enumeration(&variants, &repr, &values)
                    }
                }
            }
            _ => {
                let kind = match self.maybe_unsized(item) && !variants[0].is_empty() {
                    true => Kind::MaybeUnsized,
                    false => Kind::Sized,
                };
                let mut made = structure(&variants[0], &repr, kind)?;
                if item == self.solver.lang.unsafe_cell || item == self.solver.lang.unsafe_pinned {
                    made.niche = None;
                    let open = |scalar: Scalar| Scalar {
                        partial: scalar.partial,
                        ..Scalar::full(scalar.prim)
                    };
                    made.repr = match made.repr {
                        Repr::Memory => Repr::Memory,
                        Repr::Scalar(a) => Repr::Scalar(open(a)),
                        Repr::Pair(a, b, offset) => Repr::Pair(open(a), open(b), offset),
                        Repr::Vector(a, count) => Repr::Vector(open(a), count),
                    };
                }
                Ok(made)
            }
        }
    }

    pub fn discriminants(&mut self, item: ItemId) -> Result<Rc<[u128]>, Fault> {
        if let Some(found) = self.tags.get(&item) {
            return Ok(found.clone());
        }
        let ty = self.solver.types.discriminant(item);
        let TyKind::Int(int) = ty.kind() else {
            return Err(Fault::Invalid("a discriminant that is not an integer"));
        };
        let limit = mask(u64::from(int.bits()) / 8);
        let explicit = self.explicit_tags(item);
        let mut next = 0;
        let mut made = Vec::with_capacity(explicit.len());
        for (index, is_explicit) in explicit.into_iter().enumerate() {
            if is_explicit {
                next = self.tag_value(item, index as u32)?;
            }
            made.push(next & limit);
            next = next.wrapping_add(1);
        }
        let made: Rc<[u128]> = made.into();
        self.tags.insert(item, made.clone());
        Ok(made)
    }
}

#[cfg(test)]
pub mod show {
    use super::*;
    use std::fmt::Write;

    fn prim(prim: Prim) -> String {
        match prim {
            Prim::Int(bytes, signed) => format!("{}{}", if signed { "i" } else { "u" }, bytes * 8),
            Prim::Float(float) => format!("f{}", float.bits()),
            Prim::Pointer => "ptr".into(),
        }
    }

    fn scalar(value: Scalar) -> String {
        match value.partial {
            true => format!("{}?", prim(value.prim)),
            false => format!("{}[{}..{}]", prim(value.prim), value.start, value.end),
        }
    }

    fn repr(layout: &Layout) -> String {
        match layout.repr {
            Repr::Scalar(a) => scalar(a),
            Repr::Pair(a, b, offset) => format!("({} {}@{offset})", scalar(a), scalar(b)),
            Repr::Vector(a, count) => format!("{}x{count}", scalar(a)),
            Repr::Memory => (if layout.sized { "memory" } else { "unsized" }).into(),
        }
    }

    pub fn text(layout: &Layout) -> String {
        let mut out = format!("{} {} {}", layout.size, layout.align, repr(layout));
        if layout.uninhabited {
            out += " never";
        }
        if let Some(niche) = layout.niche {
            let (offset, start, end) = (niche.offset, niche.start, niche.end);
            write!(out, " niche {}@{offset}[{start}..{end}]", prim(niche.prim)).unwrap();
        }
        match &layout.fields {
            Fields::None => {}
            Fields::Union => out += " union",
            Fields::Array { stride, count } => write!(out, " {count}*{stride}").unwrap(),
            Fields::At(offsets) => write!(out, " {offsets:?}").unwrap(),
        }
        match &layout.variants {
            Variants::Empty => out += " empty",
            Variants::Single(index) => write!(out, " #{index}").unwrap(),
            Variants::Many {
                tag,
                encoding,
                list,
                ..
            } => {
                write!(out, " tag {}", scalar(*tag)).unwrap();
                if let Encoding::Niche {
                    untagged,
                    first,
                    last,
                    start,
                } = encoding
                {
                    write!(out, " {untagged} {first}..={last} from {start}").unwrap();
                }
                for one in list {
                    let never = if one.uninhabited { " never" } else { "" };
                    let Fields::At(offsets) = &one.fields else {
                        unreachable!()
                    };
                    write!(out, " | {} {}{never} {offsets:?}", one.size, repr(one)).unwrap();
                }
            }
        }
        out
    }
}
