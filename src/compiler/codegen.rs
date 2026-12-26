use super::ast::ItemKind;
use super::layout::{Encoding, Prim, Repr, Variants, mask, sign_extend};
use super::low::{
    self, Addr, Base, Binary, Block, Callee, Cond, Convention, Convert, Extend, FrameUse, Function,
    Inst, List, Overflow, Param, Pass, Reg, Signature, Terminator, Type, Unary, Value,
};
use super::mir::{
    self, Cast, End, Literal, OneOp, Op, Operand, Part, Place, Shape, Source, Stmt, Value as Rvalue,
};
use super::native::diagnostics;
use super::object::{self, Linkage, SectionKind, SymbolId, SymbolKind};
use super::program::Program;
use super::resolve::{ItemId, Res, unquote};
use super::solve::{FnKind, Found};
use super::token::Symbol;
use super::ty::{Abi, Args, Float, FnItem, Int, Map, Ty, TyKind, strip, subst};
use super::ty::{Const, ConstKind, Value as ConstValue};
use super::unit::Unit;
use super::{assembler, hir};
use std::collections::{BTreeMap, BTreeSet};

mod backend;
mod incremental;

type Result<T> = std::result::Result<T, String>;

#[derive(Default, serde::Serialize, serde::Deserialize)]
pub struct NativeObject {
    pub bytes: Vec<u8>,
    pub libraries: BTreeSet<String>,
    pub imports: BTreeMap<String, BTreeSet<String>>,
}

pub(super) fn link_attribute<'a>(
    mut words: impl Iterator<Item = &'a str>,
) -> Option<(String, bool)> {
    let mut name = None;
    let mut kind = None;
    let mut verbatim = false;
    while let Some(key) = words.next() {
        match key {
            "name" => name = unquote(words.nth(1)?),
            "kind" => kind = unquote(words.nth(1)?),
            "modifiers" => verbatim = unquote(words.nth(1)?)?.split(',').any(|m| m == "+verbatim"),
            _ => {}
        }
    }
    let name = name?;
    Some(match kind.as_deref() {
        Some("raw-dylib") => (name, true),
        Some("framework") => (format!("framework={name}"), false),
        _ if verbatim => (format!("dylib:+verbatim={name}"), false),
        _ => (name, false),
    })
}

#[derive(Clone, Copy)]
enum Home {
    Reg(Reg),
    Mem(Addr),
    Empty,
}

struct Module<'a, 's> {
    target: low::Target,
    program: &'a mut Program<'s>,
    windows: bool,
    unit: Unit,
    symbols: Map<(Source, Args), SymbolId>,
    vtables: Map<(Ty, Ty), SymbolId>,
    constants: Map<Const, SymbolId>,
    scalars: Map<SymbolId, (u32, u64)>,
    locations: Map<u32, SymbolId>,
    signatures: Map<(ItemId, Args), Signature>,
    helpers: Map<String, SymbolId>,
    allocator: Map<String, ItemId>,
    output: NativeObject,
    pending: Vec<(Source, Args)>,
    literals: u32,
    entry: Option<ItemId>,
}

struct Lowered {
    function: Function,
    by_value: Vec<Reg>,
    param_insts: usize,
}

impl Lowered {
    fn optimize(mut self, module: &Module) -> Function {
        self.function
            .forward_arguments(&self.by_value, self.param_insts);
        self.function.promote_slots();
        self.function.merge_blocks();
        self.function.fold_constants(&module.scalars);
        self.function.fold_stack_addresses();
        self.function
    }
}

struct Lower<'a, 'b, 's> {
    module: &'a mut Module<'b, 's>,
    body: &'a mir::Body,
    release: bool,
    args: Args,
    locals: Vec<(Home, Ty)>,
    by_value: Vec<Reg>,
    conditional_drops: Vec<(Inst, u32)>,
    caller: Option<Reg>,
    function: Function,
}

fn signed(ty: Ty) -> bool {
    matches!(ty.kind(), TyKind::Int(int) if int.signed())
}

fn int128(ty: Ty) -> bool {
    matches!(ty.kind(), TyKind::Int(Int::I128 | Int::U128))
}

fn erased(ty: Ty) -> bool {
    ty.is_unit() || ty.is_never() || matches!(ty.kind(), TyKind::FnDef(..))
}

fn tag_type(size: u64) -> Result<Ty> {
    Ok(Ty::int(match size {
        1 => Int::U8,
        2 => Int::U16,
        4 => Int::U32,
        8 => Int::U64,
        _ => return Err("unsupported enum tag size".into()),
    }))
}

impl Module<'_, '_> {
    fn symbol_address(&self, out: Reg, symbol: SymbolId) -> Inst {
        if self.target.arch == object::Arch::X64
            && !self.windows
            && self.helpers.contains_key(self.unit.name(symbol))
        {
            Inst::Import { out, symbol }
        } else {
            Inst::Address {
                out,
                addr: Addr {
                    base: Base::Symbol(symbol),
                    index: None,
                    offset: 0,
                },
            }
        }
    }

    fn wide(&mut self, ty: Ty) -> bool {
        matches!(ty.kind(), TyKind::Ptr(inner, _) | TyKind::Ref(_, inner, _) if !self.program.is_sized(*inner) && !matches!(inner.kind(), TyKind::Foreign(_)))
    }

    fn scalar_type(&mut self, ty: Ty) -> Option<Type> {
        match ty.kind() {
            TyKind::Bool => Some(Type::I8),
            TyKind::Char => Some(Type::I32),
            TyKind::Int(int) if int.bits() <= 64 => Some(match int.bits() {
                8 => Type::I8,
                16 => Type::I16,
                32 => Type::I32,
                _ => Type::I64,
            }),
            TyKind::Float(Float::F32) => Some(Type::F32),
            TyKind::Float(Float::F64) => Some(Type::F64),
            TyKind::Ptr(inner, _) | TyKind::Ref(_, inner, _) if self.program.is_sized(*inner) => {
                Some(Type::I64)
            }
            TyKind::FnPtr(_) => Some(Type::I64),
            _ => None,
        }
    }

    fn scalar(&mut self, ty: Ty) -> Result<Type> {
        self.scalar_type(ty).ok_or_else(|| {
            format!(
                "unsupported native scalar {}",
                self.program.solver.types.show(ty, &[])
            )
        })
    }

    fn param(&mut self, ty: Ty) -> Result<Param> {
        let machine = self.scalar(ty)?;
        let extend = if machine.is_int() && machine.bytes() < 4 {
            if signed(ty) {
                Extend::Sign
            } else {
                Extend::Zero
            }
        } else {
            Extend::None
        };
        Ok(Param {
            ty: machine,
            pass: Pass::Direct,
            extend,
        })
    }

    fn register_type(&mut self, ty: Ty, convention: Convention) -> Result<Option<Ty>> {
        if self.scalar_type(ty).is_some() {
            return Ok(Some(ty));
        }
        if convention == Convention::Rust {
            if let TyKind::Adt(item, _) = *ty.kind()
                && (self.program.options(item).transparent
                    || matches!(self.program.solver.types.kind(item), ItemKind::Enum(..)))
                && let Repr::Scalar(scalar) = self
                    .program
                    .layout(ty)
                    .map_err(|e| format!("ABI layout: {e:?}"))?
                    .repr
                && matches!(scalar.prim, Prim::Int(..) | Prim::Pointer)
            {
                return Ok(tag_type(scalar.size()).ok());
            }
            return Ok(None);
        }
        let layout = self
            .program
            .layout(ty)
            .map_err(|e| format!("ABI layout: {e:?}"))?;
        if layout.size > 16 {
            return Ok(None);
        }
        if matches!(layout.repr, Repr::Scalar(s) if matches!(s.prim,Prim::Int(..)|Prim::Pointer))
            || convention == Convention::Win64
            || (convention == Convention::C && self.windows)
        {
            return Ok(tag_type(layout.size).ok());
        }
        Err(format!(
            "unsupported aggregate ABI for {}",
            self.program.solver.types.show(ty, &[])
        ))
    }

    fn integer_pair(&mut self, ty: Ty, convention: Convention) -> bool {
        if convention != Convention::Sysv64
            && (convention != Convention::C
                || self.windows && self.target.arch == object::Arch::X64)
        {
            return false;
        }
        let TyKind::Adt(item, args) = *ty.kind() else {
            return false;
        };
        let Ok(layout) = self.program.layout(ty) else {
            return false;
        };
        if layout.size != 16
            || layout.align != 8
            || !matches!(&layout.fields, super::layout::Fields::At(v) if v == &[0, 8])
        {
            return false;
        }
        let fields = self.program.solver.fields(item);
        fields[0].iter().all(|field| {
            let field = self.program.normal(subst(*field, &args));
            if self.scalar_type(field) == Some(Type::I64) {
                return true;
            }
            let TyKind::Adt(id, args) = *field.kind() else {
                return false;
            };
            matches!(self.program.solver.types.kind(id), ItemKind::Union(..))
                && self.program.solver.fields(id)[0].iter().any(|member| {
                    let member = self.program.normal(subst(*member, &args));
                    self.scalar_type(member) == Some(Type::I64)
                })
        })
    }

    fn return_pair(&mut self, ty: Ty, convention: Convention) -> Option<(Ty, Ty, u64)> {
        if convention != Convention::Rust {
            return self
                .integer_pair(ty, convention)
                .then(|| (Ty::USIZE(), Ty::USIZE(), 8));
        }
        let Repr::Pair(a, b, offset) = self.program.layout(ty).ok()?.repr else {
            return None;
        };
        let scalar = |prim: Prim| match prim {
            Prim::Float(f @ (Float::F32 | Float::F64)) => Some(Ty::float(f)),
            Prim::Float(_) => None,
            Prim::Int(..) | Prim::Pointer => tag_type(prim.size()).ok(),
        };
        Some((scalar(a.prim)?, scalar(b.prim)?, offset))
    }

    fn signature(&mut self, item: ItemId, args: Args) -> Result<Signature> {
        if let Some(sig) = self.signatures.get(&(item, args)) {
            return Ok(sig.clone());
        }
        let sig = self.program.solver.fn_item_sig(FnItem::Fn(item), args);
        let mut abi = self.abi(sig, self.entry == Some(item))?;
        if abi.convention == Convention::Rust
            && self
                .program
                .solver
                .types
                .has_attribute(item, "track_caller")
        {
            abi.params.push(self.param(Ty::USIZE())?);
        }
        self.signatures.insert((item, args), abi.clone());
        Ok(abi)
    }

    fn abi(&mut self, sig: super::ty::Sig, entry: bool) -> Result<Signature> {
        let sig = self.program.normal(sig);
        let convention = match sig.abi {
            Abi::Rust | Abi::RustCall if !entry => Convention::Rust,
            Abi::Rust | Abi::C { .. } | Abi::System { .. } => Convention::C,
            Abi::Win64 { unwind: false } => Convention::Win64,
            Abi::Sysv64 { unwind: false } => Convention::Sysv64,
            Abi::Other(name) => {
                return Err(format!(
                    "unsupported native ABI {}",
                    self.program.solver.types.session.interner.text(name)
                ));
            }
            _ => return Err(format!("unsupported native ABI {:?}", sig.abi)),
        };
        let mut params = Vec::new();
        for ty in sig.inputs() {
            if self.wide(ty) && convention == Convention::Rust {
                params.extend([self.param(Ty::USIZE())?; 2]);
            } else if self.integer_pair(ty, convention) {
                let word = self.param(Ty::USIZE())?;
                params.push(Param {
                    pass: Pass::Group {
                        count: 2,
                        even: false,
                    },
                    ..word
                });
                params.push(Param {
                    pass: Pass::Grouped,
                    ..word
                });
            } else if !erased(ty) {
                let register = self.register_type(ty, convention)?;
                let mut param = self.param(register.unwrap_or(Ty::USIZE()))?;
                if register.is_none()
                    && self.target.arch == object::Arch::X64
                    && (convention == Convention::Sysv64
                        || convention == Convention::C && !self.windows)
                {
                    let layout = self
                        .program
                        .layout(ty)
                        .map_err(|e| format!("ABI layout: {e:?}"))?;
                    param.pass = Pass::OnStack {
                        size: layout.size as u32,
                        align: layout.align as u32,
                    };
                }
                params.push(param);
            }
        }
        let output = sig.output();
        let results = if entry && output.is_unit() {
            vec![Param {
                ty: Type::I32,
                pass: Pass::Direct,
                extend: Extend::None,
            }]
        } else if erased(output) {
            vec![]
        } else if let Some((a, b, _)) = self.return_pair(output, convention) {
            vec![self.param(a)?, self.param(b)?]
        } else if let Some(register) = self.register_type(output, convention)? {
            vec![self.param(register)?]
        } else {
            params.insert(
                0,
                Param {
                    pass: Pass::ResultAddress,
                    ..self.param(Ty::USIZE())?
                },
            );
            vec![]
        };
        Ok(Signature {
            convention,
            fixed: sig.variadic.then_some(params.len() as u32),
            params,
            results,
        })
    }

    fn constant(&mut self, value: Const) -> Result<SymbolId> {
        if let Some(&symbol) = self.constants.get(&value) {
            return Ok(symbol);
        }
        let ConstKind::Value(ty, _) = *value.kind() else {
            return Err("unevaluated constant".into());
        };
        let ty = self.program.normal(ty);
        let layout = self
            .program
            .layout(ty)
            .map_err(|e| format!("constant layout: {e:?}"))?;
        let name = format!("rushc_const_{}", self.constants.len());
        let symbol = self.unit.symbol(&name, Linkage::Local, SymbolKind::Data);
        self.constants.insert(value, symbol);
        let mut data = vec![0; layout.size.max(1) as usize];
        let mut refs = Vec::new();
        self.encode(value, &mut data, &mut refs, 0)?;
        let kind = if refs.is_empty() {
            if matches!(layout.size, 1 | 2 | 4 | 8) {
                let mut bytes = [0; 8];
                bytes[..data.len()].copy_from_slice(&data);
                self.scalars
                    .insert(symbol, (data.len() as u32, u64::from_le_bytes(bytes)));
            }
            SectionKind::ReadOnly
        } else {
            SectionKind::ReadOnlyWithRelocs
        };
        self.unit
            .data(symbol, kind, layout.align.max(16) as u32, data, &refs, None);
        Ok(symbol)
    }

    fn encode(
        &mut self,
        value: Const,
        bytes: &mut [u8],
        refs: &mut Vec<low::Reference>,
        base: usize,
    ) -> Result<()> {
        let ConstKind::Value(ty, val) = value.kind() else {
            return Err("unevaluated constant".into());
        };
        let ty = self.program.normal(*ty);
        let layout = self
            .program
            .layout(ty)
            .map_err(|e| format!("constant layout: {e:?}"))?;
        let size = layout.size as usize;
        if size == 0 {
            return Ok(());
        }
        let data = bytes
            .get_mut(base..base + size)
            .ok_or("constant exceeds its storage")?;
        let target = match val {
            ConstValue::Scalar(bits) => {
                if size > 16 {
                    return Err("constant exceeds 128 bits".into());
                }
                data.copy_from_slice(&bits.to_le_bytes()[..size]);
                return Ok(());
            }
            ConstValue::Tree(variant, fields) => {
                if let TyKind::Adt(item, _) = *ty.kind()
                    && let Some((at, width, bits)) = self
                        .program
                        .tag(&layout, item, *variant)
                        .map_err(|e| format!("enum values: {e:?}"))?
                {
                    data[at as usize..(at + width) as usize]
                        .copy_from_slice(&bits.to_le_bytes()[..width as usize]);
                }
                let contents = layout.variant(*variant);
                for (index, field) in fields.iter().enumerate() {
                    let at = base + contents.offset(index as u32) as usize;
                    self.encode(*field, bytes, refs, at)?;
                }
                return Ok(());
            }
            ConstValue::Str(text) => {
                if size == 16 {
                    data[8..16].copy_from_slice(&(text.len() as u64).to_le_bytes());
                }
                let name = format!("rushc_data_{}", self.literals);
                self.literals += 1;
                let id = self.unit.symbol(&name, Linkage::Local, SymbolKind::Data);
                let mut bytes = text.to_vec();
                if bytes.is_empty() {
                    bytes.push(0);
                }
                self.unit
                    .data(id, SectionKind::ReadOnly, 1, bytes, &[], None);
                id
            }
            ConstValue::Function(item, args) => self.symbol(*item, *args)?,
            ConstValue::Closure(id, args) => self.local(Source::Closure(*id), *args),
            ConstValue::Static(_) | ConstValue::Ref(_) => {
                let (target, inner) = match *val {
                    ConstValue::Static(item) => (
                        self.symbol(item, Args::empty())?,
                        self.program.solver.types.type_of(item),
                    ),
                    ConstValue::Ref(value) => {
                        let ConstKind::Value(inner, _) = *value.kind() else {
                            return Err("unevaluated reference".into());
                        };
                        (self.constant(value)?, inner)
                    }
                    _ => unreachable!(),
                };
                if size == 16 {
                    if let TyKind::Ref(_, object, _) | TyKind::Ptr(object, _) = *ty.kind()
                        && matches!(object.kind(), TyKind::Dyn(..))
                    {
                        refs.push(low::Reference {
                            at: (base + 8) as u32,
                            kind: object::RelocKind::Absolute64,
                            to: low::Referent::Symbol(self.vtable(inner, object)?),
                            addend: 0,
                        });
                    } else if let TyKind::Array(_, count) = *inner.kind() {
                        let len = self
                            .program
                            .bits(count)
                            .map_err(|e| format!("array length: {e:?}"))?;
                        data[8..16].copy_from_slice(&(len as u64).to_le_bytes());
                    } else {
                        return Err("unsupported constant metadata".into());
                    }
                }
                target
            }
        };
        if size < 8 {
            return Err("constant pointer is too narrow".into());
        }
        refs.push(low::Reference {
            at: base as u32,
            kind: object::RelocKind::Absolute64,
            to: low::Referent::Symbol(target),
            addend: 0,
        });
        Ok(())
    }

    fn virtual_traits(&mut self, ty: Ty, info: &super::ty::Dyn) -> Vec<(ItemId, Args)> {
        let Some((principal, args)) = info.principal else {
            return Vec::new();
        };
        let args = super::solve::with_self(ty, args);
        let mut traits = vec![(principal, args)];
        for &goal in self.program.solver.supers(principal).iter() {
            if let super::solve::Goal::Trait(id, params) = subst(goal, &args)
                && params[0].ty() == ty
                && !traits.contains(&(id, params))
            {
                traits.push((id, params));
            }
        }
        traits
    }

    fn virtual_methods(&mut self, ty: Ty, info: &super::ty::Dyn) -> Vec<(ItemId, Args)> {
        let traits = self.virtual_traits(ty, info);
        let sized = self.program.solver.lang.sized;
        let types = &mut self.program.solver.types;
        let mut result = Vec::new();
        for (id, params) in traits {
            let methods = types.session.items[id as usize].members.clone();
            for &method in &methods {
                if let ItemKind::Fn(f) = types.kind(method)
                    && f.receiver.is_some()
                    && f.generics
                        .params
                        .iter()
                        .all(|p| matches!(p.kind, super::ast::GenericKind::Lifetime(_)))
                    && !types.predicates(method).iter().any(|p| {
                        matches!(p,
                        super::collect::Predicate::Trait(bound, arguments) if *bound==sized &&
                        matches!(arguments[0].ty().kind(),TyKind::Param(0,_)))
                    })
                {
                    result.push((method, params));
                }
            }
        }
        result
    }

    fn vtable(&mut self, inner: Ty, object: Ty) -> Result<SymbolId> {
        let key = (inner, object);
        if let Some(&id) = self.vtables.get(&key) {
            return Ok(id);
        }
        let TyKind::Dyn(info, _) = object.kind() else {
            return Err("expected a trait object".into());
        };
        let layout = self
            .program
            .layout(inner)
            .map_err(|e| format!("vtable layout: {e:?}"))?;
        let mut bytes = vec![0; 8];
        bytes.extend(layout.size.to_le_bytes());
        bytes.extend(layout.align.to_le_bytes());
        let mut refs = Vec::new();
        if self.program.solver.needs_drop(0, inner) {
            let drop = self.local(Source::Drop(inner), Args::empty());
            refs.push(low::Reference {
                at: 0,
                kind: object::RelocKind::Absolute64,
                to: low::Referent::Symbol(drop),
                addend: 0,
            });
        }
        for (method, args) in self.virtual_methods(inner, info) {
            let at = bytes.len() as u32;
            bytes.extend([0; 8]);
            let symbol = match self.program.solver.find_member(method, args) {
                Found::Item(item, params) => self.symbol(item, params)?,
                Found::Builtin => self.local(Source::Item(method), args),
                _ => {
                    return Err(format!(
                        "cannot resolve virtual method {}",
                        self.program.solver.types.path_text(method)
                    ));
                }
            };
            refs.push(low::Reference {
                at,
                kind: object::RelocKind::Absolute64,
                to: low::Referent::Symbol(symbol),
                addend: 0,
            });
        }
        for (principal, params) in self.virtual_traits(inner, info).into_iter().skip(1) {
            let mut super_info = info.clone();
            super_info.principal = Some((principal, Args::new(params[1..].to_vec())));
            let child = Ty::new(TyKind::Dyn(super_info, super::ty::Region::Erased));
            let at = bytes.len() as u32;
            bytes.extend([0; 8]);
            refs.push(low::Reference {
                at,
                kind: object::RelocKind::Absolute64,
                to: low::Referent::Symbol(self.vtable(inner, child)?),
                addend: 0,
            });
        }
        let id = self.unit.symbol(
            &format!("rushc_vtable_{}", self.vtables.len()),
            Linkage::Local,
            SymbolKind::Data,
        );
        self.unit
            .data(id, SectionKind::ReadOnlyWithRelocs, 8, bytes, &refs, None);

        self.vtables.insert(key, id);
        Ok(id)
    }

    fn closure_signature(&mut self, id: super::ty::ClosureId, args: Args) -> Result<Signature> {
        let mut sig = subst(self.program.solver.closures[id as usize].sig, &args);
        if self.captures(id) {
            sig.types = super::solve::with_self(Ty::USIZE(), sig.types);
        }
        self.abi(sig, false)
    }

    fn captures(&self, id: super::ty::ClosureId) -> bool {
        !self.program.solver.closures[id as usize]
            .captures
            .as_ref()
            .is_some_and(Vec::is_empty)
    }

    fn local(&mut self, source: Source, args: Args) -> SymbolId {
        let key = (source, args);
        if let Some(id) = self.symbols.get(&key) {
            return *id;
        }
        let name = format!("rushc_local_{}", self.symbols.len());
        let id = self
            .unit
            .symbol(&name, Linkage::Local, SymbolKind::Function);
        self.symbols.insert(key, id);
        self.pending.push(key);
        id
    }

    fn symbol(&mut self, item: ItemId, args: Args) -> Result<SymbolId> {
        let key = (Source::Item(item), args);
        if let Some(id) = self.symbols.get(&key) {
            return Ok(*id);
        }
        if self.program.solver.types.lang("drop_glue") == Some(item) {
            let ty = self.program.normal(args[0].ty());
            if self.program.solver.needs_drop(0, ty) {
                return Ok(self.local(Source::Drop(ty), Args::empty()));
            }
        }
        let types = &self.program.solver.types;
        let (kind, external) = match types.kind(item) {
            ItemKind::Fn(f) => (SymbolKind::Function, f.body.is_none()),
            ItemKind::Static { value, .. } => (
                if types.has_attribute(item, "thread_local") {
                    SymbolKind::Thread
                } else {
                    SymbolKind::Data
                },
                value.is_none(),
            ),
            _ => return Err("expected a function or static".into()),
        };
        let attr = if external { "link_name" } else { "export_name" };
        let override_name = types
            .attribute_words(item, attr)
            .last()
            .and_then(|word| unquote(types.session.interner.text(*word)));
        let export = external
            || self.entry == Some(item)
            || override_name.is_some()
            || types.has_attribute(item, "no_mangle");
        let name = if export {
            override_name
                .unwrap_or_else(|| types.session.interner.text(types.name(item)).to_owned())
        } else {
            format!("rushc_{}_{}", item, self.unit.symbol_count())
        };
        if external
            && !matches!(
                types.parent(item).map(|p| types.kind(p)),
                Some(ItemKind::Extern(..))
            )
        {
            return Err(format!("missing function body for {name}"));
        }
        if external && let Some(&symbol) = self.helpers.get(&name) {
            self.symbols.insert(key, symbol);
            return Ok(symbol);
        }
        if external && let Some(parent) = types.parent(item) {
            let words = types.attribute_words(parent, "link");
            if let Some((mut library, raw)) =
                link_attribute(words.iter().map(|&w| types.session.interner.text(w)))
            {
                if raw && self.windows {
                    if !library.to_ascii_lowercase().ends_with(".dll") {
                        library.push_str(".dll");
                    }
                    self.output
                        .imports
                        .entry(library)
                        .or_default()
                        .insert(name.clone());
                } else {
                    self.output.libraries.insert(library);
                }
            }
        }
        let weak = external
            && types
                .attribute_words(item, "linkage")
                .iter()
                .any(|&word| types.session.interner.text(word) == "\"extern_weak\"");
        let symbol = self.unit.symbol(
            &name,
            if weak {
                Linkage::Weak
            } else if export {
                Linkage::Global
            } else {
                Linkage::Local
            },
            kind,
        );
        let symbol = if weak && kind == SymbolKind::Data {
            let cell = self.unit.symbol(
                &format!("rushc_weak_{item}"),
                Linkage::Local,
                SymbolKind::Data,
            );
            self.unit.data(
                cell,
                SectionKind::ReadOnlyWithRelocs,
                8,
                vec![0; 8],
                &[low::Reference {
                    at: 0,
                    kind: object::RelocKind::Absolute64,
                    to: low::Referent::Symbol(symbol),
                    addend: 0,
                }],
                None,
            );
            cell
        } else {
            symbol
        };
        self.symbols.insert(key, symbol);
        if external {
            self.helpers.insert(name, symbol);
        } else {
            self.pending.push(key);
        }
        Ok(symbol)
    }

    fn assemble(
        &self,
        template: &[String],
        options: &[Symbol],
        operands: Vec<(Option<Symbol>, String)>,
        entry: Option<SymbolId>,
        location: &str,
    ) -> Result<assembler::Assembly> {
        let interner = &self.program.solver.types.session.interner;
        let mut syntax = if self.target.arch == object::Arch::Arm64 {
            assembler::Syntax::Arm64
        } else {
            assembler::Syntax::Intel
        };
        let mut raw = false;
        for &option in options {
            match interner.text(option) {
                "att_syntax" if self.target.arch == object::Arch::X64 => {
                    syntax = assembler::Syntax::Att
                }
                "raw" => raw = true,
                option => return Err(format!("{location}: unknown assembly option {option}")),
            }
        }
        let mut text = template.join("\n");
        if raw && !operands.is_empty() {
            return Err(format!("{location}: raw assembly cannot use operands"));
        }
        if !raw {
            let mut names = Map::default();
            for (index, (name, value)) in operands.into_iter().enumerate() {
                let key = name.map_or_else(|| index.to_string(), |s| interner.text(s).to_owned());
                if names.insert(key, value).is_some() {
                    return Err(format!("{location}: duplicate assembly operand"));
                }
            }
            let mut expanded = String::with_capacity(text.len());
            let mut rest = text.as_str();
            let mut implicit = 0;
            while let Some(at) = rest.find(['{', '}']) {
                expanded.push_str(&rest[..at]);
                rest = &rest[at..];
                if rest.starts_with("{{") || rest.starts_with("}}") {
                    expanded.push_str(&rest[..1]);
                    rest = &rest[2..];
                    continue;
                }
                let Some((key, tail)) = rest.strip_prefix('{').and_then(|s| s.split_once('}'))
                else {
                    return Err(format!("{location}: unmatched brace in assembly"));
                };
                let value = if key.is_empty() {
                    let value = names.get(&implicit.to_string());
                    implicit += 1;
                    value
                } else {
                    names.get(key)
                };
                expanded
                    .push_str(value.ok_or_else(|| {
                        format!("{location}: unknown assembly operand {{{key}}}")
                    })?);
                rest = tail;
            }
            expanded.push_str(rest);
            text = expanded;
        }
        if let Some(id) = entry {
            text = format!("{}:\n{text}\n", self.unit.name(id));
        }
        assembler::assemble(&text, syntax, self.target.os).map_err(|e| {
            let line = text[..e.at as usize].matches('\n').count() + usize::from(entry.is_none());
            format!("{location}: assembly line {line}: {}", e.message)
        })
    }
}

fn drop_signature(wide: bool) -> Signature {
    Signature {
        convention: Convention::Rust,
        params: vec![
            Param {
                ty: Type::I64,
                pass: Pass::Direct,
                extend: Extend::None,
            };
            if wide { 2 } else { 1 }
        ],
        results: Vec::new(),
        fixed: None,
    }
}

pub fn generate(
    program: &mut Program<'_>,
    target: low::Target,
    link: bool,
    cache: Option<(std::path::PathBuf, u64, Option<u64>)>,
    release: bool,
) -> Result<NativeObject> {
    let root = program.solver.types.session.crates[program.krate as usize].root;
    let plan = cache.as_ref().and_then(|(path, version, stamp)| {
        let (key, bodies) = program
            .solver
            .types
            .session
            .body_hashes(program.krate, (*stamp)?);
        (!bodies.is_empty()).then(|| incremental::Plan {
            path: path.with_extension("bodies"),
            key,
            version: *version,
            limit: program.solver.types.session.items.len() as ItemId,
            bodies,
        })
    });
    if let Some(plan) = &plan {
        program.solver.types.session.late_inputs = Some(Default::default());
        if let Some(module) = plan.resume(program, target, release)? {
            return module.finish();
        }
    }
    let count = program.solver.types.session.items.len() as ItemId;
    let mut module = Module::new(program, target);
    let mut assemblies = Vec::new();
    for i in 0..module.program.solver.types.session.assemblies.len() {
        let session = &mut module.program.solver.types.session;
        let data = &session.assemblies[i];
        if session.modules[data.module as usize].krate != module.program.krate {
            continue;
        }
        let location = session.location(data.tokens.first().map_or(0, |t| t.start));
        let body = session.assembly(i);
        diagnostics(session)?;
        let hir::ExprKind::Asm(asm) = &body.tree.exprs[body.value as usize].kind else {
            return Err(format!("{location}: expected assembly"));
        };
        let mut operands = Vec::new();
        for (name, operand) in &asm.operands {
            let path = |expr: u32| match body.tree.exprs[expr as usize].kind {
                hir::ExprKind::Path(hir::Path {
                    target: hir::Target::Def(Res::Item(item)),
                    ..
                }) => Ok(item),
                _ => Err(format!("{location}: unresolved assembly symbol")),
            };
            let value = match *operand {
                hir::Operand::Sym(expr) => {
                    let symbol = module.symbol(path(expr)?, Args::empty())?;
                    module.unit.name(symbol).to_owned()
                }
                hir::Operand::Const(expr) => {
                    let bits = match &body.tree.exprs[expr as usize].kind {
                        hir::ExprKind::Lit(hir::Lit::Int(bits, _)) => *bits,
                        hir::ExprKind::Method(base, method, args)
                            if args.is_empty()
                                && module
                                    .program
                                    .solver
                                    .types
                                    .session
                                    .interner
                                    .text(method.name)
                                    == "len" =>
                        {
                            let ty = module.program.solver.types.type_of(path(*base)?);
                            let TyKind::Array(_, count) = ty.kind() else {
                                return Err(format!("{location}: expected a constant array"));
                            };
                            module
                                .program
                                .bits(*count)
                                .map_err(|e| format!("{location}: array length: {e:?}"))?
                        }
                        _ => module
                            .program
                            .evaluate(Source::Item(path(expr)?), Args::empty())
                            .map_err(|e| format!("{location}: assembly constant: {e:?}"))?
                            .as_bits()
                            .ok_or_else(|| format!("{location}: expected an integer constant"))?,
                    };
                    bits.to_string()
                }
                _ => return Err(format!("{location}: expected a sym or const operand")),
            };
            operands.push((*name, value));
        }
        let asm = module.assemble(&asm.template, &asm.options, operands, None, &location)?;
        assemblies.push(asm);
    }
    for item in 0..count {
        let types = &module.program.solver.types;
        if matches!(types.kind(item), ItemKind::Static { value: Some(_), .. })
            && module.program.solver.is_visible(item)
            && types.has_attribute(item, "used")
            && types.has_attribute(item, "link_section")
        {
            module.symbol(item, Args::empty())?;
            continue;
        }
        if types.crate_of(item) != module.program.krate {
            continue;
        }
        let data = &types.session.items[item as usize];
        if matches!(
            &data.item.kind,
            ItemKind::Const { value: Some(_), .. } | ItemKind::Static { value: Some(_), .. }
        ) {
            if matches!(&data.item.kind, ItemKind::Static { .. })
                && (types.has_attribute(item, "no_mangle")
                    || types.has_attribute(item, "export_name"))
            {
                module.symbol(item, Args::empty())?;
            }
            module.program.body(Source::Item(item));
            diagnostics(module.program.solver.types.session)?;
            continue;
        }
        let ItemKind::Fn(f) = &data.item.kind else {
            continue;
        };
        if f.body.is_none() {
            continue;
        }
        let main = data.module == root
            && data.parent.is_none()
            && types.session.interner.text(types.name(item)) == "main";
        let exported = main
            || types.has_attribute(item, "no_mangle")
            || types.has_attribute(item, "export_name");
        module.program.body(Source::Item(item));
        diagnostics(module.program.solver.types.session)?;
        if !exported {
            continue;
        }
        if !module.program.solver.types.params(item).is_empty() {
            return Err("native exports cannot have generic parameters".into());
        }
        if main {
            module.entry = Some(item);
        }
        module.symbol(item, Args::empty())?;
    }
    if link && module.entry.is_none() {
        return Err("missing main function".into());
    }
    if module.pending.is_empty() && assemblies.is_empty() {
        return Err(
            "no main or exported functions, add #[unsafe(no_mangle)] to an entry point".into(),
        );
    }
    let mut backend = backend::Backend::new(target, cache.map(|(path, stamp, _)| (path, stamp)))?;
    let mut failures = Vec::new();
    let mut compiled_count = 0;
    let timing = std::env::var_os("RUSHC_TIMINGS").is_some();
    let mut frontend = std::time::Duration::ZERO;
    let mut lowering = std::time::Duration::ZERO;
    let mut leaves = Map::default();
    let mut local_leaves = Map::default();
    let mut inlined = Vec::new();
    let mut callers = Vec::new();
    while let Some((source, args)) = module.pending.pop() {
        let result = (|| -> Result<()> {
            let symbol = module.symbols[&(source, args)];
            let mut adapter = None;
            let (name, signature, entry) = match source {
                Source::Closure(id) => {
                    let owner = module.program.solver.closures[id as usize].owner;
                    let name = module.program.solver.types.path_text(owner);
                    (
                        format!("{name} closure {id}"),
                        module.closure_signature(id, args)?,
                        false,
                    )
                }
                Source::Drop(ty) => (
                    format!("drop({})", module.program.solver.types.show(ty, &[])),
                    drop_signature(!module.program.is_sized(ty)),
                    false,
                ),
                Source::Constructor(ctor) => {
                    let (item, index) = match ctor {
                        FnItem::Struct(item) => (item, 0),
                        FnItem::Variant(item, index) => (item, index),
                        FnItem::Fn(_) => return Err("expected a constructor".into()),
                    };
                    let sig = module.program.solver.fn_item_sig(ctor, args);
                    let span = hir::Span::default();
                    let vars = std::iter::once(sig.output())
                        .chain(sig.inputs())
                        .map(|ty| mir::Var {
                            ty,
                            name: None,
                            mutable: false,
                            span,
                        })
                        .collect::<Vec<_>>();
                    let count = vars.len() as u32 - 1;
                    let mut body = mir::Body {
                        source,
                        vars,
                        args: count,
                        blocks: Vec::new(),
                    };
                    let fields = (1..=count).map(|i| Operand::Move(Place::var(i))).collect();
                    let value = Rvalue::Make(Shape::Adt(item, index, args, None), fields);
                    body.new_block(span);
                    body.blocks[0]
                        .stmts
                        .push((Stmt::Assign(Place::var(0), value), span));
                    body.blocks[0].end = End::Return;
                    adapter = Some(std::rc::Rc::new(body));
                    (
                        module.program.solver.types.path_text(item),
                        module.abi(sig, false)?,
                        false,
                    )
                }
                Source::Item(item) => {
                    let name = module.program.solver.types.path_text(item);
                    if module.program.solver.types.parent(item)
                        == Some(module.program.solver.lang.clone)
                        && matches!(
                            module.program.solver.find_member(item, args),
                            Found::Builtin
                        )
                    {
                        let target = args[0].ty();
                        let span = hir::Span::default();
                        let var = |ty| mir::Var {
                            ty,
                            name: None,
                            mutable: false,
                            span,
                        };
                        let mut body = mir::Body {
                            source,
                            vars: vec![var(target), var(Ty::reference(target, false))],
                            args: 1,
                            blocks: Vec::new(),
                        };
                        let mut at = body.new_block(span);
                        let input = Place::var(1).with(Part::Deref);
                        let fields = match target.kind() {
                            TyKind::Tuple(types) => types.types().collect::<Vec<_>>(),
                            TyKind::Closure(..) => module.program.captures(target),
                            _ if module.program.solver.is_copy(0, target) => {
                                body.blocks[at as usize].stmts.push((
                                    Stmt::Assign(
                                        Place::var(0),
                                        Rvalue::Use(Operand::Copy(input.clone())),
                                    ),
                                    span,
                                ));
                                Vec::new()
                            }
                            _ => return Err(format!("unsupported builtin clone for {target:?}")),
                        };
                        for (index, ty) in fields.into_iter().enumerate() {
                            let field = Part::Field(index as u32, ty);
                            let reference = Place::var(body.vars.len() as u32);
                            body.vars.push(var(Ty::reference(ty, false)));
                            let next = body.new_block(span);
                            let block = &mut body.blocks[at as usize];
                            block.stmts.push((
                                Stmt::Assign(
                                    reference.clone(),
                                    Rvalue::Ref(mir::Borrow::Shared, input.clone().with(field)),
                                ),
                                span,
                            ));
                            block.end = End::Call(Box::new(mir::Call {
                                func: mir::fn_constant(item, Args::of_types([ty])),
                                args: vec![Operand::Move(reference)],
                                dest: Place::var(0).with(field),
                                next: Some(next),
                                unwind: mir::Unwind::Continue,
                            }));
                            at = next;
                        }
                        body.blocks[at as usize].end = End::Return;
                        adapter = Some(std::rc::Rc::new(body));
                    } else if matches!(module.program.solver.types.kind(item),ItemKind::Fn(f) if f.body.is_none())
                        && matches!(
                            module.program.solver.find_member(item, args),
                            Found::Builtin
                        )
                    {
                        let target = args[0].ty();
                        let Some(callable) = module.program.solver.callable(target) else {
                            return Err(format!("unsupported virtual method {name}"));
                        };
                        let once = module.program.solver.types.parent(item)
                            == Some(module.program.solver.lang.fn_once);
                        let mut receiver = Place::var(1);
                        if once {
                            receiver.parts.push(Part::Deref);
                        }
                        let span = hir::Span::default();
                        let vars = [callable.output(), Ty::pointer(target, true), args[1].ty()]
                            .into_iter()
                            .map(|ty| mir::Var {
                                ty,
                                name: None,
                                mutable: false,
                                span,
                            })
                            .collect();
                        let mut body = mir::Body {
                            source,
                            vars,
                            args: 2,
                            blocks: Vec::new(),
                        };
                        let entry = body.new_block(span);
                        let done = body.new_block(span);
                        body.blocks[entry as usize].end = End::Call(Box::new(mir::Call {
                            func: mir::fn_constant(item, args),
                            args: vec![Operand::Move(receiver), Operand::Move(Place::var(2))],
                            dest: Place::var(0),
                            next: Some(done),
                            unwind: mir::Unwind::Continue,
                        }));
                        body.blocks[done as usize].end = End::Return;
                        adapter = Some(std::rc::Rc::new(body));
                    }
                    if matches!(
                        module.program.solver.types.kind(item),
                        ItemKind::Static { .. }
                    ) {
                        let ty = module.program.solver.types.type_of(item);
                        let layout = module
                            .program
                            .layout(ty)
                            .map_err(|e| format!("{name}: {e:?}"))?;
                        let value = module
                            .program
                            .evaluate(source, args)
                            .map_err(|e| format!("{name}: static initializer: {e:?}"))?;
                        let mut bytes = vec![0; layout.size.max(1) as usize];
                        let mut refs = Vec::new();
                        module
                            .encode(value, &mut bytes, &mut refs, 0)
                            .map_err(|e| format!("{name}: {e}"))?;
                        let types = &module.program.solver.types;
                        let section = types
                            .attribute_words(item, "link_section")
                            .last()
                            .and_then(|word| unquote(types.session.interner.text(*word)));
                        let kind = if types.has_attribute(item, "thread_local") {
                            SectionKind::ThreadData
                        } else {
                            SectionKind::Data
                        };
                        module.unit.data_in(
                            symbol,
                            (kind, section.as_deref()),
                            layout.align as u32,
                            bytes,
                            &refs,
                            None,
                        );
                        return Ok(());
                    }
                    let signature = if let Some(body) = &adapter {
                        let types = Args::of_types(
                            body.vars[1..=body.args as usize]
                                .iter()
                                .map(|v| v.ty)
                                .chain([body.vars[0].ty]),
                        );
                        module.abi(
                            super::ty::Sig {
                                types,
                                abi: Abi::Rust,
                                is_unsafe: false,
                                variadic: false,
                            },
                            false,
                        )?
                    } else {
                        module
                            .signature(item, args)
                            .map_err(|e| format!("{name}: {e}"))?
                    };
                    (name, signature, module.entry == Some(item))
                }
                _ => return Err("unsupported function source".into()),
            };
            let start = timing.then(std::time::Instant::now);
            let body = adapter.or_else(|| module.program.ready(source));
            if let Some(start) = start {
                frontend += start.elapsed();
            }
            diagnostics(module.program.solver.types.session)?;
            let body = body.ok_or_else(|| format!("cannot build {name}"))?;
            if let Some(End::Asm(asm)) = body.blocks.first().map(|block| &block.end)
                && matches!(asm.kind, hir::AsmKind::Naked)
            {
                let mut operands = Vec::new();
                for (label, operand) in &asm.operands {
                    let value = match operand {
                        mir::AsmOperand::Fn(function) => {
                            let TyKind::FnDef(FnItem::Fn(item), params) =
                                *subst(function.ty, &args).kind()
                            else {
                                return Err(format!("{name}: expected a function symbol"));
                            };
                            let id = module.symbol(item, params)?;
                            module.unit.name(id).to_owned()
                        }
                        mir::AsmOperand::Static(item) => {
                            let id = module.symbol(*item, Args::empty())?;
                            module.unit.name(id).to_owned()
                        }
                        mir::AsmOperand::Const(mir::Constant {
                            kind: Literal::Body(source, params),
                            ..
                        }) => {
                            let constant = module
                                .program
                                .evaluate(*source, subst(*params, &args))
                                .map_err(|e| format!("{name}: assembly constant: {e:?}"))?;
                            let ConstKind::Value(ty, ConstValue::Scalar(bits)) = *constant.kind()
                            else {
                                return Err(format!("{name}: expected an integer constant"));
                            };
                            let TyKind::Int(int) = ty.kind() else {
                                return Err(format!("{name}: expected an integer constant"));
                            };
                            if int.signed() {
                                sign_extend(bits, u64::from(int.bits() / 8)).to_string()
                            } else {
                                bits.to_string()
                            }
                        }
                        _ => return Err(format!("{name}: expected a sym or const operand")),
                    };
                    operands.push((*label, value));
                }
                let asm =
                    module.assemble(&asm.template, &asm.options, operands, Some(symbol), &name)?;
                module.unit.assembly(asm, Some(symbol))?;
                compiled_count += 1;
                return Ok(());
            }
            let output = body.vars[0].ty;
            if entry
                && (body.args != 0
                    || !(output.is_unit()
                        || output.is_never()
                        || output == Ty::int(super::ty::Int::I32)))
            {
                return Err("native main must take no parameters and return () or i32".into());
            }
            let before = module.unit.symbol_count();
            let pending = module.pending.len();
            let start = timing.then(std::time::Instant::now);
            let lowered = module.lower(&body, args, signature, &name, release)?;
            if let Some(start) = start {
                lowering += start.elapsed();
            }
            let defer = plan.as_ref().is_some_and(|plan| {
                matches!(source, Source::Item(item) if plan.bodies.contains_key(&item))
                    && module.unit.symbol_count() - before == module.pending.len() - pending
                    && module.pending[pending..].iter().all(|(source, _)| {
                        matches!(source, Source::Item(item) if *item < plan.limit)
                            || matches!(source, Source::Closure(_))
                    })
            });
            if release {
                callers.push((pending, symbol, lowered, name, defer, source));
            } else {
                backend.submit(&mut module.unit, symbol, lowered.function, name, defer)?;
            }
            compiled_count += 1;
            Ok(())
        })();
        if let Err(error) = result {
            if std::env::var_os("RUSHC_DIAG_ALL").is_none() {
                return Err(error);
            }
            module.program.solver.types.session.problems.clear();
            failures.push(error);
        }
        while callers.last().is_some_and(|c| c.0 == module.pending.len()) {
            let (_, symbol, mut lowered, name, defer, source) = callers.pop().unwrap();
            let types = &module.program.solver.types;
            let owner = match source {
                Source::Item(item) => Some(item),
                Source::Closure(id) => Some(module.program.solver.closures[id as usize].owner),
                _ => None,
            };
            lowered.function.inline_leaves(&leaves, |id| {
                if let Some(&item) = local_leaves.get(&id) {
                    inlined.push((item, owner.filter(|_| defer)));
                }
            });
            let function = lowered.optimize(&module);
            if let Some(item) = owner
                && let Some(leaf) = function.leaf()
                && !types
                    .attribute_words(item, "inline")
                    .iter()
                    .any(|word| types.session.interner.text(*word) == "never")
            {
                if plan.is_some() && types.crate_of(item) == module.program.krate {
                    local_leaves.insert(symbol, item);
                }
                leaves.insert(symbol, leaf);
            }
            backend.submit(&mut module.unit, symbol, function, name, defer)?;
        }
    }
    let mut deferred = backend.finish(&mut module.unit, true)?;
    if timing {
        eprintln!(
            "   Function bodies {:.3}s, lowering {:.3}s",
            frontend.as_secs_f64(),
            lowering.as_secs_f64()
        );
    }
    if !failures.is_empty() {
        eprintln!(
            "emitted {compiled_count} functions, {} failures",
            failures.len()
        );
        return Err(failures.join("\n"));
    }
    for asm in assemblies {
        module.unit.assembly(asm, None)?;
    }
    if let Some(plan) = plan {
        deferred = plan.save(&mut module, deferred, compiled_count, inlined)?;
    }
    for (id, code) in deferred {
        module.unit.function(id, code, None);
    }
    module.finish()
}

impl<'a, 's> Module<'a, 's> {
    fn new(program: &'a mut Program<'s>, target: low::Target) -> Self {
        let count = program.solver.types.session.items.len() as ItemId;
        let mut module = Self {
            target,
            program,
            windows: target.os == object::Os::Windows,
            unit: Unit::new(target),
            symbols: Map::default(),
            vtables: Map::default(),
            constants: Map::default(),
            scalars: Map::default(),
            locations: Map::default(),
            signatures: Map::default(),
            helpers: Map::default(),
            allocator: Map::default(),
            output: NativeObject::default(),
            pending: Vec::new(),
            literals: 0,
            entry: None,
        };
        for item in 0..count {
            let types = &mut module.program.solver.types;
            if let Some(suffix) = types
                .session
                .interner
                .text(types.name(item))
                .strip_prefix("__rdl_")
                && types.has_attribute(item, "rustc_std_internal_symbol")
            {
                module.allocator.insert(format!("__rust_{suffix}"), item);
            }
            if matches!(types.kind(item), ItemKind::Const { value: Some(_), .. })
                && types.session.interner.text(types.name(item)) == "_"
            {
                types.session.body(item);
            }
        }
        module.program.index.update(&mut module.program.solver);
        module
    }

    fn lower(
        &mut self,
        body: &mir::Body,
        args: Args,
        signature: Signature,
        name: &str,
        release: bool,
    ) -> Result<Lowered> {
        let mut lower = Lower {
            module: self,
            body,
            release,
            args,
            locals: Vec::with_capacity(body.vars.len()),
            by_value: Vec::new(),
            conditional_drops: Vec::new(),
            caller: None,
            function: Function {
                signature: 0,
                features: low::Features::default(),
                params: Vec::new(),
                regs: Vec::new(),
                slots: Vec::new(),
                blocks: Vec::with_capacity(body.blocks.len()),
                pads: Vec::new(),
                insts: Vec::new(),
                values: Vec::new(),
                cases: Vec::new(),
                bytes: Vec::new(),
                signatures: vec![signature],
                asms: Vec::new(),
                frame: FrameUse::Normal,
            },
        };
        let param_insts = lower.build().map_err(|e| format!("{name}: {e}"))?;
        let (function, by_value) = (lower.function, lower.by_value);
        diagnostics(self.program.solver.types.session)?;
        function.check().map_err(|e| format!("{name}: {e}"))?;
        Ok(Lowered {
            function,
            by_value,
            param_insts,
        })
    }

    fn finish(mut self) -> Result<NativeObject> {
        let mut object = self.unit.finish();
        if self.target.shared && self.target.os == object::Os::Windows {
            let mut exports = String::new();
            for sym in &object.symbols {
                if sym.linkage == Linkage::Global && sym.place.is_some() {
                    if sym.name.contains(['"', '\0']) {
                        return Err("invalid DLL export name".into());
                    }
                    exports.push_str(&format!(" /EXPORT:\"{}\"", sym.name));
                    if sym.kind == SymbolKind::Data {
                        exports.push_str(",DATA");
                    }
                }
            }
            if !exports.is_empty() {
                object.sections.push(object::Section {
                    kind: SectionKind::LinkerInfo,
                    name: ".drectve".into(),
                    data: exports.into_bytes(),
                    zeroed: 0,
                    align: 1,
                    relocs: vec![],
                    group: None,
                });
            }
        }
        self.output.bytes = object::write(&object)?;
        Ok(self.output)
    }
}

impl Lower<'_, '_, '_> {
    fn reg(&mut self, ty: Type) -> Reg {
        let reg = self.function.regs.len() as Reg;
        self.function.regs.push(ty);
        reg
    }

    fn list(&mut self, values: &[Value]) -> List {
        let start = self.function.values.len() as u32;
        self.function.values.extend_from_slice(values);
        List {
            start,
            len: values.len() as u32,
        }
    }

    fn concrete(&mut self, ty: Ty) -> Ty {
        self.module.program.normal(strip(subst(ty, &self.args)))
    }

    fn layout(&mut self, ty: Ty) -> Result<std::rc::Rc<super::layout::Layout>> {
        self.module.program.layout(ty).map_err(|e| {
            format!(
                "cannot lay out {}: {e:?}",
                self.module.program.solver.types.show(ty, &[])
            )
        })
    }

    fn dynamic_layout(&mut self, ty: Ty, meta: Value, size: bool) -> Result<Value> {
        Ok(match ty.kind() {
            TyKind::Dyn(..) => {
                let table = self.materialize(meta, Type::I64);
                let addr = Addr {
                    base: Base::Reg(table),
                    index: None,
                    offset: if size { 8 } else { 16 },
                };
                Value::Reg(self.read(Home::Mem(addr), Ty::USIZE())?)
            }
            TyKind::Str => {
                if size {
                    meta
                } else {
                    Value::Bits(1)
                }
            }
            TyKind::Slice(elem) => {
                let layout = self.layout(*elem)?;
                if size {
                    let out = self.reg(Type::I64);
                    self.function.insts.push(Inst::Binary {
                        op: Binary::Mul,
                        out,
                        left: meta,
                        right: Value::Bits(layout.size),
                    });
                    Value::Reg(out)
                } else {
                    Value::Bits(layout.align)
                }
            }

            TyKind::Adt(item, args) => {
                let fields = self.module.program.solver.fields(*item);
                let index = fields[0]
                    .len()
                    .checked_sub(1)
                    .ok_or("missing unsized tail")?;
                let tail = self.module.program.normal(subst(fields[0][index], args));
                let layout = self.layout(ty)?;
                let tail_align = self.dynamic_layout(tail, meta, false)?;
                let fixed = Value::Bits(layout.align);
                let cmp = self.reg(Type::I8);
                self.function.insts.push(Inst::Compare {
                    out: cmp,
                    ty: Type::I64,
                    cond: Cond::GtUnsigned,
                    left: tail_align,
                    right: fixed,
                });
                let align = self.choose(Type::I64, cmp, tail_align, fixed);
                if !size {
                    return Ok(align);
                }
                let tail_size = self.dynamic_layout(tail, meta, true)?;
                let mut bytes = Value::Bits(layout.offset(index as u32));
                for (add, alignment) in [(Value::Bits(0), tail_align), (tail_size, align)] {
                    let mask = self.binary(Binary::Sub, Type::I64, alignment, Value::Bits(1));
                    let inverse = self.binary(Binary::Sub, Type::I64, Value::Bits(0), alignment);
                    bytes = self.binary(Binary::Add, Type::I64, bytes, add);
                    bytes = self.binary(Binary::Add, Type::I64, bytes, mask);
                    bytes = self.binary(Binary::And, Type::I64, bytes, inverse);
                }
                bytes
            }
            _ => {
                return Err(format!(
                    "unsupported unsized type {}",
                    self.module.program.solver.types.show(ty, &[])
                ));
            }
        })
    }

    fn storage(&mut self, ty: Ty) -> Result<Home> {
        let layout = self.layout(ty)?;
        if !layout.sized || layout.size > i32::MAX as u64 || layout.align > u32::MAX as u64 {
            return Err("unsupported stack local layout".into());
        }
        let slot = self.function.slots.len() as u32;
        self.function.slots.push(low::Slot {
            size: layout.size.max(1) as u32,
            align: layout.align as u32,
        });
        Ok(Home::Mem(Addr {
            base: Base::Slot(slot),
            index: None,
            offset: 0,
        }))
    }

    fn build(&mut self) -> Result<usize> {
        let body = self.body;
        let convention = self.function.signatures[0].convention;
        let mut borrowed = vec![false; body.vars.len()];
        let mut promote = vec![false; body.vars.len()];
        for block in &body.blocks {
            for (stmt, _) in block.stmts.iter().rev() {
                if let Stmt::Assign(_, Rvalue::Ref(_, p) | Rvalue::Raw(_, p)) = stmt
                    && !p.parts.contains(&Part::Deref)
                {
                    borrowed[p.var as usize] = true;
                }
                match stmt {
                    Stmt::Assign(_, Rvalue::Ref(mir::Borrow::Shared, p)) if p.parts.is_empty() => {
                        promote[p.var as usize] = true;
                    }
                    Stmt::Assign(p, Rvalue::Make(_, fields)) if promote[p.var as usize] => {
                        for field in fields {
                            if let Operand::Copy(src) | Operand::Move(src) = field
                                && src.parts.is_empty()
                            {
                                promote[src.var as usize] = true;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        for (i, var) in body.vars.iter().enumerate() {
            let ty = self.concrete(var.ty);
            let scalar = self.module.scalar_type(ty);
            let param = i > 0
                && i <= body.args as usize
                && !(i == 1
                    && matches!(body.source, Source::Closure(id) if !self.module.captures(id)));
            let home = if i == 0
                && self.function.signatures[0]
                    .params
                    .first()
                    .is_some_and(|p| p.pass == Pass::ResultAddress)
            {
                let reg = self.reg(Type::I64);
                self.function.params.push(reg);
                if self.release
                    && convention == Convention::Rust
                    && !borrowed[i]
                    && self.layout(ty)?.size > 16
                {
                    Home::Mem(Addr {
                        base: Base::Reg(reg),
                        index: None,
                        offset: 0,
                    })
                } else {
                    self.storage(ty)?
                }
            } else if erased(ty) && !borrowed[i] {
                Home::Empty
            } else if let Some(machine) = scalar
                && !borrowed[i]
            {
                Home::Reg(self.reg(machine))
            } else {
                self.storage(ty)?
            };
            if param
                && !erased(ty)
                && (convention == Convention::Rust && self.module.wide(ty)
                    || self.module.integer_pair(ty, convention))
            {
                for offset in [0, 8] {
                    let reg = self.reg(Type::I64);
                    self.function.params.push(reg);
                    self.write(self.offset(home, offset)?, Ty::USIZE(), Value::Reg(reg))?;
                }
            } else if param && !erased(ty) {
                let reg = match home {
                    Home::Reg(r) => r,
                    Home::Mem(to)
                        if scalar.is_none()
                            && self.module.register_type(ty, convention)?.is_none() =>
                    {
                        let reg = self.reg(Type::I64);
                        let size = self.layout(ty)?.size as u32;
                        self.function.insts.push(Inst::CopyMemory {
                            to,
                            from: Addr {
                                base: Base::Reg(reg),
                                index: None,
                                offset: 0,
                            },
                            size,
                            align: 1,
                        });
                        reg
                    }
                    _ => {
                        let ty = self
                            .module
                            .register_type(ty, convention)?
                            .ok_or("unsupported parameter type")?;
                        let machine = self.module.scalar(ty)?;
                        let reg = self.reg(machine);
                        self.write(home, ty, Value::Reg(reg))?;
                        reg
                    }
                };
                self.function.params.push(reg);
            }
            self.locals.push((home, ty));
        }
        if let Source::Item(item) = body.source
            && self.function.signatures[0].convention == Convention::Rust
            && self
                .module
                .program
                .solver
                .types
                .has_attribute(item, "track_caller")
        {
            let reg = self.reg(Type::I64);
            self.function.params.push(reg);
            self.caller = Some(reg);
        }
        let param_insts = self.function.insts.len();
        let mut start = 0;
        for block in &body.blocks {
            let terminator = 'lower: {
                if block.cleanup {
                    break 'lower Terminator::Trap;
                }
                let mut literals = Map::default();
                for (stmt, span) in &block.stmts {
                    if let Stmt::Assign(place, value) = stmt {
                        literals.remove(&place.var);
                        if place.parts.is_empty() && body.vars[place.var as usize].name.is_none() {
                            let mut constant = |operand: &Operand| match operand {
                                Operand::Const(c) => match c.kind {
                                    Literal::Str(s) => Some(Const::new(ConstKind::Value(
                                        c.ty,
                                        ConstValue::Str(
                                            self.module
                                                .program
                                                .solver
                                                .types
                                                .session
                                                .interner
                                                .text(s)
                                                .as_bytes()
                                                .into(),
                                        ),
                                    ))),
                                    Literal::Scalar(bits) => Some(Const::scalar(c.ty, bits)),
                                    Literal::Const(k) if promote[place.var as usize] => {
                                        self.module.program.value(subst(k, &self.args)).ok()
                                    }
                                    Literal::Body(source, args) if promote[place.var as usize] => {
                                        self.module
                                            .program
                                            .evaluate(source, subst(args, &self.args))
                                            .ok()
                                    }
                                    _ => None,
                                },
                                Operand::Copy(p) | Operand::Move(p) if p.parts.is_empty() => {
                                    literals.get(&p.var).copied()
                                }
                                _ => None,
                            };
                            let val = match value {
                                Rvalue::Use(op) => constant(op),
                                Rvalue::Ref(mir::Borrow::Shared, p) if p.parts == [Part::Deref] => {
                                    literals.get(&p.var).copied()
                                }
                                Rvalue::Make(shape, fields) if promote[place.var as usize] => {
                                    let ty = self.locals[place.var as usize].1;
                                    let values =
                                        fields.iter().map(constant).collect::<Option<Vec<_>>>();
                                    let solver = &mut self.module.program.solver;
                                    let variant = match shape {
                                        Shape::Array(_) | Shape::Tuple => Some(0),
                                        Shape::Adt(item, index, _, None)
                                            if *item != solver.lang.unsafe_cell
                                                && !solver.needs_drop(0, ty) =>
                                        {
                                            Some(*index)
                                        }
                                        _ => None,
                                    };
                                    variant.zip(values).map(|(index, fields)| {
                                        Const::new(ConstKind::Value(
                                            ty,
                                            ConstValue::Tree(index, fields.into()),
                                        ))
                                    })
                                }
                                _ => None,
                            };
                            if let Some(val) = val {
                                literals.insert(place.var, val);
                            }
                        }
                        if let Rvalue::Ref(mir::Borrow::Shared, p) = value
                            && p.parts.is_empty()
                            && let Some(&val) = literals.get(&p.var)
                            && matches!(val.kind(), ConstKind::Value(_, ConstValue::Tree(..)))
                        {
                            let symbol = self.module.constant(val)?;
                            let out = self.reg(Type::I64);
                            self.function.insts.push(Inst::Address {
                                out,
                                addr: Addr {
                                    base: Base::Symbol(symbol),
                                    index: None,
                                    offset: 0,
                                },
                            });
                            let (home, ty) = self.place(place)?;
                            self.write(home, ty, Value::Reg(out))?;
                            continue;
                        }
                        if let Rvalue::Variant(p) | Rvalue::Discriminant(p) = value
                            && let Some(ty) = p.ty(&self.module.program.solver, &body.vars)
                            && let ty = self.concrete(ty)
                            && self.layout(ty)?.uninhabited
                        {
                            break 'lower Terminator::Trap;
                        }
                        self.assign(place, value).map_err(|e| {
                            format!(
                                "{}: {}: {e}",
                                mir::show_value(&self.module.program.solver, value),
                                self.module.program.solver.types.session.location(span.at)
                            )
                        })?;
                    }
                }
                self.end(&block.end, block.span).map_err(|e| {
                    format!(
                        "{}: {e}",
                        self.module
                            .program
                            .solver
                            .types
                            .session
                            .location(block.span.at)
                    )
                })?
            };
            let end = self.function.insts.len() as u32;
            self.function.blocks.push(Block {
                insts: start..end,
                terminator,
                ..Block::default()
            });
            start = end;
        }
        if body
            .blocks
            .iter()
            .any(|b| matches!(b.end, End::Assert { .. }))
        {
            self.function.blocks.push(Block {
                terminator: Terminator::Trap,
                cold: true,
                ..Block::default()
            });
        }
        for (call, next) in self.conditional_drops.drain(..) {
            self.function.insts.push(call);
            self.function.blocks.push(Block {
                insts: start..start + 1,
                terminator: Terminator::Jump(next),
                ..Block::default()
            });
            start += 1;
        }
        if self.release
            && convention == Convention::Rust
            && param_insts == 1
            && self.function.signatures[0].params[0].pass == Pass::ResultAddress
            && self.function.blocks[0].range().end == self.function.insts.len()
            && let [Inst::CopyMemory { from, to, size, .. }, moves @ ..] = &self.function.insts[..]
        {
            let mut source = *from;
            let mut temp = *to;
            let mut bytes = *size;
            for inst in moves {
                let Inst::CopyMemory { from, to, size, .. } = *inst else {
                    return Ok(param_insts);
                };
                if !matches!(temp.base, Base::Slot(_))
                    || from.base != temp.base
                    || from.index.is_some()
                    || to.index.is_some()
                    || to.offset != 0
                    || from.offset < 0
                    || from.offset as u64 + size as u64 > bytes as u64
                {
                    return Ok(param_insts);
                }
                source.offset += from.offset;
                temp = to;
                bytes = size;
            }
            if bytes > 128 && temp.base == Base::Reg(self.function.params[0]) {
                let out = self.reg(Type::I64);
                self.function.insts.clear();
                self.function
                    .insts
                    .push(Inst::Address { out, addr: source });
                let ptr = Ty::USIZE();
                self.helper(
                    "memmove",
                    None,
                    &[
                        (Value::Reg(self.function.params[0]), ptr),
                        (Value::Reg(out), ptr),
                        (Value::Bits(bytes as u64), ptr),
                    ],
                    ptr,
                )?;
                self.function.blocks[0].insts = 0..2;
                for block in &mut self.function.blocks[1..] {
                    block.insts = 2..2;
                }
            }
        }
        Ok(param_insts)
    }

    fn read(&mut self, home: Home, ty: Ty) -> Result<Reg> {
        match home {
            Home::Reg(reg) => Ok(reg),
            Home::Mem(addr) => {
                let machine = self.module.scalar(ty)?;
                let out = self.reg(machine);
                self.function.insts.push(Inst::Load {
                    out,
                    addr,
                    volatile: false,
                });
                Ok(out)
            }
            Home::Empty => Err("expected a runtime value".into()),
        }
    }

    fn write(&mut self, home: Home, ty: Ty, value: Value) -> Result<()> {
        match home {
            Home::Reg(out) if value != Value::Reg(out) => {
                self.function.insts.push(Inst::Copy { out, value })
            }
            Home::Mem(addr) => {
                let ty = self.module.scalar(ty)?;
                self.function.insts.push(Inst::Store {
                    ty,
                    addr,
                    value,
                    volatile: false,
                });
            }
            _ => {}
        }
        Ok(())
    }

    fn offset(&self, home: Home, offset: u64) -> Result<Home> {
        let Home::Mem(mut addr) = home else {
            return Err("expected an addressable value".into());
        };
        addr.offset = addr
            .offset
            .checked_add(i32::try_from(offset).map_err(|_| "field offset too large")?)
            .ok_or("field offset too large")?;
        Ok(Home::Mem(addr))
    }

    fn place(&mut self, p: &Place) -> Result<(Home, Ty)> {
        let (mut home, mut ty) = self.locals[p.var as usize];
        let mut variant = None;
        let mut metadata = None;
        for part in &p.parts {
            let next = part
                .after(&self.module.program.solver, ty)
                .ok_or("unsupported place projection")?;
            let next = self.concrete(next);
            home = match *part {
                Part::Deref => {
                    metadata = if !self.module.program.is_sized(next) {
                        Some(self.read(self.offset(home, 8)?, Ty::USIZE())?)
                    } else {
                        None
                    };
                    let pointer = if self.module.wide(ty)
                        || matches!(ty.kind(), TyKind::Adt(item, _) if *item == self.module.program.solver.lang.owned_box)
                    {
                        Ty::USIZE()
                    } else {
                        ty
                    };
                    let reg = self.read(home, pointer)?;
                    Home::Mem(Addr {
                        base: Base::Reg(reg),
                        index: None,
                        offset: 0,
                    })
                }
                Part::Downcast(index) => {
                    variant = Some(index);
                    home
                }
                Part::Field(index, _) => {
                    let layout = self.layout(ty)?;
                    let fields = variant.take().map_or(&*layout, |i| layout.variant(i));
                    self.offset(home, fields.offset(index))?
                }
                Part::At { offset, from_end } => {
                    let size = self.layout(next)?.size;
                    let amount = offset.checked_mul(size).ok_or("array offset too large")?;
                    if from_end && matches!(ty.kind(), TyKind::Slice(_)) {
                        let len = metadata.ok_or("missing slice length")?;
                        let rel = self.reg(Type::I64);
                        self.function.insts.push(Inst::Binary {
                            op: Binary::Mul,
                            out: rel,
                            left: Value::Reg(len),
                            right: Value::Bits(size),
                        });
                        let Home::Mem(addr) = home else {
                            return Err("missing slice storage".into());
                        };
                        let base = self.reg(Type::I64);
                        self.function.insts.push(Inst::Address { out: base, addr });
                        Home::Mem(Addr {
                            base: Base::Reg(base),
                            index: Some((rel, 1)),
                            offset: -i32::try_from(amount)
                                .map_err(|_| "slice offset out of range")?,
                        })
                    } else {
                        let offset = if from_end {
                            self.layout(ty)?
                                .size
                                .checked_sub(amount)
                                .ok_or("array offset out of range")?
                        } else {
                            amount
                        };
                        self.offset(home, offset)?
                    }
                }
                Part::Index(index) => {
                    let Home::Mem(mut addr) = home else {
                        return Err("expected array storage".into());
                    };
                    let (from, index_ty) = self.locals[index as usize];
                    let mut reg = self.read(from, index_ty)?;
                    let size = self.layout(next)?.size;
                    if addr.index.is_some() {
                        let out = self.reg(Type::I64);
                        self.function.insts.push(Inst::Address { out, addr });
                        addr = Addr {
                            base: Base::Reg(out),
                            index: None,
                            offset: 0,
                        };
                    }
                    let scale = if matches!(size, 1 | 2 | 4 | 8) {
                        size as u8
                    } else {
                        let out = self.reg(Type::I64);
                        self.function.insts.push(Inst::Binary {
                            op: Binary::Mul,
                            out,
                            left: Value::Reg(reg),
                            right: Value::Bits(size),
                        });
                        reg = out;
                        1
                    };
                    addr.index = Some((reg, scale));
                    Home::Mem(addr)
                }
                Part::Subslice { from, .. } => {
                    let (TyKind::Array(element, _) | TyKind::Slice(element)) = *ty.kind() else {
                        return Err("expected an array or slice".into());
                    };
                    let size = self.layout(element)?.size;
                    self.offset(
                        home,
                        from.checked_mul(size).ok_or("array offset too large")?,
                    )?
                }
            };
            ty = next;
        }
        Ok((home, ty))
    }

    fn literal(&mut self, mut bytes: Vec<u8>) -> Value {
        let name = format!("rushc_data_{}", self.module.literals);
        self.module.literals += 1;
        let symbol = self
            .module
            .unit
            .symbol(&name, Linkage::Local, SymbolKind::Data);
        if bytes.is_empty() {
            bytes.push(0)
        }
        self.module
            .unit
            .data(symbol, SectionKind::ReadOnly, 1, bytes, &[], None);
        let out = self.reg(Type::I64);
        let addr = Addr {
            base: Base::Symbol(symbol),
            index: None,
            offset: 0,
        };
        self.function.insts.push(Inst::Address { out, addr });
        Value::Reg(out)
    }

    fn pair(&mut self, operand: &Operand) -> Result<[Value; 2]> {
        match operand {
            Operand::Move(place) | Operand::Copy(place) => {
                if place.parts.last() == Some(&Part::Deref)
                    && let Some(t) = place.ty(&self.module.program.solver, &self.body.vars)
                    && matches!(self.concrete(t).kind(), TyKind::Dyn(..))
                {
                    let mut owner = place.clone();
                    owner.parts.pop();
                    return self.pair(&Operand::Copy(owner));
                }
                let (home, ty) = self.place(place)?;
                if !self.module.wide(ty)
                    && !matches!(ty.kind(), TyKind::Adt(_, args) if matches!(args.list().first(), Some(super::ty::Arg::Ty(inner)) if !self.module.program.is_sized(*inner)) && self.layout(ty)?.size==16)
                {
                    return Err("expected a slice".into());
                }
                let pointer = self.read(home, Ty::USIZE())?;
                let len = self.read(self.offset(home, 8)?, Ty::USIZE())?;
                Ok([Value::Reg(pointer), Value::Reg(len)])
            }
            Operand::Const(c) if let Literal::Str(symbol) = c.kind => {
                let bytes = self
                    .module
                    .program
                    .solver
                    .types
                    .session
                    .interner
                    .text(symbol)
                    .as_bytes()
                    .to_vec();
                let len = bytes.len() as u64;
                Ok([self.literal(bytes), Value::Bits(len)])
            }
            Operand::Const(c) if let Literal::CStr(bytes) = &c.kind => {
                let mut data = bytes.to_vec();
                data.push(0);
                let len = data.len() as u64;
                Ok([self.literal(data), Value::Bits(len)])
            }
            Operand::Const(c) => {
                let constant = match c.kind {
                    Literal::Body(source, args) => self
                        .module
                        .program
                        .evaluate(source, subst(args, &self.args)),
                    Literal::Const(k) => self.module.program.value(subst(k, &self.args)),
                    _ => return Err(format!("unsupported wide pointer constant {:?}", c.kind)),
                }
                .map_err(|e| format!("wide pointer constant: {e:?}"))?;
                let id = self.module.constant(constant)?;
                let home = Home::Mem(Addr {
                    base: Base::Symbol(id),
                    index: None,
                    offset: 0,
                });
                Ok([
                    Value::Reg(self.read(home, Ty::USIZE())?),
                    Value::Reg(self.read(self.offset(home, 8)?, Ty::USIZE())?),
                ])
            }
        }
    }

    fn vector_chunks(&mut self, operand: &Operand, count: usize) -> Result<[Reg; 2]> {
        let (home, ty) = match operand {
            Operand::Move(place) | Operand::Copy(place) => self.place(place)?,
            Operand::Const(c) => {
                let ty = self.concrete(c.ty);
                let home = self.storage(ty)?;
                self.assign_to(home, ty, &Rvalue::Use(operand.clone()))?;
                (home, ty)
            }
        };
        if self.layout(ty)?.size != count as u64 * 16 {
            return Err("unexpected vector size".into());
        }
        self.load_chunks(home, count)
    }

    fn load_chunks(&mut self, home: Home, count: usize) -> Result<[Reg; 2]> {
        let mut chunks = [0; 2];
        for (i, chunk) in chunks[..count].iter_mut().enumerate() {
            let Home::Mem(addr) = self.offset(home, i as u64 * 16)? else {
                return Err("expected a vector address".into());
            };
            *chunk = self.reg(Type::V128);
            self.function.insts.push(Inst::Load {
                out: *chunk,
                addr,
                volatile: false,
            });
        }
        Ok(chunks)
    }

    fn byte_mask(&mut self, value: Reg) -> Value {
        let out = self.reg(Type::I32);
        self.function.insts.push(Inst::Bitmask {
            lane: low::Lane::I8,
            out,
            value,
        });
        Value::Reg(out)
    }

    fn lanes(&mut self, operand: &Operand, ty: Ty, lane: Ty, count: u64) -> Result<Vec<Value>> {
        let storage = self.storage(ty)?;
        self.assign_to(storage, ty, &Rvalue::Use(operand.clone()))?;
        let stride = self.layout(lane)?.size;
        if stride * count > self.layout(ty)?.size {
            return Err("vector input is too short".into());
        }
        (0..count)
            .map(|i| {
                let at = self.offset(storage, stride * i)?;
                Ok(Value::Reg(self.read(at, lane)?))
            })
            .collect()
    }

    fn halves(&mut self, operand: &Operand) -> Result<[Value; 2]> {
        match operand {
            Operand::Move(place) | Operand::Copy(place) => {
                let (home, ty) = self.place(place)?;
                if !int128(ty) {
                    return Err("expected a 128-bit integer".into());
                }
                let lo = self.read(home, Ty::USIZE())?;
                let hi = self.read(self.offset(home, 8)?, Ty::USIZE())?;
                Ok([Value::Reg(lo), Value::Reg(hi)])
            }
            Operand::Const(c) => {
                let bits = match c.kind {
                    Literal::Scalar(bits) => bits,
                    Literal::Const(k) => self
                        .module
                        .program
                        .bits(subst(k, &self.args))
                        .map_err(|e| format!("integer: {e:?}"))?,
                    Literal::Body(source, args) => self
                        .module
                        .program
                        .evaluate(source, subst(args, &self.args))
                        .map_err(|e| format!("integer: {e:?}"))?
                        .as_bits()
                        .ok_or("expected integer")?,
                    _ => return Err("expected an integer constant".into()),
                };
                Ok([Value::Bits(bits as u64), Value::Bits((bits >> 64) as u64)])
            }
        }
    }

    fn operand(&mut self, operand: &Operand) -> Result<(Value, Ty)> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                let (home, ty) = self.place(place)?;
                Ok((Value::Reg(self.read(home, ty)?), ty))
            }
            Operand::Const(c) => {
                let ty = self.concrete(c.ty);
                let bits = match &c.kind {
                    Literal::Scalar(bits) => *bits,
                    Literal::Bytes(bytes) => return Ok((self.literal(bytes.to_vec()), ty)),
                    Literal::Static(item) => {
                        let symbol = self.module.symbol(*item, Args::empty())?;
                        let out = self.reg(Type::I64);
                        self.function
                            .insts
                            .push(self.module.symbol_address(out, symbol));
                        return Ok((Value::Reg(out), ty));
                    }
                    Literal::Const(k) => self
                        .module
                        .program
                        .bits(subst(*k, &self.args))
                        .map_err(|e| format!("constant: {e:?}"))?,
                    Literal::Body(source, args) => {
                        let constant = self
                            .module
                            .program
                            .evaluate(*source, subst(*args, &self.args))
                            .map_err(|e| format!("constant: {e:?}"))?;
                        if let Some(bits) = constant.as_bits() {
                            bits
                        } else {
                            let id = self.module.constant(constant)?;
                            let home = Home::Mem(Addr {
                                base: Base::Symbol(id),
                                index: None,
                                offset: 0,
                            });
                            return Ok((Value::Reg(self.read(home, ty)?), ty));
                        }
                    }
                    _ => {
                        return Err(format!(
                            "unsupported literal of type {}",
                            self.module.program.solver.types.show(ty, &[])
                        ));
                    }
                };
                let machine = self.module.scalar(ty)?;
                Ok((
                    Value::Bits(bits as u64 & (u64::MAX >> (64 - machine.bytes() * 8))),
                    ty,
                ))
            }
        }
    }

    fn helper(
        &mut self,
        name: &str,
        assembly: Option<&str>,
        inputs: &[(Value, Ty)],
        result: Ty,
    ) -> Result<Option<Value>> {
        let id = if let Some(&id) = self.module.helpers.get(name) {
            id
        } else {
            let linkage = if assembly.is_some() {
                Linkage::Local
            } else {
                Linkage::Global
            };
            let id = self.module.unit.symbol(name, linkage, SymbolKind::Function);
            if let Some(body) = assembly {
                let os = self.module.target.os;
                let syntax = if self.module.target.arch == object::Arch::Arm64 {
                    assembler::Syntax::Arm64
                } else {
                    assembler::Syntax::Intel
                };
                let text = format!("{}:\n{body}\n", self.module.unit.name(id));
                let asm = assembler::assemble(&text, syntax, os)
                    .map_err(|e| format!("{name} assembly at {}: {}", e.at, e.message))?;
                self.module.unit.assembly(asm, Some(id))?;
            }
            self.module.helpers.insert(name.to_owned(), id);
            id
        };
        let params = inputs
            .iter()
            .map(|(_, ty)| self.module.param(*ty))
            .collect::<Result<Vec<_>>>()?;
        let results = if result.is_unit() {
            Vec::new()
        } else {
            vec![self.module.param(result)?]
        };
        let output = results.first().map(|r| Value::Reg(self.reg(r.ty)));
        let signature = self.function.signatures.len() as u32;
        self.function.signatures.push(Signature {
            convention: Convention::C,
            params,
            results,
            fixed: None,
        });
        let args = self.list(&inputs.iter().map(|(v, _)| *v).collect::<Vec<_>>());
        let results = self.list(output.as_slice());
        self.function.insts.push(Inst::Call {
            callee: Callee::Symbol(id),
            signature,
            args,
            results,
            unwind: None,
        });
        Ok(output)
    }

    fn binary(&mut self, op: Binary, ty: Type, left: Value, right: Value) -> Value {
        let out = self.reg(ty);
        self.function.insts.push(Inst::Binary {
            op,
            out,
            left,
            right,
        });
        Value::Reg(out)
    }

    fn choose(&mut self, ty: Type, test: Reg, yes: Value, no: Value) -> Value {
        let out = self.reg(ty);
        self.function
            .insts
            .push(Inst::Select { out, test, yes, no });
        Value::Reg(out)
    }

    fn materialize(&mut self, value: Value, machine: Type) -> Reg {
        if let Value::Reg(reg) = value {
            return reg;
        }
        let out = self.reg(machine);
        self.function.insts.push(Inst::Copy { out, value });
        out
    }

    fn address(&mut self, place: &Place) -> Result<Value> {
        let (Home::Mem(addr), _) = self.place(place)? else {
            return Err("expected aggregate storage".into());
        };
        let out = self.reg(Type::I64);
        self.function.insts.push(Inst::Address { out, addr });
        Ok(Value::Reg(out))
    }

    fn assign(&mut self, place: &Place, value: &Rvalue) -> Result<()> {
        let (dest, ty) = self.place(place)?;
        self.assign_to(dest, ty, value)
    }

    fn assign_to(&mut self, dest: Home, ty: Ty, value: &Rvalue) -> Result<()> {
        if matches!(dest, Home::Empty) || erased(ty) {
            return Ok(());
        }
        if int128(ty) {
            let [lo, hi] = match value {
                Rvalue::Cast(Cast::Transmute, operand, _) => {
                    let from = operand
                        .ty(&self.module.program.solver, &self.body.vars)
                        .ok_or("missing transmute type")?;
                    let from = self.concrete(from);
                    if self.layout(from)?.size != 16 {
                        return Err("transmute requires equal sizes".into());
                    }
                    return self.assign_to(dest, from, &Rvalue::Use(operand.clone()));
                }
                Rvalue::Binary(op @ (Op::Div | Op::Rem), a, b) if !signed(ty) => {
                    let Home::Mem(addr) = dest else {
                        return Err("missing division result storage".into());
                    };
                    let out = self.reg(Type::I64);
                    self.function.insts.push(Inst::Address { out, addr });
                    let mut inputs = vec![(Value::Reg(out), Ty::USIZE())];
                    for v in [a, b] {
                        let storage = self.storage(ty)?;
                        self.assign_to(storage, ty, &Rvalue::Use(v.clone()))?;
                        let Home::Mem(addr) = storage else {
                            unreachable!()
                        };
                        let out = self.reg(Type::I64);
                        self.function.insts.push(Inst::Address { out, addr });
                        inputs.push((Value::Reg(out), Ty::USIZE()));
                    }
                    let setup = if self.module.windows {
                        ""
                    } else {
                        "mov rcx, rdi\nmov r8, rdx\nmov rdx, rsi"
                    };
                    let (name, lo, hi) = if *op == Op::Div {
                        ("rushc_udiv128", "r10", "r11")
                    } else {
                        ("rushc_urem128", "rax", "rdx")
                    };
                    let body = if self.module.target.arch == object::Arch::Arm64 {
                        let pair = if *op == Op::Div { "x3, x4" } else { "x7, x8" };
                        format!(
                            "ldp x3, x4, [x1]
ldp x5, x6, [x2]
mov x7, xzr
mov x8, xzr
mov x9, #128
{name}_step:
adds x3, x3, x3
adcs x4, x4, x4
adcs x7, x7, x7
adc x8, x8, x8
subs x10, x7, x5
sbcs x11, x8, x6
csel x7, x10, x7, cs
csel x8, x11, x8, cs
adc x3, x3, xzr
subs x9, x9, #1
b.ne {name}_step
stp {pair}, [x0]
ret"
                        )
                    } else {
                        format!(
                            "{setup}
mov r10, [rdx]
mov r11, [rdx+8]
xor eax, eax
xor edx, edx
mov r9d, 128
{name}_step:
shl r10, 1
rcl r11, 1
rcl rax, 1
rcl rdx, 1
cmp rdx, [r8+8]
jb {name}_next
ja {name}_sub
cmp rax, [r8]
jb {name}_next
{name}_sub:
sub rax, [r8]
sbb rdx, [r8+8]
inc r10
{name}_next:
dec r9d
jnz {name}_step
mov [rcx], {lo}
mov [rcx+8], {hi}
ret"
                        )
                    };
                    self.helper(name, Some(&body), &inputs, Ty::UNIT())?;
                    return Ok(());
                }
                Rvalue::Use(operand) => self.halves(operand)?,
                Rvalue::Cast(Cast::As, operand, _) => {
                    let from = operand
                        .ty(&self.module.program.solver, &self.body.vars)
                        .ok_or("missing integer type")?;
                    let from = self.concrete(from);
                    if int128(from) {
                        self.halves(operand)?
                    } else {
                        let (value, _) = self.operand(operand)?;
                        let machine = self.module.scalar(from)?;
                        if !machine.is_int() {
                            if let (Value::Bits(bits), TyKind::Float(float), TyKind::Int(int)) =
                                (value, from.kind(), ty.kind())
                            {
                                let bits = super::program::float_to_int(*float, bits as u128, *int)
                                    .map_err(|e| format!("float cast: {e:?}"))?;
                                self.write(dest, Ty::USIZE(), Value::Bits(bits as u64))?;
                                return self.write(
                                    self.offset(dest, 8)?,
                                    Ty::USIZE(),
                                    Value::Bits((bits >> 64) as u64),
                                );
                            }
                            let mut input = self.materialize(value, machine);
                            if machine == Type::F32 {
                                let out = self.reg(Type::F64);
                                self.function.insts.push(Inst::Convert {
                                    op: Convert::FloatToFloat,
                                    out,
                                    value: input,
                                });
                                input = out;
                            }
                            let magnitude = self.reg(Type::F64);
                            self.function.insts.push(Inst::Unary {
                                op: Unary::FloatAbs,
                                out: magnitude,
                                value: input,
                            });
                            let scale = Value::Bits(((1u128 << 64) as f64).to_bits());
                            let mag = Value::Reg(magnitude);
                            let upper = self.binary(Binary::FloatDiv, Type::F64, mag, scale);
                            let hi = self.reg(Type::I64);
                            let upper = self.materialize(upper, Type::F64);
                            self.function.insts.push(Inst::Convert {
                                op: Convert::FloatToUnsigned,
                                out: hi,
                                value: upper,
                            });
                            let integral = self.reg(Type::F64);
                            self.function.insts.push(Inst::Convert {
                                op: Convert::UnsignedToFloat,
                                out: integral,
                                value: hi,
                            });
                            let base = self.binary(
                                Binary::FloatMul,
                                Type::F64,
                                Value::Reg(integral),
                                scale,
                            );
                            let lower = self.binary(Binary::FloatSub, Type::F64, mag, base);
                            let lower = self.materialize(lower, Type::F64);
                            let lo = self.reg(Type::I64);
                            self.function.insts.push(Inst::Convert {
                                op: Convert::FloatToUnsigned,
                                out: lo,
                                value: lower,
                            });
                            let negative = self.reg(Type::I8);
                            self.function.insts.push(Inst::Compare {
                                out: negative,
                                ty: Type::F64,
                                cond: Cond::FloatLt,
                                left: Value::Reg(input),
                                right: Value::Bits(0),
                            });
                            let overflow = self.reg(Type::I8);
                            let limit = if signed(ty) {
                                i128::MAX as f64
                            } else {
                                u128::MAX as f64
                            };
                            self.function.insts.push(Inst::Compare {
                                out: overflow,
                                ty: Type::F64,
                                cond: Cond::FloatGe,
                                left: mag,
                                right: Value::Bits(limit.to_bits()),
                            });
                            let positive = [Value::Reg(lo), Value::Reg(hi)];
                            let negated = if signed(ty) {
                                let out = [self.reg(Type::I64), self.reg(Type::I64)];
                                self.function.insts.push(Inst::SubWide {
                                    out,
                                    left: [Value::Bits(0); 2],
                                    right: positive,
                                    borrow: None,
                                    overflow: None,
                                });
                                out.map(Value::Reg)
                            } else {
                                [Value::Bits(0); 2]
                            };
                            let min = if signed(ty) { [0, 1 << 63] } else { [0; 2] };
                            let max = if signed(ty) {
                                [u64::MAX, i64::MAX as u64]
                            } else {
                                [u64::MAX; 2]
                            };
                            for i in 0..2 {
                                let pos = self.choose(
                                    Type::I64,
                                    overflow,
                                    Value::Bits(max[i]),
                                    positive[i],
                                );
                                let neg = self.choose(
                                    Type::I64,
                                    overflow,
                                    Value::Bits(min[i]),
                                    negated[i],
                                );
                                let result = self.choose(Type::I64, negative, neg, pos);
                                self.write(self.offset(dest, i as u64 * 8)?, Ty::USIZE(), result)?;
                            }
                            return Ok(());
                        }
                        let mut low = self.materialize(value, machine);
                        if machine != Type::I64 {
                            let op = if signed(from) {
                                Convert::SignExtend
                            } else {
                                Convert::ZeroExtend
                            };
                            let out = self.reg(Type::I64);
                            self.function.insts.push(Inst::Convert {
                                op,
                                out,
                                value: low,
                            });
                            low = out;
                        }
                        let high = if signed(from) {
                            let out = self.reg(Type::I64);
                            self.function.insts.push(Inst::Binary {
                                op: Binary::ShrSigned,
                                out,
                                left: Value::Reg(low),
                                right: Value::Bits(63),
                            });
                            Value::Reg(out)
                        } else {
                            Value::Bits(0)
                        };
                        [Value::Reg(low), high]
                    }
                }
                Rvalue::Binary(op @ (Op::Add | Op::Sub), a, b) => {
                    let left = self.halves(a)?;
                    let right = self.halves(b)?;
                    let out = [self.reg(Type::I64), self.reg(Type::I64)];
                    self.function.insts.push(if *op == Op::Add {
                        Inst::AddWide {
                            out,
                            left,
                            right,
                            carry: None,
                            overflow: None,
                        }
                    } else {
                        Inst::SubWide {
                            out,
                            left,
                            right,
                            borrow: None,
                            overflow: None,
                        }
                    });
                    out.map(Value::Reg)
                }
                Rvalue::Unary(OneOp::Not, arg) => {
                    let halves = self.halves(arg)?;
                    halves.map(|value| {
                        self.binary(Binary::Xor, Type::I64, value, Value::Bits(u64::MAX))
                    })
                }
                Rvalue::Binary(op @ (Op::And | Op::Or | Op::Xor), a, b) => {
                    let left = self.halves(a)?;
                    let right = self.halves(b)?;
                    let op = match op {
                        Op::And => Binary::And,
                        Op::Or => Binary::Or,
                        _ => Binary::Xor,
                    };
                    std::array::from_fn(|i| self.binary(op, Type::I64, left[i], right[i]))
                }
                Rvalue::Binary(Op::Mul, a, b) => {
                    let [al, ah] = self.halves(a)?;
                    let [bl, bh] = self.halves(b)?;
                    let out = [self.reg(Type::I64), self.reg(Type::I64)];
                    self.function.insts.push(Inst::MulWide {
                        out,
                        left: al,
                        right: bl,
                        signed: false,
                    });
                    let first = self.binary(Binary::Mul, Type::I64, ah, bl);
                    let second = self.binary(Binary::Mul, Type::I64, al, bh);
                    let carry = self.binary(Binary::Add, Type::I64, first, second);
                    [
                        Value::Reg(out[0]),
                        self.binary(Binary::Add, Type::I64, Value::Reg(out[1]), carry),
                    ]
                }
                Rvalue::Binary(op @ (Op::Shl | Op::Shr), a, b) => {
                    let [low, high] = self.halves(a)?;
                    let rhs = b
                        .ty(&self.module.program.solver, &self.body.vars)
                        .ok_or("missing shift type")?;
                    let rhs = self.concrete(rhs);
                    let amount = if int128(rhs) {
                        self.halves(b)?[0]
                    } else {
                        let (v, t) = self.operand(b)?;
                        let machine = self.module.scalar(t)?;
                        if machine == Type::I64 {
                            v
                        } else {
                            let value = self.materialize(v, machine);
                            let out = self.reg(Type::I64);
                            self.function.insts.push(Inst::Convert {
                                op: Convert::ZeroExtend,
                                out,
                                value,
                            });
                            Value::Reg(out)
                        }
                    };
                    let upper = self.binary(Binary::And, Type::I64, amount, Value::Bits(64));
                    let test = self.reg(Type::I8);
                    self.function.insts.push(Inst::Compare {
                        out: test,
                        ty: Type::I64,
                        cond: Cond::Ne,
                        left: upper,
                        right: Value::Bits(0),
                    });
                    let out = self.reg(Type::I64);
                    self.function.insts.push(Inst::Funnel {
                        out,
                        high,
                        low,
                        amount,
                        left: *op == Op::Shl,
                    });
                    if *op == Op::Shl {
                        let shifted = self.binary(Binary::Shl, Type::I64, low, amount);
                        [
                            self.choose(Type::I64, test, Value::Bits(0), shifted),
                            self.choose(Type::I64, test, shifted, Value::Reg(out)),
                        ]
                    } else {
                        let shift = if signed(ty) {
                            Binary::ShrSigned
                        } else {
                            Binary::ShrUnsigned
                        };
                        let shifted = self.binary(shift, Type::I64, high, amount);
                        let fill = if signed(ty) {
                            self.binary(shift, Type::I64, high, Value::Bits(63))
                        } else {
                            Value::Bits(0)
                        };
                        [
                            self.choose(Type::I64, test, shifted, Value::Reg(out)),
                            self.choose(Type::I64, test, fill, shifted),
                        ]
                    }
                }
                _ => return Err("unsupported 128-bit operation".into()),
            };
            self.write(dest, Ty::USIZE(), lo)?;
            return self.write(self.offset(dest, 8)?, Ty::USIZE(), hi);
        }
        if let Rvalue::Binary(op, a, b) = value
            && ty == Ty::BOOL()
            && let Some(from) = a.ty(&self.module.program.solver, &self.body.vars)
            && let from = self.concrete(from)
            && int128(from)
        {
            let [al, ah] = self.halves(a)?;
            let [bl, bh] = self.halves(b)?;
            let (low, high) = match op {
                Op::Eq => (Cond::Eq, Cond::Eq),
                Op::Ne => (Cond::Ne, Cond::Ne),
                Op::Lt | Op::Le => (
                    if *op == Op::Lt {
                        Cond::LtUnsigned
                    } else {
                        Cond::LeUnsigned
                    },
                    if signed(from) {
                        Cond::LtSigned
                    } else {
                        Cond::LtUnsigned
                    },
                ),
                Op::Gt | Op::Ge => (
                    if *op == Op::Gt {
                        Cond::GtUnsigned
                    } else {
                        Cond::GeUnsigned
                    },
                    if signed(from) {
                        Cond::GtSigned
                    } else {
                        Cond::GtUnsigned
                    },
                ),
                _ => return Err("invalid 128-bit comparison".into()),
            };
            let [test, yes, no, out] = std::array::from_fn(|_| self.reg(Type::I8));
            for (out, cond, left, right) in [
                (test, Cond::Eq, ah, bh),
                (yes, low, al, bl),
                (no, high, ah, bh),
            ] {
                self.function.insts.push(Inst::Compare {
                    out,
                    ty: Type::I64,
                    cond,
                    left,
                    right,
                });
            }
            self.function.insts.push(Inst::Select {
                out,
                test,
                yes: Value::Reg(yes),
                no: Value::Reg(no),
            });
            return self.write(dest, ty, Value::Reg(out));
        }
        if let Rvalue::Cast(Cast::Transmute, operand, _) = value {
            let from = operand
                .ty(&self.module.program.solver, &self.body.vars)
                .ok_or("missing transmute input type")?;
            let from = self.concrete(from);
            let size = self.layout(from)?.size;
            if size != self.layout(ty)?.size {
                return Err("transmute requires equal sizes".into());
            }
            if size == 0 {
                return Ok(());
            }
            if self.module.scalar_type(ty).is_none() {
                return self.assign_to(dest, from, &Rvalue::Use(operand.clone()));
            }
            if self.module.scalar_type(from).is_none() {
                let storage = self.storage(from)?;
                self.assign_to(storage, from, &Rvalue::Use(operand.clone()))?;
                let value = self.read(storage, ty)?;
                return self.write(dest, ty, Value::Reg(value));
            }
        }
        if let Rvalue::Use(Operand::Const(c)) = value
            && self.module.scalar_type(ty).is_none()
            && !self.module.wide(ty)
        {
            let constant = match c.kind {
                Literal::Body(source, args) => self
                    .module
                    .program
                    .evaluate(source, subst(args, &self.args)),
                Literal::Const(k) => self.module.program.value(subst(k, &self.args)),
                Literal::Scalar(bits) => Ok(super::ty::Const::scalar(ty, bits)),
                Literal::Zero if self.layout(ty)?.size == 0 => return Ok(()),
                _ => return Err(format!("unsupported aggregate constant {:?}", c.kind)),
            }
            .map_err(|e| {
                format!(
                    "constant {}: {e:?}",
                    self.module.program.solver.types.show(ty, &[])
                )
            })?;
            let layout = self.layout(ty)?;
            if layout.size == 0 {
                return Ok(());
            }
            let Home::Mem(to) = dest else {
                return Err("missing aggregate storage".into());
            };
            let id = self.module.constant(constant)?;
            let from = Addr {
                base: Base::Symbol(id),
                index: None,
                offset: 0,
            };
            self.function.insts.push(Inst::CopyMemory {
                to,
                from,
                size: layout.size as u32,
                align: 1,
            });
            return Ok(());
        }
        if let TyKind::Adt(item, args) = *ty.kind()
            && !args.is_empty()
            && matches!(args[0], super::ty::Arg::Ty(_))
            && (item == self.module.program.solver.lang.owned_box
                || !self.module.program.is_sized(args[0].ty()))
            && matches!(value, Rvalue::Cast(Cast::Unsize, ..))
        {
            if self.layout(ty)?.size != 16 {
                return Err("unsupported boxed allocator layout".into());
            }
            return self.assign_to(dest, Ty::pointer(args[0].ty(), true), value);
        }
        if self.module.wide(ty) {
            let [pointer, len] = match value {
                Rvalue::Use(operand)
                | Rvalue::Cast(Cast::As | Cast::MutToConst | Cast::Transmute, operand, _) => {
                    self.pair(operand)?
                }
                Rvalue::Cast(Cast::Unsize, operand, _) => {
                    let from = operand
                        .ty(&self.module.program.solver, &self.body.vars)
                        .ok_or("missing unsizing source")?;
                    let from = self.concrete(from);
                    if self.module.wide(from)
                        || matches!(from.kind(),TyKind::Adt(_,args) if matches!(args.list().first(),Some(super::ty::Arg::Ty(t)) if !self.module.program.is_sized(*t)) && self.layout(from)?.size==16)
                    {
                        let inner = |ty: Ty| match ty.kind() {
                            TyKind::Ref(_, inner, _) | TyKind::Ptr(inner, _) => *inner,
                            TyKind::Adt(_, args) => args[0].ty(),
                            _ => unreachable!(),
                        };
                        let (src, dst) = (inner(from), inner(ty));
                        if src != dst
                            && !matches!((src.kind(), dst.kind()), (TyKind::Dyn(a, _), TyKind::Dyn(b, _)) if a.principal == b.principal || b.principal.is_none())
                        {
                            let (TyKind::Dyn(source, _), TyKind::Dyn(target, _)) =
                                (src.kind(), dst.kind())
                            else {
                                return Err("unsupported unsizing".into());
                            };
                            let (principal, params) =
                                target.principal.ok_or("missing principal trait")?;
                            let index = self
                                .module
                                .virtual_traits(src, source)
                                .into_iter()
                                .skip(1)
                                .position(|(id, args)| id == principal && args[1..] == params[..])
                                .ok_or("unknown supertrait")?;
                            let offset =
                                24 + 8 * (self.module.virtual_methods(src, source).len() + index);
                            let [data, table] = self.pair(operand)?;
                            let table = self.materialize(table, Type::I64);
                            let addr = Addr {
                                base: Base::Reg(table),
                                index: None,
                                offset: offset as i32,
                            };
                            let new_table = self.read(Home::Mem(addr), Ty::USIZE())?;
                            self.write(dest, Ty::USIZE(), data)?;
                            return self.write(
                                self.offset(dest, 8)?,
                                Ty::USIZE(),
                                Value::Reg(new_table),
                            );
                        }
                        return self.assign_to(dest, ty, &Rvalue::Use(operand.clone()));
                    }
                    let (pointer, from) = if let TyKind::Adt(_, args) = *from.kind()
                        && matches!(args.list().first(), Some(super::ty::Arg::Ty(_)))
                    {
                        let (Operand::Copy(p) | Operand::Move(p)) = operand else {
                            return Err("missing box storage".into());
                        };
                        if self.layout(from)?.size != 8 {
                            return Err(format!(
                                "unsupported boxed pointer coercion from {}",
                                self.module.program.solver.types.show(from, &[])
                            ));
                        }
                        let (home, _) = self.place(p)?;
                        (
                            Value::Reg(self.read(home, Ty::USIZE())?),
                            Ty::pointer(args[0].ty(), true),
                        )
                    } else {
                        self.operand(operand)?
                    };
                    let (TyKind::Ref(_, inner, _) | TyKind::Ptr(inner, _)) = from.kind() else {
                        return Err("expected an array pointer".into());
                    };
                    if let TyKind::Ref(_, object, _) | TyKind::Ptr(object, _) = *ty.kind()
                        && matches!(object.kind(), TyKind::Dyn(..))
                    {
                        let table = self.module.vtable(*inner, object)?;
                        let out = self.reg(Type::I64);
                        self.function.insts.push(Inst::Address {
                            out,
                            addr: Addr {
                                base: Base::Symbol(table),
                                index: None,
                                offset: 0,
                            },
                        });
                        self.write(dest, Ty::USIZE(), pointer)?;
                        return self.write(self.offset(dest, 8)?, Ty::USIZE(), Value::Reg(out));
                    }
                    let mut tail = *inner;
                    while let TyKind::Adt(item, args) = tail.kind() {
                        let fields = self.module.program.solver.fields(*item);
                        let last = fields
                            .first()
                            .and_then(|list| list.last())
                            .ok_or("expected an array field")?;
                        tail = self.module.program.normal(subst(*last, args));
                    }
                    let TyKind::Array(_, count) = tail.kind() else {
                        return Err("expected an array".into());
                    };
                    let len = self
                        .module
                        .program
                        .bits(*count)
                        .map_err(|e| format!("array length: {e:?}"))?;
                    [pointer, Value::Bits(len as u64)]
                }
                Rvalue::Ref(_, p) | Rvalue::Raw(_, p) if p.parts.last() == Some(&Part::Deref) => {
                    let mut pointer = p.clone();
                    pointer.parts.pop();
                    self.pair(&Operand::Copy(pointer))?
                }
                Rvalue::Ref(_, p) | Rvalue::Raw(_, p) if p.parts.contains(&Part::Deref) => {
                    let at = p
                        .parts
                        .iter()
                        .rposition(|part| *part == Part::Deref)
                        .unwrap();
                    let mut base = p.clone();
                    base.parts.truncate(at);
                    let [_, mut meta] = self.pair(&Operand::Copy(base))?;
                    let mut projected = p.clone();
                    let mut skip = 0;
                    if let Some(Part::Subslice {
                        from,
                        to,
                        from_end: true,
                    }) = p.parts.last()
                    {
                        projected.parts.pop();
                        let len = self.reg(Type::I64);
                        self.function.insts.push(Inst::Binary {
                            op: Binary::Sub,
                            out: len,
                            left: meta,
                            right: Value::Bits(from + to),
                        });
                        meta = Value::Reg(len);
                        skip = *from;
                    }
                    let (home, field) = self.place(&projected)?;
                    let stride = match field.kind() {
                        TyKind::Slice(elem) => self.layout(*elem)?.size,
                        _ if skip == 0 => 0,
                        _ => return Err("expected a slice projection".into()),
                    };
                    let Home::Mem(addr) = self.offset(home, skip * stride)? else {
                        unreachable!()
                    };
                    let out = self.reg(Type::I64);
                    self.function.insts.push(Inst::Address { out, addr });
                    [Value::Reg(out), meta]
                }
                _ => {
                    return Err(format!(
                        "unsupported wide pointer expression {}",
                        mir::show_value(&self.module.program.solver, value)
                    ));
                }
            };
            self.write(dest, Ty::USIZE(), pointer)?;
            return self.write(self.offset(dest, 8)?, Ty::USIZE(), len);
        }
        if let Rvalue::Unary(OneOp::Metadata, operand) = value {
            let [_, len] = self.pair(operand)?;
            return self.write(dest, ty, len);
        }
        match value {
            Rvalue::Variant(place) | Rvalue::Discriminant(place) => {
                let (source, enum_ty) = self.place(place)?;
                let TyKind::Adt(item, _) = *enum_ty.kind() else {
                    return Err("expected an enum".into());
                };
                let layout = self.layout(enum_ty)?;
                let tags = self
                    .module
                    .program
                    .discriminants(item)
                    .map_err(|e| format!("enum values: {e:?}"))?;
                let result = |index: u32| {
                    Value::Bits(if matches!(value, Rvalue::Variant(_)) {
                        index as u64
                    } else {
                        tags[index as usize] as u64
                    })
                };
                let (tag, offset, encoding) = match layout.variants {
                    Variants::Empty => return Err("cannot read an empty enum".into()),
                    Variants::Single(index) => return self.write(dest, ty, result(index)),
                    Variants::Many {
                        tag,
                        offset,
                        encoding,
                        ..
                    } => (tag, offset, encoding),
                };
                let tag_ty = tag_type(tag.size().min(8))?;
                let raw = self.read(self.offset(source, offset)?, tag_ty)?;
                let upper = if tag.size() == 16 {
                    Some(self.read(self.offset(source, offset + 8)?, tag_ty)?)
                } else {
                    None
                };
                let machine = self.module.scalar(tag_ty)?;
                let output = self.module.scalar(ty)?;
                if matches!(encoding, Encoding::Direct)
                    && (matches!(value, Rvalue::Discriminant(_))
                        || tags.iter().enumerate().all(|(i, &bits)| bits == i as u128))
                {
                    if machine == output {
                        return self.write(dest, ty, Value::Reg(raw));
                    }
                    let op = if machine.bytes() > output.bytes() {
                        Convert::Truncate
                    } else if matches!(tag.prim, Prim::Int(_, true)) {
                        Convert::SignExtend
                    } else {
                        Convert::ZeroExtend
                    };
                    let out = self.reg(output);
                    self.function.insts.push(Inst::Convert {
                        op,
                        out,
                        value: raw,
                    });
                    return self.write(dest, ty, Value::Reg(out));
                }
                let (fallback, first, last) = match encoding {
                    Encoding::Direct => (0, 1, tags.len() as u32 - 1),
                    Encoding::Niche {
                        untagged,
                        first,
                        last,
                        ..
                    } => (untagged, first, last),
                };
                let mut selected = result(fallback);
                for i in first..=last {
                    if i == fallback {
                        continue;
                    }
                    let bits = match encoding {
                        Encoding::Direct => tags[i as usize],
                        Encoding::Niche { start, .. } => start.wrapping_add((i - first) as u128),
                    };
                    let test = self.reg(Type::I8);
                    let out = self.reg(output);
                    self.function.insts.push(Inst::Compare {
                        out: test,
                        ty: machine,
                        cond: Cond::Eq,
                        left: Value::Reg(raw),
                        right: Value::Bits((bits & mask(tag.size())) as u64),
                    });
                    let test = if let Some(high) = upper {
                        let match_high = self.reg(Type::I8);
                        self.function.insts.push(Inst::Compare {
                            out: match_high,
                            ty: machine,
                            cond: Cond::Eq,
                            left: Value::Reg(high),
                            right: Value::Bits((bits >> 64) as u64),
                        });
                        let both = self.binary(
                            Binary::And,
                            Type::I8,
                            Value::Reg(test),
                            Value::Reg(match_high),
                        );
                        self.materialize(both, Type::I8)
                    } else {
                        test
                    };
                    self.function.insts.push(Inst::Select {
                        out,
                        test,
                        yes: result(i),
                        no: selected,
                    });
                    selected = Value::Reg(out);
                }
                return self.write(dest, ty, selected);
            }
            Rvalue::Make(shape, fields) => {
                let layout = self.layout(ty)?;
                let mut contents = &*layout;
                let mut tag_write = None;
                match shape {
                    Shape::Tuple | Shape::Array(_) | Shape::Closure(..) => {}
                    Shape::Adt(item, index, _, _) => {
                        contents = layout.variant(*index);
                        if let Some((offset, size, bits)) = self
                            .module
                            .program
                            .tag(&layout, *item, *index)
                            .map_err(|e| format!("enum values: {e:?}"))?
                        {
                            tag_write = Some((offset, size, bits));
                        }
                    }
                    _ => return Err(format!("unsupported aggregate {shape:?}")),
                }
                for (i, arg) in fields.iter().enumerate() {
                    let field = arg
                        .ty(&self.module.program.solver, &self.body.vars)
                        .ok_or("missing field type")?;
                    let field = self.concrete(field);
                    let home = self.offset(dest, contents.offset(i as u32))?;
                    self.assign_to(home, field, &Rvalue::Use(arg.clone()))?;
                }
                if let Some((offset, size, bits)) = tag_write {
                    self.write(
                        self.offset(dest, offset)?,
                        tag_type(size.min(8))?,
                        Value::Bits(bits as u64),
                    )?;
                    if size == 16 {
                        self.write(
                            self.offset(dest, offset + 8)?,
                            Ty::USIZE(),
                            Value::Bits((bits >> 64) as u64),
                        )?;
                    }
                }
                return Ok(());
            }
            Rvalue::Repeat(operand, count) => {
                let count = self
                    .module
                    .program
                    .bits(subst(*count, &self.args))
                    .map_err(|e| format!("array length: {e:?}"))?;
                let Home::Mem(to) = dest else {
                    return Err("expected array destination".into());
                };
                let layout = self.layout(ty)?;
                if layout.size == 0 {
                    return Ok(());
                }
                let TyKind::Array(elem, _) = *ty.kind() else {
                    return Err("expected an array".into());
                };
                if let Operand::Const(c) = operand
                    && let Literal::Scalar(byte) = c.kind
                    && (byte == 0 || self.module.scalar_type(elem) == Some(Type::I8))
                {
                    self.function.insts.push(Inst::FillMemory {
                        to,
                        byte: byte as u8,
                        size: layout.size as u32,
                        align: 1,
                    });
                } else {
                    self.assign_to(dest, elem, &Rvalue::Use(operand.clone()))?;
                    let stride = layout.size / count as u64;
                    let mut filled = stride;
                    while filled < layout.size {
                        let bytes = filled.min(layout.size - filled);
                        let Home::Mem(next) = self.offset(dest, filled)? else {
                            unreachable!()
                        };
                        self.function.insts.push(Inst::CopyMemory {
                            to: next,
                            from: to,
                            size: bytes as u32,
                            align: 1,
                        });
                        filled += bytes;
                    }
                }
                return Ok(());
            }
            Rvalue::Checked(op, a, b)
                if let TyKind::Tuple(types) = ty.kind()
                    && int128(types[0].ty()) =>
            {
                let left = self.halves(a)?;
                let right = self.halves(b)?;
                let signed = signed(types[0].ty());
                let out = [self.reg(Type::I64), self.reg(Type::I64)];
                let flag = self.reg(Type::I8);
                match op {
                    Op::Add => self.function.insts.push(Inst::AddWide {
                        out,
                        left,
                        right,
                        carry: (!signed).then_some(flag),
                        overflow: signed.then_some(flag),
                    }),
                    Op::Sub => self.function.insts.push(Inst::SubWide {
                        out,
                        left,
                        right,
                        borrow: (!signed).then_some(flag),
                        overflow: signed.then_some(flag),
                    }),
                    Op::Mul => {
                        let mut parts = [[Value::Bits(0); 2]; 4];
                        for (i, part) in parts.iter_mut().enumerate() {
                            let pair = [self.reg(Type::I64), self.reg(Type::I64)];
                            self.function.insts.push(Inst::MulWide {
                                out: pair,
                                left: left[i >> 1],
                                right: right[i & 1],
                                signed: false,
                            });
                            *part = pair.map(Value::Reg);
                        }
                        let mut upper = parts[3];
                        let mut lower = parts[0];
                        for cross in &parts[1..3] {
                            let carry = self.reg(Type::I8);
                            let lo = [self.reg(Type::I64), self.reg(Type::I64)];
                            self.function.insts.push(Inst::AddWide {
                                out: lo,
                                left: lower,
                                right: [Value::Bits(0), cross[0]],
                                carry: Some(carry),
                                overflow: None,
                            });
                            lower = lo.map(Value::Reg);
                            let extended = self.reg(Type::I64);
                            self.function.insts.push(Inst::Convert {
                                op: Convert::ZeroExtend,
                                out: extended,
                                value: carry,
                            });
                            let add =
                                self.binary(Binary::Add, Type::I64, cross[1], Value::Reg(extended));
                            let hi = [self.reg(Type::I64), self.reg(Type::I64)];
                            self.function.insts.push(Inst::AddWide {
                                out: hi,
                                left: upper,
                                right: [add, Value::Bits(0)],
                                carry: None,
                                overflow: None,
                            });
                            upper = hi.map(Value::Reg);
                        }
                        if signed {
                            for (a, b) in [(left, right), (right, left)] {
                                let sign = self.binary(
                                    Binary::ShrSigned,
                                    Type::I64,
                                    a[1],
                                    Value::Bits(63),
                                );
                                let sub = b.map(|v| self.binary(Binary::And, Type::I64, v, sign));
                                let hi = [self.reg(Type::I64), self.reg(Type::I64)];
                                self.function.insts.push(Inst::SubWide {
                                    out: hi,
                                    left: upper,
                                    right: sub,
                                    borrow: None,
                                    overflow: None,
                                });
                                upper = hi.map(Value::Reg);
                            }
                            let fill = self.binary(
                                Binary::ShrSigned,
                                Type::I64,
                                lower[1],
                                Value::Bits(63),
                            );
                            upper = upper.map(|v| self.binary(Binary::Xor, Type::I64, v, fill));
                        }
                        for (out, value) in out.into_iter().zip(lower) {
                            self.function.insts.push(Inst::Copy { out, value });
                        }
                        let high = self.binary(Binary::Or, Type::I64, upper[0], upper[1]);
                        self.function.insts.push(Inst::Compare {
                            out: flag,
                            ty: Type::I64,
                            cond: Cond::Ne,
                            left: high,
                            right: Value::Bits(0),
                        });
                    }
                    _ => return Err(format!("unsupported checked operation {op:?}")),
                }
                let layout = self.layout(ty)?;
                for (i, reg) in out.into_iter().enumerate() {
                    self.write(
                        self.offset(dest, layout.offset(0) + i as u64 * 8)?,
                        Ty::USIZE(),
                        Value::Reg(reg),
                    )?;
                }
                return self.write(
                    self.offset(dest, layout.offset(1))?,
                    Ty::BOOL(),
                    Value::Reg(flag),
                );
            }
            Rvalue::Checked(op, a, b) => {
                let (left, from) = self.operand(a)?;
                let (right, _) = self.operand(b)?;
                let machine = self.module.scalar(from)?;
                let op = match (op, signed(from)) {
                    (Op::Add, true) => Overflow::AddSigned,
                    (Op::Add, false) => Overflow::AddUnsigned,
                    (Op::Sub, true) => Overflow::SubSigned,
                    (Op::Sub, false) => Overflow::SubUnsigned,
                    (Op::Mul, true) => Overflow::MulSigned,
                    (Op::Mul, false) => Overflow::MulUnsigned,
                    _ => return Err(format!("unsupported checked operation {op:?}")),
                };
                let out = self.reg(machine);
                let flag = self.reg(Type::I8);
                self.function.insts.push(Inst::Overflow {
                    op,
                    out,
                    flag,
                    left,
                    right,
                });
                let layout = self.layout(ty)?;
                self.write(self.offset(dest, layout.offset(0))?, from, Value::Reg(out))?;
                return self.write(
                    self.offset(dest, layout.offset(1))?,
                    Ty::BOOL(),
                    Value::Reg(flag),
                );
            }
            Rvalue::Use(Operand::Move(from) | Operand::Copy(from))
                if self.module.scalar_type(ty).is_none() =>
            {
                let size = self.layout(ty)?.size as u32;
                if size == 0 {
                    return Ok(());
                }
                let (source, _) = self.place(from)?;
                let (Home::Mem(to), Home::Mem(from)) = (dest, source) else {
                    return Err("expected aggregate storage".into());
                };
                self.function.insts.push(Inst::CopyMemory {
                    to,
                    from,
                    size,
                    align: 1,
                });
                return Ok(());
            }
            _ => {}
        }
        let machine = self.module.scalar(ty)?;
        let out = match dest {
            Home::Reg(reg) if self.release => reg,
            _ => self.reg(machine),
        };
        let inst = match value {
            Rvalue::ThreadLocal(item) => Inst::ThreadLocal {
                out,
                symbol: self.module.symbol(*item, Args::empty())?,
                import: matches!(
                    self.module.program.solver.types.kind(*item),
                    ItemKind::Static { value: None, .. }
                ),
            },
            Rvalue::Use(operand) => {
                let (value, _) = self.operand(operand)?;
                return self.write(dest, ty, value);
            }
            Rvalue::Ref(_, place) | Rvalue::Raw(_, place) => {
                let (Home::Mem(addr), _) = self.place(place)? else {
                    return Err("cannot take this address".into());
                };
                Inst::Address { out, addr }
            }
            Rvalue::Cast(kind, operand, _) => {
                let src = operand
                    .ty(&self.module.program.solver, &self.body.vars)
                    .ok_or("missing cast source")?;
                let src = self.concrete(src);
                if *kind == Cast::Closure
                    && let TyKind::Closure(id, args) = *src.kind()
                    && !self.module.captures(id)
                {
                    let symbol = self.module.local(Source::Closure(id), args);
                    self.function.insts.push(Inst::Address {
                        out,
                        addr: Addr {
                            base: Base::Symbol(symbol),
                            index: None,
                            offset: 0,
                        },
                    });
                    return self.write(dest, ty, Value::Reg(out));
                }
                if *kind == Cast::As && int128(src) && machine.is_int() {
                    let [lo, _] = self.halves(operand)?;
                    if machine == Type::I64 {
                        return self.write(dest, ty, lo);
                    }
                    let value = self.materialize(lo, Type::I64);
                    self.function.insts.push(Inst::Convert {
                        op: Convert::Truncate,
                        out,
                        value,
                    });
                    return self.write(dest, ty, Value::Reg(out));
                }
                if *kind == Cast::As
                    && self.module.wide(src)
                    && matches!(ty.kind(), TyKind::Ptr(..))
                {
                    let [pointer, _] = self.pair(operand)?;
                    return self.write(dest, ty, pointer);
                }
                if *kind == Cast::Reify
                    && let TyKind::FnDef(function, args) = *src.kind()
                {
                    let symbol = if let FnItem::Fn(item) = function {
                        let Found::Item(item, args) =
                            self.module.program.solver.find_member(item, args)
                        else {
                            return Err("unresolved function pointer".into());
                        };
                        self.module.symbol(item, args)?
                    } else {
                        self.module.local(Source::Constructor(function), args)
                    };
                    self.function
                        .insts
                        .push(self.module.symbol_address(out, symbol));
                    return self.write(dest, ty, Value::Reg(out));
                }
                let (value, from) = self.operand(operand)?;
                let input = self.module.scalar(from)?;
                if input == machine {
                    return self.write(dest, ty, value);
                }
                let value = self.materialize(value, input);
                let op = match (kind, input.is_int(), machine.is_int()) {
                    (Cast::Transmute, _, _) => Convert::Bits,
                    (Cast::As, true, true) if input.bytes() > machine.bytes() => Convert::Truncate,
                    (Cast::As, true, true) if signed(from) => Convert::SignExtend,
                    (Cast::As, true, true) => Convert::ZeroExtend,
                    (Cast::As, false, false) => Convert::FloatToFloat,
                    (Cast::As, true, false) if signed(from) => Convert::SignedToFloat,
                    (Cast::As, true, false) => Convert::UnsignedToFloat,
                    (Cast::As, false, true) if signed(ty) => Convert::FloatToSigned,
                    (Cast::As, false, true) => Convert::FloatToUnsigned,
                    _ => return Err(format!("unsupported cast {kind:?}")),
                };
                Inst::Convert { op, out, value }
            }
            Rvalue::Unary(op, operand) => {
                let (input, _) = self.operand(operand)?;
                match op {
                    OneOp::Not if ty == Ty::BOOL() => Inst::Binary {
                        op: Binary::Xor,
                        out,
                        left: input,
                        right: Value::Bits(1),
                    },
                    OneOp::Not | OneOp::Neg => {
                        let op = if *op == OneOp::Not {
                            Unary::Not
                        } else if ty.is_float() {
                            Unary::FloatNeg
                        } else {
                            Unary::Neg
                        };
                        Inst::Unary {
                            op,
                            out,
                            value: self.materialize(input, machine),
                        }
                    }
                    _ => return Err(format!("unsupported unary operation {op:?}")),
                }
            }
            Rvalue::Binary(op, a, b) => {
                if matches!(op, Op::Eq | Op::Ne)
                    && let Some(t) = a.ty(&self.module.program.solver, &self.body.vars)
                    && let t = self.concrete(t)
                    && self.module.wide(t)
                {
                    let left = self.pair(a)?;
                    let right = self.pair(b)?;
                    let equal = *op == Op::Eq;
                    let tests = [self.reg(Type::I8), self.reg(Type::I8)];
                    for (i, out) in tests.into_iter().enumerate() {
                        self.function.insts.push(Inst::Compare {
                            out,
                            ty: Type::I64,
                            cond: if equal { Cond::Eq } else { Cond::Ne },
                            left: left[i],
                            right: right[i],
                        });
                    }
                    let value = self.binary(
                        if equal { Binary::And } else { Binary::Or },
                        Type::I8,
                        Value::Reg(tests[0]),
                        Value::Reg(tests[1]),
                    );
                    return self.write(dest, ty, value);
                }
                let (left, from) = self.operand(a)?;
                let (mut right, rhs) = self.operand(b)?;
                let input = self.module.scalar(from)?;
                let sign = signed(from);
                let float = from.is_float();
                if matches!(op, Op::Shl | Op::Shr) {
                    let other = self.module.scalar(rhs)?;
                    if other != input {
                        let reg = self.reg(input);
                        let value = self.materialize(right, other);
                        let op = if other.bytes() > input.bytes() {
                            Convert::Truncate
                        } else {
                            Convert::ZeroExtend
                        };
                        self.function.insts.push(Inst::Convert {
                            op,
                            out: reg,
                            value,
                        });
                        right = Value::Reg(reg);
                    }
                }
                if matches!(op, Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge) {
                    let cond = match op {
                        Op::Eq if float => Cond::FloatEq,
                        Op::Ne if float => Cond::FloatNe,
                        Op::Lt if float => Cond::FloatLt,
                        Op::Le if float => Cond::FloatLe,
                        Op::Gt if float => Cond::FloatGt,
                        Op::Ge if float => Cond::FloatGe,
                        Op::Eq => Cond::Eq,
                        Op::Ne => Cond::Ne,
                        Op::Lt if sign => Cond::LtSigned,
                        Op::Le if sign => Cond::LeSigned,
                        Op::Gt if sign => Cond::GtSigned,
                        Op::Ge if sign => Cond::GeSigned,
                        Op::Lt => Cond::LtUnsigned,
                        Op::Le => Cond::LeUnsigned,
                        Op::Gt => Cond::GtUnsigned,
                        _ => Cond::GeUnsigned,
                    };
                    Inst::Compare {
                        cond,
                        out,
                        ty: input,
                        left,
                        right,
                    }
                } else {
                    let op = match op {
                        Op::Add if float => Binary::FloatAdd,
                        Op::Sub if float => Binary::FloatSub,
                        Op::Mul if float => Binary::FloatMul,
                        Op::Div if float => Binary::FloatDiv,
                        Op::Rem if float => {
                            let name = if input == Type::F32 { "fmodf" } else { "fmod" };
                            let value = self
                                .helper(name, None, &[(left, from), (right, from)], from)?
                                .unwrap();
                            return self.write(dest, ty, value);
                        }
                        Op::Add => Binary::Add,
                        Op::Sub => Binary::Sub,
                        Op::Mul => Binary::Mul,
                        Op::Div if sign => Binary::DivSigned,
                        Op::Div => Binary::DivUnsigned,
                        Op::Rem if sign => Binary::RemSigned,
                        Op::Rem => Binary::RemUnsigned,
                        Op::And => Binary::And,
                        Op::Or => Binary::Or,
                        Op::Xor => Binary::Xor,
                        Op::Shl => Binary::Shl,
                        Op::Shr if sign => Binary::ShrSigned,
                        Op::Shr => Binary::ShrUnsigned,
                        _ => return Err(format!("unsupported binary operation {op:?}")),
                    };
                    Inst::Binary {
                        op,
                        out,
                        left,
                        right,
                    }
                }
            }
            _ => {
                return Err(format!(
                    "unsupported assignment {}",
                    mir::show_value(&self.module.program.solver, value)
                ));
            }
        };
        self.function.insts.push(inst);
        self.write(dest, ty, Value::Reg(out))
    }

    fn location(&mut self, span: hir::Span) -> Result<Value> {
        if let Some(reg) = self.caller {
            return Ok(Value::Reg(reg));
        }
        let at = self
            .module
            .program
            .solver
            .types
            .session
            .cause(span.at, span.mark);
        let symbol = if let Some(&symbol) = self.module.locations.get(&at) {
            symbol
        } else {
            let types = &mut self.module.program.solver.types;
            let item = types
                .lang("panic_location")
                .ok_or("missing panic location type")?;
            let ty = Ty::new(TyKind::Adt(item, types.identity(item)));
            let session = &types.session;
            let (file, line, col) = session.position(at).ok_or("missing caller location")?;
            let mut file = file.to_string_lossy().into_owned().into_bytes();
            let len = file.len() as u64;
            file.push(0);
            let layout = self.layout(ty)?;
            let path = format!("rushc_path_{}", self.module.literals);
            let location = format!("rushc_location_{}", self.module.literals);
            self.module.literals += 1;
            let path = self
                .module
                .unit
                .symbol(&path, Linkage::Local, SymbolKind::Data);
            self.module
                .unit
                .data(path, SectionKind::ReadOnly, 1, file, &[], None);
            let symbol = self
                .module
                .unit
                .symbol(&location, Linkage::Local, SymbolKind::Data);
            let mut data = vec![0; layout.size as usize];
            let offset = layout.offset(0) as usize;
            data[offset + 8..offset + 16].copy_from_slice(&len.to_le_bytes());
            for (index, value) in [(1, line), (2, col)] {
                let offset = layout.offset(index) as usize;
                data[offset..offset + 4].copy_from_slice(&(value as u32).to_le_bytes());
            }
            let reference = low::Reference {
                at: offset as u32,
                kind: object::RelocKind::Absolute64,
                to: low::Referent::Symbol(path),
                addend: 0,
            };
            self.module.unit.data(
                symbol,
                SectionKind::ReadOnlyWithRelocs,
                layout.align as u32,
                data,
                &[reference],
                None,
            );
            self.module.locations.insert(at, symbol);
            symbol
        };
        let out = self.reg(Type::I64);
        self.function.insts.push(Inst::Address {
            out,
            addr: Addr {
                base: Base::Symbol(symbol),
                index: None,
                offset: 0,
            },
        });
        Ok(Value::Reg(out))
    }

    fn unpack(&mut self, tuple: &Operand) -> Result<Vec<Operand>> {
        let ty = tuple
            .ty(&self.module.program.solver, &self.body.vars)
            .ok_or("missing argument tuple")?;
        let TyKind::Tuple(fields) = *self.concrete(ty).kind() else {
            return Err("expected an argument tuple".into());
        };
        let mut args = Vec::new();
        for (index, field) in fields.types().enumerate() {
            let (Operand::Copy(p) | Operand::Move(p)) = tuple else {
                return Err("missing argument tuple storage".into());
            };
            args.push(Operand::Move(
                p.clone().with(Part::Field(index as u32, field)),
            ));
        }
        Ok(args)
    }

    fn end(&mut self, end: &End, span: hir::Span) -> Result<Terminator> {
        Ok(match end {
            End::Return => {
                let (home, ty) = self.locals[0];
                if self.function.signatures[0]
                    .params
                    .first()
                    .is_some_and(|p| p.pass == Pass::ResultAddress)
                {
                    let Home::Mem(from) = home else {
                        return Err("missing return storage".into());
                    };
                    if matches!(from.base, Base::Slot(_)) {
                        let size = self.layout(ty)?.size as u32;
                        self.function.insts.push(Inst::CopyMemory {
                            to: Addr {
                                base: Base::Reg(self.function.params[0]),
                                index: None,
                                offset: 0,
                            },
                            from,
                            size,
                            align: 1,
                        });
                    }
                }
                let results = if self.function.signatures[0].results.is_empty() {
                    List::default()
                } else if self.function.signatures[0].results.len() == 2 {
                    let (a, b, offset) = self
                        .module
                        .return_pair(ty, self.function.signatures[0].convention)
                        .ok_or("missing return pair layout")?;
                    let lo = self.read(home, a)?;
                    let hi = self.read(self.offset(home, offset)?, b)?;
                    self.list(&[Value::Reg(lo), Value::Reg(hi)])
                } else {
                    let value = if ty.is_unit() {
                        Value::Bits(0)
                    } else {
                        let ty = self
                            .module
                            .register_type(ty, self.function.signatures[0].convention)?
                            .ok_or("missing return register")?;
                        Value::Reg(self.read(home, ty)?)
                    };
                    self.list(&[value])
                };
                Terminator::Return(results)
            }
            End::Goto(next) => Terminator::Jump(*next),
            End::Unreachable => Terminator::Trap,
            End::Assert {
                cond,
                expected,
                next,
                ..
            } => {
                let (value, _) = self.operand(cond)?;
                let value = self.materialize(value, Type::I8);
                let fail = self.body.blocks.len() as u32;
                let (yes, no) = if *expected {
                    (*next, fail)
                } else {
                    (fail, *next)
                };
                Terminator::Test { value, yes, no }
            }
            End::Switch {
                value,
                cases,
                otherwise,
            } => {
                let (value, ty) = self.operand(value)?;
                let machine = self.module.scalar(ty)?;
                let value = self.materialize(value, machine);
                if ty == Ty::BOOL()
                    && let [(bit @ 0..=1, to)] = cases.as_slice()
                {
                    let (yes, no) = if *bit == 0 {
                        (*otherwise, *to)
                    } else {
                        (*to, *otherwise)
                    };
                    return Ok(Terminator::Test { value, yes, no });
                }
                let list = List {
                    start: self.function.cases.len() as u32,
                    len: cases.len() as u32,
                };
                self.function
                    .cases
                    .extend(cases.iter().map(|&(val, to)| (val as u64, to)));
                Terminator::Switch {
                    value,
                    cases: list,
                    otherwise: *otherwise,
                }
            }
            End::Drop { place, next, .. } => {
                let ty = place
                    .ty(&self.module.program.solver, &self.body.vars)
                    .ok_or("missing drop type")?;
                let ty = self.concrete(ty);
                if self.module.program.solver.needs_drop(0, ty) {
                    if matches!(ty.kind(), TyKind::Dyn(..))
                        && place.parts.last() == Some(&Part::Deref)
                    {
                        let mut owner = place.clone();
                        owner.parts.pop();
                        let (home, _) = self.place(&owner)?;
                        let pointer = self.read(home, Ty::USIZE())?;
                        let table = self.read(self.offset(home, 8)?, Ty::USIZE())?;
                        let method = self.read(
                            Home::Mem(Addr {
                                base: Base::Reg(table),
                                index: None,
                                offset: 0,
                            }),
                            Ty::USIZE(),
                        )?;
                        let args = self.list(&[Value::Reg(pointer)]);
                        let signature = self.function.signatures.len() as u32;
                        self.function.signatures.push(drop_signature(false));
                        let call = Inst::Call {
                            callee: Callee::Reg(method),
                            signature,
                            args,
                            results: List::default(),
                            unwind: None,
                        };
                        let trap = self
                            .body
                            .blocks
                            .iter()
                            .any(|b| matches!(b.end, End::Assert { .. }));
                        let yes = (self.body.blocks.len()
                            + self.conditional_drops.len()
                            + usize::from(trap)) as u32;
                        self.conditional_drops.push((call, *next));
                        return Ok(Terminator::Branch {
                            ty: Type::I64,
                            cond: Cond::Ne,
                            left: Value::Reg(method),
                            right: Value::Bits(0),
                            yes,
                            no: *next,
                        });
                    }
                    let wide = !self.module.program.is_sized(ty);
                    let symbol = self.module.local(Source::Drop(ty), Args::empty());
                    let args = if wide {
                        let mut owner = place.clone();
                        if owner.parts.pop() != Some(Part::Deref) {
                            return Err("missing drop metadata".into());
                        }
                        let pair = self.pair(&Operand::Copy(owner))?;
                        self.list(&pair)
                    } else {
                        let pointer = self.address(place)?;
                        self.list(&[pointer])
                    };
                    let signature = self.function.signatures.len() as u32;
                    self.function.signatures.push(drop_signature(wide));
                    self.function.insts.push(Inst::Call {
                        callee: Callee::Symbol(symbol),
                        signature,
                        args,
                        results: List::default(),
                        unwind: None,
                    });
                }
                Terminator::Jump(*next)
            }
            End::Asm(asm) if matches!(asm.kind, hir::AsmKind::Inline) => {
                use mir::AsmOperand;
                let template = asm.template.join("\n");
                if template == "mov {0:r}, rbx\ncpuid\nxchg {0:r}, rbx"
                    && let [
                        (_, AsmOperand::Out(_, _, Some(ebx))),
                        (_, AsmOperand::InOut(_, _, leaf, Some(eax))),
                        (_, AsmOperand::InOut(_, _, sub, Some(ecx))),
                        (_, AsmOperand::Out(_, _, Some(edx))),
                    ] = asm.operands.as_slice()
                {
                    let storage = self.storage(Ty::tuple([Ty::U32(); 4]))?;
                    let Home::Mem(addr) = storage else {
                        unreachable!()
                    };
                    let out = self.reg(Type::I64);
                    self.function.insts.push(Inst::Address { out, addr });
                    let leaf = self.operand(leaf)?;
                    let sub = self.operand(sub)?;
                    let setup = if self.module.windows {
                        "mov r9, rcx\nmov eax, edx\nmov ecx, r8d"
                    } else {
                        "mov r9, rdi\nmov eax, esi\nmov ecx, edx"
                    };
                    self.helper("rushc_cpuid",Some(&format!("{setup}\nmov r10, rbx\ncpuid\nmov [r9], ebx\nmov [r9+4], eax\nmov [r9+8], ecx\nmov [r9+12], edx\nmov rbx, r10\nret")), &[(Value::Reg(out), Ty::USIZE()),leaf,sub],Ty::UNIT())?;
                    for (i, p) in [ebx, eax, ecx, edx].into_iter().enumerate() {
                        let (home, ty) = self.place(p)?;
                        let value = self.read(self.offset(storage, i as u64 * 4)?, Ty::U32())?;
                        self.write(home, ty, Value::Reg(value))?;
                    }
                } else if self.module.windows
                    && asm.next.is_none()
                    && let [(_, AsmOperand::In(hir::Reg::Named(reg), value))] =
                        asm.operands.as_slice()
                {
                    let body = match (self.module.target.arch, template.as_str(), reg.as_str()) {
                        (object::Arch::X64, "int $$0x29", "ecx") => "int 0x29\nud2",
                        (object::Arch::Arm64, "brk 0xF003", "x0") => "brk #0xf003",
                        _ => return Err(format!("unsupported inline assembly {template}")),
                    };
                    let input = self.operand(value)?;
                    self.helper("rushc_fastfail", Some(body), &[input], Ty::UNIT())?;
                } else if template.starts_with('#')
                    || (template.starts_with("/*")
                        && template.ends_with("*/")
                        && !template[2..template.len() - 2].contains("*/"))
                {
                    for (_, operand) in &asm.operands {
                        if let AsmOperand::InOut(_, _, input, Some(output)) = operand {
                            self.assign(output, &Rvalue::Use(input.clone()))?;
                        } else if !matches!(operand, AsmOperand::In(..)) {
                            return Err("unsupported assembly barrier".into());
                        }
                    }
                } else {
                    return Err(format!("unsupported inline assembly {template}"));
                }
                asm.next.map_or(Terminator::Trap, Terminator::Jump)
            }
            End::Call(call) => {
                let ty = call
                    .func
                    .ty(&self.module.program.solver, &self.body.vars)
                    .ok_or("unknown callee type")?;
                let ty = self.concrete(ty);
                let mut tracked = false;
                let mut receiver = None;
                let mut unpacked = None;
                let mut release = None;
                let (mut sig, callee) = if let TyKind::FnPtr(sig) = *ty.kind() {
                    let sig = self.module.abi(sig, false)?;
                    let (value, _) = self.operand(&call.func)?;
                    (sig, Callee::Reg(self.materialize(value, Type::I64)))
                } else {
                    let TyKind::FnDef(FnItem::Fn(item), params) = ty.kind() else {
                        return Err("expected a direct function call".into());
                    };
                    match self.module.program.solver.find_member(*item, *params) {
                        Found::Builtin
                            if self.module.program.solver.types.parent(*item)
                                == Some(self.module.program.solver.lang.clone)
                                && call.args.len() == 1 =>
                        {
                            let symbol = self.module.local(Source::Item(*item), *params);
                            (
                                self.module.signature(*item, *params)?,
                                Callee::Symbol(symbol),
                            )
                        }
                        Found::Builtin => {
                            let [this, tuple] = &call.args[..] else {
                                return Err(format!(
                                    "unsupported builtin {} on {}",
                                    self.module.program.solver.types.path_text(*item),
                                    self.module.program.solver.types.show(params[0].ty(), &[])
                                ));
                            };
                            let parent = self
                                .module
                                .program
                                .solver
                                .types
                                .parent(*item)
                                .ok_or("missing callable trait")?;
                            let lang = &self.module.program.solver.lang;
                            if ![lang.fn_, lang.fn_mut, lang.fn_once].contains(&parent) {
                                return Err(format!(
                                    "unsupported built-in method {}",
                                    self.module.program.solver.types.path_text(*item)
                                ));
                            }
                            let once = parent == lang.fn_once;
                            let target = params[0].ty();
                            let args = self.unpack(tuple)?;
                            match *target.kind() {
                                TyKind::Closure(id, params) => {
                                    let pointer = if once {
                                        match this {
                                            Operand::Move(p) | Operand::Copy(p) => {
                                                self.address(p)?
                                            }
                                            Operand::Const(_) if self.layout(target)?.size == 0 => {
                                                Value::Bits(self.layout(target)?.align)
                                            }
                                            _ => return Err("missing closure storage".into()),
                                        }
                                    } else {
                                        self.operand(this)?.0
                                    };
                                    if once
                                        && self.module.program.solver.closures[id as usize].kind
                                            != Some(FnKind::FnOnce)
                                        && self.module.program.solver.needs_drop(0, target)
                                    {
                                        release = Some((target, pointer));
                                    }
                                    receiver = self.module.captures(id).then_some(pointer);
                                    unpacked = Some(args);
                                    let sig = self.module.closure_signature(id, params)?;
                                    let symbol = self.module.local(Source::Closure(id), params);
                                    (sig, Callee::Symbol(symbol))
                                }
                                TyKind::FnDef(
                                    FnItem::Struct(item) | FnItem::Variant(item, _),
                                    params,
                                ) => {
                                    let variant =
                                        if let TyKind::FnDef(FnItem::Variant(_, index), _) =
                                            *target.kind()
                                        {
                                            index
                                        } else {
                                            0
                                        };
                                    self.assign(
                                        &call.dest,
                                        &Rvalue::Make(
                                            Shape::Adt(item, variant, params, None),
                                            args,
                                        ),
                                    )?;
                                    return Ok(Terminator::Jump(
                                        call.next.ok_or("missing call successor")?,
                                    ));
                                }
                                TyKind::FnDef(FnItem::Fn(_), _) | TyKind::FnPtr(_) => {
                                    let mut selected = call.clone();
                                    selected.func = match target.kind() {
                                        TyKind::FnDef(..) => {
                                            Operand::Const(mir::Constant::zero(target))
                                        }
                                        _ if once => this.clone(),
                                        _ => {
                                            let (Operand::Copy(p) | Operand::Move(p)) = this else {
                                                return Err("missing function pointer".into());
                                            };
                                            Operand::Copy(p.clone().with(Part::Deref))
                                        }
                                    };
                                    selected.args = args;
                                    return self.end(&End::Call(selected), span);
                                }
                                _ => return Err("unsupported callable type".into()),
                            }
                        }
                        Found::Object => {
                            let TyKind::Dyn(info, _) = params[0].ty().kind() else {
                                return Err("expected a trait object".into());
                            };
                            let index = self
                                .module
                                .virtual_methods(params[0].ty(), info)
                                .iter()
                                .position(|(m, _)| m == item)
                                .ok_or("unsupported virtual method")?;
                            let [pointer, table] =
                                self.pair(call.args.first().ok_or("missing receiver")?)?;
                            let table = self.materialize(table, Type::I64);
                            let addr = Addr {
                                base: Base::Reg(table),
                                index: None,
                                offset: (24 + index * 8) as i32,
                            };
                            let function = self.read(Home::Mem(addr), Ty::USIZE())?;
                            let mut sig = self.module.signature(*item, *params)?;
                            let at = usize::from(
                                sig.params
                                    .first()
                                    .is_some_and(|p| p.pass == Pass::ResultAddress),
                            );
                            let receiver_ty = self
                                .module
                                .program
                                .solver
                                .fn_item_sig(FnItem::Fn(*item), *params)
                                .inputs()
                                .next()
                                .ok_or("missing receiver type")?;
                            if matches!(receiver_ty.kind(), TyKind::Dyn(..)) {
                                receiver = Some(pointer);
                            } else if self.module.wide(receiver_ty) {
                                if sig.params.len() < at + 2 {
                                    return Err("expected a wide receiver".into());
                                }
                                sig.params.remove(at + 1);
                                receiver = Some(pointer);
                            } else if let Operand::Copy(p) | Operand::Move(p) = &call.args[0] {
                                receiver = Some(self.address(p)?);
                            } else {
                                return Err("missing receiver storage".into());
                            }
                            (sig, Callee::Reg(function))
                        }
                        Found::Item(item, params) => {
                            if self
                                .module
                                .program
                                .solver
                                .types
                                .attribute_words(item, "lang")
                                .iter()
                                .any(|word| {
                                    self.module
                                        .program
                                        .solver
                                        .types
                                        .session
                                        .interner
                                        .text(*word)
                                        == "\"panic_impl\""
                                })
                                || ["panic", "panic_impl"].iter().any(|name| {
                                    self.module.program.solver.types.lang(name) == Some(item)
                                })
                            {
                                return Ok(Terminator::Trap);
                            }
                            let path = self.module.program.solver.types.path_text(item);
                            if self.release
                                && matches!(
                                    path.as_str(),
                                    "core::intrinsics::ub_checks"
                                        | "core::ub_checks::check_language_ub"
                                )
                            {
                                let (dest, ty) = self.place(&call.dest)?;
                                self.write(dest, ty, Value::Bits(0))?;
                                return Ok(Terminator::Jump(
                                    call.next.ok_or("missing call successor")?,
                                ));
                            }
                            if let Some((_, name)) = path.rsplit_once("::")
                                && name.starts_with("__rust_")
                                && self
                                    .module
                                    .program
                                    .solver
                                    .types
                                    .has_attribute(item, "rustc_std_internal_symbol")
                            {
                                match name {
                                    "__rust_no_alloc_shim_is_unstable_v2" => {
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    "__rust_alloc_error_handler"
                                    | "__rust_panic_cleanup"
                                    | "__rust_start_panic" => {
                                        return Ok(Terminator::Trap);
                                    }
                                    _ => {}
                                }
                                if let Some(&allocator) = self.module.allocator.get(name) {
                                    let mut selected = call.clone();
                                    selected.func = mir::fn_constant(allocator, Args::empty());
                                    return self.end(&End::Call(selected), span);
                                }
                            }
                            if self.release
                                && let Some((
                                    "core::core_arch::x86::sse2"
                                    | "core::core_arch::x86::avx"
                                    | "core::core_arch::x86::avx2",
                                    name,
                                )) = path.rsplit_once("::")
                                && let Some((op, count)) = name
                                    .strip_prefix("_mm256_")
                                    .map(|s| (s, 2))
                                    .or_else(|| name.strip_prefix("_mm_").map(|s| (s, 1)))
                                && matches!(
                                    op,
                                    "movemask_epi8"
                                        | "cmpeq_epi8"
                                        | "cmpgt_epi8"
                                        | "cmplt_epi8"
                                        | "set1_epi8"
                                        | "load_si128"
                                        | "loadu_si128"
                                        | "load_si256"
                                        | "loadu_si256"
                                        | "or_si128"
                                        | "or_si256"
                                        | "and_si128"
                                        | "and_si256"
                                )
                            {
                                let (dest, result) = self.place(&call.dest)?;
                                let lane = low::Lane::I8;
                                let chunks = match (op, call.args.as_slice()) {
                                    ("movemask_epi8", [arg]) => {
                                        let a = self.vector_chunks(arg, count)?;
                                        let mut mask = self.byte_mask(a[0]);
                                        if count == 2 {
                                            let hi = self.byte_mask(a[1]);
                                            let hi = self.binary(
                                                Binary::Shl,
                                                Type::I32,
                                                hi,
                                                Value::Bits(16),
                                            );
                                            mask = self.binary(Binary::Or, Type::I32, mask, hi);
                                        }
                                        self.write(dest, result, mask)?;
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    ("set1_epi8", [arg]) => {
                                        let byte = self.operand(arg)?.0;
                                        let value = self.materialize(byte, Type::I8);
                                        let out = self.reg(Type::V128);
                                        self.function.insts.push(Inst::Splat { lane, out, value });
                                        [out; 2]
                                    }
                                    (_, [arg]) => {
                                        let ptr = self.operand(arg)?.0;
                                        let addr = Addr {
                                            base: Base::Reg(self.materialize(ptr, Type::I64)),
                                            index: None,
                                            offset: 0,
                                        };
                                        self.load_chunks(Home::Mem(addr), count)?
                                    }
                                    (_, [a, b]) => {
                                        let a = self.vector_chunks(a, count)?;
                                        let b = self.vector_chunks(b, count)?;
                                        let mut chunks = [0; 2];
                                        for i in 0..count {
                                            let (left, right) = (a[i], b[i]);
                                            let out = self.reg(Type::V128);
                                            self.function.insts.push(if op.starts_with("cmp") {
                                                Inst::VectorCompare {
                                                    cond: match op {
                                                        "cmpgt_epi8" => Cond::GtSigned,
                                                        "cmplt_epi8" => Cond::LtSigned,
                                                        _ => Cond::Eq,
                                                    },
                                                    lane,
                                                    out,
                                                    left,
                                                    right,
                                                }
                                            } else {
                                                let op = if op.starts_with("and_") {
                                                    Binary::And
                                                } else {
                                                    Binary::Or
                                                };
                                                Inst::VectorBinary {
                                                    op,
                                                    lane,
                                                    out,
                                                    left,
                                                    right,
                                                }
                                            });
                                            chunks[i] = out;
                                        }
                                        chunks
                                    }
                                    _ => return Err(format!("invalid operands for {name}")),
                                };
                                for (i, &reg) in chunks[..count].iter().enumerate() {
                                    let Home::Mem(addr) = self.offset(dest, i as u64 * 16)? else {
                                        return Err("expected a vector destination".into());
                                    };
                                    self.function.insts.push(Inst::Store {
                                        ty: Type::V128,
                                        addr,
                                        value: Value::Reg(reg),
                                        volatile: false,
                                    });
                                }
                                return Ok(Terminator::Jump(
                                    call.next.ok_or("missing call successor")?,
                                ));
                            }
                            if path.starts_with("core::core_arch::x86::")
                                && let Some((_, name)) = path.rsplit_once("::")
                                && matches!(
                                    name,
                                    "xgetbv"
                                        | "pause"
                                        | "pmaddubsw128"
                                        | "pmulhrsw"
                                        | "pmulhuw"
                                        | "packssdw"
                                        | "packuswb"
                                        | "pshufb"
                                        | "pmaddubsw"
                                        | "pmaddwd"
                                        | "psadbw"
                                        | "pshufb128"
                                        | "pclmulqdq"
                                        | "pclmulqdq_256"
                                        | "pclmulqdq_512"
                                        | "sha256msg1"
                                        | "sha256msg2"
                                        | "sha256rnds2"
                                )
                            {
                                let (dest, result) = self.place(&call.dest)?;
                                if name == "pause" {
                                    self.helper(
                                        "rushc_pause",
                                        Some("pause\nret"),
                                        &[],
                                        Ty::UNIT(),
                                    )?;
                                } else if name == "xgetbv" {
                                    let input = self.operand(&call.args[0])?;
                                    let setup = if self.module.windows {
                                        ""
                                    } else {
                                        "mov ecx, edi\n"
                                    };
                                    let output = self
                                        .helper(
                                            "rushc_xgetbv",
                                            Some(&format!(
                                                "{setup}xgetbv\nshl rdx, 32\nor rax, rdx\nret"
                                            )),
                                            &[input],
                                            result,
                                        )?
                                        .unwrap();
                                    self.write(dest, result, output)?;
                                } else {
                                    let width = self.layout(result)?.size;
                                    let mut inputs = vec![(self.address(&call.dest)?, Ty::USIZE())];
                                    let mut imm = String::new();
                                    for arg in &call.args {
                                        let ty = arg
                                            .ty(&self.module.program.solver, &self.body.vars)
                                            .ok_or("expected vector")?;
                                        let ty = self.concrete(ty);
                                        if matches!(ty.kind(), TyKind::Int(_)) {
                                            let source = if let Operand::Copy(p)
                                            | Operand::Move(p) = arg
                                            {
                                                let mut assignments = self
                                                    .body
                                                    .blocks
                                                    .iter()
                                                    .flat_map(|b| &b.stmts)
                                                    .filter_map(|(stmt, _)| match stmt {
                                                        Stmt::Assign(dst, value) if dst == p => {
                                                            Some(value)
                                                        }
                                                        _ => None,
                                                    });
                                                match (assignments.next(), assignments.next()) {
                                                    (
                                                        Some(
                                                            Rvalue::Cast(Cast::As, value, _)
                                                            | Rvalue::Use(value),
                                                        ),
                                                        None,
                                                    ) => value,
                                                    _ => arg,
                                                }
                                            } else {
                                                arg
                                            };
                                            let Value::Bits(value) = self.operand(source)?.0 else {
                                                return Err("expected an immediate".into());
                                            };
                                            imm = format!(", {}", value & 255);
                                        } else {
                                            let storage = self.storage(ty)?;
                                            self.assign_to(storage, ty, &Rvalue::Use(arg.clone()))?;
                                            let Home::Mem(addr) = storage else {
                                                unreachable!()
                                            };
                                            let out = self.reg(Type::I64);
                                            self.function.insts.push(Inst::Address { out, addr });
                                            inputs.push((Value::Reg(out), Ty::USIZE()));
                                        }
                                    }
                                    let op = match name {
                                        "pmaddubsw128" => "pmaddubsw",
                                        "pshufb128" => "pshufb",
                                        "pclmulqdq_256" | "pclmulqdq_512" => "pclmulqdq",
                                        _ => name,
                                    };
                                    let [dst, a, b, c] = if self.module.windows {
                                        ["rcx", "rdx", "r8", "r9"]
                                    } else {
                                        ["rdi", "rsi", "rdx", "rcx"]
                                    };
                                    let mut asm = String::new();
                                    if name == "sha256rnds2" {
                                        asm.push_str(&format!("movdqu xmm0, [{c}]\n"));
                                    }
                                    for offset in (0..width).step_by(16) {
                                        asm.push_str(&format!("movdqu xmm1, [{a}+{offset}]\nmovdqu xmm2, [{b}+{offset}]\n{op} xmm1, xmm2{imm}\nmovdqu [{dst}+{offset}], xmm1\n"));
                                    }
                                    asm.push_str("ret");
                                    self.helper(
                                        &format!(
                                            "rushc_{op}_{width}_{}",
                                            imm.trim_start_matches(", ")
                                        ),
                                        Some(&asm),
                                        &inputs,
                                        Ty::UNIT(),
                                    )?;
                                }
                                return Ok(Terminator::Jump(
                                    call.next.ok_or("missing call successor")?,
                                ));
                            }
                            if self.module.target.arch == object::Arch::Arm64
                                && path == "core::core_arch::arm_shared::barrier::isb"
                            {
                                self.helper("rushc_isb", Some("isb\nret"), &[], Ty::UNIT())?;
                                return Ok(Terminator::Jump(
                                    call.next.ok_or("missing call successor")?,
                                ));
                            }
                            if path == "core::intrinsics::const_eval_select" {
                                let [tuple, _, runtime] = &call.args[..] else {
                                    return Err("invalid const_eval_select arguments".into());
                                };
                                let mut selected = call.clone();
                                selected.func = runtime.clone();
                                selected.args = self.unpack(tuple)?;
                                return self.end(&End::Call(selected), span);
                            }
                            if path == "core::intrinsics::caller_location" {
                                let pointer = self.location(span)?;
                                let (dest, ty) = self.place(&call.dest)?;
                                self.write(dest, ty, pointer)?;
                                return Ok(Terminator::Jump(
                                    call.next.ok_or("missing call successor")?,
                                ));
                            }
                            if let Some(intrinsic) = path.strip_prefix("core::intrinsics::") {
                                let (dest, result) = self.place(&call.dest)?;
                                if let Some(name) = intrinsic.strip_prefix("simd::simd_") {
                                    let ty = self.concrete(params[0].ty());
                                    let super::layout::Repr::Vector(scalar, count) =
                                        self.layout(ty)?.repr
                                    else {
                                        return Err(format!("expected a vector for {name}"));
                                    };
                                    let stride = scalar.size();
                                    let lane = tag_type(stride)?;
                                    let machine = self.module.scalar(lane)?;
                                    let signed =
                                        matches!(scalar.prim, super::layout::Prim::Int(_, true));
                                    let mut values = Vec::new();
                                    if name == "splat" {
                                        let (v, from) = self.operand(&call.args[0])?;
                                        if self.module.scalar(from)? != machine {
                                            return Err("unsupported splat type".into());
                                        }
                                        values.resize(count as usize, v);
                                    } else {
                                        let left = self.lanes(&call.args[0], ty, lane, count)?;
                                        match name {
                                            "cast" => {
                                                let super::layout::Repr::Vector(to, n) =
                                                    self.layout(result)?.repr
                                                else {
                                                    return Err("expected vector result".into());
                                                };
                                                if count != n
                                                    || !matches!(
                                                        (scalar.prim, to.prim),
                                                        (
                                                            super::layout::Prim::Int(..),
                                                            super::layout::Prim::Int(..)
                                                        )
                                                    )
                                                {
                                                    return Err(
                                                        "unsupported vector conversion".into()
                                                    );
                                                }
                                                let lane = tag_type(to.size())?;
                                                let ty = self.module.scalar(lane)?;
                                                for (i, v) in left.into_iter().enumerate() {
                                                    let value = if ty == machine {
                                                        v
                                                    } else {
                                                        let op = if to.size() < stride {
                                                            Convert::Truncate
                                                        } else if signed {
                                                            Convert::SignExtend
                                                        } else {
                                                            Convert::ZeroExtend
                                                        };
                                                        let out = self.reg(ty);
                                                        let value = self.materialize(v, machine);
                                                        self.function.insts.push(Inst::Convert {
                                                            op,
                                                            out,
                                                            value,
                                                        });
                                                        Value::Reg(out)
                                                    };
                                                    self.write(
                                                        self.offset(dest, i as u64 * to.size())?,
                                                        lane,
                                                        value,
                                                    )?;
                                                }
                                                return Ok(Terminator::Jump(
                                                    call.next.ok_or("missing call successor")?,
                                                ));
                                            }
                                            "select" => {
                                                let yes =
                                                    self.lanes(&call.args[1], result, lane, count)?;
                                                let no =
                                                    self.lanes(&call.args[2], result, lane, count)?;
                                                for ((test, yes), no) in
                                                    left.into_iter().zip(yes).zip(no)
                                                {
                                                    let out = self.reg(Type::I8);
                                                    self.function.insts.push(Inst::Compare {
                                                        out,
                                                        ty: machine,
                                                        cond: Cond::Ne,
                                                        left: test,
                                                        right: Value::Bits(0),
                                                    });
                                                    values.push(self.choose(machine, out, yes, no));
                                                }
                                            }
                                            "reduce_or" | "reduce_and" | "reduce_all"
                                            | "reduce_any" => {
                                                let op =
                                                    if matches!(name, "reduce_or" | "reduce_any") {
                                                        Binary::Or
                                                    } else {
                                                        Binary::And
                                                    };
                                                let value = left
                                                    .into_iter()
                                                    .reduce(|a, b| self.binary(op, machine, a, b))
                                                    .ok_or("empty vector")?;
                                                let value = if result == Ty::BOOL() {
                                                    let out = self.reg(Type::I8);
                                                    self.function.insts.push(Inst::Compare {
                                                        out,
                                                        ty: machine,
                                                        cond: Cond::Ne,
                                                        left: value,
                                                        right: Value::Bits(0),
                                                    });
                                                    Value::Reg(out)
                                                } else {
                                                    value
                                                };
                                                self.write(dest, result, value)?;
                                                return Ok(Terminator::Jump(
                                                    call.next.ok_or("missing call successor")?,
                                                ));
                                            }
                                            "extract" => {
                                                let Value::Bits(i) = self.operand(&call.args[1])?.0
                                                else {
                                                    return Err("expected a constant lane".into());
                                                };
                                                values.push(
                                                    *left.get(i as usize).ok_or("invalid lane")?,
                                                );
                                            }
                                            "bitmask" => {
                                                let target = self.module.scalar(result)?;
                                                if u64::from(target.bytes()) * 8 < count {
                                                    return Err("short bitmask".into());
                                                }
                                                let mut bits = Value::Bits(0);
                                                for v in left.into_iter().rev() {
                                                    let sign = self.binary(
                                                        Binary::ShrUnsigned,
                                                        machine,
                                                        v,
                                                        Value::Bits(stride * 8 - 1),
                                                    );
                                                    let bit = if target == machine {
                                                        sign
                                                    } else {
                                                        let value = self.materialize(sign, machine);
                                                        let out = self.reg(target);
                                                        let op = if target.bytes() > machine.bytes()
                                                        {
                                                            Convert::ZeroExtend
                                                        } else {
                                                            Convert::Truncate
                                                        };
                                                        self.function.insts.push(Inst::Convert {
                                                            op,
                                                            out,
                                                            value,
                                                        });
                                                        Value::Reg(out)
                                                    };
                                                    bits = self.binary(
                                                        Binary::Shl,
                                                        target,
                                                        bits,
                                                        Value::Bits(1),
                                                    );
                                                    bits =
                                                        self.binary(Binary::Or, target, bits, bit);
                                                }
                                                self.write(dest, result, bits)?;
                                                return Ok(Terminator::Jump(
                                                    call.next.ok_or("missing call successor")?,
                                                ));
                                            }
                                            "shuffle" => {
                                                let right =
                                                    self.lanes(&call.args[1], ty, lane, count)?;
                                                let Operand::Const(index) = &call.args[2] else {
                                                    return Err("nonconstant shuffle".into());
                                                };
                                                let indices = match index.kind {
                                                    Literal::Body(source, args) => self
                                                        .module
                                                        .program
                                                        .evaluate(source, subst(args, &self.args)),
                                                    Literal::Const(k) => self
                                                        .module
                                                        .program
                                                        .value(subst(k, &self.args)),
                                                    _ => {
                                                        return Err(
                                                            "invalid shuffle constant".into()
                                                        );
                                                    }
                                                }
                                                .map_err(|e| format!("shuffle indices: {e:?}"))?;
                                                let mut data = indices;
                                                while let ConstKind::Value(
                                                    t,
                                                    ConstValue::Tree(_, fields),
                                                ) = data.kind()
                                                    && matches!(t.kind(), TyKind::Adt(..))
                                                    && fields.len() == 1
                                                {
                                                    data = fields[0]
                                                }
                                                let ConstKind::Value(
                                                    _,
                                                    ConstValue::Tree(_, indices),
                                                ) = data.kind()
                                                else {
                                                    return Err("expected shuffle indices".into());
                                                };
                                                let all = [left, right].concat();
                                                for index in indices {
                                                    let i = index
                                                        .as_bits()
                                                        .ok_or("invalid shuffle index")?;
                                                    values.push(
                                                        *all.get(i as usize)
                                                            .ok_or("shuffle index out of range")?,
                                                    );
                                                }
                                            }
                                            _ => {
                                                let right = self.lanes(
                                                    call.args.get(1).ok_or_else(|| {
                                                        format!("unsupported simd {name}")
                                                    })?,
                                                    ty,
                                                    lane,
                                                    count,
                                                )?;
                                                for (a, b) in left.into_iter().zip(right) {
                                                    let op = match name {
                                                        "and" => Binary::And,
                                                        "or" => Binary::Or,
                                                        "xor" => Binary::Xor,
                                                        "add" => Binary::Add,
                                                        "sub" => Binary::Sub,
                                                        "mul" => Binary::Mul,
                                                        "shl" => Binary::Shl,
                                                        "shr" if signed => Binary::ShrSigned,
                                                        "shr" => Binary::ShrUnsigned,
                                                        "eq" | "lt" | "ne" | "gt" | "ge" => {
                                                            if matches!(
                                                                scalar.prim,
                                                                super::layout::Prim::Float(_)
                                                            ) {
                                                                return Err(format!(
                                                                    "unsupported float simd {name}"
                                                                ));
                                                            }
                                                            let cond = match name {
                                                                "eq" => Cond::Eq,
                                                                "ne" => Cond::Ne,
                                                                "ge" if signed => Cond::GeSigned,
                                                                "ge" => Cond::GeUnsigned,
                                                                "gt" if signed => Cond::GtSigned,
                                                                "gt" => Cond::GtUnsigned,
                                                                _ if signed => Cond::LtSigned,
                                                                _ => Cond::LtUnsigned,
                                                            };
                                                            let out = self.reg(Type::I8);
                                                            self.function.insts.push(
                                                                Inst::Compare {
                                                                    out,
                                                                    ty: machine,
                                                                    cond,
                                                                    left: a,
                                                                    right: b,
                                                                },
                                                            );
                                                            values.push(self.choose(
                                                                machine,
                                                                out,
                                                                Value::Bits(mask(stride) as u64),
                                                                Value::Bits(0),
                                                            ));
                                                            continue;
                                                        }
                                                        _ => {
                                                            return Err(format!(
                                                                "unsupported simd {name}"
                                                            ));
                                                        }
                                                    };
                                                    if matches!(
                                                        scalar.prim,
                                                        super::layout::Prim::Float(_)
                                                    ) && !matches!(
                                                        op,
                                                        Binary::And | Binary::Or | Binary::Xor
                                                    ) {
                                                        return Err(format!(
                                                            "unsupported float simd {name}"
                                                        ));
                                                    }
                                                    values.push(self.binary(op, machine, a, b));
                                                }
                                            }
                                        }
                                    }
                                    if self.layout(result)?.size != values.len() as u64 * stride {
                                        return Err(format!("unexpected result width for {name}"));
                                    }
                                    for (i, value) in values.into_iter().enumerate() {
                                        let home = if i == 0 {
                                            dest
                                        } else {
                                            self.offset(dest, i as u64 * stride)?
                                        };
                                        self.write(home, lane, value)?;
                                    }
                                    return Ok(Terminator::Jump(
                                        call.next.ok_or("missing call successor")?,
                                    ));
                                }
                                if let Some(name) = intrinsic.strip_prefix("atomic_") {
                                    use low::{AtomicOp, Order};
                                    let mut orders = Vec::new();
                                    for param in params.iter() {
                                        let super::ty::Arg::Const(c) = *param else {
                                            continue;
                                        };
                                        let value = self
                                            .module
                                            .program
                                            .value(c)
                                            .map_err(|e| format!("atomic ordering: {e:?}"))?;
                                        let ConstKind::Value(ty, ConstValue::Tree(index, _)) =
                                            value.kind()
                                        else {
                                            continue;
                                        };
                                        let TyKind::Adt(item, _) = ty.kind() else {
                                            continue;
                                        };
                                        let bits = self
                                            .module
                                            .program
                                            .discriminants(*item)
                                            .map_err(|e| format!("atomic ordering: {e:?}"))?
                                            [*index as usize];
                                        orders.push(match bits {
                                            0 => Order::Relaxed,
                                            1 => Order::Release,
                                            2 => Order::Acquire,
                                            3 => Order::AcqRel,
                                            4 => Order::SeqCst,
                                            _ => return Err("invalid atomic ordering".into()),
                                        });
                                    }
                                    let order = *orders.first().ok_or("missing atomic ordering")?;
                                    let args = call.args.as_slice();
                                    if matches!(name, "fence" | "singlethreadfence") {
                                        self.function.insts.push(Inst::Fence {
                                            order,
                                            compiler_only: name == "singlethreadfence",
                                        });
                                    } else {
                                        let ptr = self.operand(&args[0])?.0;
                                        let base = self.materialize(ptr, Type::I64);
                                        let addr = Addr {
                                            base: Base::Reg(base),
                                            index: None,
                                            offset: 0,
                                        };
                                        let ty = params[0].ty();
                                        let machine = self.module.scalar(ty)?;
                                        match (name, &args[1..]) {
                                            ("store", [v]) => {
                                                let value = self.operand(v)?.0;
                                                self.function.insts.push(Inst::AtomicStore {
                                                    ty: machine,
                                                    addr,
                                                    value,
                                                    order,
                                                });
                                            }
                                            ("cxchg" | "cxchgweak", [old, new]) => {
                                                let expected = self.operand(old)?.0;
                                                let new = self.operand(new)?.0;
                                                let out = self.reg(machine);
                                                let done = self.reg(Type::I8);
                                                let failure = *orders
                                                    .get(1)
                                                    .ok_or("missing failure ordering")?;
                                                self.function.insts.push(Inst::Exchange {
                                                    out,
                                                    done,
                                                    addr,
                                                    expected,
                                                    new,
                                                    order,
                                                    failure,
                                                    weak: name == "cxchgweak",
                                                });
                                                let layout = self.layout(result)?;
                                                self.write(
                                                    self.offset(dest, layout.offset(0))?,
                                                    ty,
                                                    Value::Reg(out),
                                                )?;
                                                self.write(
                                                    self.offset(dest, layout.offset(1))?,
                                                    Ty::BOOL(),
                                                    Value::Reg(done),
                                                )?;
                                            }
                                            _ => {
                                                let out = self.reg(machine);
                                                let inst = if name == "load" {
                                                    Inst::AtomicLoad { out, addr, order }
                                                } else {
                                                    let op = match name {
                                                        "xchg" => AtomicOp::Swap,
                                                        "xadd" => AtomicOp::Add,
                                                        "xsub" => AtomicOp::Sub,
                                                        "and" => AtomicOp::And,
                                                        "or" => AtomicOp::Or,
                                                        "xor" => AtomicOp::Xor,
                                                        "nand" => AtomicOp::Nand,
                                                        "max" => AtomicOp::MaxSigned,
                                                        "min" => AtomicOp::MinSigned,
                                                        "umax" => AtomicOp::MaxUnsigned,
                                                        "umin" => AtomicOp::MinUnsigned,
                                                        _ => {
                                                            return Err(format!(
                                                                "unknown intrinsic {intrinsic}"
                                                            ));
                                                        }
                                                    };
                                                    let value = self.operand(&args[1])?.0;
                                                    Inst::AtomicUpdate {
                                                        op,
                                                        out,
                                                        addr,
                                                        value,
                                                        order,
                                                    }
                                                };
                                                self.function.insts.push(inst);
                                                self.write(dest, result, Value::Reg(out))?;
                                            }
                                        }
                                    }
                                    return Ok(Terminator::Jump(
                                        call.next.ok_or("missing call successor")?,
                                    ));
                                }
                                let value = match (intrinsic, call.args.as_slice()) {
                                    ("fmaf32" | "fmaf64" | "truncf32" | "truncf64", args) => {
                                        let inputs = args
                                            .iter()
                                            .map(|arg| self.operand(arg))
                                            .collect::<Result<Vec<_>>>()?;
                                        let name = if intrinsic.ends_with("f32") {
                                            &intrinsic[..intrinsic.len() - 2]
                                        } else {
                                            &intrinsic[..intrinsic.len() - 3]
                                        };
                                        let v = self.helper(name, None, &inputs, result)?.unwrap();
                                        self.write(dest, result, v)?;
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    ("float_to_int_unchecked", [value]) => {
                                        Some(Rvalue::Cast(Cast::As, value.clone(), result))
                                    }
                                    (
                                        "floorf32" | "floorf64" | "ceilf32" | "ceilf64"
                                        | "roundf32" | "roundf64" | "sqrtf32" | "sqrtf64"
                                        | "sinf32" | "sinf64" | "cosf32" | "cosf64" | "expf32"
                                        | "expf64" | "powif32" | "powif64" | "powf32" | "powf64",
                                        args,
                                    ) => {
                                        let mut inputs = args
                                            .iter()
                                            .map(|arg| self.operand(arg))
                                            .collect::<Result<Vec<_>>>()?;
                                        let mut name = intrinsic[..intrinsic.len() - 3].to_owned();
                                        if name == "powi" {
                                            name = "pow".into();
                                            let (exp, t) = inputs[1];
                                            let machine = self.module.scalar(t)?;
                                            let value = self.materialize(exp, machine);
                                            let machine = self.module.scalar(result)?;
                                            let out = self.reg(machine);
                                            self.function.insts.push(Inst::Convert {
                                                op: Convert::SignedToFloat,
                                                out,
                                                value,
                                            });
                                            inputs[1] = (Value::Reg(out), result);
                                        }
                                        if intrinsic.ends_with("f32") {
                                            name.push('f')
                                        }
                                        let v = self.helper(&name, None, &inputs, result)?.unwrap();
                                        self.write(dest, result, v)?;
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    ("three_way_compare", [a, b]) => {
                                        let (left, t) = self.operand(a)?;
                                        let right = self.operand(b)?.0;
                                        let ty = self.module.scalar(t)?;
                                        let lt = self.reg(Type::I8);
                                        let gt = self.reg(Type::I8);
                                        for (out, left, right) in
                                            [(lt, left, right), (gt, right, left)]
                                        {
                                            self.function.insts.push(Inst::Compare {
                                                out,
                                                ty,
                                                left,
                                                right,
                                                cond: if signed(t) {
                                                    Cond::LtSigned
                                                } else {
                                                    Cond::LtUnsigned
                                                },
                                            });
                                        }
                                        let order = self.binary(
                                            Binary::Sub,
                                            Type::I8,
                                            Value::Reg(gt),
                                            Value::Reg(lt),
                                        );
                                        self.write(dest, Ty::int(Int::I8), order)?;
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    ("saturating_add" | "saturating_sub", [a, b]) => {
                                        let (left, t) = self.operand(a)?;
                                        let right = self.operand(b)?.0;
                                        let ty = self.module.scalar(t)?;
                                        let add = intrinsic == "saturating_add";
                                        let op = match (signed(t), add) {
                                            (true, true) => Overflow::AddSigned,
                                            (true, false) => Overflow::SubSigned,
                                            (false, true) => Overflow::AddUnsigned,
                                            (false, false) => Overflow::SubUnsigned,
                                        };
                                        let out = self.reg(ty);
                                        let flag = self.reg(Type::I8);
                                        self.function.insts.push(Inst::Overflow {
                                            op,
                                            out,
                                            flag,
                                            left,
                                            right,
                                        });
                                        let max = u64::MAX >> (64 - ty.bytes() * 8);
                                        let bound = if signed(t) {
                                            let negative = self.reg(Type::I8);
                                            self.function.insts.push(Inst::Compare {
                                                out: negative,
                                                ty,
                                                cond: Cond::LtSigned,
                                                left,
                                                right: Value::Bits(0),
                                            });
                                            self.choose(
                                                ty,
                                                negative,
                                                Value::Bits((max >> 1) + 1),
                                                Value::Bits(max >> 1),
                                            )
                                        } else {
                                            Value::Bits(if add { max } else { 0 })
                                        };
                                        let value = self.choose(ty, flag, bound, Value::Reg(out));
                                        self.write(dest, result, value)?;
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    ("black_box" | "likely" | "unlikely", [arg]) => {
                                        Some(Rvalue::Use(arg.clone()))
                                    }
                                    ("assume", [_]) if self.release => {
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    ("volatile_load" | "volatile_store", [ptr, ..]) => {
                                        let value = self.operand(ptr)?.0;
                                        let base = self.materialize(value, Type::I64);
                                        let addr = Addr {
                                            base: Base::Reg(base),
                                            index: None,
                                            offset: 0,
                                        };
                                        let inner = params[0].ty();
                                        if self.module.scalar_type(inner).is_none() {
                                            let load = intrinsic == "volatile_load";
                                            let storage = if load {
                                                dest
                                            } else {
                                                let slot = self.storage(inner)?;
                                                self.assign_to(
                                                    slot,
                                                    inner,
                                                    &Rvalue::Use(call.args[1].clone()),
                                                )?;
                                                slot
                                            };
                                            let size = self.layout(inner)?.size;
                                            let mut at = 0;
                                            while at < size {
                                                let width = (size - at).min(8).next_power_of_two();
                                                let width = if width > size - at {
                                                    width / 2
                                                } else {
                                                    width
                                                };
                                                let lane = tag_type(width)?;
                                                let ty = self.module.scalar(lane)?;
                                                let slot = self.offset(storage, at)?;
                                                let addr = Addr {
                                                    offset: at as i32,
                                                    ..addr
                                                };
                                                if load {
                                                    let out = self.reg(ty);
                                                    self.function.insts.push(Inst::Load {
                                                        out,
                                                        addr,
                                                        volatile: true,
                                                    });
                                                    self.write(slot, lane, Value::Reg(out))?;
                                                } else {
                                                    let value = Value::Reg(self.read(slot, lane)?);
                                                    self.function.insts.push(Inst::Store {
                                                        ty,
                                                        addr,
                                                        value,
                                                        volatile: true,
                                                    });
                                                }
                                                at += width;
                                            }
                                            return Ok(Terminator::Jump(
                                                call.next.ok_or("missing call successor")?,
                                            ));
                                        }
                                        let ty = self.module.scalar(inner)?;
                                        if intrinsic == "volatile_load" {
                                            let out = self.reg(ty);
                                            self.function.insts.push(Inst::Load {
                                                out,
                                                addr,
                                                volatile: true,
                                            });
                                            self.write(dest, result, Value::Reg(out))?;
                                        } else {
                                            let value = self.operand(&call.args[1])?.0;
                                            self.function.insts.push(Inst::Store {
                                                ty,
                                                addr,
                                                value,
                                                volatile: true,
                                            });
                                        }
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    ("raw_eq" | "compare_bytes", [a, b, ..]) => {
                                        let left = self.operand(a)?.0;
                                        let right = self.operand(b)?.0;
                                        let size = if intrinsic == "raw_eq" {
                                            Value::Bits(self.layout(params[0].ty())?.size)
                                        } else {
                                            self.operand(&call.args[2])?.0
                                        };
                                        let args = self.list(&[left, right, size]);
                                        let code = self.reg(Type::I32);
                                        let results = self.list(&[Value::Reg(code)]);
                                        let callee = Callee::Symbol(self.module.unit.symbol(
                                            "memcmp",
                                            Linkage::Global,
                                            SymbolKind::Function,
                                        ));
                                        let signature = self.function.signatures.len() as u32;
                                        let pointer = self.module.param(Ty::USIZE())?;
                                        let int = self.module.param(Ty::int(Int::I32))?;
                                        self.function.signatures.push(Signature {
                                            convention: Convention::C,
                                            params: vec![pointer; 3],
                                            results: vec![int],
                                            fixed: None,
                                        });
                                        self.function.insts.push(Inst::Call {
                                            callee,
                                            signature,
                                            args,
                                            results,
                                            unwind: None,
                                        });
                                        let out = if intrinsic == "raw_eq" {
                                            let out = self.reg(Type::I8);
                                            self.function.insts.push(Inst::Compare {
                                                out,
                                                ty: Type::I32,
                                                cond: Cond::Eq,
                                                left: Value::Reg(code),
                                                right: Value::Bits(0),
                                            });
                                            out
                                        } else {
                                            code
                                        };
                                        self.write(dest, result, Value::Reg(out))?;
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    ("catch_unwind", [action, data, _]) => {
                                        let (function, ty) = self.operand(action)?;
                                        let TyKind::FnPtr(signature) = *ty.kind() else {
                                            return Err("expected a panic boundary callback".into());
                                        };
                                        let sig = self.module.abi(signature, false)?;
                                        let signature = self.function.signatures.len() as u32;
                                        self.function.signatures.push(sig);
                                        let callee =
                                            Callee::Reg(self.materialize(function, Type::I64));
                                        let pointer = self.operand(data)?.0;
                                        let args = self.list(&[pointer]);
                                        self.function.insts.push(Inst::Call {
                                            callee,
                                            signature,
                                            args,
                                            results: List::default(),
                                            unwind: None,
                                        });
                                        Some(Rvalue::Use(Operand::Const(mir::Constant::scalar(
                                            result, 0,
                                        ))))
                                    }
                                    ("assert_inhabited" | "assert_zero_valid", []) => {
                                        if self.layout(params[0].ty())?.uninhabited
                                            || (intrinsic == "assert_zero_valid"
                                                && !self
                                                    .module
                                                    .program
                                                    .zero_valid(params[0].ty())
                                                    .map_err(|e| {
                                                        format!("zero initialization: {e:?}")
                                                    })?)
                                        {
                                            return Ok(Terminator::Trap);
                                        }
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    ("forget", [_]) => {
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    (
                                        "discriminant_value",
                                        [Operand::Move(p) | Operand::Copy(p)],
                                    ) => {
                                        if matches!(params[0].ty().kind(), TyKind::Adt(item,_) if matches!(self.module.program.solver.types.kind(*item),ItemKind::Enum(..)))
                                        {
                                            Some(Rvalue::Discriminant(p.clone().with(Part::Deref)))
                                        } else {
                                            Some(Rvalue::Use(Operand::Const(
                                                mir::Constant::scalar(result, 0),
                                            )))
                                        }
                                    }
                                    ("exact_div" | "unchecked_div" | "unchecked_rem", [a, b]) => {
                                        let op = if intrinsic == "unchecked_rem" {
                                            Op::Rem
                                        } else {
                                            Op::Div
                                        };
                                        Some(Rvalue::Binary(op, a.clone(), b.clone()))
                                    }
                                    ("unchecked_shl" | "unchecked_shr", [a, b]) => {
                                        let op = if intrinsic.ends_with("shl") {
                                            Op::Shl
                                        } else {
                                            Op::Shr
                                        };
                                        Some(Rvalue::Binary(op, a.clone(), b.clone()))
                                    }
                                    ("ptr_mask", [ptr, mask]) => {
                                        Some(Rvalue::Binary(Op::And, ptr.clone(), mask.clone()))
                                    }
                                    ("ptr_metadata", [ptr]) => {
                                        if !result.is_unit() {
                                            let [_, meta] = self.pair(ptr)?;
                                            self.write(dest, Ty::USIZE(), meta)?;
                                        }
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    (
                                        "read_via_copy",
                                        [Operand::Move(place) | Operand::Copy(place)],
                                    ) => Some(Rvalue::Use(Operand::Copy(
                                        place.clone().with(Part::Deref),
                                    ))),
                                    (
                                        "write_via_move",
                                        [Operand::Move(place) | Operand::Copy(place), value],
                                    ) => {
                                        self.assign(
                                            &place.clone().with(Part::Deref),
                                            &Rvalue::Use(value.clone()),
                                        )?;
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    (
                                        "copy" | "copy_nonoverlapping" | "write_bytes",
                                        [a, b, count],
                                    ) => {
                                        let a = self.operand(a)?.0;
                                        let b = self.operand(b)?.0;
                                        let count = self.operand(count)?.0;
                                        let size = self.layout(params[0].ty())?.size;
                                        let bytes = self.reg(Type::I64);
                                        self.function.insts.push(Inst::Binary {
                                            op: Binary::Mul,
                                            out: bytes,
                                            left: count,
                                            right: Value::Bits(size),
                                        });
                                        let pointer = self.module.param(Ty::USIZE())?;
                                        let (name, first, second, param) = match intrinsic {
                                            "write_bytes" => {
                                                let value = self.materialize(b, Type::I8);
                                                let out = self.reg(Type::I32);
                                                self.function.insts.push(Inst::Convert {
                                                    op: Convert::ZeroExtend,
                                                    out,
                                                    value,
                                                });
                                                (
                                                    "memset",
                                                    a,
                                                    Value::Reg(out),
                                                    self.module.param(Ty::U32())?,
                                                )
                                            }
                                            "copy" => ("memmove", b, a, pointer),
                                            _ => ("memcpy", b, a, pointer),
                                        };
                                        let callee = Callee::Symbol(self.module.unit.symbol(
                                            name,
                                            Linkage::Global,
                                            SymbolKind::Function,
                                        ));
                                        let signature = self.function.signatures.len() as u32;
                                        self.function.signatures.push(Signature {
                                            convention: Convention::C,
                                            params: vec![pointer, param, pointer],
                                            results: vec![pointer],
                                            fixed: None,
                                        });
                                        let args = self.list(&[first, second, Value::Reg(bytes)]);
                                        let unused = self.reg(Type::I64);
                                        let results = self.list(&[Value::Reg(unused)]);
                                        self.function.insts.push(Inst::Call {
                                            callee,
                                            signature,
                                            args,
                                            results,
                                            unwind: None,
                                        });
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    (
                                        "offset"
                                        | "slice_get_unchecked"
                                        | "arith_offset"
                                        | "ptr_offset_from"
                                        | "ptr_offset_from_unsigned",
                                        [base, delta],
                                    ) => {
                                        let (base, ptr) = if intrinsic == "slice_get_unchecked" {
                                            (self.pair(base)?[0], result)
                                        } else {
                                            self.operand(base)?
                                        };
                                        let (TyKind::Ptr(elem, _) | TyKind::Ref(_, elem, _)) =
                                            *ptr.kind()
                                        else {
                                            return Err("expected a raw pointer".into());
                                        };
                                        let stride = self.layout(elem)?.size;
                                        let (delta, delta_ty) = self.operand(delta)?;
                                        if self.module.scalar(delta_ty)? != Type::I64 {
                                            return Err("expected a pointer-sized offset".into());
                                        }
                                        let part = self.reg(Type::I64);
                                        let out = self.reg(Type::I64);
                                        if intrinsic.starts_with("ptr_offset_from") {
                                            if stride == 0 {
                                                return Err("zero-sized pointer difference".into());
                                            }
                                            self.function.insts.push(Inst::Binary {
                                                op: Binary::Sub,
                                                out: part,
                                                left: base,
                                                right: delta,
                                            });
                                            self.function.insts.push(Inst::Binary {
                                                op: Binary::DivSigned,
                                                out,
                                                left: Value::Reg(part),
                                                right: Value::Bits(stride),
                                            });
                                        } else {
                                            self.function.insts.push(Inst::Binary {
                                                op: Binary::Mul,
                                                out: part,
                                                left: delta,
                                                right: Value::Bits(stride),
                                            });
                                            self.function.insts.push(Inst::Binary {
                                                op: Binary::Add,
                                                out,
                                                left: base,
                                                right: Value::Reg(part),
                                            });
                                        }
                                        self.write(dest, result, Value::Reg(out))?;
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    ("aggregate_raw_ptr", [data, meta]) => {
                                        let pointer = self.operand(data)?.0;
                                        if self.module.wide(result) {
                                            self.write(dest, Ty::USIZE(), pointer)?;
                                            let ty = meta
                                                .ty(&self.module.program.solver, &self.body.vars)
                                                .ok_or("missing metadata type")?;
                                            let ty = self.concrete(ty);
                                            self.assign_to(
                                                self.offset(dest, 8)?,
                                                ty,
                                                &Rvalue::Use(meta.clone()),
                                            )?;
                                        } else {
                                            self.write(dest, result, pointer)?;
                                        }
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    ("transmute" | "transmute_unchecked", [arg]) => {
                                        Some(Rvalue::Cast(Cast::Transmute, arg.clone(), result))
                                    }
                                    ("size_of" | "align_of", []) => {
                                        let layout = self.layout(params[0].ty())?;
                                        let n = if intrinsic == "size_of" {
                                            layout.size
                                        } else {
                                            layout.align
                                        };
                                        Some(Rvalue::Use(Operand::Const(mir::Constant::scalar(
                                            result, n as u128,
                                        ))))
                                    }
                                    ("size_of_val" | "align_of_val", [ptr]) => {
                                        let ty = params[0].ty();
                                        let size = intrinsic == "size_of_val";
                                        let value = if self.module.program.is_sized(ty) {
                                            let layout = self.layout(ty)?;
                                            Value::Bits(if size {
                                                layout.size
                                            } else {
                                                layout.align
                                            })
                                        } else {
                                            let [_, meta] = self.pair(ptr)?;
                                            self.dynamic_layout(ty, meta, size)?
                                        };
                                        self.write(dest, result, value)?;
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    (
                                        "mul_with_overflow" | "add_with_overflow"
                                        | "sub_with_overflow",
                                        [a, b],
                                    ) => {
                                        let op = match intrinsic {
                                            "mul_with_overflow" => Op::Mul,
                                            "add_with_overflow" => Op::Add,
                                            _ => Op::Sub,
                                        };
                                        Some(Rvalue::Checked(op, a.clone(), b.clone()))
                                    }
                                    (
                                        "unchecked_add" | "wrapping_add" | "unchecked_sub"
                                        | "wrapping_sub" | "unchecked_mul" | "wrapping_mul",
                                        [a, b],
                                    ) => {
                                        let op = if intrinsic.ends_with("add") {
                                            Op::Add
                                        } else if intrinsic.ends_with("sub") {
                                            Op::Sub
                                        } else {
                                            Op::Mul
                                        };
                                        Some(Rvalue::Binary(op, a.clone(), b.clone()))
                                    }
                                    ("bswap" | "bitreverse", [arg]) if int128(result) => {
                                        let op = if intrinsic == "bswap" {
                                            Unary::SwapBytes
                                        } else {
                                            Unary::ReverseBits
                                        };
                                        let [lo, hi] = self.halves(arg)?;
                                        for (offset, part) in [(0, hi), (8, lo)] {
                                            let value = self.materialize(part, Type::I64);
                                            let out = self.reg(Type::I64);
                                            self.function.insts.push(Inst::Unary {
                                                op,
                                                out,
                                                value,
                                            });
                                            self.write(
                                                self.offset(dest, offset)?,
                                                Ty::USIZE(),
                                                Value::Reg(out),
                                            )?;
                                        }
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    (
                                        "ctpop" | "ctlz" | "cttz" | "ctlz_nonzero" | "cttz_nonzero"
                                        | "bswap" | "bitreverse",
                                        [arg],
                                    ) => {
                                        let (v, t) = self.operand(arg)?;
                                        let input = self.module.scalar(t)?;
                                        let value = self.materialize(v, input);
                                        let out = self.reg(input);
                                        let op = match intrinsic {
                                            "ctpop" => Unary::CountOnes,
                                            "ctlz" | "ctlz_nonzero" => Unary::LeadingZeros,
                                            "cttz" | "cttz_nonzero" => Unary::TrailingZeros,
                                            "bswap" => Unary::SwapBytes,
                                            _ => Unary::ReverseBits,
                                        };
                                        self.function.insts.push(Inst::Unary { op, out, value });
                                        let ty = self.module.scalar(result)?;
                                        let out = if ty == input {
                                            out
                                        } else {
                                            let op = if input.bytes() > ty.bytes() {
                                                Convert::Truncate
                                            } else {
                                                Convert::ZeroExtend
                                            };
                                            let converted = self.reg(ty);
                                            self.function.insts.push(Inst::Convert {
                                                op,
                                                out: converted,
                                                value: out,
                                            });
                                            converted
                                        };
                                        self.write(dest, result, Value::Reg(out))?;
                                        return Ok(Terminator::Jump(
                                            call.next.ok_or("missing call successor")?,
                                        ));
                                    }
                                    ("abort" | "abort_immediate" | "unreachable", []) => {
                                        return Ok(Terminator::Trap);
                                    }
                                    _ => None,
                                };
                                if let Some(value) = value {
                                    self.assign_to(dest, result, &value)?;
                                    return Ok(Terminator::Jump(
                                        call.next.ok_or("missing call successor")?,
                                    ));
                                }
                            }
                            if let [arg] = call.args.as_slice()
                                && matches!(
                                    path.as_str(),
                                    "core::slice::len"
                                        | "core::str::len"
                                        | "core::slice::as_ptr"
                                        | "core::str::as_ptr"
                                )
                            {
                                let [pointer, len] = self.pair(arg)?;
                                let (dest, ty) = self.place(&call.dest)?;
                                self.write(
                                    dest,
                                    ty,
                                    if path.ends_with("len") { len } else { pointer },
                                )?;
                                return Ok(Terminator::Jump(
                                    call.next.ok_or("missing call successor")?,
                                ));
                            }
                            let sig = self.module.signature(item, params).map_err(|e| {
                                format!("{}: {e}", self.module.program.solver.types.path_text(item))
                            })?;
                            tracked = sig.convention == Convention::Rust
                                && self
                                    .module
                                    .program
                                    .solver
                                    .types
                                    .has_attribute(item, "track_caller");
                            (sig, Callee::Symbol(self.module.symbol(item, params)?))
                        }
                        _ => {
                            return Err(format!(
                                "cannot resolve {} for {}",
                                self.module.program.solver.types.path_text(*item),
                                self.module
                                    .program
                                    .solver
                                    .types
                                    .show_args(params.list(), &[])
                            ));
                        }
                    }
                };
                let mut values = Vec::new();
                let mut copy_result = None;
                if sig
                    .params
                    .first()
                    .is_some_and(|p| p.pass == Pass::ResultAddress)
                {
                    if self.release
                        && sig.convention == Convention::Rust
                        && !call.dest.parts.is_empty()
                    {
                        let (Home::Mem(to), ty) = self.place(&call.dest)? else {
                            return Err("missing call result storage".into());
                        };
                        let Home::Mem(from) = self.storage(ty)? else {
                            unreachable!()
                        };
                        let out = self.reg(Type::I64);
                        self.function.insts.push(Inst::Address { out, addr: from });
                        values.push(Value::Reg(out));
                        copy_result = Some(Inst::CopyMemory {
                            to,
                            from,
                            size: self.layout(ty)?.size as u32,
                            align: 1,
                        });
                    } else {
                        values.push(self.address(&call.dest)?);
                    }
                }
                values.extend(receiver);
                let args = unpacked
                    .as_deref()
                    .unwrap_or_else(|| &call.args[usize::from(receiver.is_some())..]);
                for arg in args {
                    let ty = arg
                        .ty(&self.module.program.solver, &self.body.vars)
                        .ok_or("unknown argument type")?;
                    let ty = self.concrete(ty);
                    if sig.fixed.is_some() && values.len() >= sig.params.len() && !erased(ty) {
                        let register = self
                            .module
                            .register_type(ty, sig.convention)?
                            .unwrap_or(Ty::USIZE());
                        sig.params.push(self.module.param(register)?);
                    }
                    if self.module.wide(ty) && sig.convention == Convention::Rust {
                        values.extend(self.pair(arg)?);
                    } else if erased(ty) {
                        continue;
                    } else if self.module.scalar_type(ty).is_none()
                        && (sig.convention != Convention::Rust
                            || self.module.register_type(ty, sig.convention)?.is_some())
                    {
                        let storage = if sig.convention == Convention::Rust
                            && let Operand::Copy(place) | Operand::Move(place) = arg
                        {
                            self.place(place)?.0
                        } else {
                            let storage = self.storage(ty)?;
                            self.assign_to(storage, ty, &Rvalue::Use(arg.clone()))?;
                            storage
                        };
                        if self.module.integer_pair(ty, sig.convention) {
                            values.push(Value::Reg(self.read(storage, Ty::USIZE())?));
                            values.push(Value::Reg(
                                self.read(self.offset(storage, 8)?, Ty::USIZE())?,
                            ));
                        } else if let Some(register) =
                            self.module.register_type(ty, sig.convention)?
                        {
                            values.push(Value::Reg(self.read(storage, register)?));
                        } else {
                            let Home::Mem(addr) = storage else {
                                unreachable!()
                            };
                            let out = self.reg(Type::I64);
                            self.function.insts.push(Inst::Address { out, addr });
                            values.push(Value::Reg(out));
                        }
                    } else if self.module.scalar_type(ty).is_none() {
                        match arg {
                            Operand::Move(place) | Operand::Copy(place) => {
                                let arg = self.address(place)?;
                                values.push(arg);
                                if self.release
                                    && sig.convention == Convention::Rust
                                    && place.parts.is_empty()
                                    && let Value::Reg(r) = arg
                                {
                                    self.by_value.push(r);
                                }
                            }
                            Operand::Const(_) => {
                                let storage = self.storage(ty)?;
                                self.assign_to(storage, ty, &Rvalue::Use(arg.clone()))?;
                                let Home::Mem(addr) = storage else {
                                    unreachable!()
                                };
                                let out = self.reg(Type::I64);
                                self.function.insts.push(Inst::Address { out, addr });
                                values.push(Value::Reg(out));
                            }
                        }
                    } else {
                        values.push(self.operand(arg)?.0);
                    }
                }
                if tracked {
                    values.push(self.location(span)?);
                }
                let args = self.list(&values);
                let result = sig.results.first().map(|p| self.reg(p.ty));
                let second = sig.results.get(1).map(|p| self.reg(p.ty));
                let convention = sig.convention;
                let results = match (result, second) {
                    (Some(lo), Some(hi)) => self.list(&[Value::Reg(lo), Value::Reg(hi)]),
                    (Some(reg), None) => self.list(&[Value::Reg(reg)]),
                    _ => List::default(),
                };
                let signature = self.function.signatures.len() as u32;
                self.function.signatures.push(sig);
                self.function.insts.push(Inst::Call {
                    callee,
                    signature,
                    args,
                    results,
                    unwind: None,
                });
                if let Some(copy) = copy_result {
                    self.function.insts.push(copy);
                } else if let (Some(lo), Some(hi)) = (result, second) {
                    let (dest, ty) = self.place(&call.dest)?;
                    let (a, b, offset) = self
                        .module
                        .return_pair(ty, convention)
                        .ok_or("missing call result pair layout")?;
                    self.write(dest, a, Value::Reg(lo))?;
                    self.write(self.offset(dest, offset)?, b, Value::Reg(hi))?;
                } else if let Some(reg) = result {
                    let (dest, ty) = self.place(&call.dest)?;
                    let ty = self
                        .module
                        .register_type(ty, convention)?
                        .ok_or("missing result register")?;
                    self.write(dest, ty, Value::Reg(reg))?;
                }
                if let Some((ty, pointer)) = release {
                    let symbol = self.module.local(Source::Drop(ty), Args::empty());
                    let args = self.list(&[pointer]);
                    let signature = self.function.signatures.len() as u32;
                    self.function.signatures.push(drop_signature(false));
                    self.function.insts.push(Inst::Call {
                        callee: Callee::Symbol(symbol),
                        signature,
                        args,
                        results: List::default(),
                        unwind: None,
                    });
                }
                call.next.map_or(Terminator::Trap, Terminator::Jump)
            }
            _ => return Err(format!("unsupported control flow {end:?}")),
        })
    }
}
