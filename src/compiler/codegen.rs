use super::ast::ItemKind;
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
use super::resolve::{ItemId, unquote};
use super::solve::Found;
use super::ty::{Abi, Args, Float, FnItem, Map, Ty, TyKind, strip, subst};
use super::unit::Unit;
use super::x64::emit;

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Copy)]
enum Home {
    Reg(Reg),
    Mem(Addr),
    Empty,
}

struct Module<'a, 's> {
    program: &'a mut Program<'s>,
    unit: Unit,
    symbols: Map<(ItemId, Args), SymbolId>,
    pending: Vec<(ItemId, Args)>,
    literals: u32,
    entry: Option<ItemId>,
}

struct Lower<'a, 'b, 's> {
    module: &'a mut Module<'b, 's>,
    body: &'a mir::Body,
    args: Args,
    locals: Vec<(Home, Ty)>,
    function: Function,
}

fn signed(ty: Ty) -> bool {
    matches!(ty.kind(), TyKind::Int(int) if int.signed())
}

fn slice(ty: Ty) -> bool {
    matches!(ty.kind(), TyKind::Ref(_, inner, _) | TyKind::Ptr(inner, _) if matches!(inner.kind(), TyKind::Str | TyKind::Slice(_)))
}

impl Module<'_, '_> {
    fn scalar(&mut self, ty: Ty) -> Result<Type> {
        match ty.kind() {
            TyKind::Bool => Ok(Type::I8),
            TyKind::Char => Ok(Type::I32),
            TyKind::Int(int) if int.bits() <= 64 => Ok(match int.bits() {
                8 => Type::I8,
                16 => Type::I16,
                32 => Type::I32,
                _ => Type::I64,
            }),
            TyKind::Float(Float::F32) => Ok(Type::F32),
            TyKind::Float(Float::F64) => Ok(Type::F64),
            TyKind::Ptr(inner, _) | TyKind::Ref(_, inner, _) if self.program.is_sized(*inner) => {
                Ok(Type::I64)
            }
            TyKind::FnPtr(_) => Ok(Type::I64),
            _ => Err(format!(
                "unsupported native scalar {}",
                self.program.solver.types.show(ty, &[])
            )),
        }
    }

    fn signature(&mut self, item: ItemId, args: Args) -> Result<Signature> {
        let sig = self.program.solver.fn_item_sig(FnItem::Fn(item), args);
        let sig = self.program.normal(sig);
        if sig.variadic {
            return Err("variadic calls are unsupported".into());
        }
        let convention = match sig.abi {
            Abi::Rust if self.entry != Some(item) => Convention::Rust,
            Abi::Rust | Abi::C { unwind: false } | Abi::System { unwind: false } => Convention::C,
            Abi::Win64 { unwind: false } => Convention::Win64,
            Abi::Sysv64 { unwind: false } => Convention::Sysv64,
            _ => return Err(format!("unsupported native ABI {:?}", sig.abi)),
        };
        let entry = self.entry == Some(item);
        let mut param = |ty: Ty| -> Result<Param> {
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
        };
        let mut params = Vec::new();
        for ty in sig.inputs() {
            if slice(ty) && convention == Convention::Rust {
                params.extend([param(Ty::USIZE())?; 2]);
            } else if !ty.is_unit() {
                params.push(param(ty)?);
            }
        }
        let output = sig.output();
        let results = if entry && output.is_unit() {
            vec![Param {
                ty: Type::I32,
                pass: Pass::Direct,
                extend: Extend::None,
            }]
        } else if output.is_unit() || output.is_never() {
            vec![]
        } else {
            vec![param(output)?]
        };
        Ok(Signature {
            convention,
            params,
            results,
            fixed: None,
        })
    }

    fn symbol(&mut self, item: ItemId, args: Args) -> Result<SymbolId> {
        if let Some(id) = self.symbols.get(&(item, args)) {
            return Ok(*id);
        }
        let types = &self.program.solver.types;
        let ItemKind::Fn(f) = types.kind(item) else {
            return Err("expected a function".into());
        };
        let external = f.body.is_none();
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
            format!("rushc_{}_{}", item, self.symbols.len())
        };
        if external
            && !matches!(
                types.parent(item).map(|p| types.kind(p)),
                Some(ItemKind::Extern(..))
            )
        {
            return Err(format!("missing function body for {name}"));
        }
        let symbol = self.unit.symbol(
            &name,
            if export {
                Linkage::Global
            } else {
                Linkage::Local
            },
            SymbolKind::Function,
        );
        self.symbols.insert((item, args), symbol);
        if !external {
            self.pending.push((item, args));
        }
        Ok(symbol)
    }
}

pub fn generate(program: &mut Program<'_>, target: low::Target, link: bool) -> Result<Vec<u8>> {
    let root = program.solver.types.session.crates[program.krate as usize].root;
    let mut module = Module {
        program,
        unit: Unit::new(target),
        symbols: Map::default(),
        pending: Vec::new(),
        literals: 0,
        entry: None,
    };
    let count = module.program.solver.types.session.items.len() as ItemId;
    for item in 0..count {
        let types = &module.program.solver.types;
        if types.crate_of(item) != module.program.krate {
            continue;
        }
        let data = &types.session.items[item as usize];
        if matches!(
            &data.item.kind,
            ItemKind::Const { value: Some(_), .. } | ItemKind::Static { value: Some(_), .. }
        ) {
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
    if module.pending.is_empty() {
        return Err(
            "no main or exported functions, add #[unsafe(no_mangle)] to an entry point".into(),
        );
    }
    let mut scratch = emit::Scratch::default();
    while let Some((item, args)) = module.pending.pop() {
        let name = module.program.solver.types.path_text(item);
        let body = module.program.ready(Source::Item(item));
        diagnostics(module.program.solver.types.session)?;
        let body = body.ok_or_else(|| format!("cannot build {name}"))?;
        let signature = module
            .signature(item, args)
            .map_err(|e| format!("{name}: {e}"))?;
        let output = body.vars[0].ty;
        if module.entry == Some(item)
            && (body.args != 0
                || !(output.is_unit()
                    || output.is_never()
                    || output == Ty::int(super::ty::Int::I32)))
        {
            return Err("native main must take no parameters and return () or i32".into());
        }
        let symbol = module.symbols[&(item, args)];
        let mut lower = Lower {
            module: &mut module,
            body: &body,
            args,
            locals: Vec::new(),
            function: Function {
                signature: 0,
                features: low::Features::default(),
                params: Vec::new(),
                regs: Vec::new(),
                slots: Vec::new(),
                blocks: Vec::new(),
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
        lower.build().map_err(|e| format!("{name}: {e}"))?;
        let function = lower.function;
        diagnostics(module.program.solver.types.session)?;
        function.check().map_err(|e| format!("{name}: {e}"))?;
        let compiled =
            emit::compile(&function, &target, &mut scratch).map_err(|e| format!("{name}: {e}"))?;
        module.unit.function(symbol, compiled, None);
    }
    object::write(&module.unit.finish())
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

    fn build(&mut self) -> Result<()> {
        let body = self.body;
        let mut borrowed = vec![false; body.vars.len()];
        for block in &body.blocks {
            for (stmt, _) in &block.stmts {
                if let Stmt::Assign(_, Rvalue::Ref(_, p) | Rvalue::Raw(_, p)) = stmt
                    && !p.parts.contains(&Part::Deref)
                {
                    borrowed[p.var as usize] = true;
                }
            }
        }
        for (i, var) in body.vars.iter().enumerate() {
            let ty = self.concrete(var.ty);
            let scalar = self.module.scalar(ty).ok();
            let param = i > 0 && i <= body.args as usize;
            let home = if ty.is_unit() || ty.is_never() || matches!(ty.kind(), TyKind::FnDef(..)) {
                Home::Empty
            } else if let Some(machine) = scalar
                && !borrowed[i]
            {
                Home::Reg(self.reg(machine))
            } else {
                let layout = self.layout(ty)?;
                if !layout.sized || layout.size > i32::MAX as u64 || layout.align > u32::MAX as u64
                {
                    return Err("unsupported stack local layout".into());
                }
                let slot = self.function.slots.len() as u32;
                self.function.slots.push(low::Slot {
                    size: layout.size.max(1) as u32,
                    align: layout.align as u32,
                });
                Home::Mem(Addr {
                    base: Base::Slot(slot),
                    index: None,
                    offset: 0,
                })
            };
            if param && slice(ty) {
                for offset in [0, 8] {
                    let reg = self.reg(Type::I64);
                    self.function.params.push(reg);
                    self.write(self.offset(home, offset)?, Ty::USIZE(), Value::Reg(reg))?;
                }
            } else if param && !ty.is_unit() {
                let reg = match home {
                    Home::Reg(r) => r,
                    _ => {
                        let reg = self.reg(scalar.ok_or("unsupported parameter type")?);
                        self.write(home, ty, Value::Reg(reg))?;
                        reg
                    }
                };
                self.function.params.push(reg);
            }
            self.locals.push((home, ty));
        }
        let mut start = 0;
        for block in &body.blocks {
            let terminator = if block.cleanup {
                Terminator::Trap
            } else {
                for (stmt, span) in &block.stmts {
                    if let Stmt::Assign(place, value) = stmt {
                        self.assign(place, value).map_err(|e| {
                            format!(
                                "{}: {e}",
                                self.module.program.solver.types.session.location(span.at)
                            )
                        })?;
                    }
                }
                self.end(&block.end).map_err(|e| {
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
        Ok(())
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
        for part in &p.parts {
            let next = part
                .after(&self.module.program.solver, ty)
                .ok_or("unsupported place projection")?;
            let next = self.concrete(next);
            home = match *part {
                Part::Deref => {
                    let reg = self.read(home, if slice(ty) { Ty::USIZE() } else { ty })?;
                    Home::Mem(Addr {
                        base: Base::Reg(reg),
                        index: None,
                        offset: 0,
                    })
                }
                Part::Field(index, _) => {
                    let layout = self.layout(ty)?;
                    self.offset(home, layout.offset(index))?
                }
                Part::At { offset, from_end } => {
                    let size = self.layout(next)?.size;
                    let amount = offset.checked_mul(size).ok_or("array offset too large")?;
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
                _ => return Err(format!("unsupported projection {part:?}")),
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
                let (home, ty) = self.place(place)?;
                if !slice(ty) {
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
            _ => Err("expected a slice or string literal".into()),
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
                    Literal::Const(k) => self
                        .module
                        .program
                        .bits(subst(*k, &self.args))
                        .map_err(|e| format!("constant: {e:?}"))?,
                    Literal::Body(source, args) => self
                        .module
                        .program
                        .evaluate(*source, subst(*args, &self.args))
                        .map_err(|e| format!("constant: {e:?}"))?
                        .as_bits()
                        .ok_or("unsupported constant")?,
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

    fn materialize(&mut self, value: Value, machine: Type) -> Reg {
        if let Value::Reg(reg) = value {
            return reg;
        }
        let out = self.reg(machine);
        self.function.insts.push(Inst::Copy { out, value });
        out
    }

    fn assign(&mut self, place: &Place, value: &Rvalue) -> Result<()> {
        let (dest, ty) = self.place(place)?;
        if matches!(dest, Home::Empty) {
            return Ok(());
        }
        if slice(ty) {
            let [pointer, len] = match value {
                Rvalue::Use(operand) => self.pair(operand)?,
                Rvalue::Cast(Cast::Unsize, operand, _) => {
                    let (pointer, from) = self.operand(operand)?;
                    let (TyKind::Ref(_, inner, _) | TyKind::Ptr(inner, _)) = from.kind() else {
                        return Err("expected an array pointer".into());
                    };
                    let TyKind::Array(_, count) = inner.kind() else {
                        return Err("expected an array".into());
                    };
                    let len = self
                        .module
                        .program
                        .bits(*count)
                        .map_err(|e| format!("array length: {e:?}"))?;
                    [pointer, Value::Bits(len as u64)]
                }
                Rvalue::Ref(_, p) | Rvalue::Raw(_, p) if matches!(&p.parts[..], [Part::Deref]) => {
                    self.pair(&Operand::Copy(Place::var(p.var)))?
                }
                _ => return Err("unsupported slice expression".into()),
            };
            self.write(dest, Ty::USIZE(), pointer)?;
            return self.write(self.offset(dest, 8)?, Ty::USIZE(), len);
        }
        if let Rvalue::Unary(OneOp::Metadata, operand) = value {
            let [_, len] = self.pair(operand)?;
            return self.write(dest, ty, len);
        }
        match value {
            Rvalue::Make(shape, fields) => {
                match shape {
                    Shape::Tuple | Shape::Array(_) => {}
                    Shape::Adt(id, 0, _, None)
                        if matches!(
                            self.module.program.solver.types.kind(*id),
                            ItemKind::Struct(..)
                        ) => {}
                    _ => return Err(format!("unsupported aggregate {shape:?}")),
                }
                let layout = self.layout(ty)?;
                let values = fields
                    .iter()
                    .map(|arg| self.operand(arg))
                    .collect::<Result<Vec<_>>>()?;
                for (i, (value, field)) in values.into_iter().enumerate() {
                    self.write(self.offset(dest, layout.offset(i as u32))?, field, value)?;
                }
                return Ok(());
            }
            Rvalue::Repeat(operand, count) => {
                let count = self
                    .module
                    .program
                    .bits(subst(*count, &self.args))
                    .map_err(|e| format!("array length: {e:?}"))?;
                let (value, elem) = self.operand(operand)?;
                let Home::Mem(to) = dest else {
                    return Err("expected array destination".into());
                };
                let layout = self.layout(ty)?;
                if let Value::Bits(byte) = value
                    && (byte == 0 || self.module.scalar(elem)? == Type::I8)
                {
                    self.function.insts.push(Inst::FillMemory {
                        to,
                        byte: byte as u8,
                        size: layout.size as u32,
                        align: 1,
                    });
                } else {
                    for i in 0..count as u32 {
                        self.write(self.offset(dest, layout.offset(i))?, elem, value)?;
                    }
                }
                return Ok(());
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
                if self.module.scalar(ty).is_err() =>
            {
                let (source, _) = self.place(from)?;
                let (Home::Mem(to), Home::Mem(from)) = (dest, source) else {
                    return Err("expected aggregate storage".into());
                };
                let size = self.layout(ty)?.size as u32;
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
        let out = self.reg(machine);
        let inst = match value {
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
                        Op::Rem if float => return Err("floating remainder is unsupported".into()),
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

    fn end(&mut self, end: &End) -> Result<Terminator> {
        Ok(match end {
            End::Return => {
                let (home, ty) = self.locals[0];
                let results = if self.function.signatures[0].results.is_empty() {
                    List::default()
                } else {
                    let value = if ty.is_unit() {
                        Value::Bits(0)
                    } else {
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
            End::Call(call) => {
                let ty = call
                    .func
                    .ty(&self.module.program.solver, &self.body.vars)
                    .ok_or("unknown callee type")?;
                let ty = self.concrete(ty);
                let TyKind::FnDef(FnItem::Fn(item), params) = ty.kind() else {
                    return Err("expected a direct function call".into());
                };
                let Found::Item(item, params) =
                    self.module.program.solver.find_member(*item, *params)
                else {
                    return Err("cannot resolve the called method".into());
                };
                if self.module.program.solver.types.lang("panic") == Some(item) {
                    return Ok(Terminator::Trap);
                }
                if let [arg] = call.args.as_slice() {
                    let path = self.module.program.solver.types.path_text(item);
                    if matches!(
                        path.as_str(),
                        "core::slice::len"
                            | "core::str::len"
                            | "core::slice::as_ptr"
                            | "core::str::as_ptr"
                    ) {
                        let [pointer, len] = self.pair(arg)?;
                        let (dest, ty) = self.place(&call.dest)?;
                        self.write(dest, ty, if path.ends_with("len") { len } else { pointer })?;
                        return Ok(Terminator::Jump(call.next.ok_or("missing call successor")?));
                    }
                }
                let sig = self.module.signature(item, params)?;
                let callee = Callee::Symbol(self.module.symbol(item, params)?);
                let mut values = Vec::new();
                for arg in &call.args {
                    let ty = arg
                        .ty(&self.module.program.solver, &self.body.vars)
                        .ok_or("unknown argument type")?;
                    let ty = self.concrete(ty);
                    if slice(ty) {
                        values.extend(self.pair(arg)?);
                    } else if !ty.is_unit() {
                        values.push(self.operand(arg)?.0);
                    }
                }
                let args = self.list(&values);
                let result = sig.results.first().map(|p| self.reg(p.ty));
                let results = result.map_or(List::default(), |reg| self.list(&[Value::Reg(reg)]));
                let signature = self.function.signatures.len() as u32;
                self.function.signatures.push(sig);
                self.function.insts.push(Inst::Call {
                    callee,
                    signature,
                    args,
                    results,
                    unwind: None,
                });
                if let Some(reg) = result {
                    let (dest, ty) = self.place(&call.dest)?;
                    self.write(dest, ty, Value::Reg(reg))?;
                }
                call.next.map_or(Terminator::Trap, Terminator::Jump)
            }
            _ => return Err(format!("unsupported control flow {end:?}")),
        })
    }
}
