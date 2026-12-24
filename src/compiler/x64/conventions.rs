use super::emit::{Scratch, compile};
use super::features::{CMPXCHG16B, SSE3};
use crate::compiler::low::harness::link_and_run;
use crate::compiler::low::random::Random;
use crate::compiler::low::*;
use crate::compiler::object::{Arch, Linkage, Os, RelocKind, SectionKind, SymbolId, SymbolKind};
use crate::compiler::unit::Unit;
use std::fmt::Write;

const ROOM: u32 = 64;
const RESULT: u32 = 31 * ROOM;

#[derive(Clone, Copy)]
struct Kind {
    name: &'static str,
    align: u32,
    fields: &'static [Type],
    signed: bool,
}

const fn kind(name: &'static str, align: u32, fields: &'static [Type]) -> Kind {
    Kind {
        name,
        align,
        fields,
        signed: name.as_bytes()[0] == b'i',
    }
}

const KINDS: [Kind; 29] = [
    kind("i8", 1, &[Type::I8]),
    kind("u8", 1, &[Type::I8]),
    kind("i16", 2, &[Type::I16]),
    kind("u16", 2, &[Type::I16]),
    kind("i32", 4, &[Type::I32]),
    kind("u32", 4, &[Type::I32]),
    kind("i64", 8, &[Type::I64]),
    kind("u64", 8, &[Type::I64]),
    kind("f32", 4, &[Type::F32]),
    kind("f64", 8, &[Type::F64]),
    kind("f32", 4, &[Type::F32]),
    kind("f64", 8, &[Type::F64]),
    kind("__m128", 16, &[Type::V128]),
    kind("i128", 16, &[Type::I64, Type::I64]),
    kind("Short", 2, &[Type::I16]),
    kind("Bytes", 1, &[Type::I8, Type::I8, Type::I8]),
    kind("Ints", 4, &[Type::I32, Type::I32]),
    kind("Singles", 4, &[Type::F32, Type::F32]),
    kind("Mixed", 4, &[Type::F32, Type::I32]),
    kind("Doubles", 8, &[Type::F64, Type::F64]),
    kind("IntDouble", 8, &[Type::I64, Type::F64]),
    kind("DoubleInt", 8, &[Type::F64, Type::I32]),
    kind("Three", 4, &[Type::F32, Type::F32, Type::F32]),
    kind("ThreeInts", 4, &[Type::I32, Type::I32, Type::I32]),
    kind("Longs", 8, &[Type::I64, Type::I64]),
    kind("Large", 8, &[Type::I64, Type::I64, Type::F64]),
    kind("LargeBytes", 4, &[Type::I32; 5]),
    kind("Aligned", 16, &[Type::I64, Type::I64, Type::I64, Type::I64]),
    kind("Odd", 2, &[Type::I16, Type::I16, Type::I16]),
];

enum Class {
    Pieces(Vec<Type>),
    Pointer,
    Stack,
}

impl Kind {
    fn is_struct(&self) -> bool {
        self.name.as_bytes()[0].is_ascii_uppercase()
    }

    fn places(&self) -> Vec<(u32, u32)> {
        let mut at = 0u32;
        let mut places = Vec::new();
        for field in self.fields {
            at = at.next_multiple_of(field.bytes().min(self.align));
            places.push((at, field.bytes()));
            at += field.bytes();
        }
        places
    }

    fn size(&self) -> u32 {
        let (at, bytes) = *self.places().last().unwrap();
        (at + bytes).next_multiple_of(self.align)
    }

    fn class(&self, convention: Convention, os: Os, result: bool) -> Class {
        let size = self.size();
        let windows = match convention {
            Convention::C => os == Os::Windows,
            Convention::Sysv64 => false,
            _ => true,
        };
        if self.fields.len() == 1 && !self.is_struct() {
            let direct = !windows || result || convention == Convention::Vectorcall;
            return if self.fields[0] == Type::V128 && !direct {
                Class::Pointer
            } else {
                Class::Pieces(self.fields.to_vec())
            };
        }
        if windows {
            return match size {
                1 => Class::Pieces(vec![Type::I8]),
                2 => Class::Pieces(vec![Type::I16]),
                4 => Class::Pieces(vec![Type::I32]),
                8 => Class::Pieces(vec![Type::I64]),
                _ if result && self.name == "i128" => Class::Pieces(vec![Type::V128]),
                _ => Class::Pointer,
            };
        }
        if size > 16 {
            return if result { Class::Pointer } else { Class::Stack };
        }
        let mut pieces = Vec::new();
        for half in 0..size.div_ceil(8) {
            let mut fields = self
                .fields
                .iter()
                .zip(self.places())
                .filter(|(_, place)| place.0 / 8 == half);
            let int = fields.any(|(field, _)| field.is_int());
            pieces.push(match (int, (size - half * 8).min(8)) {
                (true, 5..) => Type::I64,
                (true, 3..) => Type::I32,
                (true, _) => Type::I16,
                (false, 4) => Type::F32,
                (false, _) => Type::F64,
            });
        }
        Class::Pieces(pieces)
    }

    fn params(&self, class: &Class) -> Vec<Param> {
        let extend = match self.fields[0] {
            Type::I8 | Type::I16 if self.is_struct() => Extend::None,
            Type::I8 | Type::I16 if self.signed => Extend::Sign,
            Type::I8 | Type::I16 => Extend::Zero,
            _ => Extend::None,
        };
        let direct = |ty| Param {
            ty,
            pass: Pass::Direct,
            extend,
        };
        match class {
            Class::Pointer => vec![direct(Type::I64)],
            Class::Stack => vec![Param {
                pass: Pass::OnStack {
                    size: self.size(),
                    align: self.align,
                },
                ..direct(Type::I64)
            }],
            Class::Pieces(pieces) if pieces.len() == 2 => vec![
                Param {
                    pass: Pass::Group {
                        count: 2,
                        even: self.align == 16,
                    },
                    ..direct(pieces[0])
                },
                Param {
                    pass: Pass::Grouped,
                    ..direct(pieces[1])
                },
            ],
            Class::Pieces(pieces) => vec![direct(pieces[0])],
        }
    }
}

struct Case {
    convention: Convention,
    params: Vec<Kind>,
    result: Option<Kind>,
    fixed: Option<u32>,
}

struct Builder {
    function: Function,
}

impl Builder {
    fn new(signature: Signature) -> Builder {
        Builder {
            function: Function {
                signature: 0,
                features: Features::default(),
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
        }
    }

    fn reg(&mut self, ty: Type) -> Reg {
        self.function.regs.push(ty);
        self.function.regs.len() as Reg - 1
    }

    fn list(&mut self, regs: &[Reg]) -> List {
        let start = self.function.values.len() as u32;
        self.function
            .values
            .extend(regs.iter().map(|&reg| Value::Reg(reg)));
        List {
            start,
            len: regs.len() as u32,
        }
    }

    fn load(&mut self, ty: Type, base: Base, offset: u32) -> Reg {
        let out = self.reg(ty);
        self.function.insts.push(Inst::Load {
            out,
            addr: at(base, offset),
            volatile: false,
        });
        out
    }

    fn store(&mut self, reg: Reg, base: Base, offset: u32) {
        self.function.insts.push(Inst::Store {
            ty: self.function.regs[reg as usize],
            addr: at(base, offset),
            value: Value::Reg(reg),
            volatile: false,
        });
    }

    fn copy(&mut self, to: Addr, from: Addr, size: u32) {
        self.function.insts.push(Inst::CopyMemory {
            to,
            from,
            size,
            align: 1,
        });
    }

    fn address(&mut self, addr: Addr) -> Reg {
        let out = self.reg(Type::I64);
        self.function.insts.push(Inst::Address { out, addr });
        out
    }

    fn finish(mut self, end: Terminator) -> Function {
        self.function.blocks.push(Block {
            insts: 0..self.function.insts.len() as u32,
            terminator: end,
            pad: None,
            cold: false,
        });
        self.function.check().unwrap();
        self.function
    }
}

fn at(base: Base, offset: u32) -> Addr {
    Addr {
        base,
        index: None,
        offset: offset as i32,
    }
}

impl Case {
    fn random(random: &mut Random, os: Os, variadic: bool) -> Case {
        let mut conventions = vec![Convention::C, Convention::Win64, Convention::Sysv64];
        if os == Os::Windows {
            conventions.push(Convention::Vectorcall);
        }
        let most = if random.chance(20) { 24 } else { 8 };
        let count = random.below(most);
        let convention = random.pick(&conventions);
        let mut params: Vec<Kind> = (0..count).map(|_| random.pick(&KINDS)).collect();
        if convention == Convention::Vectorcall {
            for param in params.iter_mut().skip(5).filter(|it| it.name == "__m128") {
                *param = KINDS[8];
            }
        }
        let mut fixed = None;
        if variadic {
            params.insert(0, KINDS[6]);
            let named = 1 + random.below(params.len() as u32);
            for param in &mut params[named as usize..] {
                *param = random.pick(&[KINDS[4], KINDS[5], KINDS[6], KINDS[7], KINDS[9]]);
            }
            fixed = Some(named);
        }
        Case {
            convention: if variadic { Convention::C } else { convention },
            params,
            result: random.chance(80).then(|| random.pick(&KINDS)),
            fixed,
        }
    }

    fn signature(&self, os: Os) -> Signature {
        let mut params = Vec::new();
        let mut results = Vec::new();
        if let Some(kind) = &self.result {
            match kind.class(self.convention, os, true) {
                Class::Pointer => params.push(Param {
                    ty: Type::I64,
                    pass: Pass::ResultAddress,
                    extend: Extend::None,
                }),
                class => {
                    results = kind.params(&class);
                    results.iter_mut().for_each(|it| it.pass = Pass::Direct);
                }
            }
        }
        let hidden = params.len() as u32;
        let mut fixed = None;
        for (at, kind) in self.params.iter().enumerate() {
            if self.fixed == Some(at as u32) {
                fixed = Some(params.len() as u32);
            }
            params.extend(kind.params(&kind.class(self.convention, os, false)));
        }
        if self.fixed.is_some() {
            fixed = fixed.or(Some(params.len() as u32)).map(|it| it.max(hidden));
        }
        Signature {
            convention: self.convention,
            params,
            results,
            fixed,
        }
    }

    fn callee(&self, os: Os, input: SymbolId, seen: SymbolId) -> Function {
        let [input, seen] = [Base::Symbol(input), Base::Symbol(seen)];
        let signature = self.signature(os);
        let mut builder = Builder::new(signature.clone());
        for param in &signature.params {
            let reg = builder.reg(param.ty);
            builder.function.params.push(reg);
        }
        let mut next = signature
            .params
            .iter()
            .any(|it| it.pass == Pass::ResultAddress) as Reg;
        for (index, kind) in self.params.iter().enumerate() {
            let to = index as u32 * ROOM;
            match kind.class(self.convention, os, false) {
                Class::Pieces(pieces) => {
                    for half in 0..pieces.len() as u32 {
                        builder.store(next, seen, to + half * 8);
                        next += 1;
                    }
                }
                _ => {
                    builder.copy(at(seen, to), at(Base::Reg(next), 0), kind.size());
                    next += 1;
                }
            }
        }
        let mut results = Vec::new();
        if let Some(kind) = &self.result {
            match kind.class(self.convention, os, true) {
                Class::Pieces(pieces) => {
                    for (half, ty) in pieces.into_iter().enumerate() {
                        results.push(builder.load(ty, input, RESULT + half as u32 * 8));
                    }
                }
                _ => builder.copy(at(Base::Reg(0), 0), at(input, RESULT), kind.size()),
            }
        }
        let list = builder.list(&results);
        builder.finish(Terminator::Return(list))
    }

    fn caller(&self, os: Os, input: SymbolId, seen: SymbolId, callee: (Callee, u32)) -> Function {
        let [input, seen] = [Base::Symbol(input), Base::Symbol(seen)];
        let signature = self.signature(os);
        let mut builder = Builder::new(Signature {
            convention: Convention::C,
            params: Vec::new(),
            results: Vec::new(),
            fixed: None,
        });
        let mut args = Vec::new();
        if let Some(kind) = &self.result
            && let Class::Pointer = kind.class(self.convention, os, true)
        {
            args.push(builder.address(at(seen, RESULT)));
        }
        for (index, kind) in self.params.iter().enumerate() {
            let from = index as u32 * ROOM;
            match kind.class(self.convention, os, false) {
                Class::Pieces(pieces) => {
                    for (half, ty) in pieces.into_iter().enumerate() {
                        args.push(builder.load(ty, input, from + half as u32 * 8));
                    }
                }
                Class::Stack => args.push(builder.address(at(input, from))),
                Class::Pointer => {
                    let slot = Base::Slot(builder.function.slots.len() as SlotId);
                    builder.function.slots.push(Slot {
                        size: kind.size(),
                        align: kind.align,
                    });
                    builder.copy(at(slot, 0), at(input, from), kind.size());
                    args.push(builder.address(at(slot, 0)));
                }
            }
        }
        let results: Vec<Reg> = signature
            .results
            .iter()
            .map(|it| builder.reg(it.ty))
            .collect();
        builder.function.signatures.push(signature);
        let callee = match callee {
            (Callee::Reg(table), index) => {
                Callee::Reg(builder.load(Type::I64, Base::Symbol(table), index * 8))
            }
            (callee, _) => callee,
        };
        let args = builder.list(&args);
        let list = builder.list(&results);
        builder.function.insts.push(Inst::Call {
            callee,
            signature: 1,
            args,
            results: list,
            unwind: None,
        });
        for (half, &reg) in results.iter().enumerate() {
            builder.store(reg, seen, RESULT + half as u32 * 8);
        }
        builder.finish(Terminator::Return(List::default()))
    }

    fn driver(&self, index: usize, source: &mut String) {
        let name = match self.convention {
            Convention::Win64 => "win64",
            Convention::Sysv64 => "sysv64",
            Convention::Vectorcall => "vectorcall",
            _ => "C",
        };
        let result = self.result.map_or("()", |it| it.name);
        let named = self.fixed.unwrap_or(self.params.len() as u32) as usize;
        let mut params = String::new();
        let mut body = String::new();
        let mut args = String::new();
        let mut inputs = String::new();
        let mut checks = String::new();
        for (at, kind) in self.params.iter().enumerate() {
            if at < named {
                write!(params, "a{at}: {}, ", kind.name).unwrap();
            } else {
                writeln!(body, "let a{at} = rest.next_arg::<{}>();", kind.name).unwrap();
            }
            write!(args, "take::<{}>({at}), ", kind.name).unwrap();
        }
        if self.fixed.is_some() {
            params += "mut rest: ...";
        }
        let slots = self.params.iter().enumerate();
        for (at, kind) in slots.chain(self.result.iter().map(|it| (31, it))) {
            let simple = kind.fields.len() == 1 && kind.fields[0].is_int() && !kind.is_struct();
            if simple {
                writeln!(inputs, "widen({at}, take::<{}>({at}) as i64);", kind.name).unwrap();
            }
            if at < 31 {
                let cast = if simple { " as i64" } else { "" };
                writeln!(body, "put({at}, a{at}{cast});").unwrap();
            }
            for (field, bytes) in kind.places() {
                let wide = if simple { 8 } else { bytes };
                let [ours, theirs] = if at == 31 {
                    [wide, bytes]
                } else {
                    [bytes, wide]
                };
                let offset = at as u32 * ROOM + field;
                write!(checks, "({offset}, {ours}, {theirs}), ").unwrap();
            }
        }
        let simple = self
            .result
            .is_some_and(|it| it.fields.len() == 1 && it.fields[0].is_int() && !it.is_struct());
        let cast = if simple { " as i64" } else { "" };
        let call = if self.fixed.is_some() {
            String::new()
        } else {
            let types: String = self
                .params
                .iter()
                .map(|it| format!("{}, ", it.name))
                .collect();
            format!(
                "let call: unsafe extern \"{name}\" fn({types}) -> {result} = \
                 std::mem::transmute(rushc_ours[{index}]);\n\
                 put(31, call({args}){cast});\ncompare({index}, 0, checks);\n"
            )
        };
        let export = if self.convention == Convention::Vectorcall {
            ""
        } else {
            "#[unsafe(no_mangle)] "
        };
        writeln!(
            source,
            "{export}unsafe extern \"{name}\" fn theirs{index}({params}) -> {result} {{\n{body}take(31)\n}}\n\
             unsafe fn check{index}() {{\nlet checks = &[{checks}];\nfill({index});\n{inputs}{call}\
             clear();\nrushc_calls[{index}]();\ncompare({index}, 1, checks);\n}}"
        )
        .unwrap();
    }
}

fn conventions(os: Os, merged: bool) {
    const COUNT: usize = 1200;
    let target = Target {
        arch: Arch::X64,
        os,
        features: Features(CMPXCHG16B.0 | SSE3.0),
        shared: false,
    };
    let mut unit = Unit::new(target);
    if merged {
        unit.merge_sections();
    }
    let input = unit.symbol("INPUT", Linkage::Global, SymbolKind::Data);
    let seen = unit.symbol("SEEN", Linkage::Global, SymbolKind::Data);
    let theirs = unit.symbol("THEIRS", Linkage::Global, SymbolKind::Data);
    let mut random = Random(if merged { 77 } else { 5 });
    let mut scratch = Scratch::default();
    let mut source = include_str!("conventions.txt").to_string();
    let mut tables = [Vec::new(), Vec::new()];
    let mut cases = Vec::new();
    for index in 0..COUNT {
        let case = Case::random(&mut random, os, index % 6 == 5);
        case.driver(index, &mut source);
        let direct = case.convention != Convention::Vectorcall;
        let prefix = if index % 3 == 1 && os == Os::Windows {
            "__imp_"
        } else {
            ""
        };
        let callee = if direct && index % 3 < 2 {
            let name = format!("{prefix}theirs{index}");
            let symbol = unit.symbol(&name, Linkage::Global, SymbolKind::Function);
            if index % 3 == 1 {
                Callee::Import(symbol)
            } else {
                Callee::Symbol(symbol)
            }
        } else {
            Callee::Reg(theirs)
        };
        let functions = [
            case.callee(os, input, seen),
            case.caller(os, input, seen, (callee, index as u32)),
        ];
        for ((table, function), way) in tables.iter_mut().zip(functions).zip(["ours", "calls"]) {
            let compiled = compile(&function, &target, &mut scratch)
                .unwrap_or_else(|error| panic!("{index}: {error}\n{function}"));
            let symbol = unit.symbol(
                &format!("{way}{index}"),
                Linkage::Local,
                SymbolKind::Function,
            );
            unit.function(symbol, compiled, None);
            table.push(Reference {
                at: index as u32 * 8,
                kind: RelocKind::Absolute64,
                to: Referent::Symbol(symbol),
                addend: 0,
            });
        }
        cases.push(case);
    }
    for (name, table) in ["rushc_ours", "rushc_calls"].into_iter().zip(&tables) {
        let symbol = unit.symbol(name, Linkage::Global, SymbolKind::Data);
        unit.data(
            symbol,
            SectionKind::Data,
            8,
            vec![0; COUNT * 8],
            table,
            None,
        );
    }
    source += "static CHECKS: [unsafe fn(); COUNT] = [";
    let theirs: String = (0..COUNT)
        .map(|it| format!("theirs{it} as *const (), "))
        .collect();
    let checks: String = (0..COUNT).map(|it| format!("check{it}, ")).collect();
    source = source.replace("COUNT", &COUNT.to_string());
    write!(
        source,
        "{checks}];\n#[unsafe(no_mangle)] static THEIRS: Table = Table([{theirs}]);\n"
    )
    .unwrap();
    let name = format!(
        "{os:?}-conventions-{}",
        if merged { "merged" } else { "split" }
    );
    let output = link_and_run(&name, &unit.finish(), false, &source);
    let output = String::from_utf8(output).unwrap();
    let mut wrong = 0;
    for line in output.lines().filter(|it| *it != "done") {
        wrong += 1;
        if wrong <= 6 {
            let index: usize = line.split(' ').next().unwrap().parse().unwrap();
            let case = &cases[index];
            let params: Vec<_> = case.params.iter().map(|it| it.name).collect();
            println!(
                "{line}: {:?} {params:?} {:?} {:?}",
                case.convention,
                case.fixed,
                case.result.map(|it| it.name)
            );
        }
    }
    println!("{name}: {COUNT} signatures, {wrong} wrong");
    assert!(output.ends_with("done") && wrong == 0);
}

#[test]
#[ignore]
fn windows_conventions() {
    conventions(Os::Windows, false);
    conventions(Os::Windows, true);
}

#[test]
#[ignore]
fn linux_conventions() {
    conventions(Os::Linux, false);
    conventions(Os::Linux, true);
}
