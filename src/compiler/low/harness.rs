use super::interpret::{EXTERNALS, Machine};
use super::random::{BLOB_SIZE, Options, Random, program};
use super::*;
use crate::compiler::object::tests::{llvm_tool, run, save};
use crate::compiler::object::{Linkage, Object, RelocKind, SectionKind, SymbolKind};
use crate::compiler::unit::Unit;
use std::path::Path;
use std::process::Command;

pub type Compile<'a> = &'a mut dyn FnMut(&Function) -> Result<Compiled, String>;

const RECORD: usize = BLOB_SIZE as usize + 8;

pub fn link_and_run(name: &str, object: &Object, shared: bool, driver: &str) -> Vec<u8> {
    let path = save(&format!("{name}.o"), object);
    let folder = path.parent().unwrap();
    let source = path.with_extension("rs");
    let output = path.with_extension("out");
    std::fs::write(&source, driver).unwrap();
    let _ = std::fs::remove_file(&output);
    if object.os == Os::Windows {
        let program = path.with_extension("exe");
        run(Command::new(std::env::var_os("RUSHC_RUSTC").unwrap())
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["-O", "-Adead_code", "--crate-name", "driver", "-o"])
            .arg(&program)
            .arg(&source)
            .arg(format!("-Clink-arg={}", path.display())));
        let status = Command::new(&program).arg(&output).output().unwrap();
        if !status.status.success() {
            println!(
                "{name}: {} {}",
                status.status,
                String::from_utf8_lossy(&status.stderr)
            );
        }
    } else {
        let (first, link) = if shared {
            (
                format!("gcc -shared -Wl,-z,defs -nostdlib -o lib{name}.so {name}.o -lc -lm"),
                format!("-Clink-arg=lib{name}.so -Clink-arg=-Wl,-rpath,."),
            )
        } else {
            ("true".to_string(), format!("-Clink-arg={name}.o"))
        };
        let script = format!(
            "cd {} && {first} && RUSTC_BOOTSTRAP=1 rustc -O -Adead_code --crate-name driver -o {name}.elf {name}.rs {link} && ./{name}.elf {name}.out",
            mounted(folder)
        );
        let distribution = std::env::var("RUSHC_WSL").unwrap();
        let status = Command::new("wsl")
            .args(["-d", &distribution, "--", "bash", "-lc", &script])
            .output()
            .unwrap();
        if !status.status.success() {
            println!(
                "{name}: {} {}",
                status.status,
                String::from_utf8_lossy(&status.stderr)
            );
        }
    }
    std::fs::read(output).unwrap()
}

fn link_macos(name: &str, object: &Object) {
    let path = save(&format!("{name}.o"), object);
    let library = path.with_extension("tbd");
    let symbols = "_memcpy, _memset, _memmove, _floor, _floorf, _ceil, _ceilf, _trunc, _truncf, \
                   _rint, _rintf, _fma, _fmaf, _fmod, _fmodf, __Unwind_Resume, \
                   _rust_eh_personality, _rushc_throw, _rushc_caught, __tlv_bootstrap, \
                   dyld_stub_binder";
    let stub = format!(
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ x86_64-macos ]\n\
         install-name: '/usr/lib/libSystem.B.dylib'\n\
         exports:\n  - targets: [ x86_64-macos ]\n    symbols: [ {symbols} ]\n...\n"
    );
    std::fs::write(&library, stub).unwrap();
    run(llvm_tool("gcc-ld/ld64.lld.exe")
        .args(["-dylib", "-arch", "x86_64", "-fatal_warnings"])
        .args(["-platform_version", "macos", "10.12", "10.12", "-o"])
        .arg(path.with_extension("dylib"))
        .arg(&path)
        .arg(&library));
}

fn mounted(path: &Path) -> String {
    let path = path.to_str().unwrap().replace('\\', "/");
    let (drive, rest) = path.split_once(':').unwrap();
    format!("/mnt/{}{rest}", drive.to_lowercase())
}

#[test]
fn inline_pair_with_overlapping_results() {
    let param = Param {
        ty: Type::I32,
        pass: Pass::Direct,
        extend: Extend::None,
    };
    let pair = List { start: 0, len: 2 };
    let mut function = Function {
        signature: 0,
        features: Features(0),
        params: vec![0, 1],
        regs: vec![Type::I32; 2],
        slots: vec![],
        blocks: vec![Block {
            terminator: Terminator::Return(pair),
            ..Block::default()
        }],
        pads: vec![],
        insts: vec![],
        values: vec![Value::Reg(1), Value::Reg(0)],
        cases: vec![],
        bytes: vec![],
        signatures: vec![Signature {
            convention: Convention::Rust,
            params: vec![param; 2],
            results: vec![param; 2],
            fixed: None,
        }],
        asms: vec![],
        frame: FrameUse::Normal,
    };
    let leaf = function.leaf().unwrap();
    function.values.reverse();
    function.insts.push(Inst::Call {
        callee: Callee::Symbol(1),
        signature: 0,
        args: pair,
        results: pair,
        unwind: None,
    });
    function.blocks[0].insts = 0..1;
    function.inline_leaves(&[(1, leaf)].into_iter().collect(), |id| assert_eq!(id, 1));
    function.check().unwrap();
    let program = interpret::Program {
        functions: vec![function],
        ..Default::default()
    };
    let mut machine = Machine::new(&program, &[]);
    let mut a = [0; 8];
    let mut b = [0; 8];
    a[0] = 11;
    b[0] = 22;
    assert_eq!(machine.call(0, &[a, b]), Some(vec![b, a]));
}

#[test]
fn fold_private_copy_chains() {
    let slot = |s| Addr {
        base: Base::Slot(s),
        index: None,
        offset: 0,
    };
    let copy = |from, to| Inst::CopyMemory {
        from: slot(from),
        to: slot(to),
        size: 840,
        align: 8,
    };
    for (middle, folded) in [
        (copy(3, 4), true),
        (copy(3, 0), false),
        (copy(1, 4), false),
        (
            Inst::Address {
                out: 0,
                addr: slot(1),
            },
            false,
        ),
        (
            Inst::FillMemory {
                to: slot(0),
                byte: 1,
                size: 840,
                align: 8,
            },
            false,
        ),
    ] {
        let mut f = Function {
            signature: 0,
            features: Features(0),
            params: vec![],
            regs: vec![Type::I64],
            slots: vec![
                Slot {
                    size: 840,
                    align: 8
                };
                5
            ],
            blocks: vec![Block {
                insts: 0..3,
                terminator: Terminator::Return(List::default()),
                ..Block::default()
            }],
            pads: vec![],
            insts: vec![copy(0, 1), middle, copy(1, 2)],
            values: vec![],
            cases: vec![],
            bytes: vec![],
            signatures: vec![Signature {
                convention: Convention::Rust,
                params: vec![],
                results: vec![],
                fixed: None,
            }],
            asms: vec![],
            frame: FrameUse::Normal,
        };
        let mut caller = f.clone();
        let pointer = Param {
            ty: Type::I64,
            pass: Pass::Direct,
            extend: Extend::None,
        };
        caller.params.push(1);
        caller.regs.push(Type::I64);
        caller.signatures[0].params.push(pointer);
        caller.values.push(Value::Reg(0));
        let input = Addr {
            base: Base::Reg(1),
            ..slot(0)
        };
        let address = |addr| Inst::Address { out: 0, addr };
        let call = Inst::Call {
            callee: Callee::Symbol(1),
            signature: 0,
            args: List { start: 0, len: 1 },
            results: List::default(),
            unwind: None,
        };
        caller.insts = vec![
            Inst::CopyMemory {
                from: input,
                to: slot(0),
                size: 840,
                align: 1,
            },
            copy(0, 1),
            middle,
            address(slot(1)),
            call,
        ];
        caller.blocks[0].insts = 0..5;
        let original = caller.insts.clone();
        if folded {
            let mut split = caller.clone();
            split.blocks[0].insts = 0..3;
            split.blocks[0].terminator = Terminator::Jump(1);
            split.blocks.push(Block {
                insts: 3..5,
                terminator: Terminator::Return(List::default()),
                ..Block::default()
            });
            let mut joined = split.clone();
            joined.blocks.push(Block {
                insts: 5..5,
                terminator: Terminator::Jump(1),
                ..Block::default()
            });
            joined.forward_arguments(&[0], 1);
            joined.merge_blocks();
            joined.check().unwrap();
            assert_eq!(joined.blocks[0].terminator, Terminator::Jump(1));
            assert_eq!(joined.insts, original);
            joined.slots.push(Slot { size: 8, align: 8 });
            joined.insts.push(address(slot(5)));
            joined.blocks[2].insts = 5..6;
            joined.fold_stack_addresses();
            joined.check().unwrap();
            assert!(joined.blocks[2].range().is_empty());
            assert_eq!(joined.slots[5].size, 0);
            split.forward_arguments(&[0], 1);
            split.merge_blocks();
            split.check().unwrap();
            assert_eq!(split.blocks[0].range(), 0..3);
            assert!(split.blocks[1].range().is_empty());
            assert_eq!(split.insts, [middle, address(input), call]);
        }
        caller.forward_arguments(&[0], 1);
        caller.check().unwrap();
        if folded {
            assert_eq!(caller.insts, [middle, address(input), call]);
        } else {
            assert_eq!(caller.insts, original);
        }
        f.fold_stack_addresses();
        f.check().unwrap();
        if folded {
            assert_eq!(f.insts, [middle, copy(0, 2)]);
            assert_eq!(f.slots[1].size, 0);
        } else {
            assert_eq!(f.insts, [copy(0, 1), middle, copy(1, 2)]);
        }
    }
}

#[test]
fn fold_only_matching_constant_loads() {
    let addr = |base, offset| Addr {
        base,
        index: None,
        offset,
    };
    let load = |out, offset, volatile| Inst::Load {
        out,
        addr: addr(Base::Reg(1), offset),
        volatile,
    };
    let mut function = Function {
        signature: 0,
        features: Features(0),
        params: vec![],
        regs: vec![Type::I64, Type::I64, Type::I32, Type::I16, Type::I64],
        slots: vec![],
        blocks: vec![Block {
            insts: 0..9,
            terminator: Terminator::Return(List::default()),
            ..Block::default()
        }],
        pads: vec![],
        insts: vec![
            Inst::Address {
                out: 0,
                addr: addr(Base::Symbol(7), 0),
            },
            Inst::Copy {
                out: 1,
                value: Value::Reg(0),
            },
            load(2, 0, false),
            Inst::Convert {
                out: 4,
                op: Convert::ZeroExtend,
                value: 2,
            },
            load(2, 0, true),
            load(3, 0, false),
            load(2, 1, false),
            Inst::Address {
                out: 1,
                addr: addr(Base::Symbol(8), 0),
            },
            load(2, 0, false),
        ],
        values: vec![],
        cases: vec![],
        bytes: vec![],
        signatures: vec![Signature {
            convention: Convention::Rust,
            params: vec![],
            results: vec![],
            fixed: None,
        }],
        asms: vec![],
        frame: FrameUse::Normal,
    };
    let original = function.insts.clone();
    let value = 0x8000_0042;
    function.fold_constants(&[(7, (4, value))].into_iter().collect());
    function.check().unwrap();
    assert_eq!(
        function.insts[2],
        Inst::Copy {
            out: 2,
            value: Value::Bits(value)
        }
    );
    assert_eq!(
        function.insts[3],
        Inst::Copy {
            out: 4,
            value: Value::Bits(value)
        }
    );
    assert_eq!(function.insts[4..], original[4..]);
}

#[test]
fn release_optimizations_preserve_results() {
    let options = Options {
        os: Os::Linux,
        size: 40,
        vector_bytes: 16,
        floats: true,
        unwinding: false,
        merge: true,
    };
    let mut promoted = false;
    let mut folded_constants = false;
    for seed in 1..=128 {
        let mut random = Random(seed);
        let mut program = program(&mut random, options);
        let blob: Vec<u8> = (0..BLOB_SIZE).map(|_| random.next() as u8).collect();
        let args = [[interpret::BLOB as u64, 0, 0, 0, 0, 0, 0, 0]];
        let mut original = Machine::new(&program, &blob);
        let expected = original.call(0, &args);
        let memory = original.memory;
        for function in &mut program.functions {
            let regs = function.regs.len();
            function.promote_slots();
            promoted |= function.regs.len() != regs;
            let insts = function.insts.clone();
            function.merge_blocks();
            function.fold_constants(&Default::default());
            function.fold_stack_addresses();
            function.check().unwrap();
            folded_constants |= function.insts != insts;
        }
        let mut folded = Machine::new(&program, &blob);
        assert_eq!(folded.call(0, &args), expected, "seed {seed}");
        assert_eq!(folded.memory, memory, "seed {seed}");
    }
    assert!(promoted && folded_constants);
}

pub fn compare(name: &str, target: &Target, options: Options, count: u64, compile: Compile) {
    let mut unit = Unit::new(*target);
    if options.merge {
        unit.merge_sections();
    }
    let cases = unit.symbol("rushc_cases", Linkage::Global, SymbolKind::Data);
    let blobs = unit.symbol("rushc_blobs", Linkage::Global, SymbolKind::Data);
    let total = unit.symbol("rushc_count", Linkage::Global, SymbolKind::Data);
    let mut table = Vec::new();
    let mut contents = Vec::new();
    let mut programs = Vec::new();
    let externals: [SymbolId; EXTERNALS] = ["rushc_throw", "rushc_caught"]
        .map(|name| unit.symbol(name, Linkage::Global, SymbolKind::Function));
    let shared = target.shared && target.os == Os::Linux && !options.unwinding;
    let pointer = |at, to| Reference {
        at,
        kind: RelocKind::Absolute64,
        to: Referent::Symbol(to),
        addend: 0,
    };
    let read = |name| std::env::var(name).ok().and_then(|it| it.parse().ok());
    let count = read("RUSHC_COUNT").unwrap_or(count);
    let mut seed = read("RUSHC_SEED").unwrap_or(0);
    let mut insts = 0;
    while programs.len() < count as usize {
        seed += 1;
        let mut random = Random(seed);
        let size = 1 + options.size * programs.len() as u32 / count as u32;
        let program = program(&mut random, Options { size, ..options });
        let blob: Vec<u8> = (0..BLOB_SIZE).map(|_| random.next() as u8).collect();
        for function in &program.functions {
            if let Err(error) = function.check() {
                panic!("{name} {seed}: {error}\n{function}");
            }
        }
        let mut machine = Machine::new(&program, &blob);
        machine.call(0, &[[interpret::BLOB as u64, 0, 0, 0, 0, 0, 0, 0]]);
        let expected = machine.memory[interpret::BLOB..][..BLOB_SIZE as usize].to_vec();

        let own = program.functions.len() + program.data.len();
        let linkage = if shared {
            Linkage::Hidden
        } else {
            Linkage::Global
        };
        let symbols: Vec<SymbolId> = (0..own)
            .map(|at| {
                let kind = match at.checked_sub(program.functions.len()) {
                    None => SymbolKind::Function,
                    Some(at) if program.threads[at] => SymbolKind::Thread,
                    Some(_) => SymbolKind::Data,
                };
                unit.symbol(&format!("case{seed}_{at}"), linkage, kind)
            })
            .collect();
        let mut imports = vec![None; own];
        for (at, function) in program.functions.iter().enumerate() {
            insts += function.insts.len();
            let mut compiled = match compile(function) {
                Ok(compiled) => compiled,
                Err(error) => panic!("{name} {seed}: {error}\n{function}"),
            };
            for reference in compiled.pieces.iter_mut().flat_map(|it| &mut it.references) {
                let Referent::Symbol(symbol) = &mut reference.to else {
                    continue;
                };
                *symbol = if let Some(at) = program.imported(*symbol) {
                    let to = symbols[at as usize];
                    if target.os == Os::Windows {
                        *imports[at as usize].get_or_insert_with(|| {
                            let name = format!("__imp_case{seed}_{at}");
                            let id = unit.symbol(&name, Linkage::Global, SymbolKind::Data);
                            let pointer = [pointer(0, to)];
                            unit.data(id, SectionKind::ReadOnly, 8, vec![0; 8], &pointer, None);
                            id
                        })
                    } else {
                        to
                    }
                } else if let Some(at) = (*symbol as usize).checked_sub(own) {
                    externals[at]
                } else {
                    symbols[*symbol as usize]
                };
            }
            unit.function(symbols[at], compiled, None);
        }
        for (at, data) in program.data.iter().enumerate() {
            let symbol = symbols[program.functions.len() + at];
            let kind = if program.threads[at] {
                SectionKind::ThreadData
            } else {
                SectionKind::Data
            };
            unit.data(symbol, kind, 1, data.clone(), &[], None);
        }
        table.push(pointer(table.len() as u32 * 8, symbols[0]));
        contents.extend_from_slice(&blob);
        programs.push((seed, program, expected));
    }
    let space = vec![0; table.len() * 8];
    unit.data(cases, SectionKind::Data, 8, space, &table, None);
    unit.data(blobs, SectionKind::ReadOnly, 16, contents, &[], None);
    let size = programs.len() as u64;
    let bytes = size.to_le_bytes().to_vec();
    unit.data(total, SectionKind::ReadOnly, 8, bytes, &[], None);
    let object = unit.finish();
    if target.os == Os::MacOs {
        link_macos(name, &object);
        println!("{name}: {count} programs, {insts} instructions linked");
        return;
    }
    let output = link_and_run(name, &object, shared, include_str!("driver.txt"));

    let mut wrong = Vec::new();
    for (at, (seed, program, expected)) in programs.iter().enumerate() {
        let problem = match output.get(at * RECORD..(at + 1) * RECORD) {
            None => "crashed".to_string(),
            Some(record) if record[..8] != [0; 8] => "a preserved register changed".to_string(),
            Some(record) => {
                match (0..BLOB_SIZE as usize).find(|&it| record[it + 8] != expected[it]) {
                    Some(byte) => {
                        let start = byte & !15;
                        format!(
                            "byte {byte}: got {:02x?}, not {:02x?}",
                            &record[start + 8..][..16],
                            &expected[start..][..16]
                        )
                    }
                    None => continue,
                }
            }
        };
        let size: usize = program.functions.iter().map(|it| it.insts.len()).sum();
        wrong.push((size, *seed, problem.clone(), program));
        if problem == "crashed" {
            break;
        }
    }
    println!(
        "{name}: {} programs, {insts} instructions, {} wrong",
        programs.len(),
        wrong.len()
    );
    wrong.sort_by_key(|it| it.0);
    for (size, seed, problem, _) in wrong.iter().take(8) {
        println!("  seed {seed} ({size} instructions): {problem}");
    }
    if let Some((_, seed, problem, program)) = wrong.first() {
        let mut text = format!("seed {seed}: {problem}\n");
        for function in &program.functions {
            text += &format!("{function}\n");
        }
        let folder = std::env::var_os("RUSHC_OBJECTS").unwrap();
        std::fs::write(Path::new(&folder).join(format!("{name}.txt")), text).unwrap();
        panic!("{name} differs from the interpreter");
    }
}

pub fn terminate(name: &str, target: &Target, compile: Compile) -> String {
    let param = Param {
        ty: Type::I64,
        pass: Pass::Direct,
        extend: Extend::None,
    };
    let signature = Signature {
        convention: Convention::C,
        params: vec![param],
        results: Vec::new(),
        fixed: None,
    };
    let call = |to: SymbolId, value: u32, unwind| Inst::Call {
        callee: Callee::Symbol(to),
        signature: 0,
        args: List {
            start: value,
            len: 1,
        },
        results: List::default(),
        unwind,
    };
    let block = |insts, terminator, pad| Block {
        insts,
        terminator,
        pad,
        cold: pad.is_some(),
    };
    let pad = |kind, entry, outer| Pad { kind, entry, outer };
    let done = Terminator::Return(List::default());
    let function = Function {
        signature: 0,
        features: Features::default(),
        params: vec![0],
        regs: vec![Type::I64],
        slots: Vec::new(),
        blocks: vec![
            block(
                0..0,
                Terminator::Switch {
                    value: 0,
                    cases: List { start: 0, len: 4 },
                    otherwise: 5,
                },
                None,
            ),
            block(0..1, done, None),
            block(1..2, done, None),
            block(2..3, done, None),
            block(3..4, done, None),
            block(0..0, done, None),
            block(4..5, Terminator::Unreachable, Some(0)),
            block(5..7, Terminator::Resume, Some(1)),
            block(7..8, Terminator::Resume, Some(2)),
        ],
        pads: vec![
            pad(PadKind::Terminate, 6, None),
            pad(PadKind::Cleanup, 7, None),
            pad(PadKind::Cleanup, 8, Some(0)),
        ],
        insts: vec![
            call(1, 0, Some(0)),
            call(1, 0, Some(1)),
            call(1, 0, Some(2)),
            call(1, 0, None),
            call(3, 7, None),
            call(2, 1, None),
            call(1, 0, Some(0)),
            call(2, 2, None),
        ],
        values: (0..8).map(Value::Bits).collect(),
        cases: (0..4).map(|it| (it, it as BlockId + 1)).collect(),
        bytes: Vec::new(),
        signatures: vec![signature],
        asms: Vec::new(),
        frame: FrameUse::Normal,
    };
    function.check().unwrap();
    let mut unit = Unit::new(*target);
    for name in ["rushc_case", "rushc_throw", "rushc_mark", "rushc_stop"] {
        unit.symbol(name, Linkage::Global, SymbolKind::Function);
    }
    unit.function(0, compile(&function).unwrap(), None);
    let output = link_and_run(name, &unit.finish(), false, include_str!("terminate.txt"));
    String::from_utf8(output).unwrap()
}
