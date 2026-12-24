use super::interpret::Machine;
use super::random::{BLOB_SIZE, Options, Random, program};
use super::*;
use crate::compiler::object::tests::{run, save};
use crate::compiler::object::{Linkage, Object, RelocKind, SectionKind, SymbolKind};
use crate::compiler::unit::Unit;
use std::path::Path;
use std::process::Command;

pub type Compile<'a> = &'a mut dyn FnMut(&Function) -> Result<Compiled, String>;

const RECORD: usize = BLOB_SIZE as usize + 8;

pub fn link_and_run(name: &str, object: &Object, driver: &str) -> Vec<u8> {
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
        let script = format!(
            "cd {} && RUSTC_BOOTSTRAP=1 rustc -O -Adead_code --crate-name driver -o {name}.elf {name}.rs -Clink-arg={name}.o && ./{name}.elf {name}.out",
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

fn mounted(path: &Path) -> String {
    let path = path.to_str().unwrap().replace('\\', "/");
    let (drive, rest) = path.split_once(':').unwrap();
    format!("/mnt/{}{rest}", drive.to_lowercase())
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
    let externals = ["rushc_throw", "rushc_caught"]
        .map(|name| unit.symbol(name, Linkage::Global, SymbolKind::Function));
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

        let mut first = None;
        for at in 0..program.functions.len() + program.data.len() {
            let kind = if at < program.functions.len() {
                SymbolKind::Function
            } else {
                SymbolKind::Data
            };
            let id = unit.symbol(&format!("case{seed}_{at}"), Linkage::Global, kind);
            first.get_or_insert(id);
        }
        let first = first.unwrap();
        for (at, function) in program.functions.iter().enumerate() {
            insts += function.insts.len();
            let mut compiled = match compile(function) {
                Ok(compiled) => compiled,
                Err(error) => panic!("{name} {seed}: {error}\n{function}"),
            };
            for reference in compiled.pieces.iter_mut().flat_map(|it| &mut it.references) {
                if let Referent::Symbol(symbol) = &mut reference.to {
                    let own = program.functions.len() + program.data.len();
                    *symbol = match (*symbol as usize).checked_sub(own) {
                        Some(at) => externals[at],
                        None => *symbol + first,
                    };
                }
            }
            unit.function(first + at as u32, compiled, None);
        }
        for (at, data) in program.data.iter().enumerate() {
            let symbol = first + (program.functions.len() + at) as u32;
            unit.data(symbol, SectionKind::Data, 1, data.clone(), &[], None);
        }
        table.push(Reference {
            at: table.len() as u32 * 8,
            kind: RelocKind::Absolute64,
            to: Referent::Symbol(first),
            addend: 0,
        });
        contents.extend_from_slice(&blob);
        programs.push((seed, program, expected));
    }
    let space = vec![0; table.len() * 8];
    unit.data(cases, SectionKind::Data, 8, space, &table, None);
    unit.data(blobs, SectionKind::ReadOnly, 16, contents, &[], None);
    let size = programs.len() as u64;
    let bytes = size.to_le_bytes().to_vec();
    unit.data(total, SectionKind::ReadOnly, 8, bytes, &[], None);
    let output = link_and_run(name, &unit.finish(), include_str!("driver.txt"));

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
    let output = link_and_run(name, &unit.finish(), include_str!("terminate.txt"));
    String::from_utf8(output).unwrap()
}
