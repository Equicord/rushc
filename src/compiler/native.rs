use super::codegen;
use super::command::Options;
use super::low::{Features, Target};
use super::object::{Arch, Os};
use super::program::Program;
use super::resolve::Session;
use super::solve::Solver;
use std::env;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

mod workspace;
pub use workspace::query;

pub fn diagnostics(session: &Session) -> Result<(), String> {
    if let Some(error) = session.problems.first() {
        return Err(format!("{}: {}", session.location(error.at), error.message));
    }
    Ok(())
}

pub fn compile(args: Vec<OsString>) -> Result<bool, String> {
    let args = args
        .into_iter()
        .map(|arg| arg.into_string().map_err(|_| "invalid argument"))
        .collect::<Result<Vec<_>, _>>()?;
    let mut args = args.into_iter().peekable();
    if args.peek().is_some_and(|arg| arg == "--manifest-path") {
        args.next();
        let manifest = args.next().ok_or("missing manifest path")?;
        return workspace::compile(manifest.into(), args.collect());
    }
    let mut options = Options::parse(args)?;
    options.no_std = true;
    let link = match options.emit.as_slice() {
        [] => true,
        [emit] if emit == "link" => true,
        [emit] if emit == "obj" => false,
        _ => return Err("native supports --emit=obj or --emit=link".into()),
    };
    if !options.externs.is_empty()
        || !options.unstable.is_empty()
        || !options.codegen.is_empty()
        || options.test
        || options
            .crate_types
            .iter()
            .any(|kind| kind != "bin" && (kind != "lib" || link))
        || !options.links.is_empty()
        || !options.search.is_empty()
        || !options.lints.is_empty()
    {
        return Err("native expects a standalone Rust file with --emit=obj or --emit=link".into());
    }
    let host = host()?;
    let triple = options.target.as_deref().unwrap_or(host);
    if link && triple != host {
        return Err("use --emit=obj for a different target".into());
    }
    let (target, cfg) = configuration(triple, false)?;
    let sysroot = match options.sysroot.clone() {
        Some(p) => p,
        None => sysroot()?,
    };
    let os = target.os;
    let dest = options.output.take().unwrap_or_else(|| {
        let file = if link {
            format!("{}{}", options.name, std::env::consts::EXE_SUFFIX)
        } else {
            format!(
                "{}.{}",
                options.name,
                if os == Os::Windows { "obj" } else { "o" }
            )
        };
        options.out_dir.clone().unwrap_or_default().join(file)
    });
    if dest.is_dir() {
        return Err(format!("{} is a directory", dest.display()));
    }
    if dest.exists() && fs::canonicalize(&dest).ok() == fs::canonicalize(&options.root).ok() {
        return Err("the output would overwrite the input".into());
    }
    let core = Options {
        name: "core".into(),
        root: sysroot.join("lib/rustlib/src/rust/library/core/src/lib.rs"),
        edition: 2024,
        ..Options::default()
    };
    if !core.root.is_file() {
        return Err(format!(
            "missing {}, install rust-src for this toolchain",
            core.root.display()
        ));
    }
    let bytes = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let mut session = Session::new();
            let core = session.load(&core, &cfg, &[]);
            diagnostics(&session)?;
            let krate = session.load(&options, &cfg, &[("core".into(), core, true)]);
            diagnostics(&session)?;
            let mut program = Program::new(Solver::new(&mut session), krate);
            program.checked.insert(krate);
            codegen::generate(&mut program, target, link, None, false)
        })
        .map_err(|e| e.to_string())?
        .join()
        .map_err(|_| "internal error compiling native code")??;
    if !link {
        fs::write(&dest, bytes.bytes).map_err(|e| format!("{}: {e}", dest.display()))?;
        return Ok(true);
    }
    link_object(bytes, dest, false, &[], false)
}

fn host() -> Result<&'static str, String> {
    match (std::env::consts::ARCH, std::env::consts::OS) {
        ("x86_64", "windows") if cfg!(target_env = "msvc") => Ok("x86_64-pc-windows-msvc"),
        ("aarch64", "windows") if cfg!(target_env = "msvc") => Ok("aarch64-pc-windows-msvc"),
        ("x86_64", "linux") if cfg!(target_env = "gnu") => Ok("x86_64-unknown-linux-gnu"),
        ("aarch64", "linux") if cfg!(target_env = "gnu") => Ok("aarch64-unknown-linux-gnu"),
        ("x86_64", "macos") => Ok("x86_64-apple-darwin"),
        ("aarch64", "macos") => Ok("aarch64-apple-darwin"),
        _ => Err("native builds require x64 or ARM64 on Windows MSVC, Linux GNU or macOS".into()),
    }
}

fn sysroot() -> Result<PathBuf, String> {
    let sysroot = if let Some(root) = env::var_os("RUSHC_SYSROOT") {
        PathBuf::from(root)
    } else if let Some(bundled) = env::current_exe()
        .ok()
        .and_then(|p| p.parent()?.parent().map(Path::to_owned))
        && bundled
            .join("lib/rustlib/src/rust/library/core/src/lib.rs")
            .is_file()
    {
        bundled
    } else {
        let result = Command::new("rustup")
            .args(["which", "cargo"])
            .output()
            .map_err(
                |_| "set RUSHC_SYSROOT to the directory containing lib/rustlib/src/rust/library",
            )?;
        Path::new(
            std::str::from_utf8(&result.stdout)
                .map_err(|e| e.to_string())?
                .trim(),
        )
        .ancestors()
        .nth(2)
        .ok_or("set RUSHC_SYSROOT to a toolchain with rust-src")?
        .to_owned()
    };
    if !sysroot
        .join("lib/rustlib/src/rust/library/core/src/lib.rs")
        .is_file()
    {
        return Err(format!("missing rust-src in {}", sysroot.display()));
    }

    Ok(sysroot)
}

fn configuration(triple: &str, release: bool) -> Result<(Target, Vec<String>), String> {
    let (cpu, system) = triple.split_once('-').ok_or("invalid target triple")?;
    let arch = match cpu {
        "x86_64" => Arch::X64,
        "aarch64" => Arch::Arm64,
        _ => return Err(format!("unsupported architecture {cpu}")),
    };
    let (os, platform, family, format, vendor, abi) = match system {
        "pc-windows-msvc" => (Os::Windows, "windows", "windows", "coff", "pc", "msvc"),
        "unknown-linux-gnu" => (Os::Linux, "linux", "unix", "elf", "unknown", "gnu"),
        "apple-darwin" => (Os::MacOs, "macos", "unix", "macho", "apple", ""),
        _ => return Err(format!("unsupported target {triple}")),
    };
    let mut cfg = vec![
        family.to_owned(),
        format!("target_family={:?}", family),
        format!("target_os={:?}", platform),
        format!("target_env={abi:?}"),
        format!("target_vendor={vendor:?}"),
        format!("target_object_format={format:?}"),
    ];
    if !release {
        cfg.extend(["debug_assertions", "overflow_checks", "ub_checks"].map(String::from));
    }
    cfg.extend(
        [
            "fmt_debug=\"full\"",
            "panic=\"abort\"",
            "relocation_model=\"pic\"",
            "target_abi=\"\"",
            "target_endian=\"little\"",
            "target_pointer_width=\"64\"",
            "target_has_atomic",
            "target_has_atomic_load_store",
            "target_has_threads",
            "target_thread_local",
            "target_has_reliable_f128",
            "target_has_reliable_f16",
            "target_has_reliable_f16_math",
        ]
        .map(String::from),
    );
    cfg.push(format!("target_arch={cpu:?}"));
    for feature in if arch == Arch::X64 {
        &["fxsr", "sse", "sse2", "x87"][..]
    } else {
        &["neon"][..]
    } {
        cfg.push(format!("target_feature={feature:?}"));
    }
    if os == Os::Windows && arch == Arch::X64 {
        for feature in ["cmpxchg16b", "lahfsahf", "sse3"] {
            cfg.push(format!("target_feature={feature:?}"));
        }
    }
    for width in ["8", "16", "32", "64", "128", "ptr"] {
        if width == "128" && arch == Arch::X64 && os == Os::Linux {
            continue;
        }
        for kind in ["atomic", "atomic_load_store", "atomic_primitive_alignment"] {
            cfg.push(format!("target_has_{kind}={width:?}"));
        }
    }
    Ok((
        Target {
            arch,
            os,
            features: Features::default(),
            shared: false,
        },
        cfg,
    ))
}

fn link_object(
    output: codegen::NativeObject,
    dest: PathBuf,
    shared: bool,
    search: &[String],
    release: bool,
) -> Result<bool, String> {
    let dir = std::env::temp_dir().join(format!("rushc-link-{}", std::process::id()));
    fs::create_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let result = (|| {
        let object = dir.join("native.o");
        fs::write(&object, output.bytes).map_err(|e| e.to_string())?;
        let mut cc = Command::new(std::env::var_os("CC").unwrap_or_else(|| {
            if cfg!(target_env = "msvc") {
                "clang".into()
            } else {
                "cc".into()
            }
        }));
        if cfg!(target_env = "msvc") {
            cc.arg(format!("--target={}", host()?))
                .arg("-fuse-ld=lld")
                .arg("--rtlib=compiler-rt");
        }
        if shared {
            cc.arg("-shared");
        }
        if release {
            cc.arg(match env::consts::OS {
                "windows" => "-Wl,/OPT:REF",
                "macos" => "-Wl,-dead_strip",
                _ => "-Wl,--gc-sections",
            });
        }
        cc.arg(&object);
        for path in search {
            if let Some(path) = path.strip_prefix("native=") {
                cc.arg("-L").arg(path);
            } else if let Some(path) = path.strip_prefix("framework=") {
                cc.arg("-F").arg(path);
            }
        }
        let mut libraries: Vec<_> = output.libraries.into_iter().collect();
        libraries.sort_by_key(|link| !link.starts_with("static="));
        for link in libraries {
            let (kind, name) = link.split_once('=').unwrap_or(("", &link));
            if kind.starts_with("framework") {
                cc.arg("-framework").arg(name);
            } else if cfg!(target_os = "linux") && kind.contains("+verbatim") {
                cc.arg(format!("-l:{name}"));
            } else {
                cc.arg(format!("-l{name}"));
            }
        }
        for (i, (dll, names)) in output.imports.into_iter().enumerate() {
            if dll.contains(['\r', '\n', '"'])
                || names.iter().any(|name| name.contains(['\r', '\n', '"']))
            {
                return Err("invalid DLL import".into());
            }
            let def = dir.join(format!("{i}.def"));
            let lib = dir.join(format!("{i}.lib"));
            let mut contents = format!("LIBRARY \"{dll}\"\nEXPORTS\n");
            for name in names {
                contents.push_str(&format!("\"{name}\"\n"));
            }
            fs::write(&def, contents).map_err(|e| e.to_string())?;
            let status = Command::new("llvm-dlltool")
                .args([
                    "-m",
                    if cfg!(target_arch = "aarch64") {
                        "arm64"
                    } else {
                        "i386:x86-64"
                    },
                    "-d",
                ])
                .arg(def)
                .arg("-l")
                .arg(&lib)
                .status()
                .map_err(|e| format!("llvm-dlltool: {e}"))?;
            if !status.success() {
                return Err(format!("cannot create import library for {dll}"));
            }
            cc.arg(lib);
        }
        cc.arg("-o")
            .arg(&dest)
            .status()
            .map(|it| it.success())
            .map_err(|e| format!("native link failed: {e}"))
    })();
    let _ = fs::remove_dir_all(dir);
    result
}
