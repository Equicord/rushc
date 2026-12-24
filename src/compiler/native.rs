use super::codegen;
use super::command::Options;
use super::low::{Features, Target};
use super::object::{Arch, Os};
use super::program::Program;
use super::resolve::Session;
use super::solve::Solver;
use std::ffi::OsString;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

mod workspace;
pub use workspace::record;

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
        let (target, _, cfg, host) = configuration(&Options::default(), true)?;
        return workspace::compile(manifest.into(), args.collect(), target, cfg, host);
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
    let (target, sysroot, cfg, _) = configuration(&options, link)?;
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
            codegen::generate(&mut program, target, link)
        })
        .map_err(|e| e.to_string())?
        .join()
        .map_err(|_| "internal error compiling native code")??;
    if !link {
        fs::write(&dest, bytes.bytes).map_err(|e| format!("{}: {e}", dest.display()))?;
        return Ok(true);
    }
    link_object(bytes, dest, false, &[])
}

fn configuration(
    options: &Options,
    link: bool,
) -> Result<(Target, PathBuf, Vec<String>, String), String> {
    let mut query = Command::new("rustc");
    query.env("RUSTC_BOOTSTRAP", "1");
    query.args([
        "--print",
        "host-tuple",
        "--print",
        "sysroot",
        "--print",
        "cfg",
        "-Cpanic=abort",
    ]);
    if let Some(triple) = &options.target {
        query.arg("--target").arg(triple);
    }
    if let Some(root) = &options.sysroot {
        query.arg("--sysroot").arg(root);
    }
    let output = query
        .output()
        .map_err(|e| format!("cannot query the Rust toolchain: {e}"))?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).trim().into());
    }
    let config = String::from_utf8(output.stdout).map_err(|e| e.to_string())?;
    let mut lines = config.lines();
    let host = lines.next().ok_or("missing Rust host triple")?;
    if link
        && options
            .target
            .as_deref()
            .is_some_and(|target| target != host)
    {
        return Err("use --emit=obj for a different target".into());
    }
    let sysroot = PathBuf::from(lines.next().ok_or("missing Rust sysroot")?);
    let cfg: Vec<String> = lines.map(String::from).collect();
    let setting = |name: &str| {
        cfg.iter().find_map(|line| {
            let (key, value) = line.split_once('=')?;
            (key == name).then(|| value.trim_matches('"'))
        })
    };
    if setting("target_arch") != Some("x86_64") || setting("target_pointer_width") != Some("64") {
        return Err("native requires a 64-bit x86 target".into());
    }
    let os = match setting("target_os") {
        Some("windows") => Os::Windows,
        Some("linux") => Os::Linux,
        Some("macos") => Os::MacOs,
        _ => return Err("native supports Windows, Linux and macOS".into()),
    };
    let target = Target {
        arch: Arch::X64,
        os,
        features: Features::default(),
        shared: false,
    };
    Ok((target, sysroot, cfg, host.into()))
}

fn link_object(
    output: codegen::NativeObject,
    dest: PathBuf,
    shared: bool,
    search: &[String],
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
            cc.args(["--target=x86_64-pc-windows-msvc", "-fuse-ld=lld"]);
        }
        if shared {
            cc.arg("-shared");
        }
        cc.arg(&object);
        for path in search {
            if let Some(path) = path.strip_prefix("native=") {
                cc.arg("-L").arg(path);
            }
        }
        for name in output.libraries {
            cc.arg(format!("-l{name}"));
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
                .args(["-m", "i386:x86-64", "-d"])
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
