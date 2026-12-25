use super::{Options, Program, Session, Solver, Target, codegen, diagnostics, link_object};
use crate::compiler::ast::ItemKind;
use crate::compiler::object::Os;
use crate::compiler::resolve::{CrateId, input_hash};
use bincode::Options as _;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, HashMap};
use std::env::{self, consts};
use std::ffi::OsString;
use std::fs;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::Command;

pub fn query(args: Vec<OsString>) -> Result<bool, String> {
    let triple = super::host()?;
    let (target, cfg) =
        super::configuration(triple, env::var_os("RUSHC_NATIVE_RELEASE").is_some())?;
    let os = target.os;
    if args
        .iter()
        .any(|s| s == "-vV" || s == "--version" || s == "-V")
    {
        println!("rustc 1.100.0 (rushc {})", env!("CARGO_PKG_VERSION"));
        if args.iter().any(|s| s == "-vV" || s == "--verbose") {
            println!(
                "binary: rushc\ncommit-hash: unknown\ncommit-date: unknown\nhost: {triple}\nrelease: 1.100.0"
            );
        }
        return Ok(true);
    }
    let mut requests = Vec::new();
    let mut types = Vec::new();
    let mut iter = args.iter();
    while let Some(s) = iter.next() {
        let s = s.to_str().ok_or("invalid query")?;
        let (key, val) = match s.split_once('=') {
            Some(pair) => pair,
            None if matches!(s, "--print" | "--crate-type") => (
                s,
                iter.next()
                    .and_then(|a| a.to_str())
                    .ok_or("missing argument")?,
            ),
            _ => continue,
        };
        match key {
            "--print" => requests.push(val),
            "--crate-type" => types.extend(val.split(',')),
            _ => {}
        }
    }
    if requests.is_empty() {
        return Err(format!("unsupported compiler query {args:?}"));
    }
    for request in requests {
        match request {
            "file-names" => {
                for kind in &types {
                    match *kind {
                        "bin" => println!("___{}", consts::EXE_SUFFIX),
                        "lib" | "rlib" => println!("lib___.rlib"),
                        "dylib" | "proc-macro" | "cdylib" => {
                            println!("{}___{}", consts::DLL_PREFIX, consts::DLL_SUFFIX)
                        }
                        "staticlib" => println!(
                            "{}___{}",
                            consts::DLL_PREFIX,
                            if os == Os::Windows { ".lib" } else { ".a" }
                        ),
                        _ => return Err(format!("unknown crate type {kind}")),
                    }
                }
            }
            "sysroot" => println!("{}", env::var("RUSHC_SYSROOT").map_err(|e| e.to_string())?),
            "split-debuginfo" => println!("packed"),
            "crate-name" => println!("___"),
            "cfg" => println!("{}", cfg.join("\n")),
            "host-tuple" => println!("{triple}"),
            "target-features" => {
                println!("Features supported by rushc for {triple}:");
                for feature in &cfg {
                    if let Some(name) = feature.strip_prefix("target_feature=") {
                        println!("    {}", name.trim_matches('"'));
                    }
                }
            }
            _ => return Err(format!("unsupported compiler query {request}")),
        }
    }
    Ok(true)
}

#[derive(Deserialize)]
struct Plan {
    units: Vec<Unit>,
    roots: Vec<usize>,
}

#[derive(Deserialize)]
struct Unit {
    pkg_id: String,
    target: CrateTarget,
    features: Vec<String>,
    dependencies: Vec<Dependency>,
    mode: String,
    #[serde(default)]
    is_std: bool,
}

#[derive(Deserialize)]
struct CrateTarget {
    name: String,
    src_path: PathBuf,
    edition: String,
    crate_types: Vec<String>,
}

#[derive(Deserialize)]
struct Dependency {
    index: usize,
    extern_crate_name: String,
    noprelude: bool,
}

pub fn compile(manifest: PathBuf, args: Vec<String>) -> Result<bool, String> {
    let started = std::time::Instant::now();
    if args.iter().any(|a| {
        !matches!(
            a.as_str(),
            "--locked" | "--offline" | "--frozen" | "--release"
        ) && !a.starts_with("--package=")
    }) {
        return Err(
            "native workspace supports --package=NAME, --release, --locked, --offline or --frozen"
                .into(),
        );
    }
    let triple = super::host()?;
    let release = args.iter().any(|a| a == "--release");
    let (target, cfg) = super::configuration(triple, release)?;
    let sysroot = super::sysroot()?;
    let manifest = std::path::absolute(manifest).map_err(|e| e.to_string())?;
    let out = manifest
        .parent()
        .ok_or("invalid manifest path")?
        .join(if release {
            "target/rushc-native/release"
        } else {
            "target/rushc-native"
        });
    let bundled = sysroot
        .join("bin")
        .join(format!("cargo{}", consts::EXE_SUFFIX));
    let cargo_path = if bundled.is_file() {
        bundled
    } else {
        PathBuf::from("cargo")
    };
    let mut cargo = Command::new(&cargo_path);
    if release {
        cargo.env("RUSHC_NATIVE_RELEASE", "1");
    } else {
        cargo.env_remove("RUSHC_NATIVE_RELEASE");
    }
    cargo.args([
        "build",
        "--unit-graph",
        "-Zunstable-options",
        "-Zbuild-std",
        "--target",
        triple,
    ]);
    if !args.iter().any(|a| a.starts_with("--package=")) {
        cargo.arg("--workspace");
    }
    eprintln!("    Planning native build");
    let result = cargo
        .arg("--target-dir")
        .arg(out.join("plan"))
        .arg("--manifest-path")
        .arg(&manifest)
        .args(args)
        .env("RUSTC_BOOTSTRAP", "1")
        .env("CARGO_PROFILE_DEV_PANIC", "abort")
        .env("CARGO_PROFILE_RELEASE_PANIC", "abort")
        .env("RUSTC", env::current_exe().map_err(|e| e.to_string())?)
        .env_remove("RUSTC_WRAPPER")
        .env_remove("RUSTC_WORKSPACE_WRAPPER")
        .env("RUSHC_SYSROOT", &sysroot)
        .env("RUSHC_CARGO_QUERY", "1")
        .output()
        .map_err(|e| format!("cargo: {e}"))?;
    if !result.status.success() {
        return Err(String::from_utf8_lossy(&result.stderr).trim().into());
    }
    let plan: Plan =
        serde_json::from_slice(&result.stdout).map_err(|e| format!("Cargo build graph: {e}"))?;
    let metadata = Command::new(&cargo_path)
        .args([
            "metadata",
            "--no-deps",
            "--format-version=1",
            "--manifest-path",
        ])
        .arg(&manifest)
        .envs(cargo.get_envs().filter_map(|(k, v)| v.map(|v| (k, v))))
        .env_remove("RUSTC_WRAPPER")
        .env_remove("RUSTC_WORKSPACE_WRAPPER")
        .output()
        .map_err(|e| format!("cargo metadata: {e}"))?;
    if !metadata.status.success() {
        return Err(String::from_utf8_lossy(&metadata.stderr).trim().into());
    }
    let metadata: serde_json::Value =
        serde_json::from_slice(&metadata.stdout).map_err(|e| e.to_string())?;
    let mut packages = HashMap::new();
    for package in metadata["packages"]
        .as_array()
        .ok_or("missing Cargo packages")?
    {
        let mut fields = HashMap::new();
        for key in [
            "name",
            "description",
            "homepage",
            "repository",
            "license",
            "license_file",
            "rust_version",
            "readme",
        ] {
            fields.insert(
                format!("CARGO_PKG_{}", key.to_ascii_uppercase()),
                package[key].as_str().unwrap_or_default().to_owned(),
            );
        }
        if let Some(authors) = package["authors"].as_array() {
            fields.insert(
                "CARGO_PKG_AUTHORS".into(),
                authors
                    .iter()
                    .filter_map(|v| v.as_str())
                    .collect::<Vec<_>>()
                    .join(":"),
            );
        }
        packages.insert(
            package["id"]
                .as_str()
                .ok_or("missing Cargo package ID")?
                .to_owned(),
            fields,
        );
    }
    let mut hash = DefaultHasher::new();
    release.hash(&mut hash);
    result.stdout.hash(&mut hash);
    metadata.hash(&mut hash);
    sysroot.hash(&mut hash);
    let compiler = env::current_exe().map_err(|e| e.to_string())?;
    fs::metadata(compiler)
        .and_then(|m| m.modified())
        .map_err(|e| e.to_string())?
        .hash(&mut hash);
    for name in [
        "PATH",
        "CC",
        "CFLAGS",
        "AR",
        "CXX",
        "CXXFLAGS",
        "SDKROOT",
        "INCLUDE",
        "LIB",
        "LIBPATH",
        "MACOSX_DEPLOYMENT_TARGET",
    ] {
        env::var_os(name).hash(&mut hash);
    }
    fs::create_dir_all(&out).map_err(|e| e.to_string())?;
    let lock = fs::File::create(out.join(".lock")).map_err(|e| e.to_string())?;
    match lock.try_lock() {
        Ok(()) => {}
        Err(fs::TryLockError::WouldBlock) => {
            return Err(format!("another build is using {}", out.display()));
        }
        Err(fs::TryLockError::Error(e)) => return Err(e.to_string()),
    }
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(move || -> Result<(), String> {
            let mut graph = Graph {
                frontend: Frontend::default(),
                pending: HashMap::new(),
                root: 0,
                restored: false,
                snapshot: None,
                release,
                target,
                cfg,
                out,
                triple,
                units: plan.units,
                packages,
                stamp: hash.finish(),
            };
            let mut targets = Vec::new();
            for index in plan.roots {
                let t = &graph.units[index].target;
                let shared = t.crate_types.iter().any(|s| s == "cdylib");
                let name = if shared {
                    format!(
                        "{}{}{}",
                        consts::DLL_PREFIX,
                        t.name.replace('-', "_"),
                        consts::DLL_SUFFIX
                    )
                } else if t.crate_types.iter().any(|s| s == "bin") {
                    format!("{}{}", t.name, consts::EXE_SUFFIX)
                } else {
                    continue;
                };
                targets.push((index, name, shared));
            }
            if targets.is_empty() {
                return Err("no binary or cdylib targets found".into());
            }
            for (index, name, shared) in targets {
                let dest = graph.out.join(&name);
                let record = graph.out.join(format!("{name}.inputs"));
                if let Ok(bytes) = fs::read(&record)
                    && let Ok(inputs) = serde_json::from_slice::<Inputs>(&bytes)
                    && inputs.files.contains_key(&dest)
                    && inputs.current(&graph)
                {
                    eprintln!("       Fresh {name}");
                    continue;
                }
                if record.exists() {
                    fs::remove_file(&record).map_err(|e| e.to_string())?;
                }
                eprintln!("     Loading {name}");
                let start = std::time::Instant::now();
                graph.root = index;
                graph.frontend = Frontend::default();
                graph.restored = false;
                graph.snapshot = None;
                if let Some(cached) = graph.restore() {
                    graph.frontend = cached;
                    graph.restored = true;
                    if env::var_os("RUSHC_TIMINGS").is_some() {
                        eprintln!(
                            "   Reused {} resolved crates for {name}",
                            graph.frontend.loaded.len()
                        );
                    }
                } else {
                    graph.frontend.session = Session::new();
                    for lib in ["core", "alloc", "std", "proc_macro"] {
                        if let Some(i) = graph
                            .units
                            .iter()
                            .position(|u| u.is_std && u.target.name == lib)
                        {
                            let id = graph.load(i)?;
                            graph.frontend.library.push((lib.to_owned(), id, false));
                        }
                    }
                }
                if release
                    && !graph.restored
                    && std::thread::available_parallelism().is_ok_and(|n| n.get() > 1)
                {
                    let mut todo = vec![index];
                    let mut seen = BTreeSet::new();
                    while let Some(owner) = todo.pop() {
                        if graph.pending.len() == 2 {
                            break;
                        }
                        let unit = &graph.units[owner];
                        if !seen.insert(owner) || unit.is_std || unit.mode == "run-custom-build" {
                            continue;
                        }
                        todo.extend(unit.dependencies.iter().map(|dep| dep.index));
                        if owner == index || !unit.pkg_id.starts_with("registry+") {
                            continue;
                        }
                        let Some((run, build)) = graph.script(owner)? else {
                            continue;
                        };
                        if graph.pending.contains_key(&run)
                            || graph.units[run]
                                .dependencies
                                .iter()
                                .any(|dep| dep.index != build && !graph.units[dep.index].is_std)
                            || !graph.units[build]
                                .dependencies
                                .iter()
                                .any(|dep| graph.units[dep.index].target.name == "cc")
                        {
                            continue;
                        }
                        let (root, mut options) = graph.options(owner)?;
                        graph.build_script(run, build, &root, &mut options, Script::Prefetch)?;
                    }
                }
                let id = graph.load(index)?;
                if env::var_os("RUSHC_TIMINGS").is_some() {
                    eprintln!("   Loaded {name} in {:.3}s", start.elapsed().as_secs_f64());
                }
                eprintln!("   Compiling {name} with rushc");
                graph.emit(id, dest.clone(), shared)?;
                if let Some(inputs) = graph.inputs(Some(&dest))
                    && let Ok(bytes) = serde_json::to_vec(&inputs)
                {
                    fs::write(record, bytes).map_err(|e| e.to_string())?;
                }
            }
            Ok(())
        })
        .map_err(|e| e.to_string())?
        .join()
        .map_err(|_| "internal error compiling workspace")??;
    eprintln!(
        "    Finished native build in {:.2}s",
        started.elapsed().as_secs_f64()
    );
    Ok(true)
}

enum Script {
    Dependency,
    Target,
    Prefetch,
}

struct Graph {
    pending: HashMap<usize, std::thread::JoinHandle<Result<String, String>>>,
    frontend: Frontend,
    root: usize,
    restored: bool,
    snapshot: Option<u64>,
    release: bool,
    target: Target,
    cfg: Vec<String>,
    out: PathBuf,
    triple: &'static str,
    units: Vec<Unit>,
    packages: HashMap<String, HashMap<String, String>>,
    stamp: u64,
}

#[derive(Default, Serialize, Deserialize)]
struct Frontend {
    session: Session,
    loaded: HashMap<usize, CrateId>,
    library: Vec<(String, CrateId, bool)>,
    links: HashMap<CrateId, BTreeSet<String>>,
    search: Vec<String>,
    metadata: HashMap<usize, Vec<(String, String)>>,
    scripts: HashMap<usize, String>,
    roots: HashMap<usize, PathBuf>,
}

#[derive(Serialize, Deserialize)]
struct Inputs {
    stamp: u64,
    files: HashMap<PathBuf, Option<u64>>,
    scripts: Vec<(PathBuf, String, String)>,
}

impl Inputs {
    fn current(&self, graph: &Graph) -> bool {
        if self.stamp != graph.stamp
            || self
                .scripts
                .iter()
                .any(|(root, text, stamp)| graph.script_stamp(root, text) != *stamp)
        {
            return false;
        }
        let current = |(path, expected): (&PathBuf, &Option<u64>)| match expected {
            None => !path.is_file(),
            Some(hash) => fs::read(path).is_ok_and(|bytes| input_hash(&bytes) == *hash),
        };
        let workers = std::thread::available_parallelism()
            .map_or(1, usize::from)
            .min(4);
        if workers == 1 || self.files.len() < 256 {
            return self.files.iter().all(current);
        }
        let files = self.files.iter().collect::<Vec<_>>();
        std::thread::scope(|scope| {
            let jobs = files
                .chunks(files.len().div_ceil(workers))
                .map(|chunk| scope.spawn(move || chunk.iter().copied().all(current)))
                .collect::<Vec<_>>();
            jobs.into_iter().all(|job| job.join().unwrap())
        })
    }
}

impl Drop for Graph {
    fn drop(&mut self) {
        for (_, job) in self.pending.drain() {
            let _ = job.join();
        }
    }
}

impl Graph {
    fn restore(&mut self) -> Option<Frontend> {
        let file = self.out.join(format!("frontend-{}", self.root));
        let bytes = fs::read(file).ok()?;
        let (header, mut data) = bytes.split_at_checked(8)?;
        if header != (input_hash(data) ^ self.stamp).to_le_bytes() {
            return None;
        }
        let inputs: Inputs = bincode::options().deserialize_from(&mut data).ok()?;
        if !inputs.current(self) {
            return None;
        }
        let frontend = bincode::options().deserialize(data).ok()?;
        self.snapshot = Some(u64::from_le_bytes(header.try_into().ok()?));
        Some(frontend)
    }

    fn save_frontend(&mut self, script: Option<&Path>) -> Result<(), String> {
        let Some(inputs) = self.inputs(script) else {
            return Ok(());
        };
        let mut bytes = vec![0; 8];
        bincode::options()
            .serialize_into(&mut bytes, &(inputs, &self.frontend))
            .map_err(|e| e.to_string())?;
        let check = input_hash(&bytes[8..]) ^ self.stamp;
        bytes[..8].copy_from_slice(&check.to_le_bytes());
        self.snapshot = Some(check);
        fs::write(self.out.join(format!("frontend-{}", self.root)), bytes)
            .map_err(|e| e.to_string())
    }

    fn inputs(&self, dest: Option<&Path>) -> Option<Inputs> {
        let mut files = HashMap::new();
        let mut scripts = Vec::new();
        let mut pending = vec![self.root];
        pending.extend(
            self.units
                .iter()
                .enumerate()
                .filter_map(|(i, u)| u.is_std.then_some(i)),
        );
        let mut seen = BTreeSet::new();
        while let Some(i) = pending.pop() {
            if !seen.insert(i) {
                continue;
            }
            let unit = &self.units[i];
            pending.extend(unit.dependencies.iter().map(|dep| dep.index));
            if let Some(&id) = self.frontend.loaded.get(&i) {
                files.extend(self.frontend.session.crates[id as usize].inputs.clone());
            }
            if let Some(text) = self.frontend.scripts.get(&i) {
                let root = &self.frontend.roots[&i];
                if !unit.pkg_id.starts_with("registry+")
                    && !text.lines().any(|line| {
                        line.strip_prefix("cargo:")
                            .is_some_and(|v| v.trim_start_matches(':').starts_with("rerun-if-"))
                    })
                {
                    return None;
                }
                scripts.push((root.clone(), text.clone(), self.script_stamp(root, text)));
            }
        }
        if let Some(dest) = dest {
            files.insert(dest.to_owned(), Some(input_hash(&fs::read(dest).ok()?)));
        }
        Some(Inputs {
            stamp: self.stamp,
            files,
            scripts,
        })
    }

    fn script_stamp(&self, root: &Path, text: &str) -> String {
        let mut hash = DefaultHasher::new();
        self.stamp.hash(&mut hash);
        text.hash(&mut hash);
        let registry = root.join(".cargo-ok").is_file();
        let mut seen = BTreeSet::new();
        for line in text.lines() {
            let Some(value) = line.strip_prefix("cargo:") else {
                continue;
            };
            let value = value.trim_start_matches(':');
            if let Some(name) = value.strip_prefix("rerun-if-env-changed=") {
                env::var_os(name).hash(&mut hash);
            } else if let Some(path) = value.strip_prefix("rerun-if-changed=") {
                let path = root.join(path);
                if registry {
                    fs::metadata(path)
                        .and_then(|m| m.modified())
                        .ok()
                        .hash(&mut hash);
                    continue;
                }
                let mut pending = vec![path];
                while let Some(path) = pending.pop() {
                    path.hash(&mut hash);
                    if path.is_dir() {
                        if let Ok(dir) = fs::canonicalize(&path)
                            && seen.insert(dir)
                            && let Ok(entries) = fs::read_dir(&path)
                        {
                            let mut children: Vec<_> =
                                entries.flatten().map(|e| e.path()).collect();
                            children.sort();
                            pending.extend(children);
                        }
                    } else {
                        fs::read(path).ok().hash(&mut hash);
                    }
                }
            }
        }
        hash.finish().to_string()
    }

    fn emit(&mut self, id: CrateId, dest: PathBuf, shared: bool) -> Result<(), String> {
        let start = std::time::Instant::now();
        let mut program = Program::new(Solver::new(&mut self.frontend.session), id);
        let indexed = start.elapsed();
        if !self.release {
            program.checked.insert(id);
        }
        let mut output = codegen::generate(
            &mut program,
            Target {
                shared,
                ..self.target
            },
            !shared,
            (dest.parent() == Some(&self.out))
                .then(|| (dest.with_added_extension("code"), self.stamp, self.snapshot)),
            self.release,
        )
        .map_err(|e| format!("{}: {e}", dest.display()))?;
        output
            .libraries
            .extend(self.frontend.links[&id].iter().cloned());
        let emitted = start.elapsed();
        if !link_object(output, dest, shared, &self.frontend.search, self.release)? {
            return Err("native link failed".into());
        }
        if env::var_os("RUSHC_TIMINGS").is_some() {
            eprintln!(
                "   Index {:.3}s, generate {:.3}s, link {:.3}s",
                indexed.as_secs_f64(),
                (emitted - indexed).as_secs_f64(),
                (start.elapsed() - emitted).as_secs_f64()
            );
        }
        Ok(())
    }

    fn script(&self, index: usize) -> Result<Option<(usize, usize)>, String> {
        let unit = &self.units[index];
        let Some(run) = unit
            .dependencies
            .iter()
            .map(|dep| dep.index)
            .find(|&i| self.units[i].mode == "run-custom-build")
        else {
            return Ok(None);
        };
        let build = self.units[run]
            .dependencies
            .iter()
            .map(|dep| dep.index)
            .find(|&i| self.units[i].pkg_id == unit.pkg_id && self.units[i].mode == "build")
            .ok_or_else(|| format!("missing build script for {}", unit.pkg_id))?;
        Ok(Some((run, build)))
    }

    fn options(&self, index: usize) -> Result<(PathBuf, Options), String> {
        let unit = &self.units[index];
        let t = &unit.target;
        let root = t
            .src_path
            .ancestors()
            .skip(1)
            .find(|p| p.join("Cargo.toml").is_file())
            .ok_or_else(|| format!("no manifest for {}", t.src_path.display()))?
            .to_owned();
        let (source, spec) = unit
            .pkg_id
            .rsplit_once('#')
            .ok_or("missing Cargo package ID")?;
        let (package, version) = spec
            .rsplit_once('@')
            .unwrap_or((source.rsplit('/').next().unwrap(), spec));
        let name = t.name.replace('-', "_");
        let mut options = Options {
            root: t.src_path.clone(),
            edition: t.edition.parse().map_err(|_| "unknown edition")?,
            crate_types: t.crate_types.clone(),
            cfg: unit
                .features
                .iter()
                .map(|f| format!("feature={f:?}"))
                .collect(),
            env: HashMap::from([
                ("CARGO_CRATE_NAME".into(), name.clone()),
                ("CARGO_PKG_NAME".into(), package.to_owned()),
                ("CARGO_PKG_VERSION".into(), version.to_owned()),
                ("CARGO_MANIFEST_DIR".into(), root.display().to_string()),
                (
                    "CARGO_MANIFEST_PATH".into(),
                    root.join("Cargo.toml").display().to_string(),
                ),
            ]),
            name,
            ..Options::default()
        };
        if let Some(fields) = self.packages.get(&unit.pkg_id) {
            options.env.extend(fields.clone());
        }
        if t.crate_types.iter().any(|s| s == "bin") {
            options.env.insert("CARGO_BIN_NAME".into(), t.name.clone());
        }
        let (v, pre) = version.split_once('-').unwrap_or((version, ""));
        let mut parts = v.split('.');
        for key in ["MAJOR", "MINOR", "PATCH", "PRE"] {
            let value = if key == "PRE" {
                pre
            } else {
                parts.next().unwrap_or("")
            };
            options
                .env
                .insert(format!("CARGO_PKG_VERSION_{key}"), value.to_owned());
        }
        Ok((root, options))
    }

    fn load(&mut self, index: usize) -> Result<CrateId, String> {
        if let Some(&id) = self.frontend.loaded.get(&index) {
            return Ok(id);
        }
        let (root, mut options) = self.options(index)?;
        let unit = &self.units[index];
        let package = options.env["CARGO_PKG_NAME"].as_str();
        let version = &options.env["CARGO_PKG_VERSION"];
        let parallel = if unit.pkg_id.starts_with("registry+")
            && package == "cc"
            && unit.features.iter().any(|f| f == "parallel")
        {
            let runner = root.join("src/parallel/command_runner.rs");
            if self.release
                && version.starts_with("1.")
                && fs::read_to_string(&runner).is_ok_and(|source| {
                    source.contains("pub(crate) fn run_commands_in_parallel(")
                        && source.contains("Iterator<Item = Result<Command, Error>>")
                })
            {
                if env::var_os("RUSHC_TIMINGS").is_some() {
                    eprintln!("   Using parallel C compilation for cc {version}");
                }
                Some((runner, include_str!("cc_runner.rs")))
            } else {
                options.cfg.retain(|s| s != "feature=\"parallel\"");
                None
            }
        } else {
            None
        };
        let script = self.script(index)?;
        let deps = unit
            .dependencies
            .iter()
            .filter(|dep| self.units[dep.index].mode != "run-custom-build")
            .map(|dep| (dep.extern_crate_name.clone(), dep.index, !dep.noprelude))
            .collect::<Vec<_>>();
        let is_std = unit.is_std;
        let mut externs = Vec::new();
        for (name, child, prelude) in deps {
            let id = self.load(child)?;
            externs.push((name, id, prelude));
        }
        if !is_std {
            for dep in &self.frontend.library {
                if !externs.iter().any(|d| d.0 == dep.0) {
                    externs.push(dep.clone());
                }
            }
        }
        if let Some((run, script)) = script {
            match options.name.as_str() {
                "libc" | "object" if is_std => {}
                "compiler_builtins" if is_std => options.cfg.extend(
                    [
                        "intrinsics_enabled",
                        "f16_enabled",
                        "f128_enabled",
                        "mem_unaligned",
                    ]
                    .map(String::from),
                ),
                "std" if is_std => {
                    options.cfg.push("backtrace_in_libstd".into());
                    options
                        .env
                        .insert("STD_ENV_ARCH".into(), consts::ARCH.into());
                }
                _ => self.build_script(
                    run,
                    script,
                    &root,
                    &mut options,
                    if index == self.root {
                        Script::Target
                    } else {
                        Script::Dependency
                    },
                )?,
            }
        } else if index == self.root && !self.restored {
            self.save_frontend(None)?;
        }
        if index == self.root
            && let Some(stamp) = &mut self.snapshot
        {
            let mut hash = DefaultHasher::new();
            stamp.hash(&mut hash);
            options.cfg.hash(&mut hash);
            options
                .env
                .iter()
                .collect::<std::collections::BTreeMap<_, _>>()
                .hash(&mut hash);
            if let Some((run, _)) = script {
                self.frontend.scripts.get(&run).hash(&mut hash);
            }
            *stamp = hash.finish();
        }
        let start = self.frontend.session.items.len();
        self.frontend.session.source_override = parallel;
        let id = self.frontend.session.load(&options, &self.cfg, &externs);
        self.frontend.session.source_override = None;
        let mut links = options.links.iter().cloned().collect::<BTreeSet<_>>();
        for data in &self.frontend.session.items[start..] {
            if !matches!(data.item.kind, ItemKind::Extern(..)) {
                continue;
            }
            let tokens = &self.frontend.session.buffers[data.buffer as usize];
            for meta in &data.metas {
                let attr = &tokens[meta.start as usize..meta.end as usize];
                let text = |i: usize| self.frontend.session.interner.text(attr[i].symbol);
                if text(0) != "link" {
                    continue;
                }
                if let Some((name, false)) = codegen::link_attribute((1..attr.len()).map(text)) {
                    links.insert(name);
                }
            }
        }
        for (_, dep, _) in &externs {
            links.extend(self.frontend.links[dep].iter().cloned());
        }
        self.frontend.links.insert(id, links);
        diagnostics(&self.frontend.session).map_err(|e| format!("{}: {e}", options.name))?;
        self.frontend.loaded.insert(index, id);
        Ok(id)
    }

    fn build_script(
        &mut self,
        run: usize,
        index: usize,
        root: &Path,
        options: &mut Options,
        mode: Script,
    ) -> Result<(), String> {
        let target_script = matches!(mode, Script::Target);
        let package = &options.env["CARGO_PKG_NAME"];
        let out = self.out.join("build").join(format!("{package}-{run}"));
        fs::create_dir_all(&out).map_err(|e| e.to_string())?;
        let stamp = out.join("rushc-stamp");
        let cache = out.join("rushc-output");
        let registry = self.units[run].pkg_id.starts_with("registry+");
        let text = if let Some(output) = self.frontend.scripts.get(&run) {
            output.clone()
        } else if let Some(job) = self.pending.remove(&run) {
            job.join()
                .map_err(|_| format!("{package} build script worker stopped"))??
        } else if registry
            && let Ok(text) = fs::read_to_string(&cache)
            && fs::read_to_string(&stamp).is_ok_and(|s| s == self.script_stamp(root, &text))
        {
            text
        } else {
            if stamp.exists() {
                fs::remove_file(&stamp).map_err(|e| e.to_string())?;
            }
            let exe = if target_script {
                out.join(format!("build-script-{}{}", self.root, consts::EXE_SUFFIX))
            } else {
                out.join(format!("build-script{}", consts::EXE_SUFFIX))
            };
            if !target_script || !self.restored {
                eprintln!("   Compiling {package} build script with rushc");
                let id = self.load(index)?;
                self.emit(id, exe.clone(), false)?;
                if target_script {
                    self.save_frontend(Some(&exe))?;
                }
            }
            let mut cmd = Command::new(&exe);
            if self.release {
                cmd.env("RUSHC_NATIVE_RELEASE", "1");
            } else {
                cmd.env_remove("RUSHC_NATIVE_RELEASE");
            }
            for dep in &self.units[run].dependencies {
                if let Some(data) = self.frontend.metadata.get(&dep.index) {
                    cmd.envs(data.iter().map(|(k, v)| (k, v)));
                }
            }
            let mut vars = HashMap::<String, String>::new();
            for setting in &self.cfg {
                let (key, value) = setting.split_once('=').unwrap_or((setting, ""));
                let entry = vars
                    .entry(format!("CARGO_CFG_{}", key.to_ascii_uppercase()))
                    .or_default();
                if !entry.is_empty() {
                    entry.push(',');
                }
                entry.push_str(value.trim_matches('"'));
            }
            for f in &self.units[index].features {
                cmd.env(
                    format!("CARGO_FEATURE_{}", f.to_ascii_uppercase().replace('-', "_")),
                    "1",
                );
            }
            cmd.current_dir(root)
                .envs(&options.env)
                .envs(vars)
                .env("RUSTC", env::current_exe().map_err(|e| e.to_string())?)
                .env("RUSHC_CARGO_QUERY", "1")
                .env("TARGET", self.triple)
                .env("HOST", self.triple)
                .env("OPT_LEVEL", if self.release { "3" } else { "0" })
                .env("DEBUG", if self.release { "false" } else { "true" })
                .env("PROFILE", if self.release { "release" } else { "debug" })
                .env(
                    "NUM_JOBS",
                    std::thread::available_parallelism()
                        .map_or(1, usize::from)
                        .to_string(),
                )
                .env("CARGO_ENCODED_RUSTFLAGS", "")
                .env("OUT_DIR", &out);
            let package = package.clone();
            let mut execute = move || {
                let start = std::time::Instant::now();
                let result = cmd
                    .output()
                    .map_err(|e| format!("{}: {e}", exe.display()))?;
                if env::var_os("RUSHC_TIMINGS").is_some() {
                    eprintln!(
                        "   Ran {package} build script in {:.3}s",
                        start.elapsed().as_secs_f64()
                    );
                }
                if !result.status.success() {
                    return Err(format!(
                        "{package} build script {}: {}",
                        result.status,
                        String::from_utf8_lossy(&result.stderr)
                    ));
                }
                String::from_utf8(result.stdout).map_err(|e| e.to_string())
            };
            if matches!(mode, Script::Prefetch) {
                let job = std::thread::Builder::new()
                    .spawn(execute)
                    .map_err(|e| e.to_string())?;
                self.pending.insert(run, job);
                return Ok(());
            }
            execute()?
        };
        if matches!(mode, Script::Prefetch) {
            return Ok(());
        }
        let manifest = fs::read_to_string(root.join("Cargo.toml")).map_err(|e| e.to_string())?;
        let links = manifest
            .lines()
            .filter_map(|l| l.split_once('='))
            .find(|(key, _)| key.trim() == "links")
            .map(|(_, v)| {
                v.trim()
                    .trim_matches(['\'', '"'])
                    .replace('-', "_")
                    .to_ascii_uppercase()
            });
        let mut metadata = Vec::new();
        options
            .env
            .insert("OUT_DIR".into(), out.display().to_string());
        for line in text.lines() {
            let Some(line) = line.strip_prefix("cargo:") else {
                continue;
            };
            let Some((key, value)) = line.trim_start_matches(':').split_once('=') else {
                continue;
            };
            match key {
                "rustc-cfg" => options.cfg.push(value.into()),
                "rustc-link-lib" => options.links.push(value.into()),
                "rustc-link-search" => self.frontend.search.push(value.into()),
                "rustc-env" => {
                    if let Some((k, v)) = value.split_once('=') {
                        options.env.insert(k.into(), v.into());
                    }
                }
                "error" => return Err(value.into()),
                _ if let Some(prefix) = &links
                    && !key.starts_with("rustc-")
                    && !key.starts_with("rerun-")
                    && key != "warning" =>
                {
                    let (key, value) = if key == "metadata" {
                        value
                            .split_once('=')
                            .ok_or("invalid build script metadata")?
                    } else {
                        (key, value)
                    };
                    metadata.push((
                        format!(
                            "DEP_{prefix}_{}",
                            key.to_ascii_uppercase().replace('-', "_")
                        ),
                        value.to_owned(),
                    ));
                }
                _ => {}
            }
        }
        if registry && !stamp.exists() {
            fs::write(cache, &text).map_err(|e| e.to_string())?;
            fs::write(stamp, self.script_stamp(root, &text)).map_err(|e| e.to_string())?;
        }
        self.frontend.metadata.insert(run, metadata);
        self.frontend.roots.insert(run, root.to_owned());
        self.frontend.scripts.insert(run, text);
        Ok(())
    }
}
