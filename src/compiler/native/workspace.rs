use super::{Options, Program, Session, Solver, Target, codegen, diagnostics, link_object};
use crate::compiler::ast::ItemKind;
use crate::compiler::resolve::{CrateId, unquote};
use std::collections::HashMap;
use std::env::{self, consts};
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub fn record(rustc: OsString, args: Vec<OsString>) -> Result<bool, String> {
    if env::var_os("CARGO_CRATE_NAME").is_some()
        && args
            .iter()
            .any(|a| a.to_string_lossy().starts_with("extra-filename=-"))
    {
        let words = args
            .iter()
            .map(|a| a.to_string_lossy().into_owned())
            .collect::<Vec<_>>();
        let options = Options::parse(words.iter().cloned())?;
        let root = options.target.is_some()
            && env::var_os("CARGO_PRIMARY_PACKAGE").is_some()
            && options
                .crate_types
                .iter()
                .any(|t| matches!(t.as_str(), "bin" | "cdylib"));
        let dir = PathBuf::from(env::var_os("RUSHC_CARGO_INPUTS").unwrap());
        let suffix = options
            .codegen
            .iter()
            .find_map(|c| c.strip_prefix("extra-filename=-"))
            .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
            .ok_or_else(|| format!("missing Cargo fingerprint for {}", options.name))?;
        let roots = PathBuf::from(env::var_os("RUSHC_CARGO_ROOTS").ok_or("missing Cargo roots")?);
        let base = fs::read_to_string(roots.join("environment")).map_err(|e| e.to_string())?;
        let mut fields = vec![
            env::current_dir()
                .map_err(|e| e.to_string())?
                .display()
                .to_string(),
        ];
        fields.extend(words);
        fields.push(String::new());
        for (key, value) in env::vars_os() {
            let Some(key) = key.to_str() else { continue };
            if key.starts_with("CARGO_PKG_")
                || matches!(
                    key,
                    "CARGO_MANIFEST_DIR"
                        | "CARGO_BIN_NAME"
                        | "CARGO_CRATE_NAME"
                        | "CARGO_MANIFEST_PATH"
                        | "OUT_DIR"
                )
                || !base.split('\0').any(|name| name == key) && !key.starts_with("RUSHC_")
            {
                fields.push(format!("{key}={}", value.to_string_lossy()));
            }
        }
        let path = if root { roots } else { dir }.join(suffix);
        fs::write(&path, fields.join("\0")).map_err(|e| format!("{}: {e}", path.display()))?;
        if root {
            return Ok(true);
        }
    }
    Command::new(rustc)
        .args(args)
        .status()
        .map(|s| s.success())
        .map_err(|e| e.to_string())
}

fn read(path: &Path) -> Result<Options, String> {
    let input = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut fields = input.split('\0');
    let cwd = Path::new(fields.next().unwrap());
    let mut options = Options::parse(
        fields
            .by_ref()
            .take_while(|s| !s.is_empty())
            .map(String::from),
    )?;
    options.root = cwd.join(&options.root);
    options.env = fields
        .filter_map(|kv| kv.split_once('='))
        .map(|(k, v)| (k.to_owned(), v.to_owned()))
        .collect();
    Ok(options)
}

struct Graph {
    dir: PathBuf,
    cfg: Vec<String>,
    loaded: HashMap<String, CrateId>,
    session: Session,
    links: HashMap<CrateId, std::collections::BTreeSet<String>>,
}

impl Graph {
    fn load(&mut self, options: &Options) -> Result<CrateId, String> {
        let mut externs = Vec::new();
        let mut deps = options.externs.iter().collect::<Vec<_>>();
        deps.sort_by_key(|dep| dep.in_prelude);
        for dep in deps {
            let key = if let Some(path) = &dep.path {
                path.file_stem()
                    .and_then(|v| v.to_str())
                    .and_then(|v| v.rsplit_once('-'))
                    .filter(|(_, s)| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
                    .ok_or_else(|| format!("unknown Cargo artifact {}", path.display()))?
                    .1
            } else {
                &dep.name
            };
            let id = if let Some(id) = self.loaded.get(key) {
                *id
            } else {
                let child = read(&self.dir.join(key))?;
                let id = self.load(&child)?;
                self.loaded.insert(key.to_owned(), id);
                id
            };
            externs.push((dep.name.clone(), id, dep.in_prelude));
        }
        for name in ["core", "alloc", "std", "proc_macro"] {
            if let Some(&id) = self.loaded.get(name)
                && !externs.iter().any(|(n, _, _)| n == name)
            {
                externs.push((name.to_owned(), id, false));
            }
        }
        let start = self.session.items.len();
        let id = self.session.load(options, &self.cfg, &externs);
        let mut links = options
            .links
            .iter()
            .map(|s| s.rsplit('=').next().unwrap().to_owned())
            .collect::<std::collections::BTreeSet<_>>();
        for data in &self.session.items[start..] {
            if !matches!(data.item.kind, ItemKind::Extern(..)) {
                continue;
            }
            let tokens = &self.session.buffers[data.buffer as usize];
            for meta in &data.metas {
                let attr = &tokens[meta.start as usize..meta.end as usize];
                let text = |i: usize| self.session.interner.text(attr[i].symbol);
                if text(0) != "link" {
                    continue;
                }
                let mut library = None;
                let mut raw = false;
                for i in 1..attr.len().saturating_sub(2) {
                    match text(i) {
                        "name" => library = unquote(text(i + 2)),
                        "kind" => raw = unquote(text(i + 2)).as_deref() == Some("raw-dylib"),
                        _ => {}
                    }
                }
                if !raw && let Some(name) = library {
                    links.insert(name);
                }
            }
        }
        for (_, dep, _) in &externs {
            links.extend(self.links[dep].iter().cloned());
        }
        self.links.insert(id, links);
        diagnostics(&self.session).map_err(|e| format!("{}: {e}", options.name))?;
        if matches!(
            options.name.as_str(),
            "core" | "alloc" | "std" | "proc_macro"
        ) {
            self.loaded.insert(options.name.clone(), id);
        }
        Ok(id)
    }
}

pub fn compile(
    manifest: PathBuf,
    args: Vec<String>,
    target: Target,
    cfg: Vec<String>,
    host: String,
) -> Result<bool, String> {
    if args.iter().any(|a| {
        !matches!(a.as_str(), "--locked" | "--offline" | "--frozen") && !a.starts_with("--package=")
    }) {
        return Err(
            "native workspace supports --package=NAME, --locked, --offline or --frozen".into(),
        );
    }
    let manifest = std::path::absolute(manifest).map_err(|e| e.to_string())?;
    let out = manifest
        .parent()
        .ok_or("invalid manifest path")?
        .join("target/rushc-native");
    let dir = out.join("inputs");
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_nanos();
    let roots = dir.join(format!("roots-{}-{nonce}", std::process::id()));
    fs::create_dir(&roots).map_err(|e| e.to_string())?;
    let keys = env::vars_os()
        .map(|(k, _)| k.to_string_lossy().into_owned())
        .collect::<Vec<_>>();
    fs::write(roots.join("environment"), keys.join("\0")).map_err(|e| e.to_string())?;
    let mut cargo = Command::new("cargo");
    cargo.arg("check");
    if !args.iter().any(|a| a.starts_with("--package=")) {
        cargo.arg("--workspace");
    }
    let status = cargo
        .args(["-Zbuild-std", "--target"])
        .arg(host)
        .arg("--target-dir")
        .arg(out.join("cargo"))
        .arg("--manifest-path")
        .arg(manifest)
        .args(args)
        .env("RUSTC_BOOTSTRAP", "1")
        .env("CARGO_PROFILE_DEV_PANIC", "abort")
        .env(
            "RUSTC_WRAPPER",
            env::current_exe().map_err(|e| e.to_string())?,
        )
        .env_remove("RUSTC_WORKSPACE_WRAPPER")
        .env("RUSHC_CARGO_INPUTS", &dir)
        .env("RUSHC_CARGO_ROOTS", &roots)
        .status()
        .map_err(|e| e.to_string())?;
    fs::remove_file(roots.join("environment")).map_err(|e| e.to_string())?;
    let mut inputs = Vec::new();
    for entry in fs::read_dir(&roots).map_err(|e| e.to_string())? {
        let path = entry.map_err(|e| e.to_string())?.path();
        if path
            .file_name()
            .unwrap()
            .to_string_lossy()
            .bytes()
            .all(|b| b.is_ascii_hexdigit())
        {
            inputs.push(read(&path)?);
            fs::remove_file(path).map_err(|e| e.to_string())?;
        }
    }
    fs::remove_dir(roots).map_err(|e| e.to_string())?;
    if !status.success() {
        return Ok(false);
    }
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(move || {
            let mut graph = Graph {
                dir,
                cfg,
                loaded: HashMap::new(),
                session: Session::new(),
                links: HashMap::new(),
            };
            let mut targets = Vec::new();
            for options in inputs {
                let krate = graph.load(&options)?;
                targets.push((krate, options));
            }
            if targets.is_empty() {
                return Err("no binary or cdylib targets found".into());
            }
            let mut ok = true;
            for (krate, options) in targets {
                let shared = options.crate_types.iter().any(|kind| kind == "cdylib");
                let name = if shared {
                    format!(
                        "{}{}{}",
                        consts::DLL_PREFIX,
                        options.name,
                        consts::DLL_SUFFIX
                    )
                } else {
                    format!(
                        "{}{}",
                        options.env.get("CARGO_BIN_NAME").unwrap_or(&options.name),
                        consts::EXE_SUFFIX
                    )
                };
                eprintln!("   Compiling {name} with rushc");
                let mut program = Program::new(Solver::new(&mut graph.session), krate);
                program.checked.insert(krate);
                match codegen::generate(&mut program, Target { shared, ..target }, !shared) {
                    Ok(mut output) => {
                        output.libraries.extend(graph.links[&krate].iter().cloned());
                        ok &= link_object(output, out.join(name), shared, &options.search)?;
                    }
                    Err(error) => {
                        eprintln!("rushc: {name}: {error}");
                        graph.session.problems.clear();
                        ok = false;
                    }
                }
            }
            Ok(ok)
        })
        .map_err(|e| e.to_string())?
        .join()
        .map_err(|_| "internal error compiling workspace")?
}
