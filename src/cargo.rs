use std::env;
use std::ffi::OsString;
use std::path::PathBuf;
use std::process::{Command, Stdio};

pub const PROFILE: &str = "rushc";

const FAST: &[&str] = &[
    "profile.rushc.inherits=\"release\"",
    "profile.rushc.opt-level=1",
    "profile.rushc.lto=\"off\"",
    "profile.rushc.codegen-units=256",
    "profile.rushc.incremental=true",
    "profile.rushc.strip=false",
    "target.x86_64-pc-windows-msvc.linker=\"rust-lld\"",
    "target.aarch64-pc-windows-msvc.linker=\"rust-lld\"",
];

fn command() -> Result<Command, String> {
    let name = format!("cargo{}", env::consts::EXE_SUFFIX);
    let home = env::var_os("CARGO_HOME")
        .map(PathBuf::from)
        .or_else(|| env::home_dir().map(|home| home.join(".cargo")));
    let path = env::var_os("PATH").unwrap_or_default();
    home.map(|home| home.join("bin"))
        .into_iter()
        .chain(env::split_paths(&path))
        .filter(|dir| dir.is_absolute())
        .map(|dir| dir.join(&name))
        .find(|cargo| cargo.is_file())
        .map(Command::new)
        .ok_or_else(|| "cargo was not found. Install Rust from https://rustup.rs".into())
}

fn finish(mut cargo: Command) -> Result<bool, String> {
    cargo
        .status()
        .map(|status| status.success())
        .map_err(|error| format!("Could not start cargo: {error}"))
}

pub fn fast(action: &str, args: &[OsString]) -> Result<bool, String> {
    let mut cargo = command()?;
    cargo.args([action, "--profile", PROFILE]);
    for setting in FAST {
        cargo.args(["--config", setting]);
    }
    cargo.args(args);
    finish(cargo)
}

pub fn check(args: &[OsString]) -> Result<bool, String> {
    let mut cargo = command()?;
    cargo.arg("check").args(args);
    finish(cargo)
}

pub fn release(args: &[OsString]) -> Result<bool, String> {
    let fast = args.first().is_some_and(|arg| arg == "--fast");
    let args = &args[usize::from(fast)..];
    for arg in args {
        let arg = arg.to_string_lossy();
        if arg.starts_with("--config") || arg.starts_with("--profile") {
            return Err(
                "release always uses the project's own settings, remove ".to_owned() + &arg,
            );
        }
    }
    let mut cargo = command()?;
    for (name, _) in env::vars_os() {
        let upper = name.to_string_lossy().to_uppercase();
        if upper == "CARGO_INCREMENTAL" || upper.starts_with("CARGO_PROFILE_RELEASE_") {
            cargo.env_remove(&name);
        }
    }
    cargo.args(["build", "--locked"]);
    if fast {
        cargo.args(["--profile", "rushc-release"]);
        for setting in [
            "profile.rushc-release.inherits=\"release\"",
            "profile.rushc-release.lto=\"off\"",
            "profile.rushc-release.codegen-units=16",
            "profile.rushc-release.incremental=true",
        ] {
            cargo.args(["--config", setting]);
        }
    } else {
        cargo.arg("--release");
    }
    cargo.args(args);
    finish(cargo)
}

pub fn metadata() -> Result<String, String> {
    let output = command()?
        .args(["metadata", "--no-deps", "--format-version", "1"])
        .stderr(Stdio::inherit())
        .output()
        .map_err(|error| format!("Could not start cargo: {error}"))?;
    if !output.status.success() {
        return Err("cargo could not read this project".into());
    }
    String::from_utf8(output.stdout).map_err(|_| "cargo returned unreadable project data".into())
}
