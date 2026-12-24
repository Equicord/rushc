mod cargo;
mod compiler;
mod watch;

use std::process::ExitCode;

const USAGE: &str = "\
Usage: rushc <command> [cargo options]

  build     Fast build into target/rushc
  run       Fast build, then run
  check     Type-check only
  native    Compile a Rust file for x64 (native input.rs [-o file] [--emit=obj])
            Compile workspace targets (native --manifest-path Cargo.toml)
  watch     Fast build on every save
  release   The project's own release build, for shipping";

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let command = args.next().unwrap_or_default();
    let rest: Vec<_> = args.collect();
    let result = match command.to_str() {
        _ if std::env::var_os("RUSHC_CARGO_INPUTS").is_some()
            && std::path::Path::new(&command)
                .file_stem()
                .is_some_and(|name| name == "rustc") =>
        {
            compiler::native::record(command, rest)
        }
        Some("build") => cargo::fast("build", &rest),
        Some("run") => cargo::fast("run", &rest),
        Some("check") => cargo::check(&rest),
        Some("native") => compiler::native::compile(rest),
        Some("watch") => watch::watch(&rest),
        Some("release") => cargo::release(&rest),
        Some("--version" | "-V") => {
            println!("rushc {}", env!("CARGO_PKG_VERSION"));
            return ExitCode::SUCCESS;
        }
        Some("" | "help" | "--help" | "-h") => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        _ => Err(format!("Unknown command {}\n\n{USAGE}", command.display())),
    };
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("rushc: {error}");
            ExitCode::from(2)
        }
    }
}
