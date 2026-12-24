mod cargo;
mod compiler;
mod watch;

use std::process::ExitCode;

const USAGE: &str = "\
Usage: rushc <command> [cargo options]

  build     Fast build into target/rushc
  run       Fast build, then run
  check     Type-check only
  native    Compile Rust for x64 or ARM64 (native input.rs [-o file] [--emit=obj])
            Compile workspace targets (native --manifest-path Cargo.toml)
  watch     Fast build on every save
  release   The project's own release build, for shipping
            Use release --fast for incremental optimized builds without LTO";

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let command = args.next().unwrap_or_default();
    let rest: Vec<_> = args.collect();
    let result = match command.to_str() {
        _ if std::env::var_os("RUSHC_CARGO_QUERY").is_some() => {
            compiler::native::query(std::iter::once(command).chain(rest).collect())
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
