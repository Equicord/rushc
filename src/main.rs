mod cargo;
#[cfg(test)]
mod compiler;
mod watch;

use std::process::ExitCode;

const USAGE: &str = "\
Usage: rushc <command> [cargo options]

  build     Fast build into target/rushc
  run       Fast build, then run
  check     Type-check only
  watch     Fast build on every save
  release   The project's own release build, for shipping";

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let command = args.next().unwrap_or_default();
    let rest: Vec<_> = args.collect();
    let result = match command.to_str() {
        Some("build") => cargo::fast("build", &rest),
        Some("run") => cargo::fast("run", &rest),
        Some("check") => cargo::check(&rest),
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
