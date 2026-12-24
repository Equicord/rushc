# rushc

Recompile Until Something Happens. Fast rebuilds with the real rustc.

```
cargo install --locked --path .
```

| Command | Does |
| --- | --- |
| `rushc build` | Fast build into `target/rushc` |
| `rushc run` | Fast build, then run |
| `rushc check` | Type-check only |
| `rushc native src/main.rs` | Compile a standalone Rust file with the experimental x64 compiler |
| `rushc native --manifest-path Cargo.toml` | Compile workspace binaries and cdylibs with the x64 compiler |
| `rushc watch` | Fast build on every save |
| `rushc release` | The project's own release build, for shipping |

The Cargo commands pass extra arguments to Cargo.

## Native compiler

```
rustup component add rust-src
rushc native main.rs -o demo
rushc native lib.rs --edition=2024 --emit=obj -o lib.o
```

Native mode uses Rushc's Rust frontend and x64 code generator. It queries rustc for the sysroot and target configuration, then loads the source for `core`. Executables need a host C linker driver (`clang` with LLD on MSVC, `cc` elsewhere). Use `--emit=obj --target x86_64-unknown-linux-gnu` to cross-compile an object. Windows and macOS x64 targets are also supported.

Use a parameterless `fn main()` for an executable, or export functions with `#[unsafe(no_mangle)] pub extern "C" fn` for a C caller. Standalone files use the `core` prelude.

For a Cargo workspace, install `rust-src` and run `rushc native --manifest-path Cargo.toml --locked`. Add `--package=NAME` to select one package. Outputs go in `target/rushc-native` beside the manifest. Windows raw DLL imports require `llvm-dlltool`.

Workspace mode uses Cargo and rustc for build scripts, host tools and dependency metadata. Rushc reads Rust sources, including the standard library, and generates x64 code for the selected targets and their reachable Rust dependencies. The host linker combines the generated object with native libraries.

Native mode is experimental. It uses aborting panics, traps on failed assertions and checked overflow, and lacks full borrow checking and general procedural macro support. A successful link does not establish runtime compatibility.

## Security

- Building a project runs its build scripts and macros, same as cargo. Only build code you trust.
- Ship `rushc release` output only. It uses the project's own profile and lockfile, and refuses `--config` and `--profile`.
- No dependencies, no unsafe code, no background service, no shared cache.
