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
| `rushc native src/main.rs` | Compile a standalone Rust file for x64 or ARM64 |
| `rushc native --manifest-path Cargo.toml` | Compile workspace binaries and cdylibs for the host |
| `rushc watch` | Fast build on every save |
| `rushc release` | The project's own release build, for shipping |
| `rushc release --fast` | Optimized rebuilds in `target/rushc-release` with incremental compilation, 16 codegen units and LTO disabled |

The Cargo commands pass extra arguments to Cargo.

## Native compiler

```
rustup component add rust-src
rushc native main.rs -o demo
rushc native lib.rs --edition=2024 --emit=obj -o lib.o
```

Native mode uses Rushc's Rust frontend and machine code generators. It can emit x64 and ARM64 objects for Windows MSVC, Linux GNU and macOS. Use `--emit=obj --target aarch64-unknown-linux-gnu` to cross-compile an object. Linking requires a host C linker driver (`clang` with LLD on MSVC, `cc` elsewhere).

Use a parameterless `fn main()` for an executable, or export functions with `#[unsafe(no_mangle)] pub extern "C" fn` for a C caller. Standalone files use the `core` prelude.

For a Cargo workspace, install `rust-src` and run `rushc native --manifest-path Cargo.toml --locked`. Add `--package=NAME` to select one package. Outputs go in `target/rushc-native` beside the manifest. Windows raw DLL imports require `llvm-dlltool`.

`rushc native --manifest-path Cargo.toml --locked --release` writes to `target/rushc-native/release`. It disables debug assertions and ordinary runtime overflow checks, folds integer constants, asks C build scripts for optimization level 3 and enables dead stripping at link time. This experimental profile has fixed settings. It does not implement Cargo's LTO or all project profile overrides.

For release builds using the `parallel` feature of supported registry versions of `cc` 1.x, Rushc substitutes a synchronous worker pool for the async command runner in memory. It runs up to 16 C compiler processes, limited by available CPUs. Other versions keep serial compilation. Set `RUSHC_TIMINGS=1` to see which runner Rushc selected and how long each build script took.

Native workspace builds skip unchanged targets. After a target edit, Rushc can reuse resolved dependencies and the compiled build script. It reruns the target's build script and parses the target again.

Rushc can recheck an edited function, method or trait default once and lower each compiled specialization. This includes type and const generics, calls to newly reached local functions and many expression macros. For closure arguments it rechecks the enclosing function to recover the closure type. It also checks edited bodies with no callers.

For simple private functions, a signature change also rechecks direct callers. Indirect calls, edits to closure definitions, macros that declare items, changes to line positions and unsupported specializations can trigger a full pass. That pass can still reuse cached machine code. A dependency edit invalidates the target's dependency snapshot.

Set `RUSHC_TIMINGS=1` to print stage timings and reuse counts. The `Bodies` line counts source bodies checked, then compiled instances lowered and reused. The `Functions` count covers machine code generation for the bodies sent to the backend. Dependency and object snapshots can take hundreds of MiB per target. Removing `target/rushc-native` clears the native cache.

Workspace mode uses Cargo's unstable unit graph and package metadata. Rushc answers Cargo's compiler queries, builds and runs build scripts, and compiles reachable Rust code from source, including the standard library. Native dependencies can require additional C build tools. The first build needs access to the dependencies in both the workspace and standard library lockfiles.

Building Rushc itself uses rustc. Once built, `rushc native` needs the Rust library sources and, for workspaces, Cargo. It looks for `lib/rustlib/src/rust/library` and `bin/cargo` under `RUSHC_SYSROOT`, then beside a bundled `bin/rushc`, then in the toolchain selected by rustup. To use a local build without installing it, run `cargo build --release --locked` and put `target/release` first on your PATH.

Run `bash scripts/package.sh` to build `target/rushc-<target>.tar.gz` for the current host. Install `rust-src` first.

Run CI manually to test all six archives and download a preview of `rushc.json` without publishing. Each runner installs its archive through the pinned Equicord installer, builds a release, then rebuilds offline. Plugins register, start and stop in isolated QuickJS contexts with a mock host. This does not verify compatibility with a live client. A successful `v*` tag push publishes the archives and their SHA-256 hashes in `rushc.json` to GitHub Releases.

Extract `rushc-<target>.tar.gz` for x64 or ARM64 on Windows, Linux or macOS and put its `bin` directory first on your PATH. Keep the adjacent `lib` directory in place. The archive includes Cargo and the library sources. Other Rushc commands still need a Rust toolchain.

Native mode is experimental. It uses aborting panics, traps on failed assertions and checked overflow, and lacks full borrow checking and general procedural macro support. A successful link does not establish runtime compatibility.

## Security

- Building a project runs its build scripts and macros, same as cargo. Only build code you trust.
- Ship `rushc release` output only. It uses the project's own profile and lockfile, and refuses `--config` and `--profile`.
- No unsafe code, no background service, no shared cache.
