# rushc

Recompile Until Something Happens. Fast rebuilds with the real rustc, plus an experimental native compiler.

```
cargo install --locked --path .
```

## Commands

| Command | Does |
| --- | --- |
| `rushc build` | Fast build into `target/rushc` |
| `rushc run` | Fast build, then run |
| `rushc check` | Type-check only |
| `rushc watch` | Fast build on every save |
| `rushc release` | The project's own release build, for shipping |
| `rushc release --fast` | Incremental optimized build in `target/rushc-release`, 16 codegen units, no LTO |
| `rushc native` | Compile with Rushc's own compiler |

All commands except `native` pass extra arguments to Cargo.

## Native compiler

Experimental. It uses Rushc's own frontend and code generators and emits x64 and ARM64 for Windows MSVC, Linux GNU and macOS.

It needs the Rust library sources, and linking needs a C linker driver (`clang` with LLD on MSVC, `cc` elsewhere).

```
rustup component add rust-src
rushc native main.rs -o demo
rushc native lib.rs --edition=2024 --emit=obj -o lib.o
rushc native --manifest-path Cargo.toml --locked
```

- Standalone files use the `core` prelude. Give them a parameterless `fn main()`, or export `#[unsafe(no_mangle)] pub extern "C" fn` functions for a C caller.
- `--emit=obj --target aarch64-unknown-linux-gnu` cross-compiles an object.
- Workspace builds compile binaries and cdylibs for the host, including the standard library, into `target/rushc-native`. They also need Cargo. `--package=NAME` selects one package.
- The first workspace build needs the dependencies of both the workspace and standard library lockfiles.
- Windows raw DLL imports need `llvm-dlltool`. Native dependencies can need more C build tools.

### Release builds

`--release` writes to `target/rushc-native/release`. It turns off debug assertions and runtime overflow checks, folds integer constants, asks C build scripts for optimization level 3 and enables dead stripping. The profile is fixed: no LTO and not all of the project's profile overrides.

With the `parallel` feature of supported registry versions of `cc` 1.x, up to 16 C compiler processes run at once. Other versions compile serially.

### Limits

Panics abort, failed assertions and overflow checks trap, and borrow checking and procedural macro support are incomplete. A successful link does not mean the program works.

### Cache

Unchanged targets are skipped. After an edit, Rushc rechecks only the affected bodies where it can and otherwise does a full pass, reusing cached machine code. A dependency edit invalidates the target's dependency snapshot.

The cache can take hundreds of MiB per target. Delete `target/rushc-native` to clear it.

`RUSHC_TIMINGS=1` prints stage timings, reuse counts, build script times and the selected `cc` runner.

## Release archives

`bash scripts/package.sh` builds `target/rushc-<target>.tar.gz` for the current host. It needs `rust-src`.

To install an archive, extract it and put its `bin` directory on your PATH, keeping `lib` next to it. It includes Cargo and the library sources, which is enough for `rushc native`. Other commands still need a Rust toolchain.

Rushc finds Cargo and the library sources under `RUSHC_SYSROOT`, then next to a bundled `bin/rushc`, then in the rustup toolchain.

Pushing a `v*` tag publishes the six archives and their SHA-256 hashes (`rushc.json`) to GitHub Releases. Running CI manually does the same checks and uploads `rushc.json` as a preview. Both install each archive through the pinned Equicord installer, build a release, rebuild offline and run the plugins against a mock host, not a live client.

## Security

- Building a project runs its build scripts and macros, same as cargo. Only build code you trust.
- Ship `rushc release` output only, without `--fast`. It uses the project's own profile and lockfile, and refuses `--config` and `--profile`.
- No unsafe code, no background service, no shared cache.
