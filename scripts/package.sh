#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
host=$(rustc -vV | sed -n 's/^host: //p' | tr -d '\r')
if [[ -z "$host" || "$host" != "${1:-$host}" ]]; then
    echo "Expected Rust host ${1:-unknown}, found $host" >&2
    exit 1
fi

root=$(rustc --print sysroot | tr '\\' '/' | tr -d '\r')
sources=${RUSHC_SYSROOT:-$root}
if [[ ! -f "$sources/lib/rustlib/src/rust/library/core/src/lib.rs" ]]; then
    echo "Install rust-src or set RUSHC_SYSROOT to a toolchain with library sources" >&2
    exit 1
fi
cargo run --locked -- release
exe=
if [[ "$host" == *-windows-msvc ]]; then exe=.exe; fi
mkdir -p target/package/bin
cp "target/release/rushc$exe" target/package/bin/
tar -czf "target/package/rushc-$host.tar.gz" LICENSE README.md \
    -C target/package "bin/rushc$exe" \
    -C "$root" "bin/cargo$exe" share/doc/cargo share/doc/rust/licenses share/doc/rust/COPYRIGHT-library.html \
    -C "$sources" lib/rustlib/src/rust/library
mv "target/package/rushc-$host.tar.gz" target/
