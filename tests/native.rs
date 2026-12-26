#![cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]

use std::fs;
use std::process::Command;

#[test]
#[ignore = "requires rust-src and a C linker"]
fn native_program() {
    let dir = std::env::temp_dir().join(format!("rushc-native-program-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let source = dir.join("program.rs");
    let exe = dir.join(format!("program{}", std::env::consts::EXE_SUFFIX));
    fs::write(
        &source,
        r#"
unsafe extern "C" { fn putchar(c: i32) -> i32; }
use core::sync::atomic::{AtomicUsize, Ordering};
static COUNTER: AtomicUsize = AtomicUsize::new(13);
static DEFAULTS: AtomicUsize = AtomicUsize::new(0);
struct Entry(usize);
impl Default for Entry {
    fn default() -> Self { Self(DEFAULTS.fetch_add(1, Ordering::Relaxed)) }
}
struct Symbol(*const core::ffi::c_char, usize);
unsafe impl Sync for Symbol {}
static SYMBOL: Symbol = {
    let Ok(name) = core::ffi::CStr::from_bytes_with_nul(b"example\0") else { panic!() };
    Symbol(name.as_ptr(), 42)
};
const NEXT: fn(u32) -> u32 = |x| x + 1;
const TOTAL: u32 = {
    let a = b"123";
    let b = b"456";
    let (mut sum, mut i) = (0, 0);
    while i < a.len() {
        sum += a[i] as u32 + b[i] as u32;
        i += 1;
    }
    sum
};

struct Point { x: i32, y: i32 }
enum Pick { One(i32), Both(Point), None }
#[derive(PartialEq, PartialOrd)]
enum Offset { After = 13, Before = -5 }
enum Byte { Low = 1, High = 255 }
static DEFAULT: i32 = 7;
const ORIGIN: Point = Point { x: 0, y: 9 };

fn select(p: Point) -> Pick {
    if p.x < 0 { Pick::None } else if p.x == 0 { Pick::One(p.y) } else { Pick::Both(p) }
}

fn calc(p: Point) -> i32 {
    match select(p) { Pick::One(v) => v, Pick::Both(q) => q.x + q.y, Pick::None => 0 }
}

fn borrow(p: &Point, flag: bool) -> Option<&Point> {
    if flag { Some(p) } else { None }
}

fn apply(cb: fn(u32) -> u32, n: u32) -> u32 { cb(n) }
fn update(cb: &mut dyn FnMut(i32) -> i32) -> i32 { cb(9) }
fn read(cb: &dyn Fn(i32) -> i32) -> i32 { cb(5) }
trait Add { fn add(&self, n: i32) -> i32; }
trait Number: Add { fn value(&self) -> i32; }
impl Add for Point { fn add(&self, n: i32) -> i32 { self.x + n } }
impl Number for Point { fn value(&self) -> i32 { self.y } }
static POINT: Point = Point { x: 1, y: 31 };
static NUMBERS: [&(dyn Number + Sync); 2] = [&POINT, &Point { x: 2, y: 17 }];
static BYTES: [u8; 3] = [5, 6, 7];
static SLICE: &[u8] = &BYTES;
fn total(p: &dyn Number) -> i32 { p.add(p.value()) }
fn add(p: &dyn Add) -> i32 { p.add(5) }
fn upcast(p: &dyn Number) -> i32 { add(p) }
struct Set<'a>(&'a mut i32);
impl Drop for Set<'_> { fn drop(&mut self) { *self.0 = 9; } }
#[track_caller]
fn line() -> u32 { core::panic::Location::caller().line() }
extern "C" fn number() -> i32 { 33 }
#[cfg(all(target_arch="x86_64", not(target_os="macos")))]
core::arch::global_asm!(".globl asm_test", "asm_test:", "jmp {f}", f = sym number);
#[cfg(all(target_arch="x86_64",target_os="macos"))]
core::arch::global_asm!(".globl _asm_test", "_asm_test:", "jmp {f}", f = sym number);
#[cfg(all(target_arch="aarch64",not(target_os="macos")))]
core::arch::global_asm!(".globl asm_test", "asm_test:", "b {f}", f = sym number);
#[cfg(all(target_arch="aarch64",target_os="macos"))]
core::arch::global_asm!(".globl _asm_test", "_asm_test:", "b {f}", f = sym number);
unsafe extern "C" { fn asm_test() -> i32; }

static CALLBACK: extern "C" fn() -> i32 = number;
#[unsafe(naked)]
unsafe extern "C" fn through_static() -> i32 {
    #[cfg(target_arch="x86_64")]
    core::arch::naked_asm!("jmp qword ptr [rip + {ptr}]", ptr = sym CALLBACK);
    #[cfg(all(target_arch="aarch64",target_os="macos"))]
    core::arch::naked_asm!("adrp x16, {ptr}@PAGE", "ldr x16, [x16, {ptr}@PAGEOFF]", "br x16", ptr = sym CALLBACK);
    #[cfg(all(target_arch="aarch64",not(target_os="macos")))]
    core::arch::naked_asm!("adrp x16, {ptr}", "ldr x16, [x16, :lo12:{ptr}]", "br x16", ptr = sym CALLBACK);
}

fn fib(n: u32) -> u32 {
    if n < 2 { n } else { fib(n - 2) + fib(n - 1) }
}

fn show(text: &[u8]) {
    let mut i = 0;
    while i < text.len() {
        unsafe { putchar(text[i] as i32); }
        i += 1;
    }
}

fn words() -> &'static [&'static str] { &["first", "last"] }

struct Token(u8);
fn row(second: bool) -> &'static [Token] {
    match second {
        false => &[Token(3), Token(5), Token(7), Token(11)],
        true => &[Token(17), Token(19), Token(23), Token(29)],
    }
}
fn other_row(second: bool) -> &'static [Token] {
    match second {
        false => &[Token(31), Token(37), Token(41), Token(43)],
        true => &[Token(47), Token(53), Token(59), Token(61)],
    }
}

fn main() {
    #[repr(align(8192))]
    struct Aligned(u8);
    let aligned = Aligned(42);
    let addr = core::hint::black_box(&aligned.0 as *const u8);
    assert!(addr.addr() & 8191 == 0);
    struct Local;
    impl Local { fn new() -> i32 { 11 } }
    assert!(unsafe { asm_test() } == 33);
    assert!(unsafe { through_static() } == 33);
    assert!(TOTAL == 309);
    let entries: [Entry; 16] = Default::default();
    assert!(DEFAULTS.load(Ordering::Relaxed) == 16);
    for i in 0..16 { assert!(entries[i].0 == i); }
    const WIDTH: usize = 2 * 3 + 1;
    let more: [Entry; WIDTH] = Default::default();
    assert!(DEFAULTS.load(Ordering::Relaxed) == 23 && more[6].0 == 22);
    let list = words();
    assert!(fib(7) == 13 && list[0] == "first" && list[1] == "last");
    for second in [false, true] {
        let a = row(second);
        let b = other_row(second);
        assert!(a[0].0 == if second { 17 } else { 3 });
        assert!(b[3].0 == if second { 61 } else { 43 });
    }
    assert!(calc(Point { x: 2, y: 3 }) == 5);
    assert!(calc(ORIGIN) == 9);
    assert!(calc(Point { x: -1, y: 4 }) == 0);
    for offset in [Offset::Before, Offset::After] {
        let expected = match offset { Offset::Before => -5, Offset::After => 13 };
        assert!(offset as isize == expected);
    }
    assert!(Byte::Low as usize == 1 && Byte::High as usize == 255);
    assert!(Offset::Before < Offset::After && Offset::After > Offset::Before);
    assert!(Offset::Before <= Offset::Before && Offset::After >= Offset::After);
    let p = Point { x: Local::new(), y: 1 };
    let ptr = &p.x as *const i32;
    assert!(ptr.cast::<u8>().wrapping_add(3).mask(!3) == ptr.cast::<u8>());
    assert!(total(&p) == 12);
    assert!(upcast(&p) == 16);
    assert!(NUMBERS[0].value() == 31 && NUMBERS[1].value() == 17);
    assert!(SLICE.len() == 3 && SLICE[2] == 7);
    let make: fn(i32) -> Pick = Pick::One;
    assert!(matches!(make(22), Pick::One(22)));
    let pair = (4i32, 7i32);
    assert!(pair.clone().1 == 7);
    let mut changed = 0;
    { let _guard = Set(&mut changed); }
    assert!(changed == 9);
    assert!(line() == line!());
    assert!(7u32.count_ones() == 3);
    #[cfg(target_arch="x86_64")]
    unsafe {
        use core::arch::x86_64::{_mm_mulhi_epu16, _mm_set1_epi16};
        let product = _mm_mulhi_epu16(_mm_set1_epi16(-1), _mm_set1_epi16(3));
        let lanes: [u16; 8] = core::mem::transmute(product);
        assert!(lanes[0] == 2 && lanes[7] == 2);
    }
    let x = match borrow(&p, true) { Some(t) => t.x, None => 0 };
    assert!(x == 11);
    let y = match borrow(&p, false) { Some(t) => t.x, None => DEFAULT };
    assert!(y == 7);
    let n = apply(fib, 9);
    assert!(n == 34);
    assert!(apply(NEXT, 8) == 9);
    let mut count = 4;
    assert!(update(&mut |x| { count += x; count }) == 13);
    assert!(read(&|x| x + count) == 18);
    assert!(unsafe { *SYMBOL.0 } == 101 && SYMBOL.1 == 42);
    assert!(COUNTER.load(Ordering::Relaxed) == 13);
    assert!(COUNTER.fetch_add(1, Ordering::AcqRel) == 13);
    assert!(COUNTER.compare_exchange(14, 17, Ordering::SeqCst, Ordering::Acquire).is_ok());
    COUNTER.store(4, Ordering::Release);
    assert!(COUNTER.load(Ordering::Acquire) == 4);
    #[cfg(target_arch="aarch64")]
    unsafe {
        use core::arch::aarch64::{__isb, SY, vcgez_s8};
        __isb(SY);
        let bytes = [-128i8, -1, 0, 1, 127, 0, 2, -2];
        let mask: [u8; 8] = core::mem::transmute(vcgez_s8(core::mem::transmute(bytes)));
        assert!(mask[0] == 0 && mask[1] == 0 && mask[2] == 255 && mask[4] == 255);
    }
    assert!(253u8.saturating_add(4) == 255);
    assert!((-124i8).saturating_sub(10) == -128);
    assert!(9i32.cmp(&10).is_lt());
    let wide = (1u128 << 88) + 9;
    assert!(wide.swap_bytes() == (9u128 << 120) + (1u128 << 32));
    assert!(wide * 3 >> 88 == 3);
    assert!((wide * 3 + 1) / wide == 3);
    assert!((wide * 3 + 1) % wide == 1);
    assert!((wide << 6) >> 6 == wide);
    assert!((-17i128 >> 103) == -1);
    show(b"rushc");
    unsafe { putchar(n as i32 + 14); }
}
"#,
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_rushc"))
        .args(["native", "--edition=2024"])
        .arg(&source)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let run = Command::new(&exe).output().unwrap();
    assert!(run.status.success());
    assert_eq!(run.stdout, b"rushc0");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[ignore = "requires rust-src and rustc"]
fn native_object() {
    let dir = std::env::temp_dir().join(format!("rushc-native-object-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let source = dir.join("lib.rs");
    let object = dir.join("lib.o");
    let driver = dir.join("driver.rs");
    let exe = dir.join(format!("driver{}", std::env::consts::EXE_SUFFIX));
    fs::write(
        &source,
        r#"
#![no_std]
struct Point { x: i32, y: i32 }
const STEP: i32 = 3 * 4;
#[unsafe(no_mangle)]
#[unsafe(naked)]
pub unsafe extern "C" fn immediate() -> i32 {
    #[cfg(target_arch="x86_64")]
    core::arch::naked_asm!("jmp {}", sym literal::<STEP>);
    #[cfg(target_arch="aarch64")]
    core::arch::naked_asm!("b {}", sym literal::<STEP>);
}

#[unsafe(naked)]
unsafe extern "C" fn literal<const N: i32>() -> i32 {
    #[cfg(target_arch="x86_64")]
    core::arch::naked_asm!(
        "movl ${}, %eax", "addl ${0}, %eax", "subl ${delta}, %eax", "ret",
        const N, delta = const -18i32, options(att_syntax),
    );
    #[cfg(target_arch="aarch64")]
    core::arch::naked_asm!(
        "mov w0, #{}", "add w0, w0, #{0}", "add w0, w0, #{delta}", "ret",
        const N, delta = const 18,
    );
}

fn shift(p: &mut Point) { p.x += STEP; p.y -= STEP; }
fn choose<T: Copy>(a: T, b: T, flag: bool) -> T { if flag { a } else { b } }

#[unsafe(no_mangle)]
pub extern "C" fn calculate(x: i32, y: i32) -> i32 {
    let mut p = Point { x, y };
    shift(&mut p);
    let values = [p.x, p.y, x, y];
    let mut sum = 0;
    let mut i = 0;
    while i < 4 {
        sum += choose(values[i], -values[i], i & 1 == 0);
        i += 1;
    }
    match sum % 3 { 0 => p.y, 1 => p.x, _ => sum }
}

#[unsafe(no_mangle)]
pub extern "C" fn scale(x: f64, y: f64) -> f64 {
    if x >= y { x / y } else { x * 2.0 - y }
}

#[unsafe(no_mangle)]
pub fn relay(f: fn(u8, &str) -> (*const u8, usize), i: u8, s: &str, extra: usize) -> (*const u8, usize) {
    let (ptr, len) = f(i, s);
    (ptr, len + extra)
}

#[unsafe(no_mangle)]
pub fn flags(f: fn(usize, usize, usize) -> (bool, bool), a: usize, b: usize, c: usize) -> (bool, bool) {
    let (x, y) = f(a, b, c);
    (y, x)
}

#[unsafe(no_mangle)]
pub fn mixed(a: f64, b: u32) -> (f64, u32) { (a * 2.0, b + 1) }

#[unsafe(no_mangle)]
pub fn reorder(f: fn() -> (f64, u32)) -> (u32, f64) {
    let (x, y) = f();
    (y, x)
}

#[unsafe(no_mangle)]
pub fn swap_floats(f: fn() -> (f64, f64)) -> (f64, f64) {
    let (x, y) = f();
    (y, x)
}

#[unsafe(no_mangle)]
pub fn array_result(f: fn(usize) -> [usize; 3], x: usize) -> [usize; 3] {
    let [a, b, c] = f(x);
    [c, a, b]
}

#[repr(u16)]
pub enum Code { First = 5, Last = 60000 }
#[unsafe(no_mangle)]
pub fn relay_code(f: fn(Code) -> Code, value: Code) -> Code { f(value) }

#[unsafe(no_mangle)]
pub extern "C" fn cast_wide(x: f64, signed: bool, high: bool) -> u64 {
    let bits = if signed { (x as i128) as u128 } else { x as u128 };
    if high { (bits >> 64) as u64 } else { bits as u64 }
}

#[cfg(all(windows, target_arch="x86_64"))]
#[repr(C)]
pub struct Small { a: i32, b: i32 }
#[cfg(all(windows, target_arch="x86_64"))]
#[repr(C)]
pub struct Large { a: i64, b: i64 }
#[cfg(all(windows, target_arch="x86_64"))]
#[unsafe(no_mangle)]
pub extern "C" fn transform(x: Small, y: Large, f: extern "C" fn(Large) -> Small) -> Large {
    let z = f(y);
    Large { a: (x.a + z.b) as i64, b: (x.b - z.a) as i64 }
}

#[repr(C)]
pub struct Triple(i64, i64, i64);
#[repr(C)]
pub struct Pair(i64, i64);
#[unsafe(no_mangle)]
pub extern "C" fn combine(a: Pair, b: Pair, f: extern "C" fn(Pair) -> Pair) -> Pair {
    let y = f(a);
    Pair(y.0 + b.0, y.1 + b.1)
}
#[unsafe(no_mangle)]
pub extern "C" fn rotate(x: Triple, n: i64, f: extern "C" fn(Triple) -> Triple) -> Triple {
    let y = f(x);
    Triple(y.1, y.2, y.0 + n)
}
"#,
    )
    .unwrap();
    fs::write(
        &driver,
        r#"
#[repr(C)]
struct Small { a: i32, b: i32 }
#[repr(C)]
struct Large { a: i64, b: i64 }
extern "C" fn convert(y: Large) -> Small { Small { a: y.a as i32, b: y.b as i32 } }
#[repr(C)]
struct Triple(i64, i64, i64);
#[repr(C)]
struct Pair(i64, i64);
extern "C" fn swap(x: Pair) -> Pair { Pair(x.1, x.0) }
extern "C" fn reverse(x: Triple) -> Triple { Triple(x.2, x.1, x.0) }
fn measure(i: u8, s: &str) -> (*const u8, usize) { (s.as_ptr(), s.len() + i as usize) }
#[repr(u16)]
enum Code { First = 5, Last = 60000 }
unsafe extern "Rust" {
    fn relay_code(f: fn(Code) -> Code, value: Code) -> Code;
    fn relay(f: fn(u8, &str) -> (*const u8, usize), i: u8, s: &str, extra: usize) -> (*const u8, usize);
    fn flags(f: fn(usize, usize, usize) -> (bool, bool), a: usize, b: usize, c: usize) -> (bool, bool);
    fn mixed(a: f64, b: u32) -> (f64, u32);
    fn reorder(f: fn() -> (f64, u32)) -> (u32, f64);
    fn swap_floats(f: fn() -> (f64, f64)) -> (f64, f64);
    fn array_result(f: fn(usize) -> [usize; 3], x: usize) -> [usize; 3];
}
unsafe extern "C" {
    fn combine(a: Pair, b: Pair, f: extern "C" fn(Pair) -> Pair) -> Pair;
    fn rotate(x: Triple, n: i64, f: extern "C" fn(Triple) -> Triple) -> Triple;
    #[cfg(all(windows, target_arch="x86_64"))]
    fn transform(x: Small, y: Large, f: extern "C" fn(Large) -> Small) -> Large;
    fn calculate(x: i32, y: i32) -> i32;
    fn immediate() -> i32;
    fn scale(x: f64, y: f64) -> f64;
    fn cast_wide(x: f64, signed: bool, high: bool) -> u64;
}

fn main() {
    assert_eq!(unsafe { immediate() }, 42);
    let s = "hello";
    assert_eq!(unsafe { relay(measure, 7, s, 30) }, (s.as_ptr(), 42));
    for a in 0..2 {
        for c in 0..2 {
            assert_eq!(unsafe { flags(|x, y, z| (x == y, y == z), a, 1, c) }, (c == 1, a == 1));
        }
    }
    assert_eq!(unsafe { mixed(1.25, 41) }, (2.5, 42));
    assert_eq!(unsafe { reorder(|| (3.5, 19)) }, (19, 3.5));
    assert_eq!(unsafe { swap_floats(|| (-1.5, 2.75)) }, (2.75, -1.5));
    assert_eq!(unsafe { array_result(|x| [x, x + 1, x + 2], 7) }, [9, 7, 8]);
    assert_eq!(unsafe { relay_code(|x| match x { Code::Last => Code::First, _ => Code::Last }, Code::Last) } as u16, 5);
    let y = unsafe { rotate(Triple(3, 5, 7), 9, reverse) };
    assert_eq!((y.0, y.1, y.2), (5, 3, 16));
    let p = unsafe { combine(Pair(2, 5), Pair(7, 11), swap) };
    assert_eq!((p.0, p.1), (12, 13));
    for x in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, 0.0, 1.75, -3.9, 1e21, -1e26, 1e38, -1e39, 1e40] {
        for signed in [false, true] {
            let expected = if signed { (x as i128) as u128 } else { x as u128 };
            let high = unsafe { cast_wide(x, signed, true) } as u128;
            let low = unsafe { cast_wide(x, signed, false) } as u128;
            assert_eq!((high << 64) | low, expected, "{x} signed={signed}");
        }
    }
    #[cfg(all(windows, target_arch="x86_64"))]
    {
        let result = unsafe { transform(Small {a: 4, b: 9}, Large {a: 5, b: 7}, convert) };
        assert_eq!((result.a, result.b), (11, 4));
    }
    for x in -50..=50 {
        for y in -50..=50 {
            let sum = (x - y) * 2 + 24;
            let expected = match sum % 3 { 0 => y - 12, 1 => x + 12, _ => sum };
            assert_eq!(unsafe { calculate(x, y) }, expected);
            let (a,b)=(x as f64,y as f64 + 0.5);
            assert_eq!(unsafe { scale(a,b) }, if a >= b { a/b } else { a*2.0-b });
        }
    }
}
"#,
    )
    .unwrap();
    let mut compile = Command::new(env!("CARGO_BIN_EXE_rushc"));
    compile
        .args(["native", "--edition=2024", "--emit=obj"])
        .arg(&source)
        .arg("-o")
        .arg(&object);
    let output = compile.output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let linked = Command::new("rustc")
        .arg("--edition=2024")
        .arg(&driver)
        .arg("-C")
        .arg(format!("link-arg={}", object.display()))
        .arg("-o")
        .arg(&exe)
        .status()
        .unwrap();
    assert!(linked.success());
    assert!(Command::new(&exe).status().unwrap().success());
    let good = fs::read(&object).unwrap();
    fs::write(&source, "fn bad() { let x: i32 = false; } fn main() {}").unwrap();
    let error = compile.output().unwrap();
    assert!(!error.status.success());
    assert!(String::from_utf8_lossy(&error.stderr).contains("expected i32"));
    assert_eq!(fs::read(&object).unwrap(), good);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[ignore = "requires rust-src, cc and a C compiler"]
fn native_parallel_c_build() {
    let dir = std::env::temp_dir().join(format!("rushc-cc-{}", std::process::id()));
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        r#"
[package]
name = "parallel-c"
version = "0.1.0"
edition = "2024"
[build-dependencies]
cc = { version = "=1.12.0", features = ["parallel"] }
"#,
    )
    .unwrap();
    fs::write(
        dir.join("build.rs"),
        r#"fn main() {
    cc::Build::new().files(["first.c", "second.c"]).compile("example");
}"#,
    )
    .unwrap();
    fs::write(
        dir.join("src/main.rs"),
        r#"unsafe extern "C" { fn first() -> i32; fn second() -> i32; }
fn main() -> i32 { unsafe { first() + second() } }"#,
    )
    .unwrap();
    fs::write(dir.join("first.c"), "int first(void) { return 30; }").unwrap();
    fs::write(dir.join("second.c"), "#error missing_second\n").unwrap();
    let mut compile = Command::new(env!("CARGO_BIN_EXE_rushc"));
    compile
        .current_dir(&dir)
        .env("RUSTC", dir.join("missing-rustc"))
        .env("RUSHC_TIMINGS", "1")
        .args(["native", "--manifest-path", "Cargo.toml", "--release"]);
    let failed = compile.output().unwrap();
    let log = String::from_utf8_lossy(&failed.stderr);
    assert!(
        !failed.status.success() && log.contains("second.c"),
        "{log}"
    );
    assert!(log.contains("Using parallel C compilation"), "{log}");
    fs::write(dir.join("second.c"), "int second(void) { return 12; }").unwrap();
    let output = compile.args(["--locked", "--offline"]).output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let exe = dir.join(format!(
        "target/rushc-native/release/parallel-c{}",
        std::env::consts::EXE_SUFFIX
    ));
    assert_eq!(Command::new(exe).status().unwrap().code(), Some(42));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[ignore = "requires rust-src, the Cargo build-std dependencies and a C linker"]
fn native_workspace() {
    let dir = std::env::temp_dir().join(format!("rushc-workspace-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::create_dir(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("math/src")).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        r#"
[package]
name = "test-app"
edition = "2024"
version = "0.0.1"
repository = "https://example.org/test"
[lib]
crate-type = ["cdylib"]
[dependencies]
numbers = { path = "math", package = "math" }
"#,
    )
    .unwrap();
    fs::write(
        dir.join("math/Cargo.toml"),
        "[package]\nname='math'\nversion='0.0.1'\nedition='2024'",
    )
    .unwrap();
    fs::write(
        dir.join("math/src/lib.rs"),
        "pub fn sum(a: i32, b: i32) -> i32 { a + b + include_bytes!(\"delta\")[0] as i32 }",
    )
    .unwrap();
    fs::write(dir.join("math/src/delta"), [0]).unwrap();
    fs::write(
        dir.join("src/lib.rs"),
        r#"
#[unsafe(no_mangle)]
pub extern "C" fn api(a: i32, b: i32) -> i32 { numbers::sum(a, b) }
"#,
    )
    .unwrap();
    fs::write(
        dir.join("build.rs"),
        r#"
#[repr(C)]
#[derive(Debug)]
struct Fields { x: u32, y: u32 }
#[derive(Debug)]
struct Row(u8, u8, u8, u8, u8, u8);
fn main() {
    assert_eq!(format!("{:?}", Fields { x: 3, y: 4 }), "Fields { x: 3, y: 4 }");
    assert_eq!(format!("{:?}", Row(1, 2, 3, 4, 5, 6)), "Row(1, 2, 3, 4, 5, 6)");
    assert_eq!(std::mem::offset_of!(Fields, y), 4);
    assert_eq!(std::any::type_name::<u32>(), "u32");
    assert_eq!(std::hint::black_box(2.0f32).powi(-3), 0.125);
    let out = std::env::var("OUT_DIR").unwrap();
    let file = std::path::Path::new(&out).join("value.rs");
    std::fs::write(&file, "42").unwrap();
    println!("cargo:rerun-if-changed={}", file.display());
    println!("cargo:rustc-env=TEST_VALUE=hello");
}
"#,
    )
    .unwrap();
    let mut compile = Command::new(env!("CARGO_BIN_EXE_rushc"));
    compile
        .current_dir(&dir)
        .env("RUSTC", dir.join("missing-rustc"))
        .env("RUSHC_TIMINGS", "1")
        .args(["native", "--manifest-path", "Cargo.toml"]);
    let target = dir.join("target/rushc-native");
    for n in [23, 42] {
        if n == 42 {
            compile.args(["--locked", "--offline"]);
        }
        fs::write(
            dir.join("src/main.rs"),
            format!(
                r#"
use std::sync::{{Arc, atomic::{{AtomicUsize, Ordering}}}};
struct Count(Arc<AtomicUsize>);
impl Drop for Count {{
    fn drop(&mut self) {{ self.0.fetch_add(1, Ordering::SeqCst); }}
}}
struct Callbacks {{ call: fn(i32) -> i32 }}
trait Plugin {{
    const CALLBACKS: Callbacks;
}}
impl Plugin for Count {{
    const CALLBACKS: Callbacks = Callbacks {{ call: |x| x + 2 }};
}}
fn callbacks<T: Plugin>() -> &'static Callbacks {{ &T::CALLBACKS }}
fn main() -> i32 {{
    let table = callbacks::<Count>();
    let count = Arc::new(AtomicUsize::new(0));
    let copy = count.clone();
    std::thread::spawn(move || {{
        let mut items = Vec::new();
        for _ in 0..32 {{ items.push(Count(copy.clone())); }}
        drop(items.pop());
    }}).join().unwrap();
    assert_eq!(count.load(Ordering::SeqCst), 32);
    assert_eq!(Arc::strong_count(&count), 1);
    assert_eq!((table.call)(40), 42);
    assert!(env!("CARGO_PKG_REPOSITORY") == "https://example.org/test");
    assert!(include!(concat!(env!("OUT_DIR"), "/value.rs")) == 42);
    let mut items = Vec::new();
    for i in 0..48 {{ items.push(i); }}
    assert!(items[47] == 47);
    let pair = (String::from("native"), 1);
    let copy = pair.clone();
    drop(pair);
    assert!(copy.0 == "native");
    numbers::sum(env!("TEST_VALUE").len() as i32, {n} - 5)
}}
"#
            ),
        )
        .unwrap();
        let output = compile.output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let dll = format!(
            "{}test_app{}",
            std::env::consts::DLL_PREFIX,
            std::env::consts::DLL_SUFFIX
        );
        assert!(target.join(&dll).is_file());
        if n == 42 {
            let log = String::from_utf8_lossy(&output.stderr);
            assert!(log.contains(&format!("Fresh {dll}")), "{log}");
            assert!(log.contains("resolved crates for test-app"), "{log}");
            assert!(!log.contains("Compiling test-app build script"), "{log}");
        }
        let exe = target.join(format!("test-app{}", std::env::consts::EXE_SUFFIX));
        assert_eq!(Command::new(exe).status().unwrap().code(), Some(n));
    }
    let output = compile.output().unwrap();
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success() && !log.contains("Compiling"),
        "{log}"
    );
    assert!(log.contains("Finished native build"), "{log}");
    let lock = fs::File::open(target.join(".lock")).unwrap();
    lock.lock().unwrap();
    let output = compile.output().unwrap();
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success() && log.contains("another build is using"),
        "{log}"
    );
    drop(lock);
    fs::write(dir.join("math/src/delta"), [1]).unwrap();
    let output = compile.output().unwrap();
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success() && !log.contains("Fresh"), "{log}");
    let exe = target.join(format!("test-app{}", std::env::consts::EXE_SUFFIX));
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(43));
    let math = r#"
        fn combine(a: i32, b: i32) -> i32 {
            if a == b { a - b } else { a + b }
        }
        pub fn sum(a: i32, b: i32) -> i32 { combine(a, b) + 2 }
        pub fn flip(a: i32, b: i32) -> (i32, i32) { (b, a) }
        pub fn advance(n: &mut usize) -> usize {
            let old = *n;
            *n = old + 1;
            old
        }
        pub fn lookup(table: &[u8; 256], index: u8) -> (u8, bool) {
            let i = index as usize;
            (table[i], i < 255)
        }
        pub fn choose_pair(value: &mut u64, take: bool) -> (u64, u64) {
            let old = *value;
            if take {
                *value = old + 1;
                (old, *value)
            } else {
                (old, 0)
            }
        }
        pub fn take_if(value: &mut i32, take: bool) -> i32 {
            let old = *value;
            if take {
                *value = 0;
                old
            } else {
                -1
            }
        }
        pub fn rotate(input: &[u64; 4]) -> [u64; 4] {
            [input[1], input[2], input[3], input[0]]
        }
        pub fn snapshot(input: &[u64; 32]) -> [u64; 32] {
            *input
        }
        #[repr(C)]
        pub struct Record(pub u64, pub [u64; 32]);
        pub fn payload(record: Record) -> [u64; 32] {
            record.1
        }
        pub fn identity(words: [u64; 32]) -> [u64; 32] {
            words
        }
        #[derive(Clone)]
        pub struct Empty;
        pub fn mark(count: &mut u64) -> Empty {
            *count += 1;
            Empty
        }
        pub fn send(words: [u64; 32], f: fn([u64; 32], u64) -> u64) -> u64 {
            f(words, 5)
        }
        pub fn change(mut words: [u64; 32], inc: u64) -> u64 {
            words[31] += inc;
            words[31]
        }
        pub fn forward(f: fn(&[u64; 4]) -> [u64; 4], input: &[u64; 4]) -> [u64; 4] {
            f(input)
        }
        pub fn windows(bytes: &[u8]) -> (usize, usize) {
            let mut total = 0;
            let mut count = 0;
            for (i, window) in bytes.windows(3).enumerate() {
                total += i + window[0] as usize + window[2] as usize;
                count += 1;
            }
            (count, total)
        }
        #[cfg(target_arch = "x86_64")]
        use core::arch::x86_64::*;
        #[cfg(target_arch = "x86_64")]
        pub fn equal_bytes(a: __m128i, b: __m128i) -> __m128i {
            unsafe { _mm_cmpeq_epi8(a, b) }
        }
        #[cfg(target_arch = "x86_64")]
        pub unsafe fn merge_bytes(a: __m256i, b: __m256i) -> __m256i {
            unsafe { _mm256_or_si256(a, b) }
        }
        pub fn read(value: *const i32) -> i32 {
            if value.is_null() { 0 } else { unsafe { *value } }
        }
        pub fn at(bytes: &[u8], index: usize) -> u8 {
            match bytes.get(index) {
                Some(&n) => n,
                None if index == bytes.len() => 7,
                None => 9,
            }
        }
    "#;
    fs::write(dir.join("math/src/lib.rs"), math).unwrap();
    let output = compile.output().unwrap();
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success() && !log.contains("Reused"), "{log}");
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(44));
    fs::write(dir.join("src/main.rs"), "fn main() { let x: i32 = false; }").unwrap();
    let output = compile.output().unwrap();
    assert!(!output.status.success());
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(log.contains("expected i32"), "{log}");
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(44));
    fs::write(dir.join("src/main.rs"), "fn main() -> i32 { 45 }").unwrap();
    let output = compile.output().unwrap();
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success() && log.contains("Reused"), "{log}");
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(45));
    for entry in fs::read_dir(&target).unwrap() {
        let entry = entry.unwrap();
        if entry.file_name().to_string_lossy().starts_with("frontend-") {
            fs::write(entry.path(), b"broken cache").unwrap();
        }
    }
    fs::write(dir.join("src/main.rs"), "fn main() -> i32 { 46 }").unwrap();
    let output = compile.output().unwrap();
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success() && !log.contains("Reused"), "{log}");
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(46));
    fs::write(
        dir.join("build.rs"),
        r#"fn main() { println!("cargo:rustc-env=TEST_VALUE=changed"); }"#,
    )
    .unwrap();
    fs::write(
        dir.join("src/main.rs"),
        r#"fn main() -> i32 { env!("TEST_VALUE").len() as i32 }"#,
    )
    .unwrap();
    let output = compile.output().unwrap();
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success() && !log.contains("Reused"), "{log}");
    assert_eq!(Command::new(exe).status().unwrap().code(), Some(7));
    fs::write(
        dir.join("build.rs"),
        r#"fn main() {
            assert_eq!(std::env::var("PROFILE").unwrap(), "release");
            assert_eq!(std::env::var("OPT_LEVEL").unwrap(), "3");
            println!("cargo:rerun-if-changed=build.rs");
        }"#,
    )
    .unwrap();
    fs::write(
        dir.join("src/main.rs"),
        r#"fn increment(x: u8) -> u8 { x + 1 }
        fn main() -> i32 {
            assert!(!cfg!(debug_assertions));
            assert!(!core::intrinsics::ub_checks());
            assert_eq!(increment(255), 0);
            let mut words = std::hint::black_box([1u64, 2, 3, 4]);
            words = numbers::forward(numbers::rotate, &words);
            assert_eq!(words, [2, 3, 4, 1]);
            let next = Box::new(numbers::rotate(&words));
            assert_eq!(*next, [3, 4, 1, 2]);
            let mut input = std::hint::black_box([17u64; 32]);
            input[31] = 42;
            let saved = numbers::snapshot(&input);
            let words = numbers::payload(numbers::Record(99, saved));
            assert_eq!(words, saved);
            assert_eq!(numbers::identity(words), saved);
            let mut count = 0;
            let _empty = numbers::mark(&mut count).clone();
            assert_eq!(count, 1);
            input[31] = 0;
            assert_eq!((saved[0], saved[31], input[31]), (17, 42, 0));
            assert_eq!(numbers::send(saved, numbers::change), 47);
            assert_eq!(saved[31], 42);
            input[31] = 9;
            assert_eq!(numbers::change(input, { input[31] = 6; input[31] }), 15);
            assert_eq!(input[31], 6);
            let max = std::hint::black_box(u64::MAX);
            assert_eq!(max.overflowing_add(1), (0, true));
            assert_eq!(max.overflowing_sub(1), (u64::MAX - 1, false));
            assert_eq!((max as u32).overflowing_mul(3), (u32::MAX - 2, true));
            let bytes = std::hint::black_box([2, 4, 6, 8, 10]);
            assert_eq!(numbers::windows(&bytes[..2]), (0, 0));
            assert_eq!(numbers::windows(&bytes[..3]), (1, 8));
            assert_eq!(numbers::windows(&bytes), (3, 39));
            let mut value = std::hint::black_box(17);
            assert_eq!(numbers::take_if(&mut value, false), -1);
            assert_eq!(numbers::take_if(&mut value, true), 17);
            assert_eq!(value, 0);
            let mut table = [0; 256];
            table[255] = 42;
            assert_eq!(numbers::lookup(&table, std::hint::black_box(255)), (42, false));
            assert_eq!(numbers::lookup(&table, std::hint::black_box(254)), (0, true));
            let mut value = std::hint::black_box(9u64);
            assert_eq!(numbers::choose_pair(&mut value, false), (9, 0));
            assert_eq!(numbers::choose_pair(&mut value, true), (9, 10));
            assert_eq!(value, 10);
            let mut range = std::hint::black_box(65533u16..65535);
            assert_eq!(range.next(), Some(65533));
            assert_eq!(range.next(), Some(65534));
            assert_eq!(range.next(), None);
            assert_eq!(range.next(), None);
            assert_eq!(range.start, 65535);
            let mut index = std::hint::black_box(1usize);
            assert_eq!(numbers::advance(&mut index), 1);
            assert_eq!(index, 2);
            let mut iter = std::hint::black_box([[7u64; 7], [9; 7]]).into_iter();
            assert_eq!(iter.next(), Some([7; 7]));
            assert_eq!(iter.next(), Some([9; 7]));
            assert_eq!(iter.next(), None);
            let mut iter = bytes.iter();
            for expected in [2, 4, 6, 8, 10] {
                assert_eq!(iter.next(), Some(&expected));
            }
            assert_eq!(iter.next(), None);
            assert_eq!(iter.next(), None);
            #[cfg(target_arch = "x86_64")]
            unsafe {
                use core::arch::x86_64::*;
                let a = std::hint::black_box([0x80u8, 1, 0, 0xff, 0, 0, 0, 0, 1, 0x80, 0, 0, 0, 0, 0, 0xff]);
                let x = _mm_loadu_si128(a.as_ptr().cast());
                let y = _mm_cmpeq_epi8(x, _mm_set1_epi8(1));
                let zero = _mm_set1_epi8(0);
                assert_eq!(_mm_movemask_epi8(_mm_cmpgt_epi8(x, zero)), 0x102);
                assert_eq!(_mm_movemask_epi8(_mm_cmplt_epi8(x, zero)), 0x8209);
                assert_eq!(_mm_movemask_epi8(numbers::equal_bytes(x, _mm_set1_epi8(1))), 0x102);
                assert_eq!(_mm_movemask_epi8(x), 0x8209);
                assert_eq!(_mm_movemask_epi8(_mm_or_si128(x, y)), 0x830b);
                assert_eq!(_mm_movemask_epi8(_mm_and_si128(x, y)), 0);
                assert_eq!(_mm_movemask_epi8(_mm_and_si128(x, x)), 0x8209);
                if std::is_x86_feature_detected!("avx2") {
                    let mut bytes = [0u8; 32];
                    bytes[1] = 0x80;
                    bytes[16] = 1;
                    bytes[31] = 0x80;
                    let x = _mm256_loadu_si256(bytes.as_ptr().cast());
                    let y = _mm256_cmpeq_epi8(x, _mm256_set1_epi8(1));
                    let zero = _mm256_set1_epi8(0);
                    assert_eq!(_mm256_movemask_epi8(_mm256_cmpgt_epi8(x, zero)), 0x10000);
                    assert_eq!(_mm256_movemask_epi8(_mm256_cmpgt_epi8(zero, x)) as u32, 0x80000002);
                    assert_eq!(_mm256_movemask_epi8(numbers::merge_bytes(y, x)) as u32, 0x80010002);
                    assert_eq!(_mm256_movemask_epi8(x) as u32, 0x80000002);
                    assert_eq!(_mm256_movemask_epi8(_mm256_or_si256(x, y)) as u32, 0x80010002);
                    assert_eq!(_mm256_movemask_epi8(_mm256_and_si256(x, y)), 0);
                    assert_eq!(_mm256_movemask_epi8(_mm256_and_si256(x, x)) as u32, 0x80000002);
                }
            }
            assert_eq!(std::env::args_os().nth(1).unwrap(), "two words");
            let mut pair = (std::hint::black_box(8usize), 9usize);
            std::mem::swap(&mut pair.0, &mut pair.1);
            let n = pair.0 as i32;
            let (a, b) = numbers::flip(n, pair.1 as i32);
            assert_eq!((a, b), (8, 9));
            assert!(core::intrinsics::likely(a < b));
            assert!(!core::intrinsics::unlikely(a > b));
            unsafe { core::intrinsics::assume(a != b) };
            assert_eq!(numbers::sum(n, n), 2);
            assert_eq!(numbers::read(std::ptr::null()), 0);
            assert_eq!(numbers::read(&n), 9);
            for (index, expected) in [(0, 2), (4, 10), (5, 7), (usize::MAX, 9)] {
                let index = std::hint::black_box(index);
                assert_eq!(numbers::at(&bytes, index), expected);
                assert_eq!(numbers::at(&[], index), if index == 0 { 7 } else { 9 });
            }
            numbers::sum(pair.0 as i32, pair.1 as i32)
        }"#,
    )
    .unwrap();
    let output = compile.arg("--release").output().unwrap();
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success() && !log.contains("Fresh"), "{log}");
    let bin = format!("test-app{}", std::env::consts::EXE_SUFFIX);
    let mut release = Command::new(target.join("release").join(&bin));
    release.arg("two words");
    assert_eq!(release.status().unwrap().code(), Some(19));
    assert_eq!(
        Command::new(target.join(bin)).status().unwrap().code(),
        Some(7)
    );
    let output = compile.output().unwrap();
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success() && log.contains("Fresh test-app"),
        "{log}"
    );
    fs::write(
        dir.join("math/src/lib.rs"),
        math.replace("combine(a, b)", "a - b"),
    )
    .unwrap();
    let output = compile.output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(release.status().unwrap().code(), Some(3));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[ignore = "requires rust-src, the Cargo build-std dependencies and a C linker"]
fn native_rebinds_cached_calls() {
    let dir = std::env::temp_dir().join(format!("rushc-rebind-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname='rebind'\nversion='0.0.1'\nedition='2024'",
    )
    .unwrap();
    let exe = dir.join(format!(
        "target/rushc-native/rebind{}",
        std::env::consts::EXE_SUFFIX
    ));
    for (call, result) in [("one", 1), ("two", 2)] {
        fs::write(
            dir.join("src/main.rs"),
            format!(
                r#"
#![no_std]
#[unsafe(no_mangle)]
pub fn one() -> i32 {{ 1 }}
#[unsafe(no_mangle)]
pub fn two() -> i32 {{ 2 }}
fn left() -> i32 {{ one() }}
fn right() -> i32 {{ two() }}
fn main() -> i32 {{ if left() == 1 && right() == 2 {{ {call}() }} else {{ 9 }} }}
"#
            ),
        )
        .unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_rushc"))
            .current_dir(&dir)
            .env("RUSTC", dir.join("missing-rustc"))
            .env("RUSHC_TIMINGS", "1")
            .args(["native", "--manifest-path", "Cargo.toml", "--offline"])
            .output()
            .unwrap();
        let log = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{log}");
        if result == 1 {
            assert!(log.contains("Functions: 4 compiled, 1 reused"), "{log}");
        } else {
            assert!(log.contains("resolved crates for rebind"), "{log}");
            assert!(
                log.contains("Bodies: 1 checked, 1 lowered, 4 reused"),
                "{log}"
            );
            assert!(log.contains("Functions: 0 compiled"), "{log}");
        }
        assert_eq!(Command::new(&exe).status().unwrap().code(), Some(result));
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[ignore = "requires rust-src, the Cargo build-std dependencies and a C linker"]
fn native_incremental_bodies() {
    let dir = std::env::temp_dir().join(format!("rushc-bodies-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname='bodies'\nversion='0.0.1'\nedition='2024'",
    )
    .unwrap();
    let mut compile = Command::new(env!("CARGO_BIN_EXE_rushc"));
    compile
        .current_dir(&dir)
        .env("RUSTC", dir.join("missing-rustc"))
        .env("RUSHC_TIMINGS", "1")
        .args(["native", "--manifest-path", "Cargo.toml", "--offline"]);
    let exe = dir.join(format!(
        "target/rushc-native/bodies{}",
        std::env::consts::EXE_SUFFIX
    ));
    let delta = dir.join("src/delta");
    fs::write(&delta, [3]).unwrap();
    for (value, extra, status, reused) in [
        ("1", "2", 6, false),
        ("12", "2", 17, true),
        ("12", "5", 20, true),
        ("false", "2", 20, false),
        ("15", "4", 22, true),
        ("16", "4", 27, false),
        ("17", "4", 28, true),
        ("18", "4", 29, false),
        ("19", "4", 30, false),
        ("other()", "4", 30, true),
        ("other()", "5", 31, true),
    ] {
        if value == "16" {
            fs::write(&delta, [7]).unwrap();
        }
        if value == "19" {
            fs::write(exe.with_added_extension("unit"), b"broken").unwrap();
        }
        if value == "18" {
            fs::write(exe.with_added_extension("bodies"), b"broken").unwrap();
        }
        fs::write(
            dir.join("src/main.rs"),
            format!(
                r#"
fn other() -> i32 {{ 19 }}
fn value() -> i32 {{ {value} }}
fn extra() -> i32 {{ {extra} }}
fn main() -> i32 {{ value() + extra() + include_bytes!("delta")[0] as i32 }}
"#
            ),
        )
        .unwrap();
        let output = compile.output().unwrap();
        let log = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), value != "false", "{value} {log}");
        if value == "false" {
            assert!(log.contains("expected i32"), "{log}");
        }
        assert_eq!(log.contains("Bodies:"), reused, "{value} {log}");
        if reused {
            let changed = if value == "15" || (value == "other()" && extra == "4") {
                2
            } else {
                1
            };
            assert!(
                log.contains(&format!("Bodies: {changed} checked, {changed} lowered")),
                "{value} {log}"
            );
        }
        assert_eq!(
            Command::new(&exe).status().unwrap().code(),
            Some(status),
            "{value}"
        );
    }
    compile.arg("--release");
    let release = exe
        .parent()
        .unwrap()
        .join("release")
        .join(exe.file_name().unwrap());
    for (value, lowered) in [(1, 0), (7, 3), (9, 1)] {
        fs::write(
            dir.join("src/main.rs"),
            format!(
                r#"
fn value() -> i32 {{ {value} }}
fn twice() -> i32 {{ value() * 2 }}
#[inline(never)]
fn fixed() -> i32 {{ 3 }}
fn main() -> i32 {{ twice() + fixed() }}
"#
            ),
        )
        .unwrap();
        let output = compile.output().unwrap();
        let log = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{log}");
        if lowered != 0 {
            assert!(log.contains(&format!("{lowered} lowered")), "{log}");
        }
        assert_eq!(
            Command::new(&release).status().unwrap().code(),
            Some(value * 2 + 3)
        );
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[ignore = "requires rust-src, the Cargo build-std dependencies and a C linker"]
fn native_incremental_instances() {
    let dir = std::env::temp_dir().join(format!("rushc-instances-{}", std::process::id()));
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname='instances'\nversion='0.0.1'\nedition='2024'",
    )
    .unwrap();
    let mut compile = Command::new(env!("CARGO_BIN_EXE_rushc"));
    compile
        .current_dir(&dir)
        .env("RUSTC", dir.join("missing-rustc"))
        .env("RUSHC_TIMINGS", "1")
        .args(["native", "--manifest-path", "Cargo.toml", "--offline"]);
    let exe = dir.join(format!(
        "target/rushc-native/instances{}",
        std::env::consts::EXE_SUFFIX
    ));
    let mut src = r#"
struct Pair<T>(T, T);
impl<T: Copy> Pair<T> {
    fn get(&self) -> T { self.0 }
}
struct Offset(i32);
impl Offset {
    fn value(&self) -> i32 { self.0 }
    fn pick<T: Copy>(&self, a: T, b: T) -> T { choose(a, b) }
}
trait Score {
    fn score(&self) -> i32 { 1 }
}
impl Score for Offset {}
fn choose<T: Copy>(a: T, b: T) -> T { a }
fn size<const N: usize>() -> i32 { N as i32 }
fn unused<T>(arg: T) -> T { arg }
fn marker<T>(_: T) -> i32 { 0 }
fn main() -> i32 {
    let offset = Offset(3);
    offset.value() + offset.score()
        + offset.pick(4i32, 8) + offset.pick(5u8, 10) as i32
        + Pair(1i32, 2).get() + Pair(3u8, 7).get() as i32
        + size::<2>() + size::<5>() + marker(1u32) + marker(|| 3)
}
"#
    .to_owned();
    for (from, to, expected, count) in [
        ("", "", 24, None),
        ("i32 { self.0 }", "i32 { 6 }", 27, Some(1)),
        ("T { a }", "T { b }", 36, Some(2)),
        ("choose(a, b)", "choose(b, a)", 27, Some(2)),
        ("T { self.0 }", "T { self.1 }", 32, Some(2)),
        ("i32 { 1 }", "i32 { 9 }", 40, Some(1)),
        ("N as i32", "0", 33, Some(2)),
        ("T { b }", "T { false }", 33, None),
        ("T { false }", "T { a }", 42, Some(2)),
        ("T { arg }", "T { return arg }", 42, Some(0)),
        ("T { return arg }", "T { false }", 42, None),
        ("T { false }", "T { arg }", 42, Some(0)),
        ("_: T) -> i32 { 0 }", "_: T) -> i32 { 2 }", 46, Some(2)),
        ("T: Copy> Pair", "T: Copy + Sized> Pair", 46, None),
    ] {
        assert!(src.contains(from));
        src = src.replacen(from, to, 1);
        fs::write(dir.join("src/main.rs"), &src).unwrap();
        let output = compile.output().unwrap();
        let log = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), !to.contains("false"), "{to} {log}");
        assert_eq!(log.contains("Bodies:"), count.is_some(), "{to} {log}");
        if let Some(count) = count {
            let checked = if to.starts_with("_:") { 2 } else { 1 };
            assert!(
                log.contains(&format!("Bodies: {checked} checked, {count} lowered")),
                "{to} {log}"
            );
        }
        assert_eq!(
            Command::new(&exe).status().unwrap().code(),
            Some(expected),
            "{to} {log}"
        );
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
#[ignore = "requires rust-src, the Cargo build-std dependencies and a C linker"]
fn native_incremental_dependencies() {
    let dir = std::env::temp_dir().join(format!("rushc-dependencies-{}", std::process::id()));
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        "[package]\nname='dependencies'\nversion='0.0.1'\nedition='2024'",
    )
    .unwrap();
    let mut compile = Command::new(env!("CARGO_BIN_EXE_rushc"));
    compile
        .current_dir(&dir)
        .env("RUSTC", dir.join("missing-rustc"))
        .env("RUSHC_TIMINGS", "1")
        .args(["native", "--manifest-path", "Cargo.toml", "--offline"]);
    let exe = dir.join(format!(
        "target/rushc-native/dependencies{}",
        std::env::consts::EXE_SUFFIX
    ));
    let mut src = r#"
macro_rules! number { ($n:expr) => { $n } }
macro_rules! nested { () => {{ fn inner() -> i32 { 1 } inner() }} }
fn edit(n: u8) -> i32 { n as i32 }
fn caller() -> i32 { edit(5) }
fn macro_value() -> i32 { number!(1) }
fn identity<T>(t: T) -> T { t }
fn apply<F: Fn(i32) -> i32>(f: F) -> i32 { f(2) }
fn callbacks() -> i32 {
    let captured = 3;
    apply(|x| x + captured) + apply(|x| x)
}
fn main() -> i32 { caller() + macro_value() + callbacks() }
"#
    .to_owned();
    for (from, to, expected, counts) in [
        ("", "", 13, None),
        ("number!(1)", "number!(4)", 16, Some((1, 1))),
        (
            "number!(4)",
            "if !false { number!(5) } else { 0 }",
            17,
            Some((1, 1)),
        ),
        ("n: u8", "n: u64", 17, Some((2, 2))),
        ("n: u64", "n: bool", 17, None),
        ("n: bool", "n: i32", 17, Some((2, 2))),
        ("edit(5)", "edit(identity(7))", 19, Some((2, 2))),
        ("identity(7)", "identity(9u8) as i32", 21, Some((2, 2))),
        ("f(2)", "f(4)", 25, Some((2, 2))),
        ("x + captured", "x - captured", 19, None),
        ("f(4)", "f(5)", 21, Some((2, 2))),
        ("number!(5)", "nested!()", 17, None),
        ("nested!()", "number!(6)", 22, None),
        (
            "edit(identity(9u8) as i32)",
            "{ let f = edit; f(9) }",
            22,
            Some((1, 1)),
        ),
        ("n: i32", "n: u8", 22, None),
    ] {
        assert!(src.contains(from));
        src = src.replacen(from, to, 1);
        fs::write(dir.join("src/main.rs"), &src).unwrap();
        let output = compile.output().unwrap();
        let log = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.success(), to != "n: bool", "{to} {log}");
        assert_eq!(log.contains("Bodies:"), counts.is_some(), "{to} {log}");
        if let Some((checked, lowered)) = counts {
            assert!(
                log.contains(&format!("Bodies: {checked} checked, {lowered} lowered")),
                "{to} {log}"
            );
        }
        assert_eq!(
            Command::new(&exe).status().unwrap().code(),
            Some(expected),
            "{to} {log}"
        );
    }
    fs::remove_dir_all(dir).unwrap();
}
