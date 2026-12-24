#![cfg(target_arch = "x86_64")]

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

fn main() {
    let n = fib(9);
    assert!(n == 34);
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
"#,
    )
    .unwrap();
    fs::write(
        &driver,
        r#"
unsafe extern "C" {
    fn calculate(x: i32, y: i32) -> i32;
    fn scale(x: f64, y: f64) -> f64;
}

fn main() {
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
