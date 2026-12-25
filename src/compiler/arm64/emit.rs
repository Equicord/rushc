use crate::compiler::assembler::{self, Syntax};
use crate::compiler::low::*;
use crate::compiler::object::{Os, SectionKind};
use std::fmt::Write;

struct Emitter<'a> {
    function: &'a Function,
    os: Os,
    code: String,
    offsets: Vec<u32>,
    registers: u32,
}

fn float(ty: Type) -> &'static str {
    match ty {
        Type::F32 => "s",
        Type::F64 => "d",
        _ => unreachable!(),
    }
}

fn gp(ty: Type) -> &'static str {
    if ty.bytes() > 4 { "x" } else { "w" }
}

fn memory(ty: Type) -> (&'static str, &'static str) {
    match ty.bytes() {
        1 => ("b", "w"),
        2 => ("h", "w"),
        4 => ("", "w"),
        8 => ("", "x"),
        _ => unreachable!(),
    }
}

fn immediate(s: &mut String, reg: u8, value: u64) {
    writeln!(s, "movz x{reg}, #{}", value & 65535).unwrap();
    for shift in [16, 32, 48] {
        let n = (value >> shift) & 65535;
        if n != 0 {
            writeln!(s, "movk x{reg}, #{n}, lsl #{shift}").unwrap();
        }
    }
}

impl Emitter<'_> {
    fn location(&mut self, offset: u32) -> String {
        if offset <= 32760 && offset.is_multiple_of(8) {
            format!("[sp, #{offset}]")
        } else {
            immediate(&mut self.code, 16, offset as u64);
            "[sp, x16]".into()
        }
    }

    fn get(&mut self, d: u8, value: Value) {
        match value {
            Value::Bits(n) => immediate(&mut self.code, d, n),
            Value::Reg(r) => {
                let at = self.location(self.registers + r * 8);
                writeln!(self.code, "ldr x{d}, {at}").unwrap();
            }
        }
    }

    fn put(&mut self, r: Reg, d: u8) {
        let ty = self.function.regs[r as usize];
        if ty.bytes() < 8 {
            writeln!(self.code, "ubfx x{d}, x{d}, #0, #{}", 8 * ty.bytes()).unwrap();
        }
        let at = self.location(self.registers + r * 8);
        writeln!(self.code, "str x{d}, {at}").unwrap();
    }

    fn extend(&mut self, d: u8, ty: Type) {
        if ty.bytes() < 8 {
            writeln!(self.code, "sbfx x{d}, x{d}, #0, #{}", ty.bytes() * 8).unwrap();
        }
    }

    fn addr(&mut self, d: u8, addr: Addr) {
        match addr.base {
            Base::Reg(r) => self.get(d, Value::Reg(r)),
            Base::Slot(i) => {
                immediate(&mut self.code, d, self.offsets[i as usize] as u64);
                writeln!(self.code, "add x{d}, sp, x{d}").unwrap();
            }
            Base::Symbol(i) => match self.os {
                Os::MacOs => writeln!(
                    self.code,
                    "adrp x{d}, sym{i}@PAGE\nadd x{d}, x{d}, sym{i}@PAGEOFF"
                )
                .unwrap(),
                Os::Windows => {
                    writeln!(self.code, "adrp x{d}, sym{i}\nadd x{d}, x{d}, :lo12:sym{i}").unwrap()
                }
                Os::Linux => writeln!(
                    self.code,
                    "adrp x{d}, :got:sym{i}\nldr x{d}, [x{d}, :got_lo12:sym{i}]"
                )
                .unwrap(),
            },
        }
        if let Some((r, scale)) = addr.index {
            self.get(15, Value::Reg(r));
            writeln!(
                self.code,
                "add x{d}, x{d}, x15, lsl #{}",
                scale.trailing_zeros()
            )
            .unwrap();
        }
        if addr.offset != 0 {
            immediate(&mut self.code, 15, addr.offset as u64);
            writeln!(self.code, "add x{d}, x{d}, x15").unwrap();
        }
    }

    fn compare(&mut self, ty: Type, cond: Cond, a: Value, b: Value) -> &'static str {
        self.get(9, a);
        self.get(10, b);
        if ty.is_int() {
            if matches!(
                cond,
                Cond::LtSigned | Cond::LeSigned | Cond::GtSigned | Cond::GeSigned
            ) {
                self.extend(9, ty);
                self.extend(10, ty);
            }
            self.code.push_str("cmp x9, x10\n");
        } else {
            let f = float(ty);
            let g = gp(ty);
            writeln!(
                self.code,
                "fmov {f}0, {g}9\nfmov {f}1, {g}10\nfcmp {f}0, {f}1"
            )
            .unwrap();
        }
        match cond {
            Cond::Eq | Cond::FloatEq => "eq",
            Cond::Ne | Cond::FloatNe => "ne",
            Cond::LtSigned => "lt",
            Cond::LeSigned => "le",
            Cond::GtSigned | Cond::FloatGt => "gt",
            Cond::GeSigned | Cond::FloatGe => "ge",
            Cond::LtUnsigned | Cond::FloatLt => "lo",
            Cond::LeUnsigned | Cond::FloatLe => "ls",
            Cond::GtUnsigned => "hi",
            Cond::GeUnsigned => "hs",
        }
    }

    fn arguments(
        &mut self,
        sig: &Signature,
        values: &[Value],
        incoming: bool,
    ) -> Result<(), String> {
        let (mut int, mut fp, mut stack) = (0u8, 0u8, 0u32);
        for (i, (p, &v)) in sig.params.iter().zip(values).enumerate() {
            let var = sig.fixed.is_some_and(|n| i >= n as usize);
            if let Pass::Group { count, .. } = p.pass
                && int + count > 8
            {
                int = 8;
            }
            let floats = !p.ty.is_int() && !(self.os == Os::Windows && sig.fixed.is_some());
            let n = if floats { &mut fp } else { &mut int };
            let reg = if p.pass == Pass::ResultAddress {
                Some(8)
            } else if *n < 8 && !(var && self.os == Os::MacOs) {
                let d = *n;
                *n += 1;
                Some(d)
            } else {
                None
            };
            if !incoming {
                self.get(9, v);
            }
            if let Some(d) = reg {
                if floats {
                    let f = float(p.ty);
                    let g = gp(p.ty);
                    if incoming {
                        writeln!(self.code, "fmov {g}9, {f}{d}").unwrap();
                    } else {
                        writeln!(self.code, "fmov {f}{d}, {g}9").unwrap();
                    }
                } else if incoming {
                    writeln!(self.code, "mov x9, x{d}").unwrap();
                } else {
                    if p.extend == Extend::Sign {
                        self.extend(9, p.ty);
                    }
                    writeln!(self.code, "mov x{d}, x9").unwrap();
                }
            } else {
                let width = if self.os == Os::MacOs && !var {
                    p.ty.bytes()
                } else {
                    8
                };
                stack = stack.next_multiple_of(width);
                let (suffix, g) = memory(if width == 8 { Type::I64 } else { p.ty });
                if incoming {
                    writeln!(self.code, "ldr{suffix} {g}9, [x29, #{}]", 16 + stack).unwrap();
                } else {
                    writeln!(self.code, "str{suffix} {g}9, [sp, #{stack}]").unwrap();
                }
                stack += width;
            }
            if incoming {
                let Value::Reg(r) = v else {
                    return Err("invalid ARM64 parameter".into());
                };
                self.put(r, 9);
            }
        }
        Ok(())
    }

    fn results(&mut self, sig: &Signature, values: &[Value], incoming: bool) -> Result<(), String> {
        let (mut int, mut fp) = (0, 0);
        for (p, &v) in sig.results.iter().zip(values) {
            let reg = if p.ty.is_int() { int } else { 9 };
            if incoming {
                let Value::Reg(r) = v else {
                    return Err("invalid ARM64 result".into());
                };
                if !p.ty.is_int() {
                    writeln!(self.code, "fmov {}9, {}{fp}", gp(p.ty), float(p.ty)).unwrap();
                }
                self.put(r, reg);
            } else {
                self.get(reg, v);
                if !p.ty.is_int() {
                    writeln!(self.code, "fmov {}{fp}, {}9", float(p.ty), gp(p.ty)).unwrap();
                } else if p.extend == Extend::Sign {
                    self.extend(reg, p.ty);
                }
            }
            if p.ty.is_int() {
                int += 1;
            } else {
                fp += 1;
            }
        }
        Ok(())
    }
}

pub fn compile(f: &Function, target: &Target) -> Result<Compiled, String> {
    use Inst::*;
    if f.regs.iter().any(|ty| ty.bytes() > 8 || *ty == Type::F16) {
        return Err("unsupported ARM64 register type".into());
    }
    let registers = f
        .signatures
        .iter()
        .map(|s| s.params.len() as u32 * 8)
        .max()
        .unwrap_or_default();
    let mut size = registers + f.regs.len() as u32 * 8;
    let mut align = 16;
    let mut offsets = Vec::new();
    for slot in &f.slots {
        align = align.max(slot.align);
        size = size.next_multiple_of(slot.align);
        offsets.push(size);
        size += slot.size;
    }
    size = size.next_multiple_of(align.min(4096));
    let mut a = Emitter {
        function: f,
        os: target.os,
        code: String::from("stp x29, x30, [sp, #-16]!\nmov x29, sp\n"),
        offsets,
        registers,
    };
    macro_rules! emit {
        ($($arg:tt)*)=>{writeln!(a.code,$($arg)*).unwrap()}
    }
    let label = if target.os == Os::MacOs { "L" } else { ".L" };
    while size >= 4096 {
        emit!("sub sp, sp, #1, lsl #12\nstr xzr, [sp]");
        size -= 4096;
    }
    if size != 0 {
        emit!("sub sp, sp, #{size}");
    }
    if align > 16 {
        emit!("mov x9, sp\nand x9, x9, #{:#x}", !(u64::from(align) - 1));
        if align > 4096 {
            emit!(
                "{label}probe:\nsub x10, sp, #1, lsl #12\ncmp x10, x9\nb.lo {label}aligned\nmov sp, x10\nstr xzr, [sp]\nb {label}probe\n{label}aligned:"
            );
        }
        emit!("mov sp, x9");
    }
    let sig = &f.signatures[f.signature as usize];
    a.arguments(
        sig,
        &f.params.iter().copied().map(Value::Reg).collect::<Vec<_>>(),
        true,
    )?;
    for (i, block) in f.blocks.iter().enumerate() {
        emit!("{label}b{i}:");
        for j in block.range() {
            match f.insts[j] {
                Position(_) => {}
                Copy { out, value } => {
                    a.get(9, value);
                    a.put(out, 9);
                }
                Address { out, addr } => {
                    a.addr(9, addr);
                    a.put(out, 9);
                }
                Load { out, addr, .. } | AtomicLoad { out, addr, .. } => {
                    a.addr(9, addr);
                    let (s, g) = memory(f.regs[out as usize]);
                    let op = if matches!(f.insts[j], AtomicLoad { .. }) {
                        "ldar"
                    } else {
                        "ldr"
                    };
                    emit!("{op}{s} {g}10, [x9]");
                    a.put(out, 10);
                }
                Store {
                    ty, addr, value, ..
                }
                | AtomicStore {
                    ty, addr, value, ..
                } => {
                    a.addr(9, addr);
                    a.get(10, value);
                    let (s, g) = memory(ty);
                    let op = if matches!(f.insts[j], AtomicStore { .. }) {
                        "stlr"
                    } else {
                        "str"
                    };
                    emit!("{op}{s} {g}10, [x9]");
                }
                CopyMemory { to, from, size, .. } => {
                    a.addr(0, to);
                    a.addr(1, from);
                    immediate(&mut a.code, 2, size as u64);
                    emit!("bl copy_bytes");
                }
                FillMemory { to, byte, size, .. } => {
                    a.addr(0, to);
                    immediate(&mut a.code, 1, byte as u64);
                    immediate(&mut a.code, 2, size as u64);
                    emit!("bl fill_bytes");
                }
                Compare {
                    out,
                    ty,
                    cond,
                    left,
                    right,
                } => {
                    let cc = a.compare(ty, cond, left, right);
                    emit!("cset w9, {cc}");
                    a.put(out, 9);
                }
                Select { out, test, yes, no } => {
                    a.get(9, Value::Reg(test));
                    a.get(10, yes);
                    a.get(11, no);
                    emit!("cmp x9, #0\ncsel x9, x10, x11, ne");
                    a.put(out, 9);
                }
                Call {
                    signature,
                    callee,
                    args,
                    results,
                    unwind: None,
                } => {
                    let call = &f.signatures[signature as usize];
                    a.arguments(call, &f.values[args.range()], false)?;
                    match callee {
                        Callee::Reg(r) => {
                            a.get(9, Value::Reg(r));
                            emit!("blr x9");
                        }
                        Callee::Symbol(id) | Callee::Import(id) => emit!("bl sym{id}"),
                    }
                    a.results(call, &f.values[results.range()], true)?;
                }

                Inst::Unary { out, op, value } => {
                    use crate::compiler::low::Unary::*;
                    let ty = f.regs[out as usize];
                    let bits = ty.bytes() * 8;
                    a.get(9, Value::Reg(value));
                    match op {
                        Neg => emit!("neg x9, x9"),
                        Not => emit!("mvn x9, x9"),
                        SwapBytes => match bits {
                            8 => {}
                            16 => emit!("rev16 w9, w9"),
                            32 => emit!("rev w9, w9"),
                            _ => emit!("rev x9, x9"),
                        },
                        ReverseBits => emit!("rbit x9, x9\nlsr x9, x9, #{}", 64 - bits),
                        CountOnes => {
                            emit!("fmov d0, x9\ncnt v0.8b, v0.8b\naddv b0, v0.8b\numov w9, v0.b[0]")
                        }
                        LeadingZeros => emit!("clz x9, x9\nsub x9, x9, #{}", 64 - bits),
                        TrailingZeros => {
                            if bits < 64 {
                                emit!("orr x9, x9, #{}", 1u64 << bits);
                            }
                            emit!("rbit x9, x9\nclz x9, x9");
                        }
                        _ => {
                            let g = gp(ty);
                            let v = float(ty);
                            let ins = match op {
                                FloatNeg => "fneg",
                                FloatAbs => "fabs",
                                Sqrt => "fsqrt",
                                Floor => "frintm",
                                Ceil => "frintp",
                                Truncate => "frintz",
                                RoundEven => "frintn",
                                _ => unreachable!(),
                            };
                            emit!("fmov {v}0, {g}9\n{ins} {v}0, {v}0\nfmov {g}9, {v}0");
                        }
                    }
                    a.put(out, 9);
                }
                Inst::Binary {
                    out,
                    op,
                    left,
                    right,
                } => {
                    use crate::compiler::low::Binary::*;
                    let ty = f.regs[out as usize];
                    let bits = ty.bytes() * 8;
                    a.get(9, left);
                    a.get(10, right);
                    if matches!(op, DivSigned | RemSigned | ShrSigned | MulHighSigned) {
                        a.extend(9, ty);
                    }
                    if matches!(op, DivSigned | RemSigned | MulHighSigned) {
                        a.extend(10, ty);
                    }
                    if matches!(op, Shl | ShrSigned | ShrUnsigned | RotateLeft | RotateRight) {
                        emit!("and x10, x10, #{}", bits - 1);
                    }
                    match op {
                        RemSigned | RemUnsigned => {
                            let div = if op == RemSigned { "sdiv" } else { "udiv" };
                            emit!("{div} x11, x9, x10\nmsub x9, x11, x10, x9");
                        }
                        RotateLeft | RotateRight => {
                            if op == RotateLeft {
                                emit!("neg x10, x10\nand x10, x10, #{}", bits - 1);
                            }
                            emit!(
                                "mov x11, #{bits}\nsub x11, x11, x10\nlsl x11, x9, x11\nlsr x9, x9, x10\norr x9, x9, x11"
                            );
                        }
                        MulHighSigned | MulHighUnsigned if bits < 64 => {
                            emit!("mul x9, x9, x10\nlsr x9, x9, #{bits}")
                        }
                        CopySign => emit!(
                            "lsr x10, x10, #{}\nbfi x9, x10, #{}, #1",
                            bits - 1,
                            bits - 1
                        ),
                        FloatAdd | FloatSub | FloatMul | FloatDiv | FloatMin | FloatMax => {
                            let op = match op {
                                FloatAdd => "fadd",
                                FloatSub => "fsub",
                                FloatMul => "fmul",
                                FloatDiv => "fdiv",
                                FloatMin => "fminnm",
                                _ => "fmaxnm",
                            };
                            let g = gp(ty);
                            let v = float(ty);
                            emit!(
                                "fmov {v}0, {g}9\nfmov {v}1, {g}10\n{op} {v}0, {v}0, {v}1\nfmov {g}9, {v}0"
                            );
                        }
                        _ => {
                            let ins = match op {
                                Add => "add",
                                Sub => "sub",
                                Mul => "mul",
                                DivSigned => "sdiv",
                                DivUnsigned => "udiv",
                                And => "and",
                                Or => "orr",
                                Xor => "eor",
                                Shl => "lsl",
                                ShrSigned => "asr",
                                ShrUnsigned => "lsr",
                                MulHighSigned => "smulh",
                                MulHighUnsigned => "umulh",
                                _ => unreachable!(),
                            };
                            emit!("{ins} x9, x9, x10");
                        }
                    }
                    a.put(out, 9);
                }
                Inst::Convert { op, out, value } => {
                    use crate::compiler::low::Convert::*;
                    a.get(9, Value::Reg(value));
                    let src = f.regs[value as usize];
                    let dst = f.regs[out as usize];
                    match op {
                        Bits | Truncate | ZeroExtend => {}
                        SignExtend => a.extend(9, src),
                        SignedToFloat | UnsignedToFloat => {
                            let ins = if op == SignedToFloat {
                                a.extend(9, src);
                                "scvtf"
                            } else {
                                "ucvtf"
                            };
                            emit!(
                                "{ins} {}0, x9\nfmov {}9, {}0",
                                float(dst),
                                gp(dst),
                                float(dst)
                            );
                        }
                        FloatToFloat => emit!(
                            "fmov {}0, {}9\nfcvt {}1, {}0\nfmov {}9, {}1",
                            float(src),
                            gp(src),
                            float(dst),
                            float(src),
                            gp(dst),
                            float(dst)
                        ),
                        FloatToSigned
                        | FloatToUnsigned
                        | FloatToSignedUnchecked
                        | FloatToUnsignedUnchecked => {
                            let signed = matches!(op, FloatToSigned | FloatToSignedUnchecked);
                            let ins = if signed { "fcvtzs" } else { "fcvtzu" };
                            emit!(
                                "fmov {}0, {}9\n{ins} {}9, {}0",
                                float(src),
                                gp(src),
                                gp(dst),
                                float(src)
                            );
                            if dst.bytes() < 4 {
                                let max = 1u64 << (dst.bytes() * 8 - u32::from(signed));
                                immediate(&mut a.code, 10, max - 1);
                                let cc = if signed { "le" } else { "ls" };
                                emit!("cmp w9, w10\ncsel w9, w9, w10, {cc}");
                                if signed {
                                    immediate(&mut a.code, 10, 0u64.wrapping_sub(max));
                                    emit!("cmp w9, w10\ncsel w9, w9, w10, ge");
                                }
                            }
                        }
                    }
                    a.put(out, 9);
                }
                Inst::Overflow {
                    out,
                    flag,
                    op,
                    left,
                    right,
                } => {
                    use crate::compiler::low::Overflow::*;
                    let ty = f.regs[out as usize];
                    let bits = ty.bytes() * 8;
                    let signed = matches!(op, AddSigned | SubSigned | MulSigned);
                    a.get(9, left);
                    a.get(10, right);
                    if signed {
                        a.extend(9, ty);
                        a.extend(10, ty);
                    }
                    let ins = match op {
                        AddSigned | AddUnsigned => "adds",
                        SubSigned | SubUnsigned => "subs",
                        _ => "mul",
                    };
                    emit!("{ins} x11, x9, x10");
                    if bits < 64 {
                        let extract = if signed { "sbfx" } else { "ubfx" };
                        emit!("{extract} x12, x11, #0, #{bits}\ncmp x12, x11\ncset x12, ne");
                    } else if ins == "mul" {
                        if signed {
                            emit!("smulh x12, x9, x10\ncmp x12, x11, asr #63");
                        } else {
                            emit!("umulh x12, x9, x10\ncmp x12, #0");
                        }
                        emit!("cset x12, ne");
                    } else {
                        let cc = if signed {
                            "vs"
                        } else if ins == "adds" {
                            "cs"
                        } else {
                            "cc"
                        };
                        emit!("cset x12, {cc}");
                    }
                    a.put(out, 11);
                    a.put(flag, 12);
                }
                MulWide {
                    out,
                    left,
                    right,
                    signed,
                } => {
                    a.get(9, left);
                    a.get(10, right);
                    let hi = if signed { "smulh" } else { "umulh" };
                    emit!("{hi} x11, x9, x10\nmul x9, x9, x10");
                    a.put(out[0], 9);
                    a.put(out[1], 11);
                }
                AddWide {
                    out,
                    left,
                    right,
                    carry,
                    overflow,
                }
                | SubWide {
                    out,
                    left,
                    right,
                    borrow: carry,
                    overflow,
                } => {
                    a.get(9, left[0]);
                    a.get(10, left[1]);
                    a.get(11, right[0]);
                    a.get(12, right[1]);
                    let add = matches!(f.insts[j], AddWide { .. });
                    let (lo, hi, cc) = if add {
                        ("adds", "adcs", "cs")
                    } else {
                        ("subs", "sbcs", "cc")
                    };
                    emit!("{lo} x9, x9, x11\n{hi} x10, x10, x12");
                    a.put(out[0], 9);
                    a.put(out[1], 10);
                    if let Some(r) = carry {
                        emit!("cset w9, {cc}");
                        a.put(r, 9);
                    }
                    if let Some(r) = overflow {
                        emit!("cset w9, vs");
                        a.put(r, 9);
                    }
                }
                Funnel {
                    out,
                    high,
                    low,
                    amount,
                    left,
                } => {
                    a.get(9, if left { high } else { low });
                    a.get(10, if left { low } else { high });
                    a.get(11, amount);
                    let (op, other) = if left { ("lsl", "lsr") } else { ("lsr", "lsl") };
                    emit!(
                        "ands x11, x11, #63\nneg x12, x11\n{op} x9, x9, x11\n{other} x10, x10, x12\ncsel x10, xzr, x10, eq\norr x9, x9, x10"
                    );
                    a.put(out, 9);
                }
                Fence { compiler_only, .. } => {
                    if !compiler_only {
                        emit!("dmb ish");
                    }
                }
                AtomicUpdate {
                    op,
                    out,
                    addr,
                    value,
                    ..
                } => {
                    let ty = f.regs[out as usize];
                    let (s, g) = memory(ty);
                    a.addr(9, addr);
                    a.get(10, value);
                    emit!("{label}atomic{j}:\nldaxr{s} {g}11, [x9]");
                    match op {
                        AtomicOp::Swap => emit!("mov x12, x10"),
                        AtomicOp::Nand => emit!("and x12, x10, x11\nmvn x12, x12"),
                        AtomicOp::MaxSigned
                        | AtomicOp::MinSigned
                        | AtomicOp::MaxUnsigned
                        | AtomicOp::MinUnsigned => {
                            if matches!(op, AtomicOp::MaxSigned | AtomicOp::MinSigned) {
                                a.extend(10, ty);
                                a.extend(11, ty);
                            }
                            let cc = match op {
                                AtomicOp::MaxSigned => "gt",
                                AtomicOp::MinSigned => "lt",
                                AtomicOp::MaxUnsigned => "hi",
                                _ => "lo",
                            };
                            emit!("cmp x11, x10\ncsel x12, x11, x10, {cc}");
                        }
                        _ => {
                            let ins = match op {
                                AtomicOp::Add => "add",
                                AtomicOp::Sub => "sub",
                                AtomicOp::And => "and",
                                AtomicOp::Or => "orr",
                                AtomicOp::Xor => "eor",
                                _ => unreachable!(),
                            };
                            emit!("{ins} x12, x11, x10");
                        }
                    }
                    emit!("stlxr{s} w13, {g}12, [x9]\ncbnz w13, {label}atomic{j}");
                    a.put(out, 11);
                }
                Exchange {
                    out,
                    done,
                    addr,
                    expected,
                    new,
                    ..
                } => {
                    let (s, g) = memory(f.regs[out as usize]);
                    a.addr(9, addr);
                    a.get(10, expected);
                    a.get(11, new);
                    emit!(
                        "{label}atomic{j}:\nldaxr{s} {g}12, [x9]\ncmp x12, x10\nb.ne {label}done{j}\nstlxr{s} w13, {g}11, [x9]\ncbnz w13, {label}atomic{j}\n{label}done{j}:\ncset w13, eq\nclrex"
                    );
                    a.put(out, 12);
                    a.put(done, 13);
                }
                ThreadLocal { out, symbol, .. } => {
                    match target.os {
                        Os::Linux => emit!(
                            "mrs x9, tpidr_el0\nadd x9, x9, :tprel_hi12:sym{symbol}\nadd x9, x9, :tprel_lo12_nc:sym{symbol}"
                        ),
                        Os::Windows => emit!(
                            "adrp x10, tlsindex\nldr w10, [x10, :lo12:tlsindex]\nldr x9, [x18, #88]\nldr x9, [x9, x10, lsl #3]\nadd x9, x9, :secrel_hi12:sym{symbol}\nadd x9, x9, :secrel_lo12:sym{symbol}"
                        ),
                        Os::MacOs => emit!(
                            "adrp x0, sym{symbol}@TLVPPAGE\nldr x0, [x0, sym{symbol}@TLVPPAGEOFF]\nldr x9, [x0]\nblr x9\nmov x9, x0"
                        ),
                    }
                    a.put(out, if target.os == Os::MacOs { 0 } else { 9 });
                }
                other => return Err(format!("unsupported ARM64 operation {other:?}")),
            }
        }
        match block.terminator {
            Terminator::Jump(n) => emit!("b {label}b{n}"),
            Terminator::Test { value, yes, no } => {
                a.get(9, Value::Reg(value));
                emit!("cbnz x9, {label}b{yes}\nb {label}b{no}");
            }
            Terminator::Branch {
                ty,
                cond,
                left,
                right,
                yes,
                no,
            } => {
                let cc = a.compare(ty, cond, left, right);
                emit!("b.{cc} {label}b{yes}\nb {label}b{no}");
            }
            Terminator::Switch {
                value,
                cases,
                otherwise,
            } => {
                a.get(9, Value::Reg(value));
                for &(bits, n) in &f.cases[cases.range()] {
                    immediate(&mut a.code, 10, bits);
                    emit!("cmp x9, x10\nb.eq {label}b{n}");
                }
                emit!("b {label}b{otherwise}");
            }
            Terminator::Return(values) => {
                a.results(sig, &f.values[values.range()], false)?;
                emit!("mov sp, x29\nldp x29, x30, [sp], #16\nret");
            }
            _ => emit!("brk #0"),
        }
    }
    let assembly = assembler::assemble(&a.code, Syntax::Arm64, target.os).map_err(|e| {
        let line = a.code[..e.at as usize]
            .bytes()
            .filter(|&b| b == b'\n')
            .count();
        format!(
            "ARM64 {}: {}",
            a.code.lines().nth(line).unwrap_or_default(),
            e.message
        )
    })?;
    let code = assembly
        .sections
        .into_iter()
        .find(|s| s.kind == SectionKind::Code)
        .ok_or("missing ARM64 code")?;
    let mut references = Vec::new();
    for r in code.relocs {
        let name = &assembly.symbols[r.symbol as usize].name;
        let to = match name.as_str() {
            "copy_bytes" => Referent::Helper(Helper::CopyMemory),
            "fill_bytes" => Referent::Helper(Helper::FillMemory),
            "tlsindex" => Referent::Helper(Helper::TlsIndex),
            _ => Referent::Symbol(
                name.strip_prefix("sym")
                    .and_then(|s| s.parse().ok())
                    .ok_or_else(|| format!("bad ARM64 symbol {name}"))?,
            ),
        };
        references.push(Reference {
            at: r.at as u32,
            to,
            kind: r.kind,
            addend: r.addend,
        });
    }
    Ok(Compiled {
        pieces: vec![Piece {
            kind: PieceKind::Code,
            align: 4,
            data: code.data,
            references,
        }],
        positions: Vec::new(),
    })
}
