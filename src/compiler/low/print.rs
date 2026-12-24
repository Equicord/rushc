use super::*;
use std::fmt::{Display, Formatter, Result};

impl Display for Value {
    fn fmt(&self, to: &mut Formatter) -> Result {
        match self {
            Value::Reg(reg) => write!(to, "r{reg}"),
            Value::Bits(bits) if *bits < 10 => write!(to, "{bits}"),
            Value::Bits(bits) => write!(to, "{bits:#x}"),
        }
    }
}

impl Display for Addr {
    fn fmt(&self, to: &mut Formatter) -> Result {
        match self.base {
            Base::Reg(reg) => write!(to, "[r{reg}")?,
            Base::Slot(slot) => write!(to, "[slot{slot}")?,
            Base::Symbol(symbol) => write!(to, "[symbol{symbol}")?,
        }
        if let Some((reg, scale)) = self.index {
            write!(to, " + r{reg}*{scale}")?;
        }
        if self.offset != 0 {
            write!(to, " {:+}", self.offset)?;
        }
        write!(to, "]")
    }
}

impl Function {
    fn list(&self, to: &mut Formatter, list: List) -> Result {
        for (index, value) in self.values[list.range()].iter().enumerate() {
            write!(to, "{}{value}", if index == 0 { "" } else { ", " })?;
        }
        Ok(())
    }

    fn inst(&self, to: &mut Formatter, inst: &Inst) -> Result {
        let mut outs = 0;
        let mut result = Ok(());
        self.defs(inst, |reg| {
            let comma = if outs == 0 { "" } else { ", " };
            let ty = self.regs[reg as usize];
            result = result.and_then(|()| write!(to, "{comma}r{reg}:{ty:?}"));
            outs += 1;
        });
        result?;
        if outs > 0 {
            write!(to, " = ")?;
        }
        match *inst {
            Inst::Position(at) => write!(to, "position {at}"),
            Inst::Copy { value, .. } => write!(to, "{value}"),
            Inst::Address { addr, .. } => write!(to, "address {addr}"),
            Inst::Load { addr, volatile, .. } => {
                write!(to, "load{} {addr}", if volatile { " volatile" } else { "" })
            }
            Inst::Store {
                ty,
                addr,
                value,
                volatile,
            } => {
                let volatile = if volatile { " volatile" } else { "" };
                write!(to, "store{volatile} {ty:?} {addr}, {value}")
            }
            Inst::CopyMemory {
                to: target,
                from,
                size,
                align,
            } => write!(to, "copy {target}, {from}, {size} align {align}"),
            Inst::FillMemory {
                to: target,
                byte,
                size,
                align,
            } => write!(to, "fill {target}, {byte}, {size} align {align}"),
            Inst::Unary { op, value, .. } => write!(to, "{op:?} r{value}"),
            Inst::Binary {
                op, left, right, ..
            } => write!(to, "{op:?} {left}, {right}"),
            Inst::Overflow {
                op, left, right, ..
            } => write!(to, "overflow {op:?} {left}, {right}"),
            Inst::Compare {
                ty,
                cond,
                left,
                right,
                ..
            } => write!(to, "{cond:?} {ty:?} {left}, {right}"),
            Inst::Convert { op, value, .. } => {
                let from = self.regs[value as usize];
                write!(to, "{op:?} {from:?} r{value}")
            }
            Inst::Select { test, yes, no, .. } => write!(to, "select r{test}, {yes}, {no}"),
            Inst::Call {
                callee,
                signature,
                args,
                unwind,
                ..
            } => {
                write!(to, "call {callee:?} signature{signature}(")?;
                self.list(to, args)?;
                write!(to, ")")?;
                match unwind {
                    Some(pad) => write!(to, " unwind pad{pad}"),
                    None => Ok(()),
                }
            }
            Inst::Asm(id) => write!(to, "{:?}", self.asms[id as usize]),
            Inst::Shuffle {
                lane,
                left,
                right,
                indices,
                ..
            } => {
                let indices = &self.bytes[indices.range()];
                write!(to, "shuffle {lane:?} r{left}, r{right}, {indices:?}")
            }
            Inst::Machine { op, args, .. } => {
                write!(to, "machine {op}(")?;
                self.list(to, args)?;
                write!(to, ")")
            }
            _ => write!(to, "{inst:?}"),
        }
    }

    fn end(&self, to: &mut Formatter, end: &Terminator) -> Result {
        match *end {
            Terminator::Jump(block) => write!(to, "jump b{block}"),
            Terminator::Test { value, yes, no } => write!(to, "test r{value} ? b{yes} : b{no}"),
            Terminator::Branch {
                ty,
                cond,
                left,
                right,
                yes,
                no,
            } => write!(to, "if {cond:?} {ty:?} {left}, {right} ? b{yes} : b{no}"),
            Terminator::Switch {
                value,
                cases,
                otherwise,
            } => {
                write!(to, "switch r{value}")?;
                for (case, block) in &self.cases[cases.range()] {
                    write!(to, " {case:#x}: b{block},")?;
                }
                write!(to, " else b{otherwise}")
            }
            Terminator::Return(list) => {
                write!(to, "return ")?;
                self.list(to, list)
            }
            Terminator::Resume => write!(to, "resume"),
            Terminator::Unreachable => write!(to, "unreachable"),
            Terminator::Trap => write!(to, "trap"),
        }
    }
}

impl Display for Function {
    fn fmt(&self, to: &mut Formatter) -> Result {
        writeln!(to, "{:?}", self.signatures[self.signature as usize])?;
        writeln!(to, "params {:?} slots {:?}", self.params, self.slots)?;
        for (id, pad) in self.pads.iter().enumerate() {
            writeln!(to, "pad{id} {pad:?}")?;
        }
        for (id, block) in self.blocks.iter().enumerate() {
            write!(to, "b{id}:")?;
            if let Some(pad) = block.pad {
                write!(to, " pad{pad}")?;
            }
            writeln!(to, "{}", if block.cold { " cold" } else { "" })?;
            for inst in &self.insts[block.range()] {
                write!(to, "    ")?;
                self.inst(to, inst)?;
                writeln!(to)?;
            }
            write!(to, "    ")?;
            self.end(to, &block.terminator)?;
            writeln!(to)?;
        }
        Ok(())
    }
}
