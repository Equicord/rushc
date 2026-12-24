use super::system::{barrier, operation, place, prefetch, register, state};
use super::{
    Address, Assembler, Code, Cond, Error, Extend, Inst, Label, Mem, Mode, NAMES, Offset, Operand,
    Reg, Shape, Shift, Target, Vreg, Width, halfword,
};
use crate::compiler::assembler::{CONSTANT, Directive, Machine, Parser, Value, same_code};
use crate::compiler::object::{Os, RelocKind, SectionId, SymbolId};
use crate::compiler::x64::Extra;
use std::collections::HashMap;
use std::sync::LazyLock;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Step {
    Save {
        what: Saved,
        offset: i64,
        pushed: bool,
    },
    SetFrame,
    AddFrame(i64),
    Nop,
    SaveNext,
    TrapFrame,
    Context,
    EcContext,
    ClearUnwoundToCall,
    SignLink,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Saved {
    R19R20,
    FrameAndLink,
    Reg(Reg),
    Pair(Reg),
    WithLink(Reg),
    Float(Vreg),
    FloatPair(Vreg),
    Any { register: Operand, pair: bool },
}

#[derive(Default)]
pub struct Own {
    aliases: HashMap<String, Named>,
    pool: Vec<Entry>,
    bare: bool,
}

struct Entry {
    section: SectionId,
    value: Value,
    bytes: u8,
    label: Label,
    placed: bool,
}

#[derive(Clone, Copy)]
enum Named {
    Reg(Reg, Width),
    Scalar(Vreg, Shape),
    Vector(Vreg),
}

enum Modifier {
    Shift(Shift),
    Extend(Extend),
}

const REGISTER: &str = "expected a register";
const NAME: &str = "unknown name for this instruction";
const SHAPE: &str = "expected a vector register with an arrangement";
const COMMA: &str = "expected `,`";
const RELOCATION: &str = "this relocation is not supported";
const UNSUPPORTED: &str = "this directive is not supported";

static CONDITIONS: [(&str, Cond); 18] = [
    ("eq", Cond::Eq),
    ("ne", Cond::Ne),
    ("hs", Cond::Hs),
    ("cs", Cond::Hs),
    ("lo", Cond::Lo),
    ("cc", Cond::Lo),
    ("mi", Cond::Mi),
    ("pl", Cond::Pl),
    ("vs", Cond::Vs),
    ("vc", Cond::Vc),
    ("hi", Cond::Hi),
    ("ls", Cond::Ls),
    ("ge", Cond::Ge),
    ("lt", Cond::Lt),
    ("gt", Cond::Gt),
    ("le", Cond::Le),
    ("al", Cond::Al),
    ("nv", Cond::Nv),
];

static SHAPES: [(&str, Shape); 16] = [
    ("8b", Shape::B8),
    ("16b", Shape::B16),
    ("4h", Shape::H4),
    ("8h", Shape::H8),
    ("2s", Shape::S2),
    ("4s", Shape::S4),
    ("1d", Shape::D1),
    ("2d", Shape::D2),
    ("1q", Shape::Q1),
    ("b", Shape::B),
    ("h", Shape::H),
    ("s", Shape::S),
    ("d", Shape::D),
    ("4b", Shape::B4),
    ("2h", Shape::H2),
    ("2b", Shape::B2),
];

static MNEMONICS: LazyLock<HashMap<String, Inst>> = LazyLock::new(|| {
    let mut all: HashMap<String, Inst> = NAMES
        .iter()
        .map(|&(name, inst)| (name.to_ascii_lowercase(), inst))
        .collect();
    let hinted = Cond::ALL.map(|cond| {
        all.remove(&format!("bc{cond:?}").to_ascii_lowercase())
            .unwrap()
    });
    for (name, cond) in CONDITIONS {
        all.insert(format!("b{name}"), cond.jump());
        all.insert(format!("b.{name}"), cond.jump());
        all.insert(format!("bc.{name}"), hinted[cond as usize]);
    }
    all
});

fn shape(name: &str) -> Option<Shape> {
    let found = SHAPES.iter().find(|(known, _)| *known == name)?;
    Some(found.1)
}

fn with_shape(operand: Operand, shape: Shape) -> Operand {
    match operand {
        Operand::Vector(reg, _) => Operand::Vector(reg, shape),
        Operand::Lane(reg, _, lane) => Operand::Lane(reg, shape, lane),
        Operand::List(reg, count, _) => Operand::List(reg, count, shape),
        Operand::ListLane(reg, count, _, lane) => Operand::ListLane(reg, count, shape, lane),
        operand => operand,
    }
}

impl Machine for Assembler {
    type Own = Own;

    same_code!();

    fn start() -> Self {
        Assembler {
            rigid: true,
            ..Assembler::default()
        }
    }

    fn modifier(word: &str) -> Option<RelocKind> {
        Some(match word.to_ascii_lowercase().as_str() {
            "page" => RelocKind::Page21,
            "pageoff" => RelocKind::PageOffset12,
            "gotpage" => RelocKind::GotPage21,
            "gotpageoff" => RelocKind::GotPageOffset12,
            "tlvppage" => RelocKind::ThreadPage21,
            "tlvppageoff" => RelocKind::ThreadPageOffset12,
            "imgrel" => RelocKind::Image32,
            "secrel32" => RelocKind::SectionOffset32,
            _ => return None,
        })
    }

    fn instruction(
        parser: &mut Parser<Self>,
        mnemonic: String,
        _: Extra,
    ) -> Result<(), &'static str> {
        parser.instruction(mnemonic)
    }

    fn directive(parser: &mut Parser<Self>, name: &str) -> Result<bool, &'static str> {
        match name {
            ".word" => parser.directive(".long")?,
            ".xword" | ".dword" => parser.directive(".quad")?,
            ".align" => parser.directive(".p2align")?,
            ".inst" => loop {
                let word = u32::try_from(parser.constant()?)
                    .map_err(|_| "an instruction word has 32 bits")?;
                parser.code().bytes.extend_from_slice(&word.to_le_bytes());
                if !parser.eat(b',') {
                    break;
                }
            },
            ".ltorg" | ".pool" => parser.place_pool(),
            ".unreq" => {
                let name = parser.word().ok_or("expected a register alias")?;
                parser.own.aliases.remove(&name.to_ascii_lowercase());
            }
            ".arch" | ".arch_extension" | ".cpu" => {
                while !parser.at_end() {
                    parser.at += parser.text[parser.at..]
                        .chars()
                        .next()
                        .map_or(0, char::len_utf8);
                }
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    fn cfi(_: &mut Parser<Self>, name: &str) -> Result<Directive, &'static str> {
        Ok(match name {
            "negate_ra_state" => Directive::NegateRaState,
            "negate_ra_state_with_pc" => Directive::NegateRaStateWithPc,
            "b_key_frame" => Directive::BKeyFrame,
            "mte_tagged_frame" => Directive::MteTaggedFrame,
            _ => return Err(UNSUPPORTED),
        })
    }

    fn seh(parser: &mut Parser<Self>, name: &str) -> Result<Directive, &'static str> {
        let step = match name {
            "pushframe" => return Ok(Directive::SehPushFrame { code: false }),
            "set_fp" => Step::SetFrame,
            "add_fp" => {
                parser.eat(b'#');
                Step::AddFrame(parser.constant()?)
            }
            "nop" => Step::Nop,
            "save_next" => Step::SaveNext,
            "trap_frame" => Step::TrapFrame,
            "context" => Step::Context,
            "ec_context" => Step::EcContext,
            "clear_unwound_to_call" => Step::ClearUnwoundToCall,
            "pac_sign_lr" => Step::SignLink,
            _ => {
                let (base, pushed) = match name.strip_suffix("_x") {
                    Some(base) if base != "save_any_reg_p" => (base, true),
                    None if name == "save_any_reg_px" => ("save_any_reg_p", true),
                    _ => (name, false),
                };
                let what = match base {
                    "save_r19r20" if pushed => Saved::R19R20,
                    "save_fplr" => Saved::FrameAndLink,
                    "save_reg" | "save_regp" | "save_lrpair" | "save_freg" | "save_fregp"
                    | "save_any_reg" | "save_any_reg_p" => {
                        let named = parser.named()?;
                        parser.expect(b',', COMMA)?;
                        match (base, named) {
                            ("save_reg", Named::Reg(reg, Width::X)) => Saved::Reg(reg),
                            ("save_regp", Named::Reg(reg, Width::X)) => Saved::Pair(reg),
                            ("save_lrpair", Named::Reg(reg, Width::X)) if !pushed => {
                                Saved::WithLink(reg)
                            }
                            ("save_freg", Named::Scalar(reg, Shape::D)) => Saved::Float(reg),
                            ("save_fregp", Named::Scalar(reg, Shape::D)) => Saved::FloatPair(reg),
                            ("save_any_reg" | "save_any_reg_p", named) => Saved::Any {
                                register: match named {
                                    Named::Reg(reg, Width::X) => Operand::Reg(reg, Width::X),
                                    Named::Scalar(reg, shape @ (Shape::D | Shape::Q)) => {
                                        Operand::Vector(reg, shape)
                                    }
                                    _ => return Err("this register cannot be used here"),
                                },
                                pair: base == "save_any_reg_p",
                            },
                            _ => return Err("this register cannot be used here"),
                        }
                    }
                    _ => return Err(UNSUPPORTED),
                };
                parser.eat(b'#');
                Step::Save {
                    what,
                    offset: parser.constant()?,
                    pushed,
                }
            }
        };
        Ok(Directive::SehStep(step))
    }

    fn dwarf_register(parser: &mut Parser<Self>) -> Result<u8, &'static str> {
        if parser.peek().is_some_and(|byte| byte.is_ascii_digit()) {
            return u8::try_from(parser.constant()?).map_err(|_| "unknown register");
        }
        Ok(match parser.named()? {
            Named::Reg(Reg::SP, _) => 31,
            Named::Reg(Reg(number @ 0..31), _) => number,
            Named::Scalar(Vreg(number), _) | Named::Vector(Vreg(number)) => 64 + number,
            _ => return Err("this register cannot be used here"),
        })
    }

    fn end(parser: &mut Parser<Self>) {
        for section in 0..parser.parts.len() as SectionId {
            parser.current = section;
            parser.place_pool();
        }
    }
}

impl Parser<'_, Assembler> {
    fn instruction(&mut self, mnemonic: String) -> Result<(), &'static str> {
        self.peek();
        if self.text[self.at..].starts_with(".req") {
            self.word();
            let named = self.named()?;
            self.own.aliases.insert(mnemonic, named);
            return Ok(());
        }
        let mut suffix = None;
        let mut operands = Vec::with_capacity(5);
        let inst = match mnemonic.as_str() {
            "ic" | "dc" | "at" | "tlbi" | "cfp" | "cpp" | "dvp" | "cosp" => {
                let name = self.word().ok_or(NAME)?.to_ascii_lowercase();
                let (bits, takes) = operation(&mnemonic, &name).ok_or(NAME)?;
                operands.push(Operand::System(bits));
                if takes {
                    self.expect(b',', COMMA)?;
                }
                Inst::Sys
            }
            "sys" | "sysl" => {
                if mnemonic == "sysl" {
                    operands.push(self.operand(Inst::Sysl, true)?);
                    self.expect(b',', COMMA)?;
                }
                let mut fields = [0; 4];
                for (index, most) in [7, 15, 15, 7].into_iter().enumerate() {
                    if index != 0 {
                        self.expect(b',', COMMA)?;
                    }
                    let number = if most == 15 {
                        let word = self.word().ok_or(NAME)?.to_ascii_lowercase();
                        word.strip_prefix('c').and_then(|word| word.parse().ok())
                    } else {
                        self.eat(b'#');
                        u16::try_from(self.constant()?).ok()
                    };
                    fields[index] = number.filter(|&number| number <= most).ok_or(NAME)?;
                }
                let [op1, n, m, op2] = fields;
                operands.push(Operand::System(place(0, op1, n, m, op2)));
                self.eat(b',');
                if mnemonic == "sys" {
                    Inst::Sys
                } else {
                    Inst::Sysl
                }
            }
            "bti" | "psb" | "tsb" | "gcsb" | "chkfeat" => {
                let word = self.word().unwrap_or("").to_ascii_lowercase();
                let number = match (mnemonic.as_str(), word.as_str()) {
                    ("bti", "") => 32,
                    ("bti", "c") => 34,
                    ("bti", "j") => 36,
                    ("bti", "jc") => 38,
                    ("psb", "csync") => 17,
                    ("tsb", "csync") => 18,
                    ("gcsb", "dsync") => 19,
                    ("chkfeat", "x16") => 40,
                    _ => return Err(NAME),
                };
                operands.push(Operand::Imm(number));
                Inst::Hint
            }
            name => match (MNEMONICS.get(name), name.split_once('.')) {
                (Some(&inst), _) => inst,
                (None, Some((name, wanted))) => {
                    suffix = Some(shape(wanted).ok_or("unknown instruction")?);
                    *MNEMONICS.get(name).ok_or("unknown instruction")?
                }
                _ => return Err("unknown instruction"),
            },
        };
        let mut bare = Vec::new();
        while !self.at_end() {
            if let Some(last) = operands.last_mut()
                && let Some((modifier, amount)) = self.modifier()?
            {
                *last = match (*last, modifier, amount) {
                    (Operand::Reg(reg, width), Modifier::Shift(shift), Some(amount)) => {
                        Operand::Shifted(reg, width, shift, amount)
                    }
                    (Operand::Reg(reg, width), Modifier::Extend(extend), amount) => {
                        Operand::Extended(reg, width, extend, amount.unwrap_or(0))
                    }
                    (Operand::Imm(value), Modifier::Shift(shift), Some(amount)) => {
                        Operand::ShiftedImm(value, shift, amount)
                    }
                    _ => return Err("this shift cannot be used here"),
                };
            } else if let (Inst::Ldr, &[Operand::Reg(reg, width)]) = (inst, operands.as_slice())
                && self.eat(b'=')
            {
                return self.load_constant(reg, width);
            } else {
                let operand = self.operand(inst, operands.is_empty())?;
                if std::mem::take(&mut self.own.bare) {
                    bare.push(operands.len());
                }
                operands.push(operand);
            }
            if !self.eat(b',') {
                break;
            }
        }
        if let (Some(&first), Some(suffix)) = (bare.first(), suffix) {
            operands[first] = with_shape(operands[first], suffix);
            let rest = &bare[1..];
            let choices = SHAPES.len() + 1;
            let found = (0..choices.pow(rest.len() as u32)).any(|mut choice| {
                for &index in rest {
                    let shape = match choice % choices {
                        0 => suffix,
                        other => SHAPES[other - 1].1,
                    };
                    operands[index] = with_shape(operands[index], shape);
                    choice /= choices;
                }
                Assembler::accepts(inst, &operands)
            });
            if !found {
                return Err("no form of this instruction takes these operands");
            }
        } else if bare
            .iter()
            .any(|&index| !matches!(operands[index], Operand::Lane(..)))
        {
            return Err(SHAPE);
        }
        if let [first, rest @ .., Operand::Mem(mem)] = operands.as_slice() {
            use Inst::*;
            let base = |operand: &Operand| matches!(operand, Operand::Reg(reg, _) if *reg == mem.base && *reg != Reg::SP);
            let overlaps = match inst {
                Stxr | Stxrb | Stxrh | Stxp | Stlxr | Stlxrb | Stlxrh | Stlxp => {
                    base(first)
                        || rest.iter().any(|operand| match (first, operand) {
                            (Operand::Reg(status, _), Operand::Reg(reg, _)) => status == reg,
                            _ => false,
                        })
                }
                Ldp | Stp | Ldr | Ldrb | Ldrh | Ldrsb | Ldrsh | Ldrsw | Str | Strb | Strh
                | Ldraa | Ldrab
                    if mem.mode != Mode::Offset && matches!(first, Operand::Reg(..)) =>
                {
                    base(first) || rest.iter().any(base)
                }
                Ldpsw if mem.mode == Mode::Pre => base(first) || rest.iter().any(base),
                Ldp | Ldpsw => rest.first() == Some(first),
                _ => false,
            };
            if overlaps {
                return Err("the result of this instruction is unpredictable with these registers");
            }
        }
        self.code()
            .emit(inst, &operands)
            .map_err(|error| error.message)
    }

    fn operand(&mut self, inst: Inst, first: bool) -> Result<Operand, &'static str> {
        use Inst::*;
        match self.peek() {
            Some(b'{') => return self.list(),
            Some(b'[') => return self.memory(inst),
            _ => {}
        }
        let start = self.at;
        if let Some(word) = self.word() {
            let lower = word.to_ascii_lowercase();
            let named = match inst {
                Isb if lower != "sy" => None,
                Dsb | Dmb | Isb => barrier(&lower).map(Operand::Imm),
                Prfm | Prfum if first => prefetch(&lower).map(Operand::Imm),
                Msr if first => {
                    let rest = self.text[self.at..].trim_start_matches([',', ' ', '\t']);
                    if rest.starts_with(|next: char| next == '#' || next.is_ascii_digit()) {
                        state(&lower).map(Operand::State)
                    } else {
                        register(&lower).map(Operand::System)
                    }
                }
                Mrs if !first => register(&lower).map(Operand::System),
                Csel | Csinc | Csinv | Csneg | Cset | Csetm | Cinc | Cinv | Cneg | Ccmp | Ccmn
                | Fcsel | Fccmp | Fccmpe => CONDITIONS
                    .iter()
                    .find(|(name, _)| *name == lower)
                    .map(|&(_, cond)| Operand::Cond(cond)),
                _ => None,
            };
            if let Some(operand) = named {
                return Ok(operand);
            }
            if let Some((named, shape)) = self.shaped(&lower)? {
                return match (named, shape) {
                    (Named::Reg(reg, width), None) => Ok(Operand::Reg(reg, width)),
                    (Named::Scalar(reg, shape), None) => Ok(Operand::Vector(reg, shape)),
                    (Named::Vector(reg), shape) => {
                        self.own.bare = shape.is_none();
                        Ok(match self.lane()? {
                            Some(lane) => Operand::Lane(reg, shape.unwrap_or(Shape::B), lane),
                            None if matches!(
                                shape,
                                Some(Shape::B | Shape::H | Shape::S | Shape::D)
                            ) =>
                            {
                                return Err(SHAPE);
                            }
                            None => Operand::Vector(reg, shape.unwrap_or(Shape::B16)),
                        })
                    }
                    _ => Err(SHAPE),
                };
            }
            self.at = start;
        }
        self.immediate(inst)
    }

    fn lookup(&self, name: &str) -> Option<Named> {
        if let Some(&named) = self.own.aliases.get(name) {
            return Some(named);
        }
        let (kind, digits) = name.split_at_checked(1)?;
        Some(match (name, kind) {
            ("sp", _) => Named::Reg(Reg::SP, Width::X),
            ("wsp", _) => Named::Reg(Reg::SP, Width::W),
            ("xzr", _) => Named::Reg(Reg::ZR, Width::X),
            ("wzr", _) => Named::Reg(Reg::ZR, Width::W),
            ("fp", _) => Named::Reg(Reg::FP, Width::X),
            ("lr", _) => Named::Reg(Reg::LR, Width::X),
            _ => {
                let number: u8 = digits.parse().ok().filter(|number| *number < 32)?;
                if digits.len() != 1 + (number > 9) as usize {
                    return None;
                }
                match kind {
                    "x" => Named::Reg(Reg(number), Width::X),
                    "w" => Named::Reg(Reg(number), Width::W),
                    "v" => Named::Vector(Vreg(number)),
                    "b" => Named::Scalar(Vreg(number), Shape::B),
                    "h" => Named::Scalar(Vreg(number), Shape::H),
                    "s" => Named::Scalar(Vreg(number), Shape::S),
                    "d" => Named::Scalar(Vreg(number), Shape::D),
                    "q" => Named::Scalar(Vreg(number), Shape::Q),
                    _ => return None,
                }
            }
        })
    }

    fn named(&mut self) -> Result<Named, &'static str> {
        let word = self.word().ok_or(REGISTER)?;
        self.lookup(&word.to_ascii_lowercase()).ok_or(REGISTER)
    }

    fn shaped(&self, word: &str) -> Result<Option<(Named, Option<Shape>)>, &'static str> {
        if let Some(named) = self.lookup(word) {
            return Ok(Some((named, None)));
        }
        let Some((name, wanted)) = word.split_once('.') else {
            return Ok(None);
        };
        let Some(named) = self.lookup(name) else {
            return Ok(None);
        };
        Ok(Some((named, Some(shape(wanted).ok_or(SHAPE)?))))
    }

    fn lane(&mut self) -> Result<Option<u8>, &'static str> {
        if !self.eat(b'[') {
            return Ok(None);
        }
        self.eat(b'#');
        let lane = u8::try_from(self.constant()?).map_err(|_| "this lane does not exist")?;
        self.expect(b']', "expected `]`")?;
        Ok(Some(lane))
    }

    fn list(&mut self) -> Result<Operand, &'static str> {
        self.at += 1;
        let mut first = None;
        let mut count = 0;
        loop {
            let word = self.word().ok_or(REGISTER)?.to_ascii_lowercase();
            let Some((Named::Vector(Vreg(number)), shape)) = self.shaped(&word)? else {
                return Err(SHAPE);
            };
            let &mut (start, usual) = first.get_or_insert((number, shape));
            let place = number.wrapping_sub(start) & 31;
            let range = count == 1 && self.text[..self.at - word.len()].trim_end().ends_with('-');
            if shape != usual || place > 3 || !range && place != count {
                return Err("these registers do not form a list");
            }
            count = place + 1;
            if self.eat(b'}') {
                break;
            }
            if !self.eat(b',') && !(count == 1 && self.eat(b'-')) {
                return Err("expected `}`");
            }
        }
        let (start, shape) = first.ok_or(REGISTER)?;
        self.own.bare = shape.is_none();
        let shape = shape.unwrap_or(Shape::B16);
        Ok(match self.lane()? {
            Some(lane) => Operand::ListLane(Vreg(start), count, shape, lane),
            None => Operand::List(Vreg(start), count, shape),
        })
    }

    fn memory(&mut self, inst: Inst) -> Result<Operand, &'static str> {
        self.at += 1;
        let Named::Reg(base, Width::X) = self.named()? else {
            return Err("the base of an address is a 64-bit register");
        };
        let mut mem = Mem::base(base, 0);
        let has_offset = self.eat(b',');
        if has_offset {
            mem.offset = self.offset(inst)?;
        }
        self.expect(b']', "expected `]`")?;
        if has_offset {
            if self.eat(b'!') {
                mem.mode = Mode::Pre;
            }
        } else if self.eat(b',') {
            mem.mode = Mode::Post;
            mem.offset = self.offset(inst)?;
        }
        Ok(Operand::Mem(mem))
    }

    fn offset(&mut self, inst: Inst) -> Result<Offset, &'static str> {
        let start = self.at;
        if let Some(word) = self.word()
            && let Some(Named::Reg(reg, width)) = self.lookup(&word.to_ascii_lowercase())
        {
            if !self.eat(b',') {
                return Ok(Offset::Reg(reg, width, Extend::Uxtx, None));
            }
            return match self.modifier()? {
                Some((Modifier::Shift(Shift::Lsl), Some(amount))) => {
                    Ok(Offset::Reg(reg, width, Extend::Uxtx, Some(amount)))
                }
                Some((Modifier::Extend(extend), amount)) if extend != Extend::Uxtx => {
                    Ok(Offset::Reg(reg, width, extend, amount))
                }
                _ => Err("this shift cannot be used here"),
            };
        }
        self.at = start;
        match self.immediate(inst)? {
            Operand::Imm(value) => Ok(Offset::Imm(value)),
            Operand::Address(address) => Ok(Offset::Address(address)),
            _ => Err(CONSTANT),
        }
    }

    fn modifier(&mut self) -> Result<Option<(Modifier, Option<u8>)>, &'static str> {
        self.peek();
        let start = self.at;
        let word = self.word().unwrap_or("").to_ascii_lowercase();
        let modifier = match word.as_str() {
            "lsl" => Modifier::Shift(Shift::Lsl),
            "lsr" => Modifier::Shift(Shift::Lsr),
            "asr" => Modifier::Shift(Shift::Asr),
            "ror" => Modifier::Shift(Shift::Ror),
            "msl" => Modifier::Shift(Shift::Msl),
            "uxtb" => Modifier::Extend(Extend::Uxtb),
            "uxth" => Modifier::Extend(Extend::Uxth),
            "uxtw" => Modifier::Extend(Extend::Uxtw),
            "uxtx" => Modifier::Extend(Extend::Uxtx),
            "sxtb" => Modifier::Extend(Extend::Sxtb),
            "sxth" => Modifier::Extend(Extend::Sxth),
            "sxtw" => Modifier::Extend(Extend::Sxtw),
            "sxtx" => Modifier::Extend(Extend::Sxtx),
            _ => {
                self.at = start;
                return Ok(None);
            }
        };
        if self.at_end() || matches!(self.peek(), Some(b',' | b']')) {
            return Ok(Some((modifier, None)));
        }
        self.eat(b'#');
        let amount = u8::try_from(self.constant()?).map_err(|_| "this shift is out of range")?;
        Ok(Some((modifier, Some(amount))))
    }

    fn immediate(&mut self, inst: Inst) -> Result<Operand, &'static str> {
        self.eat(b'#');
        let mut kind = None;
        if self.eat(b':') {
            let word = self.word().ok_or("expected a relocation name")?;
            kind = Some(match word.to_ascii_lowercase().as_str() {
                "pg_hi21" => RelocKind::Page21,
                "lo12" => RelocKind::PageOffset12,
                "got" => RelocKind::GotPage21,
                "got_lo12" => RelocKind::GotPageOffset12,
                "gottprel" => RelocKind::ThreadPage21,
                "gottprel_lo12" => RelocKind::ThreadPageOffset12,
                "tprel_hi12" | "secrel_hi12" => RelocKind::ThreadOffsetHigh12,
                "tprel_lo12_nc" | "secrel_lo12" => RelocKind::ThreadOffsetLow12,
                _ => return Err(RELOCATION),
            });
            self.expect(b':', "expected `:`")?;
        }
        self.peek();
        let rest = &self.text[self.at..];
        let digits = |text: &str| text.bytes().take_while(u8::is_ascii_digit).count();
        let mut length = rest.starts_with(['-', '+']) as usize;
        let whole = digits(&rest[length..]);
        length += whole;
        let mut real = false;
        if rest[length..].starts_with('.') && digits(&rest[length + 1..]) != 0 {
            length += 1 + digits(&rest[length + 1..]);
            real = true;
        }
        if rest[length..].starts_with(['e', 'E']) {
            let sign = rest[length + 1..].starts_with(['-', '+']) as usize;
            let exponent = digits(&rest[length + 1 + sign..]);
            if exponent != 0 {
                length += 1 + sign + exponent;
                real = true;
            }
        }
        if real && whole != 0 {
            self.at += length;
            let value = rest[..length].parse().map_err(|_| CONSTANT)?;
            return Ok(Operand::Real(value));
        }
        let raw = inst == Inst::Fmov && rest.starts_with("0x");
        let value = self.expression()?;
        if value.is_constant() && kind.is_none() {
            if !raw {
                return Ok(Operand::Imm(value.constant));
            }
            let bits = u8::try_from(value.constant).map_err(|_| "this constant has 8 bits")?;
            let exponent = (bits >> 4 & 3) as i32 + if bits & 0x40 != 0 { -3 } else { 1 };
            let size = (16 + (bits & 15) as i32) as f64 / 16.0 * 2f64.powi(exponent);
            return Ok(Operand::Real(if bits & 0x80 != 0 { -size } else { size }));
        }
        let Value {
            constant: addend,
            plus: Some(name),
            minus: None,
            ..
        } = value
        else {
            return Err(CONSTANT);
        };
        let (target, kind) = match kind.or(value.kind) {
            Some(kind) => (Target::Symbol(self.symbol(name)), kind),
            None if inst == Inst::Adrp && self.os != Os::MacOs => {
                (Target::Symbol(self.symbol(name)), RelocKind::Page21)
            }
            None => (Target::Label(self.label_for(name)), RelocKind::Branch26),
        };
        Ok(Operand::Address(Address {
            target,
            addend,
            kind,
        }))
    }

    fn load_constant(&mut self, reg: Reg, width: Width) -> Result<(), &'static str> {
        let value = self.expression()?;
        if value.minus.is_some() || value.kind.is_some() {
            return Err(CONSTANT);
        }
        let constant = value.constant;
        let operand = Operand::Reg(reg, width);
        if value.is_constant() {
            if width == Width::W && !(-0x8000_0000..=0xffff_ffff).contains(&constant) {
                return Err("this value does not fit");
            }
            if halfword(constant as u64, width).is_some() {
                let amount = constant.trailing_zeros() % 64 / 16 * 16;
                let half =
                    Operand::ShiftedImm(constant >> amount & 0xffff, Shift::Lsl, amount as u8);
                return self
                    .code()
                    .emit(Inst::Movz, &[operand, half])
                    .map_err(|error| error.message);
            }
        }
        let bytes = if width == Width::W { 4 } else { 8 };
        let shared = value.is_constant() || constant == 0;
        let found = self.own.pool.iter().find(|entry| {
            let same = (entry.section, entry.bytes) == (self.current, bytes);
            shared && same && (entry.value.constant, entry.value.plus) == (constant, value.plus)
        });
        let label = match found {
            Some(entry) => entry.label,
            None => {
                let label = self.code().label();
                self.own.pool.push(Entry {
                    section: self.current,
                    value,
                    bytes,
                    label,
                    placed: false,
                });
                label
            }
        };
        let address = Operand::Address(Address {
            target: Target::Label(label),
            addend: 0,
            kind: RelocKind::Branch26,
        });
        self.code()
            .emit(Inst::Ldr, &[operand, address])
            .map_err(|error| error.message)
    }

    fn place_pool(&mut self) {
        let mut pool = std::mem::take(&mut self.own.pool);
        for entry in &mut pool {
            if entry.placed || entry.section != self.current {
                continue;
            }
            entry.placed = true;
            let part = &mut self.parts[self.current as usize];
            part.align = part.align.max(entry.bytes as u32);
            part.code.align(entry.bytes as u32, Some(0), u32::MAX);
            part.code.bind(entry.label);
            match entry.value.plus {
                Some(name) => {
                    let address = Address {
                        target: Target::Symbol(self.symbol(name)),
                        addend: entry.value.constant,
                        kind: if entry.bytes == 4 {
                            RelocKind::Absolute32
                        } else {
                            RelocKind::Absolute64
                        },
                    };
                    self.code().address(address, entry.bytes);
                }
                None => {
                    let bytes = &entry.value.constant.to_le_bytes()[..entry.bytes as usize];
                    self.code().bytes.extend_from_slice(bytes);
                }
            }
        }
        self.own.pool = pool;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::assembler::{Assembly, Syntax, assemble};

    const WORDS: &[(&str, u32)] = &[
        ("add x0, x1, x2", 0x8b020020),
        ("add w3, w4, w5, lsl #31", 0x0b057c83),
        ("add x6, sp, x7", 0x8b2763e6),
        ("add sp, sp, w8, uxtw #2", 0x8b284bff),
        ("add x0, x1, #4095", 0x913ffc20),
        ("add x0, x1, #0xfff000", 0x917ffc20),
        ("add x0, x1, #-1", 0xd1000420),
        ("adds xzr, x1, w2, sxth", 0xab22a03f),
        ("sub wsp, w1, #1, lsl #12", 0x5140043f),
        ("subs x0, sp, x1, uxtx #4", 0xeb2173e0),
        ("cmp x0, #0", 0xf100001f),
        ("cmn w1, w2, asr #3", 0x2b820c3f),
        ("neg x1, x2, lsr #7", 0xcb421fe1),
        ("negs w1, w2", 0x6b0203e1),
        ("adc x0, x1, x2", 0x9a020020),
        ("sbcs w0, w1, w2", 0x7a020020),
        ("ngc x3, x4", 0xda0403e3),
        ("and x0, x1, #0xff00ff00ff00ff", 0x92009c20),
        ("and sp, x1, #1", 0x9240003f),
        ("ands w0, w1, #0x80000001", 0x72010420),
        ("bic x0, x1, x2, ror #63", 0x8ae2fc20),
        ("bics w0, w1, w2", 0x6a220020),
        ("orr w0, wzr, #0x55555555", 0x3200f3e0),
        ("orn x0, x1, x2, lsl #1", 0xaa220420),
        ("eor x9, x10, #0xfffffffffffffffe", 0xd27ff949),
        ("eon w1, w2, w3", 0x4a230041),
        ("tst x1, #0x7ff0", 0xf27c283f),
        ("mvn x1, x2, asr #5", 0xaaa217e1),
        ("mov x0, sp", 0x910003e0),
        ("mov w1, w2", 0x2a0203e1),
        ("mov x0, #0", 0xd2800000),
        ("mov x0, #-1", 0x92800000),
        ("mov w0, #0xffff0000", 0x52bfffe0),
        ("mov x0, #0x1234000000000000", 0xd2e24680),
        ("mov x1, #0x5555555555555555", 0xb200f3e1),
        ("movz x1, #0xffff, lsl #48", 0xd2ffffe1),
        ("movk w2, #1, lsl #16", 0x72a00022),
        ("movn x3, #0", 0x92800003),
        ("madd x0, x1, x2, x3", 0x9b020c20),
        ("msub w0, w1, w2, w3", 0x1b028c20),
        ("mul x0, x1, x2", 0x9b027c20),
        ("mneg w0, w1, w2", 0x1b02fc20),
        ("smull x0, w1, w2", 0x9b227c20),
        ("umaddl x0, w1, w2, x3", 0x9ba20c20),
        ("smulh x0, x1, x2", 0x9b427c20),
        ("umulh x0, x1, x2", 0x9bc27c20),
        ("sdiv w0, w1, w2", 0x1ac20c20),
        ("udiv x0, x1, x2", 0x9ac20820),
        ("lsl x0, x1, #63", 0xd3410020),
        ("lsl w0, w1, w2", 0x1ac22020),
        ("lsr w0, w1, #31", 0x531f7c20),
        ("asr x0, x1, #1", 0x9341fc20),
        ("ror x0, x1, #17", 0x93c14420),
        ("rorv w0, w1, w2", 0x1ac22c20),
        ("extr x0, x1, x2, #40", 0x93c2a020),
        ("ubfx x0, x1, #4, #60", 0xd344fc20),
        ("sbfiz w0, w1, #3, #5", 0x131d1020),
        ("bfi x0, x1, #8, #16", 0xb3783c20),
        ("bfxil w0, w1, #2, #3", 0x33021020),
        ("bfc x0, #4, #5", 0xb37c13e0),
        ("ubfm x0, x1, #3, #2", 0xd3430820),
        ("sxtb x0, w1", 0x93401c20),
        ("sxtw x0, w1", 0x93407c20),
        ("uxth w0, w1", 0x53003c20),
        ("clz x0, x1", 0xdac01020),
        ("cls w0, w1", 0x5ac01420),
        ("rbit x0, x1", 0xdac00020),
        ("rev w0, w1", 0x5ac00820),
        ("rev16 x0, x1", 0xdac00420),
        ("rev32 x0, x1", 0xdac00820),
        ("ctz x0, x1", 0xdac01820),
        ("cnt w0, w1", 0x5ac01c20),
        ("abs x0, x1", 0xdac02020),
        ("smax x0, x1, #-128", 0x91c20020),
        ("umin w0, w1, w2", 0x1ac26c20),
        ("csel x0, x1, x2, ne", 0x9a821020),
        ("csinc w0, w1, w2, hs", 0x1a822420),
        ("cset x0, eq", 0x9a9f17e0),
        ("csetm w0, lt", 0x5a9fa3e0),
        ("cinc x0, x1, gt", 0x9a81d420),
        ("cinv w0, w1, ls", 0x5a818020),
        ("cneg x0, x1, mi", 0xda815420),
        ("ccmp x0, #31, #15, al", 0xfa5fe80f),
        ("ccmn w0, w1, #0, vc", 0x3a417000),
        ("crc32b w0, w1, w2", 0x1ac24020),
        ("crc32cx w0, w1, x2", 0x9ac25c20),
        ("rmif x1, #63, #15", 0xba1f842f),
        ("setf8 w1", 0x3a00082d),
        ("cfinv", 0xd500401f),
        ("ldr x0, [x1]", 0xf9400020),
        ("ldr x0, [x1, #32760]", 0xf97ffc20),
        ("ldr w0, [sp, #-4]", 0xb85fc3e0),
        ("ldr x0, [x1, #1]", 0xf8401020),
        ("ldr x0, [x1, #8]!", 0xf8408c20),
        ("ldr x0, [x1], #-256", 0xf8500420),
        ("ldr x0, [x1, x2]", 0xf8626820),
        ("ldr w0, [x1, w2, sxtw #2]", 0xb862d820),
        ("ldrb w0, [x1, x2, lsl #0]", 0x38627820),
        ("ldrh w0, [x1, #8190]", 0x797ffc20),
        ("ldrsb x0, [x1, #4095]", 0x39bffc20),
        ("ldrsw x0, [x1, x2, sxtx]", 0xb8a2e820),
        ("ldrsw x0, [x1, #16]", 0xb9801020),
        ("str wzr, [x1, #16380]", 0xb93ffc3f),
        ("strb w0, [x1], #1", 0x38001420),
        ("ldur x0, [x1, #255]", 0xf84ff020),
        ("sturh w0, [x1, #-256]", 0x78100020),
        ("ldtr w0, [x1, #4]", 0xb8404820),
        ("sttrb w0, [x1]", 0x38000820),
        ("ldapur x0, [x1, #-1]", 0xd95ff020),
        ("stlurb w0, [x1, #3]", 0x19003020),
        ("ldr b0, [x1, #4095]", 0x3d7ffc20),
        ("ldr q31, [x1, #65520]", 0x3dfffc3f),
        ("str q0, [x1, x2, lsl #4]", 0x3ca27820),
        ("str d1, [sp, #-16]!", 0xfc1f0fe1),
        ("stur h2, [x3, #7]", 0x7c007062),
        ("ldp x29, x30, [sp], #16", 0xa8c17bfd),
        ("stp x29, x30, [sp, #-512]!", 0xa9a07bfd),
        ("ldp w0, w1, [x2, #252]", 0x295f8440),
        ("ldpsw x0, x1, [x2, #-256]", 0x69600440),
        ("stp q0, q1, [x2, #1008]", 0xad1f8440),
        ("stnp d0, d1, [x2]", 0x6c000440),
        ("ldp s0, s1, [x2, #-4]", 0x2d7f8440),
        ("ldxr x0, [x1]", 0xc85f7c20),
        ("ldaxrb w0, [x1]", 0x085ffc20),
        ("stlxrh w0, w1, [x2]", 0x4800fc41),
        ("ldaxp x0, x1, [x2]", 0xc87f8440),
        ("stxp w0, w1, w2, [sp]", 0x88200be1),
        ("ldar x0, [x1]", 0xc8dffc20),
        ("stlrb w0, [x1]", 0x089ffc20),
        ("stllr x0, [x1]", 0xc89f7c20),
        ("ldapr w0, [x1]", 0xb8bfc020),
        ("clrex", 0xd5033f5f),
        ("clrex #3", 0xd503335f),
        ("prfm pldl1keep, [x0]", 0xf9800000),
        ("prfm pstl3strm, [x0, x1, lsl #3]", 0xf8a17815),
        ("prfum plil2keep, [x0, #-8]", 0xf89f800a),
        ("casal x0, x1, [x2]", 0xc8e0fc41),
        ("casb w0, w1, [x2]", 0x08a07c41),
        ("caspa x0, x1, x2, x3, [x4]", 0x48607c82),
        ("swpl w0, w1, [x2]", 0xb8608041),
        ("ldaddal x0, x1, [x2]", 0xf8e00041),
        ("ldclrh w0, w1, [x2]", 0x78201041),
        ("ldsmaxa x0, x1, [x2]", 0xf8a04041),
        ("stadd w0, [x1]", 0xb820003f),
        ("stumin x0, [x1]", 0xf820703f),
        ("ldiapp x0, x1, [x2]", 0xd9411840),
        ("stilp w0, w1, [x2, #-8]!", 0x99010840),
        ("swpp x0, x1, [x2]", 0x19218040),
        ("ldg x0, [x1, #16]", 0xd9601020),
        ("irg x0, sp", 0x9adf13e0),
        ("stgp x0, x1, [x2, #-16]!", 0x69bf8440),
        ("br x16", 0xd61f0200),
        ("blr x8", 0xd63f0100),
        ("ret", 0xd65f03c0),
        ("ret x1", 0xd65f0020),
        ("braa x0, sp", 0xd71f081f),
        ("blraaz x1", 0xd63f083f),
        ("retab", 0xd65f0fff),
        ("eret", 0xd69f03e0),
        ("svc #0x80", 0xd4001001),
        ("brk #0xf000", 0xd43e0000),
        ("hlt #1", 0xd4400020),
        ("udf #0", 0x00000000),
        ("dmb ish", 0xd5033bbf),
        ("dsb sy", 0xd5033f9f),
        ("dsb oshnxs", 0xd503323f),
        ("isb", 0xd5033fdf),
        ("nop", 0xd503201f),
        ("yield", 0xd503203f),
        ("wfe", 0xd503205f),
        ("sevl", 0xd50320bf),
        ("esb", 0xd503221f),
        ("csdb", 0xd503229f),
        ("sb", 0xd50330ff),
        ("hint #127", 0xd5032fff),
        ("wfet x1", 0xd5031001),
        ("bti", 0xd503241f),
        ("bti jc", 0xd50324df),
        ("paciasp", 0xd503233f),
        ("autibsp", 0xd50323ff),
        ("xpaclri", 0xd50320ff),
        ("pacia x0, x1", 0xdac10020),
        ("autdza x3", 0xdac13be3),
        ("pacga x0, x1, sp", 0x9adf3020),
        ("xpaci x9", 0xdac143e9),
        ("ldraa x0, [x1, #-8]", 0xf87ff420),
        ("mrs x0, tpidr_el0", 0xd53bd040),
        ("mrs x0, cntvct_el0", 0xd53be040),
        ("mrs x1, midr_el1", 0xd5380001),
        ("mrs x2, s3_3_c4_c2_0", 0xd53b4202),
        ("msr nzcv, x0", 0xd51b4200),
        ("msr fpcr, xzr", 0xd51b441f),
        ("msr daifset, #2", 0xd50342df),
        ("msr spsel, #1", 0xd50041bf),
        ("tlbi vmalle1is", 0xd508831f),
        ("tlbi vae1, x0", 0xd5088720),
        ("dc civac, x0", 0xd50b7e20),
        ("dc zva, x1", 0xd50b7421),
        ("ic iallu", 0xd508751f),
        ("ic ivau, x2", 0xd50b7522),
        ("at s1e1r, x3", 0xd5087803),
        ("sys #3, c7, c14, #1, x0", 0xd50b7e20),
        ("sysl x0, #1, c2, c3, #4", 0xd5292380),
        ("fmov s0, #1.0", 0x1e2e1000),
        ("fmov d0, #-31.0", 0x1e77f000),
        ("fmov h0, #0.125", 0x1ee81000),
        ("fmov x0, d1", 0x9e660020),
        ("fmov d1, xzr", 0x9e6703e1),
        ("fmov v0.d[1], x1", 0x9eaf0020),
        ("fmov x1, v0.d[1]", 0x9eae0001),
        ("fmov v0.4s, #0.5", 0x4f03f400),
        ("fadd s0, s1, s2", 0x1e222820),
        ("fsub h0, h1, h2", 0x1ee23820),
        ("fnmul d0, d1, d2", 0x1e628820),
        ("fmadd s0, s1, s2, s3", 0x1f020c20),
        ("fnmsub d0, d1, d2, d3", 0x1f628c20),
        ("fabs d0, d1", 0x1e60c020),
        ("fsqrt h0, h1", 0x1ee1c020),
        ("frintx s0, s1", 0x1e274020),
        ("frint32z d0, d1", 0x1e684020),
        ("fcvt h0, d1", 0x1e63c020),
        ("fcvtzs x0, s1", 0x9e380020),
        ("fcvtzu w0, d1, #32", 0x1e598020),
        ("scvtf d0, x1, #64", 0x9e420020),
        ("ucvtf h0, w1", 0x1ee30020),
        ("fjcvtzs w0, d1", 0x1e7e0020),
        ("fcmp s0, #0.0", 0x1e202008),
        ("fcmpe d0, d1", 0x1e612010),
        ("fccmp d0, d1, #4, ne", 0x1e611404),
        ("fcsel s0, s1, s2, ge", 0x1e22ac20),
        ("fmaxnm d0, d1, d2", 0x1e626820),
        ("add v0.16b, v1.16b, v2.16b", 0x4e228420),
        ("add d0, d1, d2", 0x5ee28420),
        ("sub v0.2d, v1.2d, v2.2d", 0x6ee28420),
        ("mul v0.8h, v1.8h, v2.h[7]", 0x4f728820),
        ("mla v0.2s, v1.2s, v2.s[3]", 0x2fa20820),
        ("sqdmulh s0, s1, v2.s[1]", 0x5fa2c020),
        ("sqrdmlah v0.4h, v1.4h, v2.4h", 0x2e428420),
        ("and v0.8b, v1.8b, v2.8b", 0x0e221c20),
        ("bif v0.16b, v1.16b, v2.16b", 0x6ee21c20),
        ("bic v0.4s, #0xff, lsl #24", 0x6f0777e0),
        ("orr v1.8h, #1", 0x4f009421),
        ("mov v0.16b, v1.16b", 0x4ea11c20),
        ("mvn v0.8b, v1.8b", 0x2e205820),
        ("cmeq v0.4s, v1.4s, #0", 0x4ea09820),
        ("cmhi d0, d1, d2", 0x7ee23420),
        ("cmtst v0.8h, v1.8h, v2.8h", 0x4e628c20),
        ("sshl v0.2d, v1.2d, v2.2d", 0x4ee24420),
        ("shl v0.16b, v1.16b, #7", 0x4f0f5420),
        ("sshr d0, d1, #64", 0x5f400420),
        ("sri v0.4s, v1.4s, #1", 0x6f3f4420),
        ("sqshrun b0, h1, #8", 0x7f088420),
        ("rshrn2 v0.8h, v1.4s, #16", 0x4f108c20),
        ("ushll v0.2d, v1.2s, #0", 0x2f20a420),
        ("sxtl2 v0.8h, v1.16b", 0x4f08a420),
        ("shll v0.8h, v1.8b, #8", 0x2e213820),
        ("uaddl v0.8h, v1.8b, v2.8b", 0x2e220020),
        ("saddw2 v0.2d, v1.2d, v2.4s", 0x4ea21020),
        ("umull2 v0.4s, v1.8h, v2.h[3]", 0x6f72a020),
        ("sqdmlal d0, s1, v2.s[2]", 0x5f823820),
        ("addhn v0.8b, v1.8h, v2.8h", 0x0e224020),
        ("xtn2 v0.4s, v1.2d", 0x4ea12820),
        ("sqxtun h0, s1", 0x7e612820),
        ("addp d0, v1.2d", 0x5ef1b820),
        ("addv b0, v1.16b", 0x4e31b820),
        ("uaddlv d0, v1.4s", 0x6eb03820),
        ("smaxv s0, v1.4s", 0x4eb0a820),
        ("fmaxnmv h0, v1.8h", 0x4e30c820),
        ("fadd v0.4h, v1.4h, v2.4h", 0x0e421420),
        ("fmla v0.4s, v1.4s, v2.s[0]", 0x4f821020),
        ("fmla v0.8h, v1.8h, v2.h[7]", 0x4f321820),
        ("fmul d0, d1, v2.d[1]", 0x5fc29820),
        ("fcmgt v0.2d, v1.2d, #0.0", 0x4ee0c820),
        ("facge s0, s1, s2", 0x7e22ec20),
        ("frecpe v0.2s, v1.2s", 0x0ea1d820),
        ("fcvtl2 v0.2d, v1.4s", 0x4e617820),
        ("fcvtxn s0, d1", 0x7e616820),
        ("scvtf v0.4s, v1.4s, #3", 0x4f3de420),
        ("fcvtzu v0.2d, v1.2d", 0x6ee1b820),
        ("faddp s0, v1.2s", 0x7e30d820),
        ("fcadd v0.4s, v1.4s, v2.4s, #270", 0x6e82f420),
        ("fcmla v0.4h, v1.4h, v2.h[1], #90", 0x2f623020),
        ("fmlal2 v0.4s, v1.4h, v2.h[5]", 0x6f928820),
        ("sdot v0.4s, v1.16b, v2.4b[3]", 0x4fa2e820),
        ("usdot v0.2s, v1.8b, v2.8b", 0x0e829c20),
        ("sudot v0.4s, v1.16b, v2.4b[0]", 0x4f02f020),
        ("usmmla v0.4s, v1.16b, v2.16b", 0x4e82ac20),
        ("bfdot v0.4s, v1.8h, v2.2h[1]", 0x4f62f020),
        ("bfmlalt v0.4s, v1.8h, v2.h[6]", 0x4fe2f820),
        ("bfmmla v0.4s, v1.8h, v2.8h", 0x6e42ec20),
        ("bfcvtn2 v0.8h, v1.4s", 0x4ea16820),
        ("bfcvt h0, s1", 0x1e634020),
        ("dup v0.4s, w1", 0x4e040c20),
        ("dup v0.2d, v1.d[1]", 0x4e180420),
        ("mov b0, v1.b[15]", 0x5e1f0420),
        ("mov v0.h[3], w1", 0x4e0e1c20),
        ("mov v0.s[1], v2.s[3]", 0x6e0c6440),
        ("umov w0, v1.b[9]", 0x0e133c20),
        ("smov x0, v1.s[2]", 0x4e142c20),
        ("mov x0, v1.d[1]", 0x4e183c20),
        ("movi v0.16b, #0xff", 0x4f07e7e0),
        ("movi v0.4s, #1, msl #8", 0x4f00c420),
        ("movi d0, #0xff00ff00ff00ff00", 0x2f05e540),
        ("mvni v0.4h, #2, lsl #8", 0x2f00a440),
        ("ext v0.16b, v1.16b, v2.16b, #15", 0x6e027820),
        ("zip1 v0.2d, v1.2d, v2.2d", 0x4ec23820),
        ("trn2 v0.8b, v1.8b, v2.8b", 0x0e026820),
        ("rev64 v0.4s, v1.4s", 0x4ea00820),
        ("cnt v0.8b, v1.8b", 0x0e205820),
        ("tbl v0.16b, {v1.16b - v4.16b}, v5.16b", 0x4e056020),
        ("tbx v0.8b, {v31.16b, v0.16b}, v1.8b", 0x0e0133e0),
        ("ld1 {v0.16b}, [x0]", 0x4c407000),
        ("ld1 {v0.2d - v3.2d}, [x0], #64", 0x4cdf2c00),
        ("ld1 {v31.b}[15], [x0], x1", 0x4dc11c1f),
        ("ld1r {v0.8h}, [sp]", 0x4d40c7e0),
        ("ld2 {v0.4s, v1.4s}, [x0], x2", 0x4cc28800),
        ("ld3r {v0.1d, v1.1d, v2.1d}, [x0], #24", 0x0ddfec00),
        ("st1 {v0.d}[1], [x0], #8", 0x4d9f8400),
        ("st4 {v29.h, v30.h, v31.h, v0.h}[7], [x0]", 0x4d20781d),
        ("aese v0.16b, v1.16b", 0x4e284820),
        ("aesimc v0.16b, v1.16b", 0x4e287820),
        ("sha1c q0, s1, v2.4s", 0x5e020020),
        ("sha1h s0, s1", 0x5e280820),
        ("sha256h2 q0, q1, v2.4s", 0x5e025020),
        ("sha512su1 v0.2d, v1.2d, v2.2d", 0xce628820),
        ("eor3 v0.16b, v1.16b, v2.16b, v3.16b", 0xce020c20),
        ("rax1 v0.2d, v1.2d, v2.2d", 0xce628c20),
        ("xar v0.2d, v1.2d, v2.2d, #63", 0xce82fc20),
        ("sm3tt1a v0.4s, v1.4s, v2.s[3]", 0xce42b020),
        ("sm4e v0.4s, v1.4s", 0xcec08420),
        ("sm4ekey v0.4s, v1.4s, v2.4s", 0xce62c820),
        ("pmull v0.1q, v1.1d, v2.1d", 0x0ee2e020),
        ("pmull2 v0.8h, v1.16b, v2.16b", 0x4e22e020),
        ("add.4s v0, v1, v2", 0x4ea28420),
        ("fmla.2d v0, v1, v2[1]", 0x4fc21820),
        ("ld1.8b {v0, v1}, [x0]", 0x0c40a000),
        ("umov.h w0, v1[2]", 0x0e0a3c20),
    ];

    fn hex(assembly: &Assembly) -> String {
        assembly.sections[0]
            .data
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }

    fn unwind(text: &str, os: Os) -> Vec<(u64, Directive)> {
        assemble(text, Syntax::Arm64, os)
            .unwrap()
            .unwind
            .into_iter()
            .map(|unwind| (unwind.at as u64, unwind.what))
            .collect()
    }

    #[test]
    fn instructions() {
        for os in [Os::Linux, Os::Windows, Os::MacOs] {
            for (text, expected) in WORDS {
                let assembly = assemble(text, Syntax::Arm64, os)
                    .unwrap_or_else(|error| panic!("{text}: {}", error.message));
                assert_eq!(
                    assembly.sections[0].data,
                    expected.to_le_bytes(),
                    "{text} for {os:?}"
                );
            }
        }
    }

    #[test]
    fn labels_alignment_and_pools() {
        for (text, expected) in [
            (
                "f: b.eq 1f; cbz x0, 2f; tbz w1, #3, 1f; 1: add x0, x0, #1; 2: b 1b; adr x1, f
                ldr x2, 2b; .p2align 4; bl f; b . + 8; .byte 1; .balign 4; .hword 2b - 1b",
                "60000054600000b42100183600040091ffffff1761ffff10c2ffff581f2003d5\
                 f8ffff9702000014010000000400",
            ),
            (
                "ldr x0, =0x123456789abcdef0; ldr w1, =0x12345678; ldr x2, =1; ldr x3, =g + 8
                ldr x4, =0x123456789abcdef0; ret; .ltorg; ldr w5, =0x12345678",
                "c0000058e1000018220080d2e300005844000058c0035fd6\
                 f0debc9a785634127856341200000000000000000000000085ffff18",
            ),
            (
                "nop; .byte 1; .p2align 3; nop; .p2align 4; ret",
                "1f2003d5010000001f2003d51f2003d5c0035fd6",
            ),
            (
                "count .req x3; .arch armv8-a+crc; .arch_extension lse; add count, count, #1
                .unreq count; .inst 0xd503201f, 0xd65f03c0",
                "630400911f2003d5c0035fd6",
            ),
        ] {
            let assembly = assemble(text, Syntax::Arm64, Os::Linux).unwrap();
            assert_eq!(hex(&assembly), expected);
        }
    }

    #[test]
    fn statements_on_each_system() {
        let nops = |count| Some("1f2003d5".repeat(count));
        for (text, linux, mac) in [
            ("nop; nop // nop", nops(2), nops(1)),
            ("nop %% nop", None, nops(2)),
            (
                "add x0, x0, #(8+8)%%nop ; nop",
                None,
                Some("004000911f2003d5".to_string()),
            ),
            ("nop /* ; */\n# nop\nnop", nops(2), nops(2)),
        ] {
            for (os, expected) in [
                (Os::Linux, &linux),
                (Os::Windows, &linux),
                (Os::MacOs, &mac),
            ] {
                let found = assemble(text, Syntax::Arm64, os).ok();
                assert_eq!(found.as_ref().map(hex), *expected, "{text} for {os:?}");
            }
        }
    }

    #[test]
    fn relocations() {
        use RelocKind::*;
        let elf = "adrp x0, v; add x0, x0, :lo12:v + 8; ldr x1, [x0, :lo12:v]
            ldr q1, [x0, #:lo12:v]; adrp x0, :got:v; ldr x0, [x0, :got_lo12:v]
            adrp x0, :gottprel:t; ldr x0, [x0, :gottprel_lo12:t]; add x0, x0, :tprel_hi12:t
            add x0, x0, :tprel_lo12_nc:t; bl g; b g + 4; b.ne g; cbz x1, g; tbnz x1, #40, g
            .xword g + 4; .word g - .";
        let elf_relocs = [
            (0, Page21, "v", 0),
            (4, PageOffset12, "v", 8),
            (8, PageOffset12, "v", 0),
            (12, PageOffset12, "v", 0),
            (16, GotPage21, "v", 0),
            (20, GotPageOffset12, "v", 0),
            (24, ThreadPage21, "t", 0),
            (28, ThreadPageOffset12, "t", 0),
            (32, ThreadOffsetHigh12, "t", 0),
            (36, ThreadOffsetLow12, "t", 0),
            (40, Branch26, "g", 0),
            (44, Branch26, "g", 4),
            (48, Branch19, "g", 0),
            (52, Branch19, "g", 0),
            (56, Branch14, "g", 0),
            (60, Absolute64, "g", 4),
            (68, Relative32, "g", 0),
        ];
        let coff = "adrp x0, v; ldr x1, [x0, :lo12:v + 16]; bl g; b.ne g
            add x0, x0, :secrel_hi12:t; ldr x2, [x0, :secrel_lo12:t]; .long v@IMGREL
            .secrel32 v; .secidx v; .xword g + 4";
        let coff_relocs = [
            (0, Page21, "v", 0),
            (4, PageOffset12, "v", 16),
            (8, Branch26, "g", 0),
            (12, Branch19, "g", 0),
            (16, ThreadOffsetHigh12, "t", 0),
            (20, ThreadOffsetLow12, "t", 0),
            (24, Image32, "v", 0),
            (28, SectionOffset32, "v", 0),
            (32, Section16, "v", 0),
            (34, Absolute64, "g", 4),
        ];
        let macho = "adrp x0, _v@PAGE %% ldr x1, [x0, _v@PAGEOFF] %% adrp x0, _v@GOTPAGE
            ldr x0, [x0, _v@GOTPAGEOFF] %% adrp x0, _t@TLVPPAGE
            ldr x0, [x0, _t@TLVPPAGEOFF] %% bl _g %% .quad _g + 4";
        let macho_relocs = [
            (0, Page21, "_v", 0),
            (4, PageOffset12, "_v", 0),
            (8, GotPage21, "_v", 0),
            (12, GotPageOffset12, "_v", 0),
            (16, ThreadPage21, "_t", 0),
            (20, ThreadPageOffset12, "_t", 0),
            (24, Branch26, "_g", 0),
            (28, Absolute64, "_g", 4),
        ];
        for (text, os, expected) in [
            (elf, Os::Linux, &elf_relocs[..]),
            (coff, Os::Windows, &coff_relocs[..]),
            (macho, Os::MacOs, &macho_relocs[..]),
        ] {
            let assembly = assemble(text, Syntax::Arm64, os).unwrap();
            let found: Vec<_> = assembly.sections[0]
                .relocs
                .iter()
                .map(|reloc| {
                    let name = assembly.symbols[reloc.symbol as usize].name.as_str();
                    (reloc.at, reloc.kind, name, reloc.addend)
                })
                .collect();
            assert_eq!(found, expected);
        }
    }

    #[test]
    fn unwind_directives() {
        let text = "f: .cfi_startproc; .cfi_b_key_frame; pacibsp; .cfi_negate_ra_state
            stp x29, x30, [sp, #-32]!; .cfi_def_cfa_offset 32; .cfi_offset w30, -24
            .cfi_offset d8, -16; mov x29, sp; .cfi_def_cfa x29, 32; ret; .cfi_endproc";
        assert_eq!(
            unwind(text, Os::Linux),
            [
                (0, Directive::Start { simple: false }),
                (0, Directive::BKeyFrame),
                (4, Directive::NegateRaState),
                (8, Directive::DefCfaOffset(32)),
                (8, Directive::Offset(30, -24)),
                (8, Directive::Offset(72, -16)),
                (12, Directive::DefCfa(29, 32)),
                (16, Directive::End),
            ]
        );

        let text = ".seh_proc f; f: pacibsp; .seh_pac_sign_lr
            stp x19, x20, [sp, #-64]!; .seh_save_regp_x x19, 64
            stp d8, d9, [sp, #16]; .seh_save_fregp d8, 16
            stp x29, x30, [sp, #32]; .seh_save_fplr 32
            str q10, [sp, #48]; .seh_save_any_reg q10, 48
            add x29, sp, #32; .seh_add_fp 32; sub sp, sp, #16; .seh_stackalloc 16
            .seh_endprologue; .seh_startepilogue; add sp, sp, #16; .seh_stackalloc 16
            .seh_endepilogue; ret; .seh_endproc";
        let save = |what, offset, pushed| {
            Directive::SehStep(Step::Save {
                what,
                offset,
                pushed,
            })
        };
        let any = Saved::Any {
            register: Operand::Vector(Vreg(10), Shape::Q),
            pair: false,
        };
        assert_eq!(
            unwind(text, Os::Windows),
            [
                (0, Directive::SehStart(0)),
                (4, Directive::SehStep(Step::SignLink)),
                (8, save(Saved::Pair(Reg(19)), 64, true)),
                (12, save(Saved::FloatPair(Vreg(8)), 16, false)),
                (16, save(Saved::FrameAndLink, 32, false)),
                (20, save(any, 48, false)),
                (24, Directive::SehStep(Step::AddFrame(32))),
                (28, Directive::SehAlloc(16)),
                (28, Directive::SehEndPrologue),
                (28, Directive::SehStartEpilogue),
                (32, Directive::SehAlloc(16)),
                (32, Directive::SehEndEpilogue),
                (36, Directive::SehEnd),
            ]
        );
    }

    #[test]
    fn errors_point_at_the_statement() {
        for (text, at) in [
            ("nop; bogus x0", 5),
            ("str", 0),
            ("nop\nmov x0, w1", 4),
            ("add x0, x1, #4097", 0),
            ("ldr x0, [w1]", 0),
            ("ldr x0, [x0], #8", 0),
            ("stxr w0, x0, [x1]", 0),
            ("add v0.4s, v1.4h, v2.4s", 0),
            ("add v0, v1, v2", 0),
            ("ret; tbz x0, #64, .", 5),
            ("nop; b 1f", 5),
            ("f: .zero 0x8000; nop; tbz x0, #1, f", 22),
            ("mrs x0, bogus_el1", 0),
            (".macro m; .endm", 0),
        ] {
            let error = assemble(text, Syntax::Arm64, Os::Linux).unwrap_err();
            assert_eq!(error.at, at, "{text}: {}", error.message);
        }
    }

    #[test]
    #[ignore = "compares with the rustc in RUSHC_RUSTC"]
    fn same_as_rustc() {
        let rustc = std::env::var_os("RUSHC_RUSTC").unwrap();
        let operands = [
            "x1",
            "w2",
            "sp",
            "s3",
            "d4",
            "v5.16b",
            "v6.4s",
            "v7.2d",
            "v8.h[1]",
            "[x9]",
            "[x10, #16]",
            "#4",
        ];
        let mut lists = vec![String::new()];
        for first in operands {
            lists.push(first.to_string());
            for second in operands {
                lists.push(format!("{first}, {second}"));
                for third in operands {
                    lists.push(format!("{first}, {second}, {third}"));
                }
            }
        }
        let extensions = [
            "crc", "lse", "lse128", "rdma", "fp16", "fp16fml", "dotprod", "i8mm", "bf16", "aes",
            "sha2", "sha3", "sm4", "rcpc", "rcpc3", "pauth", "flagm", "memtag", "sb", "ssbs",
            "ras", "predres2", "cssc", "ls64", "wfxt", "lor", "ite", "fp8", "faminmax", "bti",
            "xs",
        ];
        let mut lines: Vec<String> = [".arch armv8.5-a".to_string()]
            .into_iter()
            .chain(
                extensions
                    .iter()
                    .map(|name| format!(".arch_extension {name}")),
            )
            .chain(WORDS.iter().map(|(text, _)| text.to_string()))
            .collect();
        for (name, _) in NAMES {
            for list in &lists {
                let line = format!("{} {list}", name.to_ascii_lowercase());
                if assemble(&line, Syntax::Arm64, Os::Linux).is_ok() {
                    lines.push(line);
                }
            }
        }
        for (target, os) in [
            ("aarch64-unknown-linux-gnu", Os::Linux),
            ("aarch64-pc-windows-msvc", Os::Windows),
            ("aarch64-apple-darwin", Os::MacOs),
        ] {
            let mut lines = lines.clone();
            let folder = std::env::temp_dir().join(format!("rushc-same-as-rustc-{target}"));
            std::fs::create_dir_all(&folder).unwrap();
            let source = "#![feature(no_core, rustc_attrs)]
                #![allow(internal_features)]
                #![no_core]
                #![crate_type = \"lib\"]
                #[rustc_builtin_macro]
                macro_rules! global_asm { () => {}; }
                #[rustc_builtin_macro]
                macro_rules! include_str { () => {}; }
                global_asm!(include_str!(\"text.s\"), options(raw));";
            std::fs::write(folder.join("lib.rs"), source).unwrap();
            let mut refused = Vec::new();
            loop {
                std::fs::write(folder.join("text.s"), lines.join("\n")).unwrap();
                let output = std::process::Command::new(&rustc)
                    .args(["--target", target, "--emit=obj", "-Awarnings"])
                    .args(["-o", "lib.o", "lib.rs"])
                    .env("RUSTC_BOOTSTRAP", "1")
                    .current_dir(&folder)
                    .output()
                    .unwrap();
                if output.status.success() {
                    break;
                }
                let errors = String::from_utf8_lossy(&output.stderr);
                let mut wrong: Vec<usize> = errors
                    .split("error: ")
                    .filter_map(|error| error.split_once("<inline asm>:")?.1.split(':').next())
                    .map(|line| line.parse::<usize>().unwrap() - 1)
                    .collect();
                assert!(!wrong.is_empty(), "{errors}");
                wrong.sort();
                wrong.dedup();
                for line in wrong.into_iter().rev() {
                    refused.push(lines.remove(line));
                }
            }
            let object = std::fs::read(folder.join("lib.o")).unwrap();
            let ours = assemble(&lines.join("\n"), Syntax::Arm64, os).unwrap();
            let ours = &ours.sections[0].data;
            assert!(object.windows(ours.len()).any(|bytes| bytes == ours));
            std::fs::remove_dir_all(&folder).unwrap();
            println!(
                "{} lines are the same for {target}, rustc refused {refused:?}",
                lines.len()
            );
        }
    }
}
