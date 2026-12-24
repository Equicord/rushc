use super::emit::*;
use super::{Code, Label, Place as Bound};
use crate::compiler::assembler::{Syntax, assemble};
use crate::compiler::low::*;
use crate::compiler::object::{Os, put16};
use crate::compiler::unwind::*;

const WINDOWS_CATCH: &str = "
    push rbp
    sub rsp, 64
    lea rbp, [rsp + 64]
    mov qword ptr [rbp - 16], -2
    mov qword ptr [rbp - 32], r8
    mov qword ptr [rbp - 24], rdx
    mov rax, rcx
    mov rcx, rdx
    call rax
    xor eax, eax
leave:
    add rsp, 64
    pop rbp
    ret
landed:
    mov eax, 1
    jmp leave
caught:
    mov qword ptr [rsp + 16], rdx
    push rbp
    sub rsp, 32
    lea rbp, [rdx + 64]
    mov rdx, qword ptr [rbp - 8]
    mov rcx, qword ptr [rbp - 24]
    call qword ptr [rbp - 32]
    lea rax, [rip + landed]
    add rsp, 32
    pop rbp
    ret
foreign:
    mov qword ptr [rsp + 16], rdx
    push rbp
    sub rsp, 32
    lea rbp, [rdx + 64]
    xor edx, edx
    mov rcx, qword ptr [rbp - 24]
    call qword ptr [rbp - 32]
    lea rax, [rip + landed]
    add rsp, 32
    pop rbp
    ret
finish:
";

const CATCH: &str = "
    push rbx
    push r14
    sub rsp, 8
    mov rbx, rsi
    mov r14, rdx
    mov rax, rdi
    mov rdi, rsi
    call rax
returned:
    xor eax, eax
leave:
    add rsp, 8
    pop r14
    pop rbx
    ret
landing:
    mov rdi, rbx
    mov rsi, rax
    call r14
    mov eax, 1
    jmp leave
finish:
";

#[derive(Clone, Copy, Debug)]
pub enum Step {
    Push(u8),
    Allocate(u32),
    Frame(u8),
    Vector(u8, u32),
}

fn windows_info(out: &mut Piece, piece: u32, steps: &[(u8, Step)], handled: bool) -> u32 {
    let start = out.data.len() as u32;
    let mut codes: Vec<u16> = Vec::new();
    let mut frame = 0;
    for &(at, step) in steps.iter().rev() {
        let head = |code: u16, info: u32| at as u16 | code << 8 | (info as u16) << 12;
        match step {
            Step::Push(register) => codes.push(head(0, register as u32)),
            Step::Allocate(size) if size <= 128 => codes.push(head(2, size / 8 - 1)),
            Step::Allocate(size) if size < 0x8_0000 => {
                codes.extend([head(1, 0), (size / 8) as u16]);
            }
            Step::Allocate(size) => codes.extend([head(1, 1), size as u16, (size >> 16) as u16]),
            Step::Frame(bias) => {
                codes.push(head(3, 0));
                frame = RBP | bias;
            }
            Step::Vector(register, offset) => {
                let number = (register - VECTOR) as u32;
                if offset < 0x10_0000 {
                    codes.extend([head(8, number), (offset / 16) as u16]);
                } else {
                    codes.extend([head(9, number), offset as u16, (offset >> 16) as u16]);
                }
            }
        }
    }
    let flags = if handled { 3 << 3 } else { 0 };
    let size = steps.last().map_or(0, |it| it.0);
    out.data
        .extend_from_slice(&[1 | flags, size, codes.len() as u8, frame]);
    if !codes.len().is_multiple_of(2) {
        codes.push(0);
    }
    put16(&mut out.data, &codes);
    if handled {
        let handler = Some(Referent::Helper(Helper::Personality));
        put_words(out, &[(handler, 0), (Some(Referent::Piece(piece)), 0)]);
    }
    start
}

fn frame_codes(steps: &[(u8, Step)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(steps.len() * 5);
    let mut offset = 8;
    let mut last = 0;
    for &(at, step) in steps {
        offset += match step {
            Step::Push(_) => 8,
            Step::Allocate(size) => size,
            _ => continue,
        };
        match at - last {
            delta @ ..64 => out.push(0x40 | delta),
            delta => out.extend_from_slice(&[2, delta]),
        }
        last = at;
        out.push(0x0e);
        put_uleb(&mut out, offset);
        if let Step::Push(register) = step {
            const NUMBERS: [u8; 8] = [0, 2, 1, 3, 7, 6, 4, 5];
            out.push(0x80 | NUMBERS.get(register as usize).unwrap_or(&register));
            put_uleb(&mut out, offset / 8);
        }
    }
    out
}

impl Emitter<'_> {
    pub fn unwind_tables(&self, code: &Code, pieces: &mut Vec<Piece>) {
        let find = |label: Label| match code.labels[label.0 as usize] {
            Bound::At(at) => at,
            _ => 0,
        };
        let function = self.function;
        let size = code.bytes.len() as u32;
        let reached = &self.s.alloc.pads;
        let sites: Vec<Site> = self
            .s
            .sites
            .iter()
            .map(|&(label, pad)| Site {
                end: find(label),
                pad,
            })
            .collect();
        let handled = !self.s.pads.is_empty();
        let table = pieces.len() as u32;
        if self.os != Os::Windows {
            if function.frame == FrameUse::NoUnwindInfo {
                return;
            }
            if handled {
                let mut landings = vec![0; function.pads.len()];
                for &(label, pad) in &self.s.pads {
                    landings[pad as usize] = find(label);
                }
                pieces.push(Piece {
                    kind: PieceKind::UnwindInfo,
                    align: 4,
                    data: call_sites(function, reached, &sites, &landings, size),
                    references: Vec::new(),
                });
            }
            let codes = frame_codes(&self.frame.steps);
            let table = handled.then_some(table);
            pieces.push(frame_entry(self.os, size, table, &codes));
            return;
        }
        if self.frame.steps.is_empty() {
            return;
        }
        let mut info = Piece {
            kind: PieceKind::UnwindInfo,
            align: 4,
            data: Vec::new(),
            references: Vec::new(),
        };
        let parent = self.frame.inner + self.frame.pushes.len() as u32 * 8 + 16;
        let funclets: Vec<Funclet> = self
            .s
            .pads
            .iter()
            .map(|&(label, pad)| Funclet {
                pad,
                begin: find(label),
                parent,
            })
            .collect();
        if handled {
            let help = self.frame.thrown as u32;
            function_info(function, reached, &sites, &funclets, help, table, &mut info);
        }
        let main = windows_info(&mut info, table, &self.frame.steps, handled);
        let mut known = [None; 2];
        let mut starts = vec![(0, main)];
        for funclet in &funclets {
            let catches = function.pads[funclet.pad as usize].kind == PadKind::Terminate;
            let known = &mut known[catches as usize];
            let steps = &self.frame.inner_steps;
            let at = *known.get_or_insert_with(|| windows_info(&mut info, table, steps, catches));
            starts.push((funclet.begin, at));
        }
        pieces.push(info);
        pieces.push(windows_index(&starts, find(self.end), table));
    }
}

fn windows_index(starts: &[(u32, u32)], end: u32, table: u32) -> Piece {
    let mut index = Piece {
        kind: PieceKind::UnwindIndex,
        align: 4,
        data: Vec::with_capacity(starts.len() * 12),
        references: Vec::with_capacity(starts.len() * 3),
    };
    let code = Some(Referent::Piece(0));
    for (at, &(begin, info)) in starts.iter().enumerate() {
        let end = starts.get(at + 1).map_or(end, |it| it.0);
        put_words(
            &mut index,
            &[
                (code, begin),
                (code, end),
                (Some(Referent::Piece(table)), info),
            ],
        );
    }
    index
}

pub fn catcher(os: Os) -> Compiled {
    let windows = os == Os::Windows;
    let text = if windows { WINDOWS_CATCH } else { CATCH };
    let mut assembly = assemble(text, Syntax::Intel, os).expect("the text is constant");
    let find = |name: &str| {
        let symbol = assembly.symbols.iter().find(|it| it.name == name);
        symbol.and_then(|it| it.place).map_or(0, |it| it.1 as u32)
    };
    let size = find("finish");
    let mut info = Piece {
        kind: PieceKind::UnwindInfo,
        align: 4,
        data: Vec::new(),
        references: Vec::new(),
    };
    let index = if windows {
        let [caught, foreign] = ["caught", "foreign"].map(find);
        let code = Some(Referent::Piece(0));
        let own = Some(Referent::Piece(1));
        let plain = |value: u32| (None, value);
        let mut words = vec![
            plain(0x1993_0522),
            plain(2),
            (own, 40),
            plain(1),
            (own, 56),
            plain(3),
            (own, 116),
            plain(48),
            plain(0),
            plain(1),
        ];
        words.extend([u32::MAX, 0, u32::MAX, 0].map(plain));
        words.extend([0, 0, 1, 2].map(plain));
        words.extend([
            (own, 76),
            plain(8),
            (Some(Referent::Helper(Helper::ThrowInfo)), 0),
            plain(56),
            (code, caught),
            plain(56),
        ]);
        words.extend([64, 0, 0].map(plain));
        words.extend([(code, foreign), plain(56)]);
        words.extend([
            (code, 0),
            plain(0),
            (code, caught),
            plain(1),
            (code, foreign),
            plain(1),
        ]);
        put_words(&mut info, &words);
        let push = Step::Push(RBP);
        let steps = [(1, push), (5, Step::Allocate(64)), (10, Step::Frame(64))];
        let main = windows_info(&mut info, 1, &steps, true);
        let inner = windows_info(&mut info, 1, &[(6, push), (10, Step::Allocate(32))], true);
        windows_index(&[(0, main), (caught, inner), (foreign, inner)], size, 1)
    } else {
        let [returned, landing] = ["returned", "landing"].map(find);
        let mut table = vec![0];
        put_uleb(&mut table, returned);
        put_uleb(&mut table, landing);
        table.push(1);
        put_uleb(&mut table, returned);
        put_uleb(&mut table, size - returned);
        table.extend_from_slice(&[0, 0]);
        info.data = vec![0xff, 0xff, 1, table.len() as u8];
        info.data.append(&mut table);
        info.data.extend_from_slice(&[1, 0]);
        let steps = [
            (1, Step::Push(RBX)),
            (3, Step::Push(14)),
            (7, Step::Allocate(8)),
        ];
        frame_entry(os, size, Some(1), &frame_codes(&steps))
    };
    Compiled {
        pieces: vec![
            Piece {
                kind: PieceKind::Code,
                align: 16,
                data: std::mem::take(&mut assembly.sections[0].data),
                references: Vec::new(),
            },
            info,
            index,
        ],
        positions: Vec::new(),
    }
}
