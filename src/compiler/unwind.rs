use super::low::{Function, PadId, PadKind, Piece, PieceKind, Reference, Referent};
use super::object::{Arch, Os, RelocKind, put32};
use super::regalloc::NONE;

const NO_STATE: u32 = u32::MAX;

#[derive(Clone, Copy, Debug)]
pub struct Site {
    pub end: u32,
    pub pad: PadId,
}

#[derive(Clone, Copy, Debug)]
pub struct Funclet {
    pub pad: PadId,
    pub begin: u32,
    pub parent: u32,
}

pub fn put_uleb(out: &mut Vec<u8>, mut value: u32) {
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

pub fn put_words(out: &mut Piece, words: &[(Option<Referent>, u32)]) {
    for &(to, value) in words {
        if let Some(to) = to {
            out.references.push(Reference {
                at: out.data.len() as u32,
                kind: RelocKind::Image32,
                to,
                addend: value as i64,
            });
            put32(&mut out.data, &[0]);
        } else {
            put32(&mut out.data, &[value]);
        }
    }
}

fn roots(function: &Function, reached: &[bool]) -> Vec<PadId> {
    let mut roots: Vec<PadId> = Vec::with_capacity(function.pads.len());
    for (id, pad) in (0..).zip(&function.pads) {
        roots.push(match pad.outer {
            Some(outer) if pad.kind == PadKind::Cleanup && reached[outer as usize] => {
                roots[outer as usize]
            }
            _ => id,
        });
    }
    roots
}

pub fn call_sites(
    function: &Function,
    reached: &[bool],
    sites: &[Site],
    landings: &[u32],
    size: u32,
) -> Vec<u8> {
    let roots = roots(function, reached);
    let mut table = Vec::new();
    let mut start = 0;
    let mut sites = sites.iter().copied().peekable();
    while start < size {
        let rest = Site {
            end: size,
            pad: NONE,
        };
        let mut site = sites.next().unwrap_or(rest);
        while let Some(next) = sites.next_if(|it| it.pad == site.pad) {
            site.end = next.end;
        }
        if site.pad == NONE && sites.peek().is_none() {
            site.end = size;
        }
        put_uleb(&mut table, start);
        put_uleb(&mut table, site.end - start);
        match roots.get(site.pad as usize) {
            Some(&root) => {
                put_uleb(&mut table, landings[site.pad as usize]);
                table.push((function.pads[root as usize].kind == PadKind::Terminate) as u8);
            }
            None => table.extend_from_slice(&[0, 0]),
        }
        start = site.end;
    }
    let mut out = vec![0xff, 0xff, 1];
    put_uleb(&mut out, table.len() as u32);
    out.extend_from_slice(&table);
    out.extend_from_slice(&[0x7f, 0]);
    out
}

pub fn function_info(
    function: &Function,
    reached: &[bool],
    sites: &[Site],
    funclets: &[Funclet],
    help: u32,
    piece: u32,
    out: &mut Piece,
) {
    let code = Some(Referent::Piece(0));
    let own = Some(Referent::Piece(piece));
    let plain = |value: u32| (None, value);
    let roots = roots(function, reached);
    let mut order: Vec<PadId> = (0..function.pads.len() as PadId)
        .filter(|&it| reached[it as usize])
        .collect();
    order.sort_by_key(|&it| roots[it as usize]);

    let mut states = vec![NO_STATE; function.pads.len()];
    let mut unwind = Vec::new();
    let mut catches = Vec::new();
    for group in order.chunk_by(|&a, &b| roots[a as usize] == roots[b as usize]) {
        let low = unwind.len() as u32;
        for &id in group {
            states[id as usize] = unwind.len() as u32;
            let pad = &function.pads[id as usize];
            unwind.push(if pad.kind == PadKind::Cleanup {
                let outer = pad.outer.map_or(NO_STATE, |it| states[it as usize]);
                (outer, funclets.iter().find(|it| it.pad == id))
            } else {
                (NO_STATE, None)
            });
        }
        if function.pads[group[0] as usize].kind == PadKind::Terminate {
            let handler = funclets.iter().find(|it| it.pad == group[0]);
            catches.extend(handler.map(|it| (it, low, unwind.len() as u32)));
            unwind.push((NO_STATE, None));
        }
    }

    let mut addresses = Vec::new();
    let mut start = 0;
    let mut current = None;
    for site in sites {
        let state = states.get(site.pad as usize).copied().unwrap_or(NO_STATE);
        if current != Some(state) {
            addresses.push((start, state));
            current = Some(state);
        }
        start = site.end + 1;
    }
    for funclet in funclets {
        if let Some(catch) = catches.iter().find(|it| it.0.pad == funclet.pad) {
            addresses.push((funclet.begin, catch.2));
        }
    }

    let tries_at = 40 + unwind.len() as u32 * 8;
    let handlers_at = tries_at + catches.len() as u32 * 20;
    let addresses_at = handlers_at + catches.len() as u32 * 20;
    let tries = if catches.is_empty() {
        plain(0)
    } else {
        (own, tries_at)
    };
    let mut words = vec![
        plain(0x1993_0522),
        plain(unwind.len() as u32),
        (own, 40),
        plain(catches.len() as u32),
        tries,
        plain(addresses.len() as u32),
        (own, addresses_at),
        plain(help),
        plain(0),
        plain(1),
    ];
    for (outer, funclet) in unwind {
        words.push(plain(outer));
        words.push(funclet.map_or(plain(0), |it| (code, it.begin)));
    }
    for (at, &(_, low, state)) in (0..).zip(&catches) {
        words.extend([low, state - 1, state, 1].map(plain));
        words.push((own, handlers_at + at * 20));
    }
    for (funclet, ..) in catches {
        words.extend([64, 0, 0].map(plain));
        words.extend([(code, funclet.begin), plain(funclet.parent)]);
    }
    for (at, state) in addresses {
        words.extend([(code, at), plain(state)]);
    }
    put_words(out, &words);
}

pub fn frame_entry(os: Os, size: u32, table: Option<u32>, codes: &[u8]) -> Piece {
    let (kind, bytes) = if os == Os::MacOs {
        (RelocKind::Relative64, 8)
    } else {
        (RelocKind::Relative32, 4)
    };
    let mut data = vec![0; bytes];
    data.extend_from_slice(&(size as u64).to_le_bytes()[..bytes]);
    let mut references = vec![Reference {
        at: 0,
        kind,
        to: Referent::Piece(0),
        addend: 0,
    }];
    data.push(if table.is_some() { bytes as u8 } else { 0 });
    if let Some(table) = table {
        references.push(Reference {
            at: data.len() as u32,
            kind,
            to: Referent::Piece(table),
            addend: 0,
        });
        data.resize(data.len() + bytes, 0);
    }
    data.extend_from_slice(codes);
    Piece {
        kind: PieceKind::UnwindIndex,
        align: 8,
        data,
        references,
    }
}

pub fn common_entry(arch: Arch, os: Os, personality: bool) -> Vec<u8> {
    let pointer = if os == Os::MacOs { 0x10 } else { 0x1b };
    let (register, codes): (u8, &[u8]) = match arch {
        Arch::X64 => (16, &[0x0c, 7, 8, 0x90, 1]),
        Arch::Arm64 => (30, &[0x0c, 31, 0]),
    };
    let mut out = vec![1];
    if personality {
        out.extend_from_slice(b"zPLR\0\x01\x78");
        out.extend_from_slice(&[register, 7, 0x9b, 0, 0, 0, 0, pointer, pointer]);
    } else {
        out.extend_from_slice(b"zR\0\x01\x78");
        out.extend_from_slice(&[register, 1, pointer]);
    }
    out.extend_from_slice(codes);
    out
}
