use super::low::{Compiled, Helper, PieceKind, Reference, Referent, Target};
use super::object::*;

#[derive(Debug)]
pub struct Unit {
    object: Object,
    merged: bool,
    shared: Vec<(&'static str, SectionId)>,
    helpers: Vec<(Helper, SymbolId)>,
}

struct Contents {
    kind: SectionKind,
    align: u32,
    data: Vec<u8>,
    relocs: Vec<Reloc>,
}

impl Unit {
    pub fn new(target: Target) -> Unit {
        Unit {
            object: Object {
                arch: target.arch,
                os: target.os,
                sections: Vec::new(),
                symbols: Vec::new(),
            },
            merged: target.os == Os::MacOs,
            shared: Vec::new(),
            helpers: Vec::new(),
        }
    }

    pub fn merge_sections(&mut self) {
        self.merged = true;
    }

    pub fn symbol(&mut self, name: &str, linkage: Linkage, kind: SymbolKind) -> SymbolId {
        let name = match name.strip_prefix('\x01') {
            Some(name) => name.to_string(),
            None if self.object.os == Os::MacOs => format!("_{name}"),
            None => name.to_string(),
        };
        if linkage != Linkage::Local {
            for &(_, id) in &self.helpers {
                let symbol = &mut self.object.symbols[id as usize];
                if symbol.name == name {
                    symbol.linkage = linkage;
                    symbol.kind = kind;
                    return id;
                }
            }
        }
        self.add_symbol(name, linkage, kind)
    }

    pub fn function(&mut self, symbol: SymbolId, compiled: Compiled, group: Option<Group>) {
        let windows = self.object.os == Os::Windows;
        let first = self.object.symbols.len() as SymbolId;
        for at in 1..compiled.pieces.len() as u32 {
            let name = format!(".L{}", first + at);
            self.add_symbol(name, Linkage::Local, SymbolKind::Data);
        }
        let mut code = 0;
        for (at, piece) in (0..).zip(compiled.pieces) {
            let id = if at == 0 { symbol } else { first + at - 1 };
            let relocs = self.relocs(&piece.references, |piece| {
                if piece == 0 {
                    symbol
                } else {
                    first + piece - 1
                }
            });
            let (kind, name) = match (piece.kind, self.object.os) {
                (PieceKind::Code, _) => (SectionKind::Code, None),
                (PieceKind::ReadOnly, _) => (SectionKind::ReadOnly, None),
                (PieceKind::UnwindInfo, Os::Windows) => (SectionKind::Unwind, Some(".xdata")),
                (PieceKind::UnwindInfo, Os::Linux) => {
                    (SectionKind::ReadOnly, Some(".gcc_except_table"))
                }
                (PieceKind::UnwindInfo, Os::MacOs) => {
                    (SectionKind::ReadOnly, Some("__TEXT,__gcc_except_tab"))
                }
                (PieceKind::UnwindIndex, Os::Windows) => (SectionKind::Unwind, Some(".pdata")),
                (PieceKind::UnwindIndex, Os::Linux) => (SectionKind::Unwind, Some(".eh_frame")),
                (PieceKind::UnwindIndex, Os::MacOs) => {
                    (SectionKind::Unwind, Some("__TEXT,__eh_frame"))
                }
            };
            let group = if at == 0 {
                group
            } else if windows || matches!(group, Some(Group::Any(_))) {
                Some(Group::With(code))
            } else {
                None
            };
            let contents = Contents {
                kind,
                align: piece.align,
                data: piece.data,
                relocs,
            };
            self.place(id, name, contents, group);
            if at == 0 {
                code = self.object.symbols[id as usize].place.map_or(0, |it| it.0);
            }
        }
    }

    pub fn data(
        &mut self,
        symbol: SymbolId,
        kind: SectionKind,
        align: u32,
        bytes: Vec<u8>,
        references: &[Reference],
        group: Option<Group>,
    ) {
        let relocs = self.relocs(references, |_| symbol);
        let contents = Contents {
            kind,
            align,
            data: bytes,
            relocs,
        };
        self.place(symbol, None, contents, group);
    }

    pub fn finish(self) -> Object {
        self.object
    }

    fn add_symbol(&mut self, name: String, linkage: Linkage, kind: SymbolKind) -> SymbolId {
        self.object.symbols.push(Symbol {
            name,
            place: None,
            size: 0,
            linkage,
            kind,
        });
        self.object.symbols.len() as SymbolId - 1
    }

    fn relocs(&mut self, references: &[Reference], piece: impl Fn(u32) -> SymbolId) -> Vec<Reloc> {
        let mut relocs = Vec::with_capacity(references.len());
        for reference in references {
            relocs.push(Reloc {
                at: reference.at as u64,
                kind: reference.kind,
                symbol: match reference.to {
                    Referent::Symbol(symbol) => symbol,
                    Referent::Piece(at) => piece(at),
                    Referent::Helper(helper) => self.helper(helper),
                },
                addend: reference.addend,
            });
        }
        relocs
    }

    fn helper(&mut self, helper: Helper) -> SymbolId {
        if let Some(known) = self.helpers.iter().find(|it| it.0 == helper) {
            return known.1;
        }
        let windows = self.object.os == Os::Windows;
        let name = match helper {
            Helper::CopyMemory => "memcpy",
            Helper::FillMemory => "memset",
            Helper::ProbeStack => "__chkstk",
            Helper::Floor => "floor",
            Helper::FloorSingle => "floorf",
            Helper::Ceil => "ceil",
            Helper::CeilSingle => "ceilf",
            Helper::Truncate => "trunc",
            Helper::TruncateSingle => "truncf",
            Helper::RoundEven => "rint",
            Helper::RoundEvenSingle => "rintf",
            Helper::MulAdd => "fma",
            Helper::MulAddSingle => "fmaf",
            Helper::HalfToSingle => "__extendhfsf2",
            Helper::SingleToHalf => "__truncsfhf2",
            Helper::DoubleToHalf => "__truncdfhf2",
            Helper::Personality if windows => "__CxxFrameHandler3",
            Helper::Personality => "rust_eh_personality",
            Helper::ThrowInfo => "__rust_panic_type_info",
            Helper::ResumeUnwind => "_Unwind_Resume",
            Helper::TlsIndex => "_tls_index",
            Helper::TlsAddress => "__tls_get_addr",
        };
        let name = if self.object.os == Os::MacOs {
            format!("_{name}")
        } else {
            name.to_string()
        };
        let known = self
            .object
            .symbols
            .iter()
            .position(|it| it.linkage != Linkage::Local && it.name == name);
        let kind = if helper == Helper::TlsIndex {
            SymbolKind::Data
        } else {
            SymbolKind::Function
        };
        let id = match known {
            Some(id) => id as SymbolId,
            None => self.add_symbol(name, Linkage::Global, kind),
        };
        self.helpers.push((helper, id));
        id
    }

    fn place(
        &mut self,
        symbol: SymbolId,
        name: Option<&'static str>,
        contents: Contents,
        group: Option<Group>,
    ) {
        let Contents {
            kind,
            align,
            data,
            relocs,
        } = contents;
        let os = self.object.os;
        let name = name.unwrap_or(match (os, kind) {
            (Os::Windows, SectionKind::Code) => ".text",
            (Os::Windows, SectionKind::ReadOnly | SectionKind::ReadOnlyWithRelocs) => ".rdata",
            (Os::Windows, SectionKind::Data) => ".data",
            (Os::Windows, SectionKind::Zeroed) => ".bss",
            (Os::Windows, SectionKind::ThreadData | SectionKind::ThreadZeroed) => ".tls$",
            (Os::Linux, SectionKind::Code) => ".text",
            (Os::Linux, SectionKind::ReadOnly) => ".rodata",
            (Os::Linux, SectionKind::ReadOnlyWithRelocs) => ".data.rel.ro",
            (Os::Linux, SectionKind::Data) => ".data",
            (Os::Linux, SectionKind::Zeroed) => ".bss",
            (Os::Linux, SectionKind::ThreadData) => ".tdata",
            (Os::Linux, SectionKind::ThreadZeroed) => ".tbss",
            (Os::MacOs, SectionKind::Code) => "__TEXT,__text",
            (Os::MacOs, SectionKind::ReadOnly) => "__TEXT,__const",
            (Os::MacOs, SectionKind::ReadOnlyWithRelocs) => "__DATA,__const",
            (Os::MacOs, SectionKind::Data) => "__DATA,__data",
            (Os::MacOs, SectionKind::Zeroed) => "__DATA,__bss",
            (Os::MacOs, SectionKind::ThreadData) => "__DATA,__thread_data",
            (Os::MacOs, SectionKind::ThreadZeroed) => "__DATA,__thread_bss",
            (_, SectionKind::Unwind) => ".eh_frame",
            (_, SectionKind::Debug) => ".debug",
            (_, SectionKind::LinkerInfo) => ".drectve",
        });
        let zeroed = matches!(kind, SectionKind::Zeroed | SectionKind::ThreadZeroed);
        let size = data.len() as u64;
        let one = name == ".eh_frame" || self.merged && group.is_none();
        let known = self.shared.iter().find(|it| one && it.0 == name);
        let id = match known {
            Some(known) => known.1,
            None => {
                let own = match group {
                    None if os == Os::Windows && !one => Some(Group::Only(symbol)),
                    group => group,
                };
                let name = if os == Os::Linux && !one {
                    format!("{name}.{}", self.object.symbols[symbol as usize].name)
                } else {
                    name.to_string()
                };
                self.object.sections.push(Section {
                    name,
                    kind,
                    align,
                    data: Vec::new(),
                    zeroed: 0,
                    relocs: Vec::new(),
                    group: own,
                });
                self.object.sections.len() as SectionId - 1
            }
        };
        if one && known.is_none() {
            self.shared.push((name, id));
        }
        let section = &mut self.object.sections[id as usize];
        section.align = section.align.max(align);
        let start = section.size().next_multiple_of(align as u64);
        if zeroed {
            section.zeroed = start + size;
        } else if start == 0 {
            section.data = data;
            section.relocs = relocs;
        } else {
            let fill = if kind == SectionKind::Code { 0xcc } else { 0 };
            section.data.resize(start as usize, fill);
            section.data.extend_from_slice(&data);
            let moved = relocs.into_iter().map(|reloc| Reloc {
                at: reloc.at + start,
                ..reloc
            });
            section.relocs.extend(moved);
        }
        let symbol = &mut self.object.symbols[symbol as usize];
        symbol.place = Some((id, start));
        symbol.size = size;
    }
}
