use super::low::{Compiled, Helper, PieceKind, Reference, Referent, Target};
use super::object::*;
use super::{unwind, x64};

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Unit {
    object: Object,
    merged: bool,
    shared: Vec<(String, SectionId)>,
    helpers: Vec<(Helper, SymbolId)>,
    common: [Option<u32>; 2],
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
            common: [None; 2],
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
        let private = if self.object.os == Os::MacOs {
            "l_"
        } else {
            ".L"
        };
        let linkage = self.object.symbols[symbol as usize].linkage;
        let code_symbol = if self.object.os != Os::Linux || linkage == Linkage::Local {
            symbol
        } else {
            let name = format!("{private}{}", self.object.symbols.len());
            self.add_symbol(name, Linkage::Local, SymbolKind::Function)
        };
        let first = self.object.symbols.len() as SymbolId;
        for at in 1..compiled.pieces.len() as u32 {
            if compiled.pieces[at as usize].kind != PieceKind::UnwindIndex {
                let name = format!("{private}{}", first + at);
                self.add_symbol(name, Linkage::Local, SymbolKind::Data);
            }
        }
        let handled = compiled
            .pieces
            .iter()
            .any(|it| it.kind == PieceKind::UnwindInfo);
        let mut code = 0;
        for (at, piece) in (0..).zip(compiled.pieces) {
            let id = match piece.kind {
                PieceKind::UnwindIndex => None,
                PieceKind::Code => Some(symbol),
                _ => Some(first + at - 1),
            };
            let relocs = self.relocs(&piece.references, |piece| {
                if piece == 0 {
                    code_symbol
                } else {
                    first + piece - 1
                }
            });
            if piece.kind == PieceKind::UnwindIndex && !windows {
                self.frame_entry(piece.data, relocs, handled);
                continue;
            }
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
                (PieceKind::UnwindIndex, _) => (SectionKind::Unwind, Some(".pdata")),
            };
            let group = if at == 0 {
                group
            } else if windows && (group.is_some() || !self.merged)
                || matches!(group, Some(Group::Any(_)))
            {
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
            let size = contents.data.len() as u64;
            let place = self.place(id, name, contents, group);
            if at == 0 {
                code = place.0;
                let own = &mut self.object.symbols[code_symbol as usize];
                own.place = Some(place);
                own.size = size;
            }
        }
    }

    fn frame_entry(&mut self, data: Vec<u8>, relocs: Vec<Reloc>, handled: bool) {
        let common = match self.common[handled as usize] {
            Some(at) => at,
            None => {
                let Object { arch, os, .. } = self.object;
                let personality = handled.then(|| self.helper(Helper::Personality));
                let reloc = personality.map(|symbol| Reloc {
                    at: 11,
                    kind: if os == Os::MacOs {
                        RelocKind::GotLoad32
                    } else {
                        RelocKind::Relative32
                    },
                    symbol,
                    addend: 0,
                });
                let data = unwind::common_entry(arch, os, handled);
                let at = self.frame_record(data, reloc.into_iter().collect(), None);
                self.common[handled as usize] = Some(at);
                at
            }
        };
        self.frame_record(data, relocs, Some(common));
    }

    fn frame_record(&mut self, data: Vec<u8>, relocs: Vec<Reloc>, common: Option<u32>) -> u32 {
        let name = if self.object.os == Os::MacOs {
            "__TEXT,__eh_frame"
        } else {
            ".eh_frame"
        };
        let known = self.shared.iter().find(|it| it.0 == name);
        let start = known.map_or(0, |it| self.object.sections[it.1 as usize].size() as u32);
        let size = (data.len() + 8).next_multiple_of(8);
        let mut record = Vec::with_capacity(size);
        put32(
            &mut record,
            &[size as u32 - 4, common.map_or(0, |it| start + 4 - it)],
        );
        record.extend_from_slice(&data);
        record.resize(size, 0);
        let relocs = relocs.into_iter().map(|reloc| Reloc {
            at: reloc.at + 8,
            ..reloc
        });
        let contents = Contents {
            kind: SectionKind::Unwind,
            align: 8,
            data: record,
            relocs: relocs.collect(),
        };
        self.place(None, Some(name), contents, None);
        start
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
        self.data_in(symbol, (kind, None), align, bytes, references, group);
    }

    pub fn data_in(
        &mut self,
        symbol: SymbolId,
        (kind, name): (SectionKind, Option<&str>),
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
        self.place(Some(symbol), name, contents, group);
    }

    pub fn finish(self) -> Object {
        self.object
    }

    pub fn symbol_count(&self) -> usize {
        self.object.symbols.len()
    }

    pub fn name(&self, symbol: SymbolId) -> &str {
        &self.object.symbols[symbol as usize].name
    }

    pub fn assembly(
        &mut self,
        asm: super::assembler::Assembly,
        entry: Option<SymbolId>,
    ) -> Result<(), String> {
        if !asm.unwind.is_empty() {
            return Err("unsupported global assembly unwind directives".into());
        }
        let base = self.object.sections.len() as u32;
        let mut ids = Vec::new();
        for mut symbol in asm.symbols {
            if let Some((section, _)) = &mut symbol.place {
                *section += base;
            }
            if let Some(id) = self.object.symbols.iter().position(|s| {
                s.name == symbol.name
                    && (symbol.place.is_none()
                        || s.place.is_none()
                        || (s.linkage != Linkage::Local && symbol.linkage != Linkage::Local))
            }) {
                if symbol.place.is_some() {
                    if self.object.symbols[id].place.is_some() {
                        return Err(format!("duplicate assembly symbol {}", symbol.name));
                    }
                    if entry == Some(id as SymbolId) {
                        symbol.linkage = self.object.symbols[id].linkage;
                    }
                    self.object.symbols[id] = symbol;
                }
                ids.push(id as u32);
            } else {
                ids.push(self.object.symbols.len() as u32);
                self.object.symbols.push(symbol);
            }
        }
        for mut section in asm.sections {
            for reloc in &mut section.relocs {
                reloc.symbol = ids[reloc.symbol as usize];
            }
            match &mut section.group {
                Some(Group::Any(id) | Group::Only(id)) => *id = ids[*id as usize],
                Some(Group::With(section)) => *section += base,
                None => {}
            }
            self.object.sections.push(section);
        }
        Ok(())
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
        let os = self.object.os;
        let windows = os == Os::Windows;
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
            Helper::Personality if os == Os::Linux => "DW.ref.rust_eh_personality",
            Helper::Personality => "rust_eh_personality",
            Helper::ThrowInfo => "__rust_panic_type_info",
            Helper::ResumeUnwind => "_Unwind_Resume",
            Helper::TlsIndex => "_tls_index",
            Helper::TlsAddress => "__tls_get_addr",
            Helper::Catch => "__rust_try",
        };
        let name = if os == Os::MacOs {
            format!("_{name}")
        } else {
            name.to_string()
        };
        let known = self
            .object
            .symbols
            .iter()
            .position(|it| it.linkage != Linkage::Local && it.name == name);
        let known = known.filter(|_| helper != Helper::Catch);
        let id = match known {
            Some(id) => id as SymbolId,
            None => self.add_symbol(name, Linkage::Global, SymbolKind::Function),
        };
        self.helpers.push((helper, id));
        match helper {
            Helper::TlsIndex => self.object.symbols[id as usize].kind = SymbolKind::Data,
            Helper::Personality if os == Os::Linux => {
                let personality = "rust_eh_personality".to_string();
                let to = self.add_symbol(personality, Linkage::Global, SymbolKind::Function);
                let pointer = &mut self.object.symbols[id as usize];
                pointer.kind = SymbolKind::Data;
                pointer.linkage = Linkage::Hidden;
                let reference = Reference {
                    at: 0,
                    kind: RelocKind::Absolute64,
                    to: Referent::Symbol(to),
                    addend: 0,
                };
                let group = Some(Group::Any(id));
                self.data(id, SectionKind::Data, 8, vec![0; 8], &[reference], group);
            }
            Helper::ThrowInfo => {
                let table = "??_7type_info@@6B@".to_string();
                let to = self.add_symbol(table, Linkage::Global, SymbolKind::Data);
                let reference = Reference {
                    at: 0,
                    kind: RelocKind::Absolute64,
                    to: Referent::Symbol(to),
                    addend: 0,
                };
                self.object.symbols[id as usize].kind = SymbolKind::Data;
                let mut bytes = vec![0; 16];
                bytes.extend_from_slice(b"rust_panic\0\0\0\0\0\0");
                let group = Some(Group::Any(id));
                self.data(id, SectionKind::Data, 8, bytes, &[reference], group);
            }
            Helper::Catch => {
                self.object.symbols[id as usize].linkage = Linkage::Local;
                let compiled = match self.object.arch {
                    Arch::X64 => x64::unwind::catcher(os),
                    Arch::Arm64 => unimplemented!("catching panics on arm64"),
                };
                self.function(id, compiled, None);
            }
            _ => {}
        }
        id
    }

    fn place(
        &mut self,
        symbol: Option<SymbolId>,
        name: Option<&str>,
        contents: Contents,
        group: Option<Group>,
    ) -> (SectionId, u64) {
        let Contents {
            kind,
            align,
            data,
            relocs,
        } = contents;
        let os = self.object.os;
        let named = name.is_some();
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
        let one = symbol.is_none() && os != Os::Windows || self.merged && group.is_none();
        let known = self.shared.iter().find(|it| one && it.0 == name);
        let id = match known {
            Some(known) => known.1,
            None => {
                let own = match group {
                    None if os == Os::Windows && !one => symbol.map(Group::Only),
                    group => group,
                };
                let name = match symbol {
                    Some(symbol) if os == Os::Linux && !one && !named => {
                        format!("{name}.{}", self.object.symbols[symbol as usize].name)
                    }
                    _ => name.to_string(),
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
            self.shared.push((name.to_owned(), id));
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
        if let Some(symbol) = symbol {
            let symbol = &mut self.object.symbols[symbol as usize];
            symbol.place = Some((id, start));
            symbol.size = size;
        }
        (id, start)
    }
}
