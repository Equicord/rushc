use super::{coff, elf, macho};

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Arch {
    X64,
    Arm64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[allow(clippy::enum_variant_names)]
pub enum Os {
    Windows,
    Linux,
    MacOs,
}

pub type SectionId = u32;
pub type SymbolId = u32;

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Object {
    pub arch: Arch,
    pub os: Os,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum SectionKind {
    Code,
    ReadOnly,
    ReadOnlyWithRelocs,
    Data,
    Zeroed,
    ThreadData,
    ThreadZeroed,
    Unwind,
    Debug,
    LinkerInfo,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Section {
    pub name: String,
    pub kind: SectionKind,
    pub align: u32,
    pub data: Vec<u8>,
    pub zeroed: u64,
    pub relocs: Vec<Reloc>,
    pub group: Option<Group>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Group {
    Any(SymbolId),
    Only(SymbolId),
    With(SectionId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Linkage {
    Local,
    Hidden,
    Global,
    Weak,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum SymbolKind {
    Function,
    Data,
    Thread,
}

#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub struct Symbol {
    pub name: String,
    pub place: Option<(SectionId, u64)>,
    pub size: u64,
    pub linkage: Linkage,
    pub kind: SymbolKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Reloc {
    pub at: u64,
    pub kind: RelocKind,
    pub symbol: SymbolId,
    pub addend: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum RelocKind {
    Absolute64,
    Absolute32,
    Image32,
    Section16,
    SectionOffset32,
    Relative32,
    Relative64,
    Call32,
    GotLoad32,
    ThreadOffset32,
    ThreadGot32,
    ThreadGeneral32,
    Branch26,
    Branch19,
    Branch14,
    Page21,
    PageOffset12,
    GotPage21,
    GotPageOffset12,
    ThreadPage21,
    ThreadPageOffset12,
    ThreadOffsetHigh12,
    ThreadOffsetLow12,
}

pub fn write(object: &Object) -> Result<Vec<u8>, String> {
    for section in &object.sections {
        if !section.align.is_power_of_two() {
            return Err(format!(
                "section {} has alignment {}, which is not a power of two",
                section.name, section.align
            ));
        }
        if section.is_zeroed() && !(section.data.is_empty() && section.relocs.is_empty()) {
            return Err(format!("zeroed section {} has contents", section.name));
        }
        for reloc in &section.relocs {
            let width = match reloc.kind {
                RelocKind::Absolute64 | RelocKind::Relative64 => 8,
                RelocKind::Section16 => 2,
                _ => 4,
            };
            if reloc.at + width > section.data.len() as u64 {
                return Err(format!(
                    "{:?} relocation at {} is outside section {}",
                    reloc.kind, reloc.at, section.name
                ));
            }
        }
    }
    for symbol in &object.symbols {
        if symbol.linkage == Linkage::Local && symbol.place.is_none() {
            return Err(format!("local symbol {} is not defined", symbol.name));
        }
    }
    match object.os {
        Os::Windows => coff::write(object),
        Os::Linux => elf::write(object),
        Os::MacOs => macho::write(object),
    }
}

impl Object {
    pub fn root(&self, mut id: SectionId) -> Result<SectionId, String> {
        for _ in 0..self.sections.len() {
            match self.sections[id as usize].group {
                Some(Group::With(parent)) => id = parent,
                _ => return Ok(id),
            }
        }
        Err(format!(
            "section {} is grouped with itself",
            self.sections[id as usize].name
        ))
    }

    pub fn unsupported(&self, reloc: &Reloc) -> String {
        format!(
            "{:?} relocation with addend {} against {} cannot be written for {:?} {:?}",
            reloc.kind, reloc.addend, self.symbols[reloc.symbol as usize].name, self.os, self.arch
        )
    }
}

impl Section {
    pub fn size(&self) -> u64 {
        self.data.len() as u64 + self.zeroed
    }

    pub fn is_zeroed(&self) -> bool {
        matches!(self.kind, SectionKind::Zeroed | SectionKind::ThreadZeroed)
    }
}

pub enum Immediate {
    Add,
    Access { shift: u32 },
}

impl Immediate {
    pub fn of(instruction: u32) -> Option<Self> {
        if instruction & 0x1f80_0000 == 0x1100_0000 {
            Some(Self::Add)
        } else if instruction & 0x3b00_0000 == 0x3900_0000 {
            let whole_vector = instruction & 0xc480_0000 == 0x0480_0000;
            Some(Self::Access {
                shift: if whole_vector { 4 } else { instruction >> 30 },
            })
        } else {
            None
        }
    }
}

pub fn add_string(strings: &mut Vec<u8>, text: &str) -> u32 {
    let offset = strings.len() as u32;
    strings.extend_from_slice(text.as_bytes());
    strings.push(0);
    offset
}

pub fn read32(data: &[u8], at: u64) -> u32 {
    let at = at as usize;
    u32::from_le_bytes(data[at..at + 4].try_into().unwrap())
}

pub fn put16(out: &mut Vec<u8>, values: &[u16]) {
    for value in values {
        out.extend_from_slice(&value.to_le_bytes());
    }
}

pub fn put32(out: &mut Vec<u8>, values: &[u32]) {
    for value in values {
        out.extend_from_slice(&value.to_le_bytes());
    }
}

pub fn put64(out: &mut Vec<u8>, values: &[u64]) {
    for value in values {
        out.extend_from_slice(&value.to_le_bytes());
    }
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use std::path::{Path, PathBuf};
    use std::process::Command;

    pub type Part<'a> = (&'a [u8], Option<(u64, RelocKind, &'a str, i64)>);

    pub type Instruction<'a> = (u32, Option<(RelocKind, &'a str, i64)>);

    pub struct Builder(pub Object);

    impl Builder {
        pub fn new(os: Os, arch: Arch) -> Self {
            Self(Object {
                arch,
                os,
                sections: Vec::new(),
                symbols: Vec::new(),
            })
        }

        pub fn symbol(&mut self, name: &str) -> SymbolId {
            let known = self.0.symbols.iter().position(|it| it.name == name);
            known.unwrap_or_else(|| {
                self.0.symbols.push(Symbol {
                    name: name.to_string(),
                    place: None,
                    size: 0,
                    linkage: Linkage::Global,
                    kind: SymbolKind::Data,
                });
                self.0.symbols.len() - 1
            }) as SymbolId
        }

        pub fn section(&mut self, name: &str, kind: SectionKind, parts: &[Part]) -> SectionId {
            let mut data = Vec::new();
            let mut relocs = Vec::new();
            for (bytes, reloc) in parts {
                if let Some((at, kind, symbol, addend)) = *reloc {
                    relocs.push(Reloc {
                        at: data.len() as u64 + at,
                        kind,
                        symbol: self.symbol(symbol),
                        addend,
                    });
                }
                data.extend_from_slice(bytes);
            }
            self.0.sections.push(Section {
                name: name.to_string(),
                kind,
                align: 16,
                data,
                zeroed: 0,
                relocs,
                group: None,
            });
            self.0.sections.len() as SectionId - 1
        }

        pub fn define(
            &mut self,
            name: &str,
            place: (SectionId, u64),
            linkage: Linkage,
            kind: SymbolKind,
        ) -> SymbolId {
            let id = self.symbol(name);
            let symbol = &mut self.0.symbols[id as usize];
            symbol.place = Some(place);
            symbol.linkage = linkage;
            symbol.kind = kind;
            symbol.size = self.0.sections[place.0 as usize].size() - place.1;
            id
        }

        pub fn function(
            &mut self,
            section: &str,
            name: &str,
            linkage: Linkage,
            parts: &[Part],
        ) -> SectionId {
            let id = self.section(section, SectionKind::Code, parts);
            self.define(name, (id, 0), linkage, SymbolKind::Function);
            id
        }

        pub fn arm64(&mut self, section: &str, name: &str, code: &[Instruction]) -> SectionId {
            let words: Vec<_> = code.iter().map(|(word, _)| word.to_le_bytes()).collect();
            let parts = words.iter().zip(code).map(|(word, (_, reloc))| {
                let reloc = reloc.map(|(kind, symbol, addend)| (0, kind, symbol, addend));
                (&word[..], reloc)
            });
            let parts: Vec<Part> = parts.collect();
            self.function(section, name, Linkage::Global, &parts)
        }

        pub fn group(&mut self, section: SectionId, group: Group) {
            self.0.sections[section as usize].group = Some(group);
        }
    }

    pub fn one_reloc(os: Os, arch: Arch, bytes: &[u8], reloc: (u64, RelocKind, i64)) -> Object {
        let (at, kind, addend) = reloc;
        let mut builder = Builder::new(os, arch);
        let name = if os == Os::MacOs {
            "__TEXT,__text"
        } else {
            ".text"
        };
        let part = (bytes, Some((at, kind, "target", addend)));
        builder.function(name, "place", Linkage::Global, &[part]);
        builder.0
    }

    pub fn many_functions(
        os: Os,
        names: [&str; 2],
        main: &str,
        before: &[Part],
        after: &[Part],
    ) -> Object {
        const COUNT: u32 = 70_000;
        let [code, table] = names;
        let mut builder = Builder::new(os, Arch::X64);
        builder.0.symbols.reserve(COUNT as usize);
        let mut relocs = Vec::new();
        for number in 0..COUNT {
            let mut data = vec![0xb8];
            data.extend_from_slice(&number.to_le_bytes());
            data.push(0xc3);
            builder.0.sections.push(Section {
                name: code.to_string(),
                kind: SectionKind::Code,
                align: 16,
                data,
                zeroed: 0,
                relocs: Vec::new(),
                group: Some(Group::Any(number)),
            });
            builder.0.symbols.push(Symbol {
                name: format!("function_number_{number}"),
                place: Some((number, 0)),
                size: 6,
                linkage: Linkage::Global,
                kind: SymbolKind::Function,
            });
            relocs.push(Reloc {
                at: 8 * u64::from(number),
                kind: RelocKind::Absolute64,
                symbol: number,
                addend: 0,
            });
        }
        let data = vec![0; 8 * COUNT as usize];
        let section = builder.section(table, SectionKind::ReadOnlyWithRelocs, &[(&data, None)]);
        builder.0.sections[section as usize].relocs = relocs;
        builder.define("table", (section, 0), Linkage::Local, SymbolKind::Data);
        let last = 8 * i64::from(COUNT - 1) - 4;
        let load: Part = (
            b"\x48\x8b\x05\0\0\0\0\xff\xd0",
            Some((3, RelocKind::Relative32, "table", last)),
        );
        let parts = [before, &[load], after].concat();
        builder.function(code, main, Linkage::Global, &parts);
        builder.0
    }

    pub fn save(name: &str, object: &Object) -> PathBuf {
        let folder = std::env::var_os("RUSHC_OBJECTS").unwrap();
        let path = Path::new(&folder).join(name);
        std::fs::write(&path, write(object).unwrap()).unwrap();
        path
    }

    pub fn llvm_tool(name: &str) -> Command {
        let folder = std::env::var_os("RUSHC_LLVM_TOOLS").unwrap();
        Command::new(Path::new(&folder).join(name))
    }

    pub fn run(command: &mut Command) -> String {
        let output = command.output().unwrap();
        assert!(
            output.status.success(),
            "{command:?}\n{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    }

    #[test]
    fn rejects_objects_no_format_can_hold() {
        for os in [Os::Windows, Os::Linux, Os::MacOs] {
            let mut builder = Builder::new(os, Arch::X64);
            let section = builder.section("a,b", SectionKind::Data, &[(&[0; 4], None)]);
            builder.group(section, Group::With(section));
            assert_eq!(
                write(&builder.0).unwrap_err(),
                "section a,b is grouped with itself"
            );
            builder.0.sections[0].align = 3;
            assert_eq!(
                write(&builder.0).unwrap_err(),
                "section a,b has alignment 3, which is not a power of two"
            );
            let object = one_reloc(os, Arch::X64, &[0; 4], (2, RelocKind::Relative32, 0));
            assert!(write(&object).unwrap_err().contains("is outside section"));
        }
    }
}
