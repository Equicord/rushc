use super::object::{
    Arch, Group, Immediate, Linkage, Object, Reloc, RelocKind, Section, SectionKind, Symbol,
    SymbolKind, add_string, put16, put32, read32,
};
use std::collections::HashMap;

const MAX_SMALL_SECTIONS: usize = 0xfeff;
const BIG_OBJECT_ID: [u8; 16] = [
    0xc7, 0xa1, 0xba, 0xd1, 0xee, 0xba, 0xa9, 0x4b, 0xaf, 0x20, 0xfa, 0xf6, 0x6a, 0xa4, 0xdc, 0xb8,
];
const COMDAT: u32 = 0x1000;
const MANY_RELOCS: u32 = 0x0100_0000;
const NO_DUPLICATES: u16 = 1;
const PICK_ANY: u16 = 2;
const ASSOCIATIVE: u16 = 5;
const EXTERNAL: u8 = 2;
const STATIC: u8 = 3;
const WEAK_EXTERNAL: u8 = 105;
const SEARCH_ALIAS: u32 = 3;
const ABSOLUTE: u32 = u32::MAX;
const UNASSIGNED: u32 = u32::MAX;
const BASE64: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

struct SymbolTable {
    bytes: Vec<u8>,
    strings: Vec<u8>,
    count: u32,
    big: bool,
}

pub fn write(object: &Object) -> Result<Vec<u8>, String> {
    let big = object.sections.len() > MAX_SMALL_SECTIONS;
    let symbol_size = if big { 20 } else { 18 };
    let mut table = SymbolTable {
        bytes: Vec::with_capacity(
            symbol_size * (2 * object.sections.len() + object.symbols.len() * 5 / 4),
        ),
        strings: vec![0; 4],
        count: 0,
        big,
    };
    let names = object.symbols.iter().map(|symbol| symbol.name.len() + 1);
    table.strings.reserve(names.sum());

    let mut groups: Vec<Option<(u32, u16)>> = Vec::with_capacity(object.sections.len());
    for section in &object.sections {
        groups.push(match section.group {
            Some(Group::Any(leader)) => Some((leader, PICK_ANY)),
            Some(Group::Only(leader)) => Some((leader, NO_DUPLICATES)),
            _ => None,
        });
    }
    for (id, symbol) in object.symbols.iter().enumerate() {
        let Some((section, _)) = symbol.place.filter(|_| symbol.linkage == Linkage::Weak) else {
            continue;
        };
        let group = &mut groups[section as usize];
        let ungrouped = object.sections[section as usize].group.is_none() && group.is_none();
        if ungrouped || group.is_some_and(|(leader, _)| leader as usize == id) {
            *group = Some((id as u32, PICK_ANY));
        }
    }

    let mut long_names = HashMap::new();
    let mut names = Vec::with_capacity(object.sections.len());
    let mut comdats = vec![false; object.sections.len()];
    let mut indexes = vec![UNASSIGNED; object.symbols.len()];
    for (id, section) in object.sections.iter().enumerate() {
        let name = if section.name.len() > 8 {
            let offset = *long_names
                .entry(section.name.as_str())
                .or_insert_with(|| add_string(&mut table.strings, &section.name));
            Name::Long(offset)
        } else {
            Name::Short(padded(&section.name))
        };
        names.push(name);
        let group = groups[object.root(id as u32)? as usize];
        let Some((leader, selection)) = group else {
            continue;
        };
        comdats[id] = true;
        let symbol = &object.symbols[leader as usize];
        let main = match symbol.place {
            Some((main, _)) if groups[main as usize] == group => main,
            _ => {
                return Err(format!(
                    "section {} is grouped under {}, which is not defined in that group",
                    section.name, symbol.name
                ));
            }
        };
        let (selection, associated) = if main as usize == id {
            (selection, 0)
        } else {
            (ASSOCIATIVE, main + 1)
        };
        table.put(name, 0, id as u32 + 1, 0, STATIC, 1);
        let relocs = section.relocs.len().min(0xffff) as u32;
        put32(&mut table.bytes, &[section.size() as u32, relocs, 0]);
        put16(
            &mut table.bytes,
            &[associated as u16, selection, (associated >> 16) as u16],
        );
        table.finish_auxiliary();
        if main as usize == id {
            indexes[leader as usize] = table.add(symbol);
        }
    }
    for (symbol, index) in object.symbols.iter().zip(&mut indexes) {
        if *index == UNASSIGNED {
            *index = table.add(symbol);
        }
    }

    let headers = if big { 56 } else { 20 } + 40 * object.sections.len() as u64;
    let contents = object
        .sections
        .iter()
        .map(|section| file_size(section) + 10 * reloc_records(section));
    let symbols_at = headers + contents.sum::<u64>();
    let total = symbols_at + (table.bytes.len() + table.strings.len()) as u64;
    if total > u64::from(u32::MAX) {
        return Err("the object file would be larger than 4 GiB".to_string());
    }
    let mut out = Vec::with_capacity(total as usize);
    let machine = match object.arch {
        Arch::X64 => 0x8664,
        Arch::Arm64 => 0xaa64,
    };
    let sections = object.sections.len() as u32;
    if big {
        put16(&mut out, &[0, 0xffff, 2, machine]);
        put32(&mut out, &[0]);
        out.extend_from_slice(&BIG_OBJECT_ID);
        put32(
            &mut out,
            &[0, 0, 0, 0, sections, symbols_at as u32, table.count],
        );
    } else {
        put16(&mut out, &[machine, sections as u16]);
        put32(&mut out, &[0, symbols_at as u32, table.count, 0]);
    }

    let mut data_at = headers;
    for (id, section) in object.sections.iter().enumerate() {
        out.extend_from_slice(&match names[id] {
            Name::Short(name) => name,
            Name::Long(offset) => section_reference(offset),
        });
        let size = file_size(section);
        let records = reloc_records(section);
        let relocs_at = data_at + size;
        if section.align > 8192 {
            return Err(format!(
                "section {} needs alignment {}, but Windows object files allow at most 8192",
                section.name, section.align
            ));
        }
        let kind = match section.kind {
            SectionKind::Code => 0x6000_0020,
            SectionKind::ReadOnly | SectionKind::ReadOnlyWithRelocs | SectionKind::Unwind => {
                0x4000_0040
            }
            SectionKind::Data | SectionKind::ThreadData | SectionKind::ThreadZeroed => 0xc000_0040,
            SectionKind::Zeroed => 0xc000_0080,
            SectionKind::Debug => 0x4200_0040,
            SectionKind::LinkerInfo => 0x0000_0a00,
        };
        let mut flags = kind | (section.align.trailing_zeros() + 1) << 20;
        if comdats[id] {
            flags |= COMDAT;
        }
        if records > 0xffff {
            flags |= MANY_RELOCS;
        }
        put32(
            &mut out,
            &[
                0,
                0,
                section.size() as u32,
                if size == 0 { 0 } else { data_at as u32 },
                if records == 0 { 0 } else { relocs_at as u32 },
                0,
                records.min(0xffff) as u32,
                flags,
            ],
        );
        data_at = relocs_at + 10 * records;
    }

    for section in &object.sections {
        let start = out.len();
        out.extend_from_slice(&section.data);
        out.resize(start + file_size(section) as usize, 0);
        let records = reloc_records(section);
        if records > 0xffff {
            put32(&mut out, &[records as u32, 0]);
            put16(&mut out, &[0]);
        }
        for reloc in &section.relocs {
            let field = &mut out[start + reloc.at as usize..];
            let kind = match object.arch {
                Arch::X64 => relocate_x64(field, reloc),
                Arch::Arm64 => relocate_arm64(field, reloc),
            }
            .ok_or_else(|| object.unsupported(reloc))?;
            put32(&mut out, &[reloc.at as u32, indexes[reloc.symbol as usize]]);
            put16(&mut out, &[kind]);
        }
    }

    out.extend_from_slice(&table.bytes);
    put32(&mut out, &[table.strings.len() as u32]);
    out.extend_from_slice(&table.strings[4..]);
    Ok(out)
}

#[derive(Clone, Copy)]
enum Name {
    Short([u8; 8]),
    Long(u32),
}

impl SymbolTable {
    fn name(&mut self, name: &str) -> Name {
        if name.len() > 8 {
            Name::Long(add_string(&mut self.strings, name))
        } else {
            Name::Short(padded(name))
        }
    }

    fn put(&mut self, name: Name, value: u32, section: u32, kind: u16, class: u8, auxiliary: u8) {
        match name {
            Name::Short(name) => self.bytes.extend_from_slice(&name),
            Name::Long(offset) => put32(&mut self.bytes, &[0, offset]),
        }
        put32(&mut self.bytes, &[value]);
        if self.big {
            put32(&mut self.bytes, &[section]);
        } else {
            put16(&mut self.bytes, &[section as u16]);
        }
        put16(&mut self.bytes, &[kind]);
        self.bytes.extend_from_slice(&[class, auxiliary]);
        self.count += 1;
    }

    fn add(&mut self, symbol: &Symbol) -> u32 {
        let first = self.count;
        let kind = match symbol.kind {
            SymbolKind::Function => 0x20,
            SymbolKind::Data | SymbolKind::Thread => 0,
        };
        let name = self.name(&symbol.name);
        let place = symbol
            .place
            .map(|(section, offset)| (section + 1, offset as u32));
        if symbol.linkage == Linkage::Weak {
            let default = self.name(&format!(".weak.{}.default", symbol.name));
            let (section, offset) = place.unwrap_or((ABSOLUTE, 0));
            self.put(default, offset, section, kind, EXTERNAL, 0);
            self.put(name, 0, 0, kind, WEAK_EXTERNAL, 1);
            put32(&mut self.bytes, &[first, SEARCH_ALIAS, 0, 0]);
            put16(&mut self.bytes, &[0]);
            self.finish_auxiliary();
            return first + 1;
        }
        let (section, offset) = place.unwrap_or_default();
        let class = match symbol.linkage {
            Linkage::Local => STATIC,
            _ => EXTERNAL,
        };
        self.put(name, offset, section, kind, class, 0);
        first
    }

    fn finish_auxiliary(&mut self) {
        if self.big {
            put16(&mut self.bytes, &[0]);
        }
        self.count += 1;
    }
}

fn padded(name: &str) -> [u8; 8] {
    let mut bytes = [0; 8];
    bytes[..name.len()].copy_from_slice(name.as_bytes());
    bytes
}

fn section_reference(mut offset: u32) -> [u8; 8] {
    if offset <= 9_999_999 {
        return padded(&format!("/{offset}"));
    }
    let mut encoded = *b"//AAAAAA";
    for digit in encoded[2..].iter_mut().rev() {
        *digit = BASE64[(offset % 64) as usize];
        offset /= 64;
    }
    encoded
}

fn file_size(section: &Section) -> u64 {
    match section.kind {
        SectionKind::Zeroed => 0,
        _ => section.size(),
    }
}

fn reloc_records(section: &Section) -> u64 {
    let count = section.relocs.len() as u64;
    if count < 0xffff { count } else { count + 1 }
}

fn relocate_x64(field: &mut [u8], reloc: &Reloc) -> Option<u16> {
    let addend = reloc.addend;
    let (kind, value) = match reloc.kind {
        RelocKind::Absolute64 => {
            field[..8].copy_from_slice(&addend.to_le_bytes());
            return Some(1);
        }
        RelocKind::Section16 if addend == 0 => {
            field[..2].fill(0);
            return Some(10);
        }
        RelocKind::Absolute32 => (2, addend),
        RelocKind::Image32 => (3, addend),
        RelocKind::Relative32 | RelocKind::Call32 => match addend {
            -9..=-5 => (-addend as u16, 0),
            _ => (4, addend + 4),
        },
        RelocKind::SectionOffset32 | RelocKind::ThreadOffset32 => (11, addend),
        _ => return None,
    };
    field[..4].copy_from_slice(&i32::try_from(value).ok()?.to_le_bytes());
    Some(kind)
}

fn relocate_arm64(field: &mut [u8], reloc: &Reloc) -> Option<u16> {
    let addend = reloc.addend;
    let (kind, value) = match reloc.kind {
        RelocKind::Absolute64 => {
            field[..8].copy_from_slice(&addend.to_le_bytes());
            return Some(14);
        }
        RelocKind::Section16 if addend == 0 => {
            field[..2].fill(0);
            return Some(13);
        }
        RelocKind::Branch26 if addend == 0 => return Some(3),
        RelocKind::Branch19 if addend == 0 => return Some(15),
        RelocKind::Branch14 if addend == 0 => return Some(16),
        RelocKind::Absolute32 => (1, i32::try_from(addend).ok()? as u32),
        RelocKind::Image32 => (2, i32::try_from(addend).ok()? as u32),
        RelocKind::Relative32 => (17, i32::try_from(addend + 4).ok()? as u32),
        RelocKind::SectionOffset32 | RelocKind::ThreadOffset32 => {
            (8, i32::try_from(addend).ok()? as u32)
        }
        RelocKind::Page21 if (-0x10_0000..0x10_0000).contains(&addend) => {
            let addend = addend as u32;
            let immediate = (addend & 3) << 29 | (addend >> 2 & 0x7_ffff) << 5;
            (4, read32(field, 0) & 0x9f00_001f | immediate)
        }
        RelocKind::PageOffset12 => {
            let instruction = read32(field, 0);
            let (kind, shift) = match Immediate::of(instruction)? {
                Immediate::Add => (6, 0),
                Immediate::Access { shift } => (7, shift),
            };
            let low = addend as u32 & 0xfff;
            if !low.is_multiple_of(1 << shift) {
                return None;
            }
            (kind, instruction & 0xffc0_03ff | (low >> shift) << 10)
        }
        RelocKind::ThreadOffsetHigh12 if addend == 0 => return Some(10),
        RelocKind::ThreadOffsetLow12 if addend == 0 => {
            return Some(match Immediate::of(read32(field, 0))? {
                Immediate::Add => 9,
                Immediate::Access { .. } => 11,
            });
        }
        _ => return None,
    };
    field[..4].copy_from_slice(&value.to_le_bytes());
    Some(kind)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::object::tests::{
        Builder, Part, llvm_tool, many_functions, one_reloc, run, save,
    };
    use crate::compiler::object::{Os, RelocKind::*, read32, write};
    use std::process::Command;

    fn half(data: &[u8], at: usize) -> u16 {
        u16::from_le_bytes([data[at], data[at + 1]])
    }

    fn encode(arch: Arch, bytes: &[u8], reloc: (u64, RelocKind, i64)) -> Option<(u16, u32)> {
        let out = write(&one_reloc(Os::Windows, arch, bytes, reloc)).ok()?;
        let data = read32(&out, 40);
        let relocs = read32(&out, 44) as usize;
        Some((
            half(&out, relocs + 8),
            read32(&out, u64::from(data) + reloc.0),
        ))
    }

    #[test]
    fn converts_x64_addends() {
        let code = [0; 16];
        let encode = |kind, addend| encode(Arch::X64, &code, (4, kind, addend));
        assert_eq!(encode(Absolute64, 7), Some((1, 7)));
        assert_eq!(encode(Absolute32, 7), Some((2, 7)));
        assert_eq!(encode(Image32, 7), Some((3, 7)));
        assert_eq!(encode(Relative32, -4), Some((4, 0)));
        assert_eq!(encode(Call32, -4), Some((4, 0)));
        assert_eq!(encode(Relative32, 12), Some((4, 16)));
        assert_eq!(encode(Relative32, -5), Some((5, 0)));
        assert_eq!(encode(Relative32, -9), Some((9, 0)));
        assert_eq!(encode(Relative32, -10), Some((4, -6i32 as u32)));
        assert_eq!(encode(Section16, 0), Some((10, 0)));
        assert_eq!(encode(SectionOffset32, 8), Some((11, 8)));
        assert_eq!(encode(ThreadOffset32, 8), Some((11, 8)));
        assert_eq!(encode(Relative32, 1 << 40), None);
        for kind in [Relative64, GotLoad32, ThreadGot32, Branch26, Page21] {
            assert_eq!(encode(kind, 0), None);
        }
    }

    #[test]
    fn stores_arm64_addends_in_the_instruction() {
        let encode = |instruction: u32, kind, addend| {
            encode(Arch::Arm64, &instruction.to_le_bytes(), (0, kind, addend))
        };
        assert_eq!(encode(0x9400_0000, Branch26, 0), Some((3, 0x9400_0000)));
        assert_eq!(encode(0x9400_0000, Branch26, 4), None);
        assert_eq!(encode(0x9000_0008, Page21, 5), Some((4, 0xb000_0028)));
        assert_eq!(encode(0x9000_0008, Page21, 1 << 20), None);
        assert_eq!(encode(0x9100_0108, PageOffset12, 5), Some((6, 0x9100_1508)));
        assert_eq!(encode(0xb940_0109, PageOffset12, 4), Some((7, 0xb940_0509)));
        assert_eq!(
            encode(0x3dc0_0100, PageOffset12, 16),
            Some((7, 0x3dc0_0500))
        );
        assert_eq!(encode(0xb940_0109, PageOffset12, 2), None);
        assert_eq!(
            encode(0x9140_0108, ThreadOffsetHigh12, 0),
            Some((10, 0x9140_0108))
        );
        assert_eq!(
            encode(0x9100_0108, ThreadOffsetLow12, 0),
            Some((9, 0x9100_0108))
        );
        assert_eq!(
            encode(0xb940_0109, ThreadOffsetLow12, 0),
            Some((11, 0xb940_0109))
        );
        assert_eq!(encode(0, Relative32, 0), Some((17, 4)));
    }

    #[test]
    fn puts_the_leader_after_its_section_symbol() {
        let mut builder = Builder::new(Os::Windows, Arch::X64);
        let code = builder.section(".text", SectionKind::Code, &[(b"\xc3\xc3", None)]);
        let function = SymbolKind::Function;
        builder.define("inside", (code, 1), Linkage::Local, function);
        let leader = builder.define("leader", (code, 0), Linkage::Global, function);
        let unwind = builder.section(".pdata", SectionKind::Unwind, &[(&[0; 12], None)]);
        builder.group(code, Group::Any(leader));
        builder.group(unwind, Group::With(code));
        let out = write(&builder.0).unwrap();
        let symbols = &out[read32(&out, 8) as usize..];
        let record = |id: usize| &symbols[18 * id..][..18];
        assert_eq!(read32(&out, 12), 6);
        assert_eq!(&record(0)[..8], b".text\0\0\0");
        assert_eq!(half(record(1), 14), PICK_ANY);
        assert_eq!(&record(2)[..8], b"leader\0\0");
        assert_eq!(&record(3)[..8], b".pdata\0\0");
        assert_eq!((half(record(4), 12), half(record(4), 14)), (1, ASSOCIATIVE));
        assert_eq!(&record(5)[..8], b"inside\0\0");
    }

    #[test]
    fn encodes_long_section_names() {
        assert_eq!(&section_reference(4), b"/4\0\0\0\0\0\0");
        assert_eq!(&section_reference(9_999_999), b"/9999999");
        assert_eq!(&section_reference(10_000_000), b"//AAmJaA");
    }

    #[test]
    fn switches_format_for_many_sections_and_relocs() {
        let object = many_functions(Os::Windows, [".text", ".rdata"], "main", &[], &[]);
        let out = write(&object).unwrap();
        assert_eq!(read32(&out, 0), 0xffff_0000);
        assert_eq!(read32(&out, 44), 70_002);
        let table = 56 + 40 * 70_000;
        assert_eq!(half(&out, table + 32), 0xffff);
        assert_ne!(read32(&out, table as u64 + 36) & MANY_RELOCS, 0);
        let relocs = u64::from(read32(&out, table as u64 + 24));
        assert_eq!(read32(&out, relocs), 70_001);
    }

    fn sample_x64() -> [Object; 2] {
        let mut main = Builder::new(Os::Windows, Arch::X64);
        let global = Linkage::Global;
        let local = Linkage::Local;
        let data = SymbolKind::Data;
        let add_result: Part = (b"\x01\xc3", None);
        main.function(
            ".text",
            "main",
            global,
            &[
                (b"\x53\x48\x83\xec\x20", None),
                (b"\x48\x8d\x0d\0\0\0\0", Some((3, Relative32, "text", -4))),
                (
                    b"\xff\x15\0\0\0\0",
                    Some((2, Relative32, "__imp_lstrlenA", -4)),
                ),
                (b"\x89\xc3", None),
                (b"\xe8\0\0\0\0", Some((1, Call32, "shared_helper", -4))),
                add_result,
                (b"\x80\x3d\0\0\0\0\x03", Some((2, Relative32, "three", -5))),
                (b"\x0f\x94\xc0\x0f\xb6\xc0\xc1\xe0\x04", None),
                add_result,
                (
                    b"\xc7\x05\0\0\0\0\x20\0\0\0",
                    Some((2, Relative32, "zero", -8)),
                ),
                (b"\x03\x1d\0\0\0\0", Some((2, Relative32, "zero", -4))),
                (
                    b"\x48\x8b\x05\0\0\0\0",
                    Some((3, Relative32, "pointer", -4)),
                ),
                (b"\x03\x18", None),
                (b"\x8b\x05\0\0\0\0", Some((2, Relative32, "_tls_index", -4))),
                (b"\x65\x48\x8b\x0c\x25\x58\0\0\0\x48\x8b\x04\xc1", None),
                (b"\x03\x98\0\0\0\0", Some((2, ThreadOffset32, "thread", 0))),
                (b"\xe8\0\0\0\0", Some((1, Call32, "chosen_by_linker", -4))),
                add_result,
                (b"\x48\x8b\x05\0\0\0\0", Some((3, Relative32, "pointer", 4))),
                add_result,
                (b"\xe8\0\0\0\0", Some((1, Call32, "private", -4))),
                add_result,
                (b"\x8b\x05\0\0\0\0", Some((2, Relative32, "table", -4))),
                (
                    b"\x48\x8d\x0d\0\0\0\0",
                    Some((3, Relative32, "__ImageBase", -4)),
                ),
                (b"\x03\x1c\x01", None),
                (b"\x89\xd8\x48\x83\xc4\x20\x5b\xc3", None),
            ],
        );
        let section = main.section(".rdata", SectionKind::ReadOnly, &[(b"hello\0", None)]);
        main.define("text", (section, 0), local, data);
        let section = main.section(".data", SectionKind::Data, &[(&[9, 3], None)]);
        main.define("three", (section, 1), global, data);
        let section = main.section(".bss", SectionKind::Zeroed, &[]);
        main.0.sections[section as usize].zeroed = 64;
        main.define("zero", (section, 32), local, data);
        let section = main.section(
            ".rdata$with_long_name",
            SectionKind::ReadOnlyWithRelocs,
            &[
                (&[0; 8], Some((0, Absolute64, "numbers", 4))),
                (&[0; 8], Some((0, Absolute64, "missing_weak_symbol", 0))),
                (&[0; 4], Some((0, Image32, "numbers", 8))),
            ],
        );
        main.define("pointer", (section, 0), local, data);
        main.define("table", (section, 16), local, data);
        let numbers: Vec<u8> = [1u32, 64, 1024].map(u32::to_le_bytes).concat();
        let section = main.section(".rdata", SectionKind::ReadOnly, &[(&numbers, None)]);
        main.define("numbers", (section, 0), local, data);
        let bytes = [9, 0, 0, 0, 128, 0, 0, 0];
        let section = main.section(".tls$", SectionKind::ThreadData, &[(&bytes, None)]);
        main.define("thread", (section, 4), local, SymbolKind::Thread);
        main.function(
            ".text",
            "chosen_by_linker",
            Linkage::Weak,
            &[(b"\xb8\x01\0\0\0\xc3", None)],
        );
        main.function(
            ".text",
            "weak_in_both",
            Linkage::Weak,
            &[(b"\xb8\0\0\0\0\xc3", None)],
        );
        let missing = main.symbol("missing_weak_symbol");
        main.0.symbols[missing as usize].linkage = Linkage::Weak;
        let private = main.function(".text", "private", local, &[(b"\xb8\0\x02\0\0\xc3", None)]);
        let leader = main.symbol("private");
        main.group(private, Group::Only(leader));

        let mut other = Builder::new(Os::Windows, Arch::X64);
        other.function(
            ".text",
            "chosen_by_linker",
            global,
            &[(b"\xb8\0\x01\0\0\xc3", None)],
        );
        other.function(
            ".text",
            "weak_in_both",
            Linkage::Weak,
            &[(b"\xb8\0\0\0\0\xc3", None)],
        );
        let private = other.function(".text", "private", local, &[(b"\xcc", None)]);
        let leader = other.symbol("private");
        other.group(private, Group::Any(leader));
        for object in [&mut main, &mut other] {
            let code = object.function(
                ".text",
                "shared_helper",
                global,
                &[(b"\xb8\x07\0\0\0\xc3", None)],
            );
            let leader = object.symbol("shared_helper");
            object.group(code, Group::Any(leader));
            let info = object.section(".xdata", SectionKind::Unwind, &[(&[1, 0, 0, 0], None)]);
            object.define("unwind_info", (info, 0), local, data);
            object.group(info, Group::With(code));
            let unwind = object.section(
                ".pdata",
                SectionKind::Unwind,
                &[
                    (&[0; 4], Some((0, Image32, "shared_helper", 0))),
                    (&[0; 4], Some((0, Image32, "shared_helper", 6))),
                    (&[0; 4], Some((0, Image32, "unwind_info", 0))),
                ],
            );
            object.0.sections[unwind as usize].align = 4;
            object.group(unwind, Group::With(info));
        }
        [main.0, other.0]
    }

    fn sample_arm64() -> Object {
        let mut main = Builder::new(Os::Windows, Arch::Arm64);
        let global = Linkage::Global;
        let data = SymbolKind::Data;
        main.arm64(
            ".text",
            "main",
            &[
                (0xa9be_7bfd, None),
                (0x9000_0000, Some((Page21, "numbers", 0x1234))),
                (0x9100_0000, Some((PageOffset12, "numbers", 0x1234))),
                (0x9400_0000, Some((Branch26, "helper", 0))),
                (0x9000_0008, Some((Page21, "__imp_lstrlenA", 0))),
                (0xf940_0108, Some((PageOffset12, "__imp_lstrlenA", 0))),
                (0xd63f_0100, None),
                (0x9000_0008, Some((Page21, "numbers", 0x1010))),
                (0x3940_0109, Some((PageOffset12, "numbers", 0x1011))),
                (0x7940_0109, Some((PageOffset12, "numbers", 0x1012))),
                (0xb940_0109, Some((PageOffset12, "numbers", 0x1014))),
                (0xf940_0109, Some((PageOffset12, "numbers", 0x1018))),
                (0x3dc0_0100, Some((PageOffset12, "numbers", 0x1020))),
                (0x9140_0108, Some((ThreadOffsetHigh12, "thread", 0))),
                (0x9100_0108, Some((ThreadOffsetLow12, "thread", 0))),
                (0xb940_0109, Some((ThreadOffsetLow12, "thread", 0))),
                (0x3400_0009, Some((Branch19, "helper", 0))),
                (0x3600_0009, Some((Branch14, "helper", 0))),
                (0xa8c2_7bfd, None),
                (0xd65f_03c0, None),
            ],
        );
        let section = main.arm64(".text", "helper", &[(0xd65f_03c0, None)]);
        let leader = main.symbol("helper");
        main.group(section, Group::Any(leader));
        let section = main.section(
            ".rdata",
            SectionKind::ReadOnlyWithRelocs,
            &[
                (&[0; 8], Some((0, Absolute64, "numbers", 4))),
                (&[0; 4], Some((0, Image32, "numbers", 8))),
                (&[0; 4], Some((0, Relative32, "numbers", 12))),
                (&[0; 4], Some((0, SectionOffset32, "numbers", 16))),
                (&[0; 4], Some((0, Section16, "numbers", 0))),
            ],
        );
        main.define("table", (section, 0), global, data);
        let section = main.section(".data", SectionKind::Data, &[(&[7; 0x2000], None)]);
        main.define("numbers", (section, 0), global, data);
        let section = main.section(".tls$", SectionKind::ThreadData, &[(&[5; 0x1010], None)]);
        main.define("thread", (section, 0x1008), global, SymbolKind::Thread);
        main.0
    }

    #[test]
    #[ignore = "needs LIB, RUSHC_LINK, RUSHC_LLVM_TOOLS, RUSHC_ARM64_KERNEL32 and RUSHC_OBJECTS"]
    fn linked_programs_run() {
        let [main, other] = sample_x64();
        let small = [save("main.obj", &main), save("other.obj", &other)];
        let after: [Part; 1] = [(b"\x48\x83\xc4\x28\xc3", None)];
        let names = [".text$mn", ".rdata"];
        let before: [Part; 1] = [(b"\x48\x83\xec\x28", None)];
        let object = many_functions(Os::Windows, names, "main", &before, &after);
        let many = [save("many.obj", &object)];
        let microsoft = || Command::new(std::env::var_os("RUSHC_LINK").unwrap());
        for (objects, code) in [(&small[..], 2044), (&many[..], 69_999)] {
            for (name, mut linker) in [
                ("microsoft", microsoft()),
                ("lld", llvm_tool("gcc-ld/lld-link.exe")),
            ] {
                let program = objects[0].with_extension(format!("{name}.exe"));
                run(linker
                    .args(["/nologo", "/subsystem:console", "/opt:ref", "/debug"])
                    .args(["libcmt.lib", "kernel32.lib"])
                    .arg(format!("/out:{}", program.display()))
                    .args(objects));
                let status = Command::new(&program).status().unwrap();
                assert_eq!(status.code(), Some(code), "{name}");
            }
        }
        let arm64 = save("arm64.obj", &sample_arm64());
        for (name, mut linker) in [
            ("microsoft", microsoft()),
            ("lld", llvm_tool("gcc-ld/lld-link.exe")),
        ] {
            let import = std::env::var_os("RUSHC_ARM64_KERNEL32").unwrap();
            run(linker
                .args(["/nologo", "/machine:arm64", "/dll", "/noentry"])
                .args(["/nodefaultlib", "/export:main", "/export:table"])
                .args(["/export:numbers", "/debug:none"])
                .arg(format!("/out:{}", arm64.with_extension(name).display()))
                .arg(&arm64)
                .arg(import));
        }
    }
}
