use super::object::{
    Arch, Group, Immediate, Linkage, Object, Reloc, RelocKind, Section, SectionKind, SymbolKind,
    add_string, put16, put32, put64, read32,
};
use std::collections::HashMap;

const PROGBITS: u32 = 1;
const SYMTAB: u32 = 2;
const STRTAB: u32 = 3;
const RELA: u32 = 4;
const NOTE: u32 = 7;
const NOBITS: u32 = 8;
const INIT_ARRAY: u32 = 14;
const FINI_ARRAY: u32 = 15;
const PREINIT_ARRAY: u32 = 16;
const GROUP: u32 = 17;
const SYMTAB_SHNDX: u32 = 18;
const WRITE: u64 = 0x1;
const ALLOC: u64 = 0x2;
const EXECUTE: u64 = 0x4;
const INFO_LINK: u64 = 0x40;
const LINK_ORDER: u64 = 0x80;
const IN_GROUP: u64 = 0x200;
const TLS: u64 = 0x400;
const EXCLUDE: u64 = 0x8000_0000;
const RESERVED_SECTIONS: u32 = 0xff00;
const WIDE_INDEX: u16 = 0xffff;
const STACK_NOTE: &str = ".note.GNU-stack";
const MAPPING_SYMBOL: &str = "$x";
const NO_GROUP: u32 = u32::MAX;

struct Comdat {
    signature: u32,
    members: u32,
}

#[derive(Default)]
struct Header {
    name: u32,
    kind: u32,
    flags: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    entry: u64,
}

pub fn write(object: &Object) -> Result<Vec<u8>, String> {
    let mut comdats: Vec<Comdat> = Vec::new();
    let mut comdat_of_symbol = vec![NO_GROUP; object.symbols.len()];
    let mut comdat_of_section = vec![NO_GROUP; object.sections.len()];
    for (id, section) in object.sections.iter().enumerate() {
        let root = object.root(id as u32)?;
        if let Some(Group::Any(signature)) = object.sections[root as usize].group {
            let comdat = &mut comdat_of_symbol[signature as usize];
            if *comdat == NO_GROUP {
                *comdat = comdats.len() as u32;
                comdats.push(Comdat {
                    signature,
                    members: 0,
                });
            }
            comdats[*comdat as usize].members += if section.relocs.is_empty() { 1 } else { 2 };
            comdat_of_section[id] = *comdat;
        }
    }

    let first_section = comdats.len() as u32 + 1;
    let first_rela = first_section + object.sections.len() as u32;
    let relocated = object.sections.iter().filter(|it| !it.relocs.is_empty());
    let needs_stack_note = object.sections.iter().all(|it| it.name != STACK_NOTE);
    let symtab = first_rela + relocated.count() as u32 + u32::from(needs_stack_note);
    let wide = first_rela > RESERVED_SECTIONS;
    let strtab = symtab + 1 + u32::from(wide);

    let locals = object
        .symbols
        .iter()
        .filter(|it| it.linkage == Linkage::Local);
    let mapped =
        |section: &Section| object.arch == Arch::Arm64 && section.kind == SectionKind::Code;
    let mappings = object.sections.iter().filter(|it| mapped(it)).count() as u32;
    let first_mapping = 1 + locals.count() as u32;
    let first_global = first_mapping + mappings;
    let symbol_count = 1 + mappings + object.symbols.len() as u32;
    let mut next_local = 1;
    let mut next_global = first_global;
    let mut indexes = Vec::with_capacity(object.symbols.len());
    for symbol in &object.symbols {
        let next = if symbol.linkage == Linkage::Local {
            &mut next_local
        } else {
            &mut next_global
        };
        indexes.push(*next);
        *next += 1;
    }

    let names = object.symbols.iter().map(|it| it.name.len() + 1);
    let mut strings = Vec::with_capacity(names.sum::<usize>() + 4096);
    strings.push(0);
    let mut section_names = HashMap::new();
    for section in &object.sections {
        section_names
            .entry(section.name.as_str())
            .or_insert_with(|| {
                strings.extend_from_slice(b".rela");
                add_string(&mut strings, &section.name)
            });
    }

    let contents = object.sections.iter().map(|it| {
        let data = if it.is_zeroed() { 0 } else { it.size() };
        data as usize + it.align as usize + 24 * it.relocs.len()
    });
    let mut out = Vec::with_capacity(
        contents.sum::<usize>()
            + (24 + 4) * symbol_count as usize
            + 12 * object.sections.len()
            + 64 * (strtab as usize + 2)
            + strings.capacity(),
    );
    out.resize(64, 0);

    let mut data_offsets = Vec::with_capacity(object.sections.len());
    for section in &object.sections {
        if section.is_zeroed() {
            data_offsets.push(out.len() as u64);
        } else {
            out.resize(out.len().next_multiple_of(section.align as usize), 0);
            data_offsets.push(out.len() as u64);
            out.extend_from_slice(&section.data);
            out.resize(out.len() + section.zeroed as usize, 0);
        }
    }

    out.resize(out.len().next_multiple_of(8), 0);
    let relas_at = out.len() as u64;
    for section in &object.sections {
        for reloc in &section.relocs {
            let kind = match object.arch {
                Arch::X64 => kind_x64(&section.data, reloc),
                Arch::Arm64 => kind_arm64(&section.data, reloc),
            }
            .ok_or_else(|| object.unsupported(reloc))?;
            let symbol = u64::from(indexes[reloc.symbol as usize]);
            put64(
                &mut out,
                &[reloc.at, symbol << 32 | kind, reloc.addend as u64],
            );
        }
    }

    let symtab_at = out.len();
    let wide_at = symtab_at + 24 * symbol_count as usize;
    let wide_size = if wide { 4 * symbol_count as usize } else { 0 };
    out.resize(wide_at + wide_size, 0);
    let mut put_symbol = |index: u32, name: u32, info: [u8; 2], place: (u32, u64), size: u64| {
        let (section, value) = place;
        let index = index as usize;
        let entry = &mut out[symtab_at + 24 * index..][..24];
        entry[..4].copy_from_slice(&name.to_le_bytes());
        entry[4..6].copy_from_slice(&info);
        entry[6..8].copy_from_slice(&short_index(section).to_le_bytes());
        entry[8..16].copy_from_slice(&value.to_le_bytes());
        entry[16..].copy_from_slice(&size.to_le_bytes());
        if section >= RESERVED_SECTIONS {
            out[wide_at + 4 * index..][..4].copy_from_slice(&section.to_le_bytes());
        }
    };
    for (symbol, index) in object.symbols.iter().zip(&indexes) {
        let group = symbol
            .place
            .and_then(|(section, _)| object.sections[section as usize].group);
        let global = if matches!(group, Some(Group::Any(_))) {
            2
        } else {
            1
        };
        let (binding, visibility) = match symbol.linkage {
            Linkage::Local => (0, 0),
            Linkage::Hidden => (global, 2),
            Linkage::Global => (global, 0),
            Linkage::Weak => (2, 0),
        };
        let kind = match symbol.kind {
            SymbolKind::Thread => 6,
            _ if symbol.place.is_none() => 0,
            SymbolKind::Function => 2,
            SymbolKind::Data => 1,
        };
        let place = symbol.place.map_or((0, 0), |(section, offset)| {
            (first_section + section, offset)
        });
        let name = add_string(&mut strings, &symbol.name);
        let info = [binding << 4 | kind, visibility];
        put_symbol(*index, name, info, place, symbol.size);
    }
    let mapping_name = add_string(&mut strings, MAPPING_SYMBOL);
    let code = (first_section..).zip(&object.sections);
    let code = code.filter(|(_, section)| mapped(section));
    for (index, (section, _)) in (first_mapping..).zip(code) {
        put_symbol(index, mapping_name, [0, 0], (section, 0), 0);
    }

    let comdats_at = out.len() as u64;
    let mut cursors = Vec::with_capacity(comdats.len());
    for comdat in &comdats {
        let leader = &object.symbols[comdat.signature as usize];
        put32(&mut out, &[u32::from(leader.linkage != Linkage::Local)]);
        cursors.push(out.len());
        out.resize(out.len() + 4 * comdat.members as usize, 0);
    }
    let mut rela = first_rela;
    for (id, section) in object.sections.iter().enumerate() {
        let has_relocs = !section.relocs.is_empty();
        if comdat_of_section[id] != NO_GROUP {
            let cursor = &mut cursors[comdat_of_section[id] as usize];
            for member in &[first_section + id as u32, rela][..1 + usize::from(has_relocs)] {
                out[*cursor..*cursor + 4].copy_from_slice(&member.to_le_bytes());
                *cursor += 4;
            }
        }
        rela += u32::from(has_relocs);
    }

    let group_name = add_string(&mut strings, ".group");
    let stack_note_name = add_string(&mut strings, STACK_NOTE);
    let symtab_name = add_string(&mut strings, ".symtab");
    let wide_name = add_string(&mut strings, ".symtab_shndx");
    let strtab_name = add_string(&mut strings, ".strtab");
    if strings.len() > u32::MAX as usize {
        return Err("the symbol names take more than 4 GiB".to_string());
    }
    let strings_at = out.len() as u64;
    out.extend_from_slice(&strings);
    out.resize(out.len().next_multiple_of(8), 0);

    let headers_at = out.len() as u64;
    let section_count = strtab + 1;
    let many = section_count >= RESERVED_SECTIONS;
    Header {
        size: if many { u64::from(section_count) } else { 0 },
        link: if strtab >= RESERVED_SECTIONS {
            strtab
        } else {
            0
        },
        ..Header::default()
    }
    .put(&mut out);
    let mut offset = comdats_at;
    for comdat in &comdats {
        let size = 4 + 4 * u64::from(comdat.members);
        Header {
            name: group_name,
            kind: GROUP,
            offset,
            size,
            link: symtab,
            info: indexes[comdat.signature as usize],
            align: 4,
            entry: 4,
            ..Header::default()
        }
        .put(&mut out);
        offset += size;
    }
    for (id, section) in object.sections.iter().enumerate() {
        let name = section.name.as_str();
        let is = |family| {
            name.strip_prefix(family)
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        };
        let (kind, entry) = if section.is_zeroed() {
            (NOBITS, 0)
        } else if is(".init_array") {
            (INIT_ARRAY, 8)
        } else if is(".fini_array") {
            (FINI_ARRAY, 8)
        } else if is(".preinit_array") {
            (PREINIT_ARRAY, 8)
        } else if is(".note") && name != STACK_NOTE {
            (NOTE, 0)
        } else {
            (PROGBITS, 0)
        };
        let mut flags = match section.kind {
            SectionKind::Code => ALLOC | EXECUTE,
            SectionKind::ReadOnly | SectionKind::Unwind => ALLOC,
            SectionKind::ReadOnlyWithRelocs | SectionKind::Data | SectionKind::Zeroed => {
                ALLOC | WRITE
            }
            SectionKind::ThreadData | SectionKind::ThreadZeroed => ALLOC | WRITE | TLS,
            SectionKind::Debug => 0,
            SectionKind::LinkerInfo => EXCLUDE,
        };
        let mut link = 0;
        if comdat_of_section[id] != NO_GROUP {
            flags |= IN_GROUP;
        } else if let Some(Group::With(parent)) = section.group {
            flags |= LINK_ORDER;
            link = first_section + parent;
        }
        Header {
            name: section_names[name],
            kind,
            flags,
            offset: data_offsets[id],
            size: section.size(),
            link,
            align: u64::from(section.align),
            entry,
            ..Header::default()
        }
        .put(&mut out);
    }
    offset = relas_at;
    for (id, section) in object.sections.iter().enumerate() {
        if section.relocs.is_empty() {
            continue;
        }
        let in_group = comdat_of_section[id] != NO_GROUP;
        let size = 24 * section.relocs.len() as u64;
        Header {
            name: section_names[section.name.as_str()] - 5,
            kind: RELA,
            flags: INFO_LINK | if in_group { IN_GROUP } else { 0 },
            offset,
            size,
            link: symtab,
            info: first_section + id as u32,
            align: 8,
            entry: 24,
        }
        .put(&mut out);
        offset += size;
    }
    if needs_stack_note {
        Header {
            name: stack_note_name,
            kind: PROGBITS,
            offset: strings_at,
            align: 1,
            ..Header::default()
        }
        .put(&mut out);
    }
    Header {
        name: symtab_name,
        kind: SYMTAB,
        offset: symtab_at as u64,
        size: 24 * u64::from(symbol_count),
        link: strtab,
        info: first_global,
        align: 8,
        entry: 24,
        ..Header::default()
    }
    .put(&mut out);
    if wide {
        Header {
            name: wide_name,
            kind: SYMTAB_SHNDX,
            offset: wide_at as u64,
            size: wide_size as u64,
            link: symtab,
            align: 4,
            entry: 4,
            ..Header::default()
        }
        .put(&mut out);
    }
    Header {
        name: strtab_name,
        kind: STRTAB,
        offset: strings_at,
        size: strings.len() as u64,
        align: 1,
        ..Header::default()
    }
    .put(&mut out);

    let machine = match object.arch {
        Arch::X64 => 62,
        Arch::Arm64 => 183,
    };
    let mut header = Vec::with_capacity(64);
    header.extend_from_slice(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0");
    put16(&mut header, &[1, machine]);
    put32(&mut header, &[1]);
    put64(&mut header, &[0, 0, headers_at]);
    put32(&mut header, &[0]);
    let count = if many { 0 } else { section_count as u16 };
    put16(&mut header, &[64, 0, 0, 64, count, short_index(strtab)]);
    out[..64].copy_from_slice(&header);
    Ok(out)
}

impl Header {
    fn put(self, out: &mut Vec<u8>) {
        put32(out, &[self.name, self.kind]);
        put64(out, &[self.flags, 0, self.offset, self.size]);
        put32(out, &[self.link, self.info]);
        put64(out, &[self.align, self.entry]);
    }
}

fn short_index(section: u32) -> u16 {
    if section < RESERVED_SECTIONS {
        section as u16
    } else {
        WIDE_INDEX
    }
}

fn kind_x64(data: &[u8], reloc: &Reloc) -> Option<u64> {
    Some(match reloc.kind {
        RelocKind::Absolute64 => 1,
        RelocKind::Absolute32 => 10,
        RelocKind::Relative32 => 2,
        RelocKind::Relative64 => 24,
        RelocKind::Call32 => 4,
        RelocKind::GotLoad32 => match &data[..reloc.at as usize] {
            [.., 0x48..=0x4f, 0x8b, _] if reloc.addend == -4 => 42,
            [.., 0xff, 0x15 | 0x25] if reloc.addend == -4 => 41,
            _ => 9,
        },
        RelocKind::ThreadOffset32 => 23,
        RelocKind::ThreadGot32 => 22,
        RelocKind::ThreadGeneral32 => 19,
        _ => return None,
    })
}

fn kind_arm64(data: &[u8], reloc: &Reloc) -> Option<u64> {
    Some(match reloc.kind {
        RelocKind::Absolute64 => 257,
        RelocKind::Absolute32 => 258,
        RelocKind::Relative64 => 260,
        RelocKind::Relative32 => 261,
        RelocKind::Call32 => 314,
        RelocKind::GotLoad32 => 315,
        RelocKind::Branch14 => 279,
        RelocKind::Branch19 => 280,
        RelocKind::Branch26 => {
            let is_call = read32(data, reloc.at) >> 31 == 1;
            if is_call { 283 } else { 282 }
        }
        RelocKind::Page21 => 275,
        RelocKind::PageOffset12 => match Immediate::of(read32(data, reloc.at))? {
            Immediate::Add => 277,
            Immediate::Access { shift } => [278, 284, 285, 286, 299][shift as usize],
        },
        RelocKind::GotPage21 => 311,
        RelocKind::GotPageOffset12 => 312,
        RelocKind::ThreadPage21 => 541,
        RelocKind::ThreadPageOffset12 => 542,
        RelocKind::ThreadOffsetHigh12 => 549,
        RelocKind::ThreadOffsetLow12 => match Immediate::of(read32(data, reloc.at))? {
            Immediate::Add => 551,
            Immediate::Access { shift } => [553, 555, 557, 559, 571][shift as usize],
        },
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::object::tests::{
        Builder, Part, llvm_tool, many_functions, one_reloc, run, save,
    };
    use crate::compiler::object::{Os, RelocKind::*, write};
    use std::process::Command;

    const RETURN: [u8; 4] = 0xd65f_03c0u32.to_le_bytes();

    fn read64(data: &[u8], at: u64) -> u64 {
        u64::from(read32(data, at)) | u64::from(read32(data, at + 4)) << 32
    }

    fn header(out: &[u8], index: u32) -> Header {
        let at = read64(out, 40) + 64 * u64::from(index);
        Header {
            name: read32(out, at),
            kind: read32(out, at + 4),
            flags: read64(out, at + 8),
            offset: read64(out, at + 24),
            size: read64(out, at + 32),
            link: read32(out, at + 40),
            info: read32(out, at + 44),
            align: read64(out, at + 48),
            entry: read64(out, at + 56),
        }
    }

    fn encode(arch: Arch, bytes: &[u8], reloc: (u64, RelocKind, i64)) -> Option<(u32, i64)> {
        let out = write(&one_reloc(Os::Linux, arch, bytes, reloc)).ok()?;
        let rela = header(&out, 2).offset;
        assert_eq!(read64(&out, rela), reloc.0);
        Some((read32(&out, rela + 8), read64(&out, rela + 16) as i64))
    }

    #[test]
    fn picks_x64_relocations() {
        let encode = |bytes: &[u8], kind, addend| {
            let code = [bytes, &[0; 8]].concat();
            encode(Arch::X64, &code, (bytes.len() as u64, kind, addend))
        };
        for (kind, number) in [
            (Absolute64, 1),
            (Absolute32, 10),
            (Relative32, 2),
            (Relative64, 24),
            (Call32, 4),
            (ThreadOffset32, 23),
            (ThreadGot32, 22),
            (ThreadGeneral32, 19),
        ] {
            assert_eq!(encode(&[], kind, -4), Some((number, -4)));
        }
        assert_eq!(encode(b"\x4c\x8b\x05", GotLoad32, -4), Some((42, -4)));
        assert_eq!(encode(b"\xff\x15", GotLoad32, -4), Some((41, -4)));
        assert_eq!(encode(b"\x48\x3b\x05", GotLoad32, -4), Some((9, -4)));
        for kind in [Image32, Section16, SectionOffset32, Branch26, Page21] {
            assert_eq!(encode(&[], kind, 0), None);
        }
    }

    #[test]
    fn picks_arm64_relocations_from_the_instruction() {
        let encode = |instruction: u32, kind| {
            let found = encode(Arch::Arm64, &instruction.to_le_bytes(), (0, kind, 8));
            found.map(|(number, _)| number)
        };
        assert_eq!(encode(0x9400_0000, Branch26), Some(283));
        assert_eq!(encode(0x1400_0000, Branch26), Some(282));
        for (instruction, plain, thread) in [
            (0x9100_0108, 277, 551),
            (0x3940_0109, 278, 553),
            (0x7940_0109, 284, 555),
            (0xb940_0109, 285, 557),
            (0xf940_0109, 286, 559),
            (0x3dc0_0100, 299, 571),
        ] {
            assert_eq!(encode(instruction, PageOffset12), Some(plain));
            assert_eq!(encode(instruction, ThreadOffsetLow12), Some(thread));
        }
        assert_eq!(encode(0xd65f_03c0, PageOffset12), None);
        assert_eq!(encode(0, ThreadGot32), None);
    }

    #[test]
    fn orders_symbols_and_groups_sections() {
        let mut builder = Builder::new(Os::Linux, Arch::Arm64);
        let part: Part = (&RETURN, None);
        let shared = builder.function(".text.a", "shared", Linkage::Global, &[part]);
        let private = builder.function(".text.b", "private", Linkage::Local, &[part]);
        let leader = builder.symbol("shared");
        builder.group(shared, Group::Any(leader));
        let pointer: Part = (&[0; 8], Some((0, Absolute64, "shared", 0)));
        for parent in [shared, private] {
            let section = builder.section("extra", SectionKind::ReadOnly, &[pointer]);
            builder.group(section, Group::With(parent));
        }
        let out = write(&builder.0).unwrap();
        let group = header(&out, 1);
        let words = (0..group.size / 4).map(|word| read32(&out, group.offset + 4 * word));
        assert_eq!(words.collect::<Vec<_>>(), [1, 2, 4, 6]);
        assert_eq!((group.kind, group.info), (GROUP, 4));
        assert_eq!(header(&out, 2).flags, ALLOC | EXECUTE | IN_GROUP);
        assert_eq!(header(&out, 4).flags, ALLOC | IN_GROUP);
        assert_eq!(header(&out, 6).flags, INFO_LINK | IN_GROUP);
        assert_eq!(header(&out, 5).flags, ALLOC | LINK_ORDER);
        assert_eq!(header(&out, 5).link, 3);
        let symtab = header(&out, group.link);
        assert_eq!((symtab.kind, symtab.info, symtab.size), (SYMTAB, 4, 5 * 24));
        let strings = header(&out, symtab.link).offset;
        let names = (1..5).map(|index| {
            let name = strings + u64::from(read32(&out, symtab.offset + 24 * index));
            let name = &out[name as usize..];
            std::str::from_utf8(name.split(|byte| *byte == 0).next().unwrap()).unwrap()
        });
        assert_eq!(
            names.collect::<Vec<_>>(),
            ["private", MAPPING_SYMBOL, MAPPING_SYMBOL, "shared"]
        );
    }

    #[test]
    fn widens_section_indexes() {
        let names = [".text", ".data.rel.ro"];
        let out = write(&many_functions(Os::Linux, names, "main", &[], &[])).unwrap();
        assert_eq!(read32(&out, 60), 0xffff_0000);
        let first = header(&out, 0);
        let strtab = first.link;
        assert_eq!(first.size, u64::from(strtab) + 1);
        assert_eq!(header(&out, strtab).kind, STRTAB);
        let wide = header(&out, strtab - 1);
        assert_eq!(wide.kind, SYMTAB_SHNDX);
        let symtab = header(&out, wide.link);
        let main = symtab.size / 24 - 1;
        let main_section = 70_000 + 1 + 70_001;
        assert_eq!(read32(&out, wide.offset + 4 * main), main_section);
        assert_eq!(read32(&out, symtab.offset + 24 * main + 4) >> 16, 0xffff);
    }

    fn sample_x64() -> [Object; 2] {
        let mut main = Builder::new(Os::Linux, Arch::X64);
        let global = Linkage::Global;
        let local = Linkage::Local;
        let data = SymbolKind::Data;
        let add_result: Part = (b"\x01\xc3", None);
        main.function(
            ".text.main",
            "main",
            global,
            &[
                (b"\x53\x31\xdb", None),
                (b"\x48\x8d\x3d\0\0\0\0", Some((3, Relative32, "text", -4))),
                (b"\xe8\0\0\0\0", Some((1, Call32, "strlen", -4))),
                add_result,
                (b"\xe8\0\0\0\0", Some((1, Call32, "shared_helper", -4))),
                add_result,
                (
                    b"\xff\x15\0\0\0\0",
                    Some((2, GotLoad32, "shared_helper", -4)),
                ),
                add_result,
                (b"\x48\x8b\x05\0\0\0\0", Some((3, GotLoad32, "numbers", -4))),
                (b"\x03\x18", None),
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
                (
                    b"\x64\x03\x1c\x25\0\0\0\0",
                    Some((4, ThreadOffset32, "thread", 0)),
                ),
                (
                    b"\x64\x03\x1c\x25\0\0\0\0",
                    Some((4, ThreadOffset32, "thread_zero", 0)),
                ),
                (
                    b"\x48\x8b\x05\0\0\0\0",
                    Some((3, ThreadGot32, "other_thread", -4)),
                ),
                (b"\x64\x03\x18", None),
                (b"\xe8\0\0\0\0", Some((1, Call32, "chosen_by_linker", -4))),
                add_result,
                (b"\x48\x8b\x05\0\0\0\0", Some((3, Relative32, "pointer", 4))),
                add_result,
                (b"\xe8\0\0\0\0", Some((1, Call32, "private", -4))),
                add_result,
                (b"\x48\x8d\x0d\0\0\0\0", Some((3, Relative32, "table", -4))),
                (b"\x48\x63\x01\x03\x1c\x01", None),
                (b"\x48\x8b\x41\x08\x03\x5c\x01\x08", None),
                (b"\x03\x1d\0\0\0\0", Some((2, Relative32, "started", -4))),
                (b"\x89\xde", None),
                (b"\x48\x8d\x3d\0\0\0\0", Some((3, Relative32, "format", -4))),
                (b"\x31\xc0", None),
                (b"\xe8\0\0\0\0", Some((1, Call32, "printf", -4))),
                (b"\x31\xc0\x5b\xc3", None),
            ],
        );
        let texts = main.section(".rodata", SectionKind::ReadOnly, &[(b"hello\0%d\0", None)]);
        main.define("text", (texts, 0), local, data);
        main.define("format", (texts, 6), local, data);
        let section = main.section(".data.three", SectionKind::Data, &[(&[9, 3], None)]);
        main.define("three", (section, 1), global, data);
        for (name, kind, symbol, symbol_kind) in [
            (".bss.zero", SectionKind::Zeroed, "zero", data),
            (".bss.started", SectionKind::Zeroed, "started", data),
            (
                ".tbss.zero",
                SectionKind::ThreadZeroed,
                "thread_zero",
                SymbolKind::Thread,
            ),
        ] {
            let section = main.section(name, kind, &[]);
            main.0.sections[section as usize].zeroed = 64;
            main.define(symbol, (section, 32), local, symbol_kind);
        }
        let section = main.section(
            ".data.rel.ro.pointer",
            SectionKind::ReadOnlyWithRelocs,
            &[
                (&[0; 8], Some((0, Absolute64, "numbers", 4))),
                (&[0; 8], Some((0, Absolute64, "missing_weak_symbol", 0))),
            ],
        );
        main.define("pointer", (section, 0), local, data);
        let section = main.section(
            ".rodata.table",
            SectionKind::ReadOnly,
            &[
                (&[0; 8], Some((0, Relative32, "numbers", 8))),
                (&[0; 8], Some((0, Relative64, "numbers", 0))),
            ],
        );
        main.define("table", (section, 0), local, data);
        let numbers: Vec<u8> = [1u32, 64, 1024].map(u32::to_le_bytes).concat();
        let section = main.section(
            ".rodata.numbers",
            SectionKind::ReadOnly,
            &[(&numbers, None)],
        );
        main.define("numbers", (section, 0), Linkage::Hidden, data);
        let bytes = [9, 0, 0, 0, 128, 0, 0, 0];
        let section = main.section(".tdata.thread", SectionKind::ThreadData, &[(&bytes, None)]);
        main.define("thread", (section, 4), local, SymbolKind::Thread);
        main.function(
            ".text.chosen",
            "chosen_by_linker",
            Linkage::Weak,
            &[(b"\xb8\x01\0\0\0\xc3", None)],
        );
        let missing = main.symbol("missing_weak_symbol");
        main.0.symbols[missing as usize].linkage = Linkage::Weak;
        let imported = main.symbol("other_thread");
        main.0.symbols[imported as usize].kind = SymbolKind::Thread;
        main.function(
            ".text.start",
            "start",
            local,
            &[
                (
                    b"\x83\x05\0\0\0\0\x02",
                    Some((2, Relative32, "started", -5)),
                ),
                (b"\xc3", None),
            ],
        );
        let pointer: Part = (&[0; 8], Some((0, Absolute64, "start", 0)));
        let section = main.section(".init_array", SectionKind::Data, &[pointer]);
        main.0.sections[section as usize].align = 8;
        main.section(
            ".debug_example",
            SectionKind::Debug,
            &[(&[0; 4], Some((0, Absolute32, "text", 0)))],
        );
        for (name, contents) in [("private", b"order kept"), ("unused", b"order drop")] {
            let code = main.function(
                &format!(".text.{name}"),
                name,
                local,
                &[(b"\xb8\0\x02\0\0\xc3", None)],
            );
            let extra = main.section("extra", SectionKind::ReadOnly, &[(contents, None)]);
            main.group(extra, Group::With(code));
        }
        let unwind = main.section(
            ".eh_frame",
            SectionKind::Unwind,
            &[
                (b"\x14\0\0\0\0\0\0\0\x01zR\0\x01\x78\x10\x01\x1b", None),
                (b"\x0c\x07\x08\x90\x01\0\0", None),
                (b"\x14\0\0\0\x1c\0\0\0", None),
                (&[0; 4], Some((0, Relative32, "private", 0))),
                (b"\x06\0\0\0\0\0\0\0\0\0\0\0", None),
            ],
        );
        main.0.sections[unwind as usize].align = 8;

        let mut other = Builder::new(Os::Linux, Arch::X64);
        other.function(
            ".text.chosen",
            "chosen_by_linker",
            global,
            &[(b"\xb8\0\x01\0\0\xc3", None)],
        );
        let bytes = 4096u32.to_le_bytes();
        let section = other.section(".tdata", SectionKind::ThreadData, &[(&bytes, None)]);
        other.define("other_thread", (section, 0), global, SymbolKind::Thread);
        for object in [&mut main, &mut other] {
            let code = object.function(
                ".text.shared_helper",
                "shared_helper",
                global,
                &[
                    (b"\x8b\x05\0\0\0\0", Some((2, Relative32, "seven", -4))),
                    (b"\xc3", None),
                ],
            );
            let leader = object.symbol("shared_helper");
            object.group(code, Group::Any(leader));
            let bytes = 7u32.to_le_bytes();
            let section = object.section(".rodata.seven", SectionKind::ReadOnly, &[(&bytes, None)]);
            object.define("seven", (section, 0), local, data);
            object.group(section, Group::With(code));
        }
        [main.0, other.0]
    }

    fn sample_arm64() -> Object {
        let mut main = Builder::new(Os::Linux, Arch::Arm64);
        let global = Linkage::Global;
        let data = SymbolKind::Data;
        main.arm64(
            ".text",
            "main",
            &[
                (0xa9be_7bfd, None),
                (0x9400_0000, Some((Branch26, "imported", 0))),
                (0x9400_0000, Some((Branch26, "helper", 0))),
                (0x9000_0000, Some((Page21, "numbers", 0x1234))),
                (0x9100_0000, Some((PageOffset12, "numbers", 0x1234))),
                (0x9000_0008, Some((Page21, "numbers", 0x1010))),
                (0x3940_0109, Some((PageOffset12, "numbers", 0x1011))),
                (0x7940_0109, Some((PageOffset12, "numbers", 0x1012))),
                (0xb940_0109, Some((PageOffset12, "numbers", 0x1014))),
                (0xf940_0109, Some((PageOffset12, "numbers", 0x1018))),
                (0x3dc0_0100, Some((PageOffset12, "numbers", 0x1020))),
                (0x9000_0008, Some((GotPage21, "imported_data", 0))),
                (0xf940_0108, Some((GotPageOffset12, "imported_data", 0))),
                (0xd53b_d048, None),
                (0x9140_0108, Some((ThreadOffsetHigh12, "thread", 0))),
                (0x9100_0108, Some((ThreadOffsetLow12, "thread", 0))),
                (0xb940_0109, Some((ThreadOffsetLow12, "thread", 4))),
                (0x9000_0008, Some((ThreadPage21, "imported_thread", 0))),
                (
                    0xf940_0108,
                    Some((ThreadPageOffset12, "imported_thread", 0)),
                ),
                (0x3400_0009, Some((Branch19, "helper", 0))),
                (0x3600_0009, Some((Branch14, "helper", 0))),
                (0xa8c2_7bfd, None),
                (0x1400_0000, Some((Branch26, "helper", 0))),
            ],
        );
        let section = main.arm64(".text", "helper", &[(0xd65f_03c0, None)]);
        let imported = main.symbol("imported_thread");
        main.0.symbols[imported as usize].kind = SymbolKind::Thread;
        let leader = main.symbol("helper");
        main.group(section, Group::Any(leader));
        let section = main.section(
            ".data.rel.ro",
            SectionKind::ReadOnlyWithRelocs,
            &[
                (&[0; 8], Some((0, Absolute64, "numbers", 4))),
                (&[0; 8], Some((0, Relative64, "numbers", 8))),
                (&[0; 4], Some((0, Relative32, "numbers", 12))),
                (&[0; 4], Some((0, Call32, "imported", 0))),
                (&[0; 4], Some((0, GotLoad32, "imported_data", 0))),
            ],
        );
        main.define("table", (section, 0), global, data);
        let section = main.section(".data", SectionKind::Data, &[(&[7; 0x2000], None)]);
        main.define("numbers", (section, 0), global, data);
        let section = main.section(".tdata", SectionKind::ThreadData, &[(&[5; 0x1010], None)]);
        main.define("thread", (section, 0x1008), global, SymbolKind::Thread);
        let part: Part = (&[0; 4], Some((0, Absolute32, "table", 4)));
        main.section(".debug_example", SectionKind::Debug, &[part]);
        main.0
    }

    #[test]
    #[ignore = "links with lld from RUSHC_LLVM_TOOLS and in WSL Ubuntu, in RUSHC_OBJECTS"]
    fn linked_programs_run() {
        let [main, other] = sample_x64();
        let main_path = save("main.o", &main);
        let folder = main_path.parent().unwrap();
        save("other.o", &other);
        let before: [Part; 1] = [(b"\x48\x83\xec\x08", None)];
        let after: [Part; 4] = [
            (b"\x89\xc6", None),
            (
                b"\x48\x8d\x3d\0\0\0\0\x31\xc0",
                Some((3, Relative32, "format", -4)),
            ),
            (b"\xe8\0\0\0\0", Some((1, Call32, "printf", -4))),
            (b"\x31\xc0\x48\x83\xc4\x08\xc3", None),
        ];
        let names = [".text", ".data.rel.ro"];
        let mut many = Builder(many_functions(Os::Linux, names, "main", &before, &after));
        let section = many.section(".rodata", SectionKind::ReadOnly, &[(b"%d\0", None)]);
        many.define("format", (section, 0), Linkage::Local, SymbolKind::Data);
        save("many.o", &many.0);

        let wsl = |arguments: &[&str]| {
            let mut command = Command::new("wsl.exe");
            command.args(["-d", "Ubuntu", "--exec"]).args(arguments);
            run(command.current_dir(folder))
        };
        let program_holds = |text: &[u8]| {
            let program = std::fs::read(folder.join("program")).unwrap();
            program.windows(text.len()).any(|it| it == text)
        };
        for (objects, expected) in [
            (&["main.o", "other.o"][..], "6151"),
            (&["many.o"][..], "69999"),
        ] {
            for options in [
                &["-pie"][..],
                &["-no-pie"][..],
                &["-static"][..],
                &["-pie", "-fuse-ld=gold"][..],
            ] {
                let strict = ["-Wl,--gc-sections", "-Wl,--fatal-warnings", "-o", "program"];
                wsl(&[&["gcc"], options, objects, &strict].concat());
                assert_eq!(wsl(&["./program"]), expected, "{options:?}");
                // gold drops every SHF_LINK_ORDER section under --gc-sections, clang's too.
                let kept = objects.len() == 2 && !options.contains(&"-fuse-ld=gold");
                assert_eq!(program_holds(b"order kept"), kept, "{options:?}");
                assert!(!program_holds(b"order drop"), "{options:?}");
            }
            let system = "//wsl.localhost/Ubuntu/usr/lib/x86_64-linux-gnu";
            run(llvm_tool("gcc-ld/ld.lld.exe")
                .current_dir(folder)
                .args(["-pie", "--gc-sections", "--fatal-warnings", "-o", "program"])
                .args(["-dynamic-linker", "/lib64/ld-linux-x86-64.so.2"])
                .arg(format!("{system}/Scrt1.o"))
                .args(objects)
                .arg(format!("{system}/libc.so.6")));
            assert_eq!(wsl(&["./program"]), expected, "lld");
            assert_eq!(program_holds(b"order kept"), objects.len() == 2);
            assert!(!program_holds(b"order drop"));
        }

        save("arm64.o", &sample_arm64());
        let mut imports = Builder::new(Os::Linux, Arch::Arm64);
        imports.arm64(".text", "imported", &[(0xd65f_03c0, None)]);
        for (name, kind, symbol, symbol_kind) in [
            (
                ".data",
                SectionKind::Data,
                "imported_data",
                SymbolKind::Data,
            ),
            (
                ".tdata",
                SectionKind::ThreadData,
                "imported_thread",
                SymbolKind::Thread,
            ),
        ] {
            let section = imports.section(name, kind, &[(&[1; 8], None)]);
            imports.define(symbol, (section, 0), Linkage::Global, symbol_kind);
        }
        save("arm64_imports.o", &imports.0);
        for arguments in [
            &["-shared", "arm64_imports.o", "-o", "libimports.so"][..],
            &[
                "-pie",
                "-e",
                "main",
                "arm64.o",
                "libimports.so",
                "-o",
                "arm64.elf",
            ][..],
        ] {
            run(llvm_tool("gcc-ld/ld.lld.exe")
                .current_dir(folder)
                .arg("--fatal-warnings")
                .args(arguments));
        }
    }
}
