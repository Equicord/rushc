use super::object::{
    Arch, Group, Linkage, Object, Reloc, RelocKind, Section, SectionKind, SymbolKind, put32, put64,
};
use std::collections::HashMap;

const SUBSECTIONS_VIA_SYMBOLS: u32 = 0x2000;
const EXTERNAL: u8 = 0x1;
const PRIVATE_EXTERNAL: u8 = 0x10;
const IN_SECTION: u8 = 0xe;
const WEAK_REFERENCE: u16 = 0x40;
const WEAK_DEFINITION: u16 = 0x80;
const ALTERNATE_ENTRY: u16 = 0x200;
const ZERO_FILL: u32 = 0x1;
const INIT_POINTERS: u32 = 0x9;
const EXIT_POINTERS: u32 = 0xa;
const THREAD_DATA: u32 = 0x11;
const THREAD_ZERO_FILL: u32 = 0x12;
const THREAD_DESCRIPTORS: u32 = 0x13;
const CODE: u32 = 0x8000_0400;
const DEBUG: u32 = 0x0200_0000;
const EH_FRAME: u32 = 0x6800_000b;
const DESCRIPTOR_SECTION: &str = "__DATA,__thread_vars";
const DESCRIPTOR_SIZE: u64 = 24;
const DESCRIPTOR_START: &str = "__tlv_bootstrap";
const LINKER_LOCAL: &str = "ltmp";

struct Output<'a> {
    segment: &'a str,
    name: &'a str,
    flags: u32,
    align: u32,
    address: u64,
    size: u64,
    relocs_at: u32,
    relocs: u32,
}

struct Entry<'a> {
    name: &'a str,
    suffix: &'static str,
    place: Option<(u32, u64)>,
    linkage: Linkage,
}

pub fn write(object: &Object) -> Result<Vec<u8>, String> {
    let descriptor_section = object.sections.len() as u32;
    let mut entries = Vec::with_capacity(object.symbols.len() + object.sections.len());
    let mut storage = Vec::new();
    for (id, symbol) in object.symbols.iter().enumerate() {
        let mut place = symbol.place;
        if let Some((section, _)) = place
            && symbol.kind == SymbolKind::Thread
            && matches!(
                object.sections[section as usize].kind,
                SectionKind::ThreadData | SectionKind::ThreadZeroed
            )
        {
            storage.push(id as u32);
            let offset = DESCRIPTOR_SIZE * (storage.len() as u64 - 1);
            place = Some((descriptor_section, offset));
        }
        entries.push(Entry {
            name: &symbol.name,
            suffix: "",
            place,
            linkage: symbol.linkage,
        });
    }
    let mut descriptors = Section {
        name: DESCRIPTOR_SECTION.to_string(),
        kind: SectionKind::Data,
        align: 8,
        data: vec![0; DESCRIPTOR_SIZE as usize * storage.len()],
        zeroed: 0,
        relocs: Vec::with_capacity(2 * storage.len()),
        group: None,
    };
    if !storage.is_empty() {
        let known = entries.iter().position(|it| it.name == DESCRIPTOR_START);
        let start = known.unwrap_or(entries.len()) as u32;
        if known.is_none() {
            entries.push(Entry {
                name: DESCRIPTOR_START,
                suffix: "",
                place: None,
                linkage: Linkage::Global,
            });
        }
        for id in storage {
            let at = 12 * descriptors.relocs.len() as u64;
            for (at, symbol) in [(at, start), (at + 16, entries.len() as u32)] {
                descriptors.relocs.push(Reloc {
                    at,
                    kind: RelocKind::Absolute64,
                    symbol,
                    addend: 0,
                });
            }
            let symbol = &object.symbols[id as usize];
            entries.push(Entry {
                name: &symbol.name,
                suffix: "$tlv$init",
                place: symbol.place,
                linkage: Linkage::Local,
            });
        }
    }
    let mut sections: Vec<&Section> = object.sections.iter().collect();
    if !descriptors.data.is_empty() {
        sections.push(&descriptors);
    }

    let mut coalesced = vec![false; sections.len()];
    let mut outputs: Vec<Output> = Vec::new();
    let mut output_of = HashMap::new();
    let mut parts = Vec::with_capacity(sections.len());
    for (id, section) in sections.iter().enumerate() {
        if id < object.sections.len() {
            let root = object.root(id as u32)?;
            coalesced[id] = matches!(object.sections[root as usize].group, Some(Group::Any(_)));
        }
        let (segment, name) = section
            .name
            .split_once(',')
            .filter(|(segment, name)| {
                segment.len() <= 16 && name.len() <= 16 && !name.contains(',')
            })
            .ok_or_else(|| {
                format!(
                    "section {} needs a segment and a section name of at most 16 bytes each",
                    section.name
                )
            })?;
        let flags = match section.kind {
            SectionKind::Code => CODE,
            SectionKind::Zeroed => ZERO_FILL,
            SectionKind::ThreadData => THREAD_DATA,
            SectionKind::ThreadZeroed => THREAD_ZERO_FILL,
            SectionKind::Debug | SectionKind::LinkerInfo => DEBUG,
            _ => match name {
                "__eh_frame" => EH_FRAME,
                "__compact_unwind" => DEBUG,
                "__thread_vars" => THREAD_DESCRIPTORS,
                "__mod_init_func" => INIT_POINTERS,
                "__mod_term_func" => EXIT_POINTERS,
                _ => 0,
            },
        };
        let output = *output_of.entry((segment, name, flags)).or_insert_with(|| {
            outputs.push(Output {
                segment,
                name,
                flags,
                align: 1,
                address: 0,
                size: 0,
                relocs_at: 0,
                relocs: 0,
            });
            outputs.len() - 1
        });
        let target = &mut outputs[output];
        let offset = target.size.next_multiple_of(u64::from(section.align));
        target.align = target.align.max(section.align);
        target.size = offset + section.size();
        parts.push((output, offset));
    }
    if outputs.len() > 255 {
        return Err(format!(
            "{} differently named sections, but macOS object files allow at most 255",
            outputs.len()
        ));
    }

    let mut order: Vec<usize> = (0..outputs.len()).collect();
    order.sort_by_key(|id| is_zero_fill(outputs[*id].flags));
    let mut rank = vec![0; outputs.len()];
    let mut address = 0u64;
    let mut file_size = 0;
    for (position, id) in order.iter().enumerate() {
        rank[*id] = position;
        let output = &mut outputs[*id];
        output.address = address.next_multiple_of(u64::from(output.align));
        address = output.address + output.size;
        if !is_zero_fill(output.flags) {
            file_size = address;
        }
    }
    let mut by_output: Vec<usize> = (0..sections.len()).collect();
    by_output.sort_by_key(|id| rank[parts[*id].0]);

    let mut anchors: Vec<(u32, u64, u32)> = Vec::with_capacity(entries.len());
    for (id, entry) in entries.iter().enumerate() {
        if let Some((section, offset)) = entry.place {
            anchors.push((section, offset, id as u32));
        }
    }
    let mut starts = vec![false; sections.len()];
    for (section, offset, _) in &anchors {
        starts[*section as usize] |= *offset == 0;
    }
    for (id, section) in sections.iter().enumerate() {
        let atoms = !matches!(section.kind, SectionKind::Debug | SectionKind::LinkerInfo);
        if atoms && !starts[id] && section.size() > 0 {
            anchors.push((id as u32, 0, entries.len() as u32));
            entries.push(Entry {
                name: LINKER_LOCAL,
                suffix: "",
                place: Some((id as u32, 0)),
                linkage: Linkage::Local,
            });
        }
    }
    anchors.sort_unstable();

    if entries.len() >= 1 << 24 {
        return Err("more than 16777215 symbols in one macOS object file".to_string());
    }
    let rank_of = |entry: &Entry| match (entry.linkage, entry.place) {
        (Linkage::Local, _) => 0,
        (_, Some(_)) => 1,
        (_, None) => 2,
    };
    let mut counts = [0u32; 3];
    for entry in &entries {
        counts[rank_of(entry)] += 1;
    }
    let mut next = [0, counts[0], counts[0] + counts[1]];
    let mut indexes = Vec::with_capacity(entries.len());
    for entry in &entries {
        let next = &mut next[rank_of(entry)];
        indexes.push(*next);
        *next += 1;
    }

    let commands = 72 + 80 * outputs.len() + 24 + 24 + 80;
    let data_at = (32 + commands).next_multiple_of(16);
    let relocs = sections.iter().map(|it| it.relocs.len()).sum::<usize>();
    let names = entries.iter().map(|it| it.name.len() + it.suffix.len() + 1);
    let strings_size = 1 + names.sum::<usize>();
    let mut out = Vec::with_capacity(
        data_at + file_size as usize + 8 + 16 * relocs + 16 * entries.len() + strings_size,
    );
    out.resize(data_at, 0);
    for id in &by_output {
        let section = sections[*id];
        let (output, offset) = parts[*id];
        if !is_zero_fill(outputs[output].flags) {
            out.resize(data_at + (outputs[output].address + offset) as usize, 0);
            out.extend_from_slice(&section.data);
        }
    }
    out.resize((data_at + file_size as usize).next_multiple_of(8), 0);

    for id in by_output.iter().rev() {
        let section = sections[*id];
        let (output, offset) = parts[*id];
        if section.relocs.is_empty() {
            continue;
        }
        let output = &mut outputs[output];
        if output.relocs == 0 {
            output.relocs_at = out.len() as u32;
        }
        let before = out.len();
        for reloc in section.relocs.iter().rev() {
            let at = offset + reloc.at;
            let field = data_at + (output.address + at) as usize;
            let symbol = indexes[reloc.symbol as usize];
            let is_instruction = object.arch == Arch::X64 && section.kind == SectionKind::Code;
            let wide = reloc.kind == RelocKind::Relative64;
            if wide || reloc.kind == RelocKind::Relative32 && !is_instruction {
                let key = (*id as u32, reloc.at, u32::MAX);
                let nearest = anchors.partition_point(|anchor| *anchor <= key);
                let anchor = nearest.checked_sub(1).map(|it| anchors[it]);
                let Some((_, anchor, base)) = anchor.filter(|it| it.0 == *id as u32) else {
                    return Err(object.unsupported(reloc));
                };
                let value = reloc.addend - (reloc.at - anchor) as i64;
                if wide {
                    out[field..field + 8].copy_from_slice(&value.to_le_bytes());
                } else {
                    let value = i32::try_from(value).map_err(|_| object.unsupported(reloc))?;
                    out[field..field + 4].copy_from_slice(&value.to_le_bytes());
                }
                let length = if wide { 3 } else { 2 };
                let subtract = match object.arch {
                    Arch::X64 => 5,
                    Arch::Arm64 => 1,
                };
                let base = indexes[base as usize];
                put_reloc(&mut out, at, base, false, length, subtract);
                put_reloc(&mut out, at, symbol, false, length, 0);
                continue;
            }
            let encoded = match object.arch {
                Arch::X64 => relocate_x64(&mut out, field, reloc),
                Arch::Arm64 => relocate_arm64(&mut out[field..], reloc),
            };
            let (kind, relative, length) = encoded.ok_or_else(|| object.unsupported(reloc))?;
            if object.arch == Arch::Arm64 && kind != 0 && reloc.addend != 0 {
                let addend = reloc.addend as u32 & 0xff_ffff;
                put32(&mut out, &[at as u32, addend | 2 << 25 | 10 << 28]);
            }
            put_reloc(&mut out, at, symbol, relative, length, kind);
        }
        output.relocs += ((out.len() - before) / 8) as u32;
    }

    let symbols_at = out.len();
    out.resize(symbols_at + 16 * entries.len(), 0);
    let mut strings = Vec::with_capacity(strings_size);
    strings.push(0);
    for (entry, index) in entries.iter().zip(&indexes) {
        let name = strings.len() as u32;
        strings.extend_from_slice(entry.name.as_bytes());
        strings.extend_from_slice(entry.suffix.as_bytes());
        strings.push(0);
        let mut kind = match entry.linkage {
            Linkage::Local => 0,
            Linkage::Hidden if entry.place.is_some() => EXTERNAL | PRIVATE_EXTERNAL,
            _ => EXTERNAL,
        };
        let mut description = 0;
        let mut section = 0;
        let mut value = 0;
        if let Some((id, offset)) = entry.place {
            let (output, start) = parts[id as usize];
            kind |= IN_SECTION;
            section = rank[output] as u8 + 1;
            value = outputs[output].address + start + offset;
            if entry.linkage == Linkage::Weak
                || entry.linkage != Linkage::Local && coalesced[id as usize]
            {
                description |= WEAK_DEFINITION;
            }
            if offset > 0 && outputs[output].flags != THREAD_DESCRIPTORS {
                description |= ALTERNATE_ENTRY;
            }
        } else if entry.linkage == Linkage::Weak {
            description = WEAK_REFERENCE;
        }
        let record = &mut out[symbols_at + 16 * *index as usize..][..16];
        record[..4].copy_from_slice(&name.to_le_bytes());
        record[4] = kind;
        record[5] = section;
        record[6..8].copy_from_slice(&description.to_le_bytes());
        record[8..].copy_from_slice(&value.to_le_bytes());
    }
    let strings_at = out.len();
    out.extend_from_slice(&strings);
    if out.len() > u32::MAX as usize {
        return Err("the object file would be larger than 4 GiB".to_string());
    }

    let mut header = Vec::with_capacity(data_at);
    let (cpu, model, system) = match object.arch {
        Arch::X64 => (0x0100_0007, 3, 10 << 16 | 12 << 8),
        Arch::Arm64 => (0x0100_000c, 0, 11 << 16),
    };
    put32(&mut header, &[0xfeed_facf, cpu, model, 1, 4]);
    put32(&mut header, &[commands as u32, SUBSECTIONS_VIA_SYMBOLS, 0]);
    put32(&mut header, &[0x19, 72 + 80 * outputs.len() as u32]);
    put64(&mut header, &[0, 0, 0, address, data_at as u64, file_size]);
    put32(&mut header, &[7, 7, outputs.len() as u32, 0]);
    for id in &order {
        let output = &outputs[*id];
        for name in [output.name, output.segment] {
            let end = header.len() + 16;
            header.extend_from_slice(name.as_bytes());
            header.resize(end, 0);
        }
        put64(&mut header, &[output.address, output.size]);
        let offset = if is_zero_fill(output.flags) {
            0
        } else {
            data_at as u32 + output.address as u32
        };
        let align = output.align.trailing_zeros();
        put32(
            &mut header,
            &[offset, align, output.relocs_at, output.relocs, output.flags],
        );
        put32(&mut header, &[0; 3]);
    }
    put32(&mut header, &[0x32, 24, 1, system, 0, 0]);
    put32(
        &mut header,
        &[
            0x2,
            24,
            symbols_at as u32,
            entries.len() as u32,
            strings_at as u32,
            strings.len() as u32,
        ],
    );
    let [locals, defined, undefined] = counts;
    put32(&mut header, &[0xb, 80, 0, locals, locals, defined]);
    put32(&mut header, &[locals + defined, undefined]);
    put32(&mut header, &[0; 12]);
    out[..header.len()].copy_from_slice(&header);
    Ok(out)
}

fn is_zero_fill(flags: u32) -> bool {
    matches!(flags & 0xff, ZERO_FILL | THREAD_ZERO_FILL)
}

fn put_reloc(out: &mut Vec<u8>, at: u64, symbol: u32, relative: bool, length: u32, kind: u32) {
    let external = 1 << 27;
    let details = symbol | u32::from(relative) << 24 | length << 25 | external | kind << 28;
    put32(out, &[at as u32, details]);
}

fn relocate_x64(data: &mut [u8], at: usize, reloc: &Reloc) -> Option<(u32, bool, u32)> {
    let addend = reloc.addend;
    let (kind, value) = match reloc.kind {
        RelocKind::Absolute64 => {
            data[at..at + 8].copy_from_slice(&addend.to_le_bytes());
            return Some((0, false, 3));
        }
        RelocKind::Absolute32 => {
            data[at..at + 4].copy_from_slice(&i32::try_from(addend).ok()?.to_le_bytes());
            return Some((0, false, 2));
        }
        RelocKind::Relative32 => match addend {
            -5 => (6, addend + 4),
            -6 => (7, addend + 4),
            -8 => (8, addend + 4),
            _ => (1, addend + 4),
        },
        RelocKind::Call32 => (2, addend + 4),
        RelocKind::GotLoad32 => match &data[..at] {
            [.., 0x48..=0x4f, 0x8b, _] => (3, addend + 4),
            _ => (4, addend + 4),
        },
        RelocKind::ThreadGot32 => (9, addend + 4),
        _ => return None,
    };
    data[at..at + 4].copy_from_slice(&i32::try_from(value).ok()?.to_le_bytes());
    Some((kind, true, 2))
}

fn relocate_arm64(field: &mut [u8], reloc: &Reloc) -> Option<(u32, bool, u32)> {
    let addend = reloc.addend;
    let short = (-0x80_0000..0x80_0000).contains(&addend);
    Some(match reloc.kind {
        RelocKind::Absolute64 => {
            field[..8].copy_from_slice(&addend.to_le_bytes());
            (0, false, 3)
        }
        RelocKind::Absolute32 => {
            field[..4].copy_from_slice(&i32::try_from(addend).ok()?.to_le_bytes());
            (0, false, 2)
        }
        RelocKind::Branch26 if short => (2, true, 2),
        RelocKind::Page21 if short => (3, true, 2),
        RelocKind::PageOffset12 if short => (4, false, 2),
        RelocKind::GotPage21 if addend == 0 => (5, true, 2),
        RelocKind::GotPageOffset12 if addend == 0 => (6, false, 2),
        RelocKind::GotLoad32 if addend == 0 => (7, true, 2),
        RelocKind::ThreadPage21 if addend == 0 => (8, true, 2),
        RelocKind::ThreadPageOffset12 if addend == 0 => (9, false, 2),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::object::tests::{
        Builder, Instruction, Part, llvm_tool, many_functions, one_reloc, run, save,
    };
    use crate::compiler::object::{Os, RelocKind::*, read32, write};

    const TEXT: &str = "__TEXT,__text";
    const CONST: &str = "__TEXT,__const";

    fn section_field(out: &[u8], section: u64, field: u64) -> u32 {
        read32(out, 32 + 72 + 80 * section + field)
    }

    fn relocs(out: &[u8], section: u64) -> Vec<(u32, u32, u32)> {
        let at = u64::from(section_field(out, section, 56));
        let count = u64::from(section_field(out, section, 60));
        let words = (0..count).map(|id| {
            let details = read32(out, at + 8 * id + 4);
            (read32(out, at + 8 * id), details >> 28, details & 0xff_ffff)
        });
        words.collect()
    }

    fn symbols(out: &[u8]) -> Vec<(String, u8, u8, u16, u32)> {
        let command = u64::from(32 + read32(out, 36) + 24);
        let table = read32(out, command + 8) as usize;
        let strings = &out[read32(out, command + 16) as usize..];
        let records = out[table..].chunks(16);
        let records = records.take(read32(out, command + 12) as usize).map(|it| {
            let name = &strings[read32(it, 0) as usize..];
            let name = name.split(|byte| *byte == 0).next().unwrap();
            let name = String::from_utf8(name.to_vec()).unwrap();
            let description = u16::from_le_bytes([it[6], it[7]]);
            (name, it[4], it[5], description, read32(it, 8))
        });
        records.collect()
    }

    type Encoded = (Vec<(u32, u32, u32)>, u32);

    fn encode(arch: Arch, bytes: &[u8], reloc: (u64, RelocKind, i64)) -> Option<Encoded> {
        let out = write(&one_reloc(Os::MacOs, arch, bytes, reloc)).ok()?;
        let data = u64::from(section_field(&out, 0, 48));
        Some((relocs(&out, 0), read32(&out, data + reloc.0)))
    }

    #[test]
    fn converts_x64_addends() {
        let encode = |bytes: &[u8], kind, addend| {
            let code = [bytes, &[0; 8]].concat();
            let at = bytes.len() as u64;
            let (relocs, field) = encode(Arch::X64, &code, (at, kind, addend))?;
            assert_eq!((relocs.len(), relocs[0].0, relocs[0].2), (1, at as u32, 1));
            Some((relocs[0].1, field as i32))
        };
        assert_eq!(encode(&[], Absolute64, 7), Some((0, 7)));
        assert_eq!(encode(&[], Call32, -4), Some((2, 0)));
        assert_eq!(encode(&[], Relative32, -4), Some((1, 0)));
        assert_eq!(encode(&[], Relative32, 4), Some((1, 8)));
        assert_eq!(encode(&[], Relative32, -5), Some((6, -1)));
        assert_eq!(encode(&[], Relative32, -6), Some((7, -2)));
        assert_eq!(encode(&[], Relative32, -8), Some((8, -4)));
        assert_eq!(encode(b"\x4c\x8b\x05", GotLoad32, -4), Some((3, 0)));
        assert_eq!(encode(b"\xff\x15", GotLoad32, -4), Some((4, 0)));
        assert_eq!(encode(b"\x48\x8b\x3d", ThreadGot32, -4), Some((9, 0)));
        for kind in [Image32, Section16, SectionOffset32, ThreadOffset32, Page21] {
            assert_eq!(encode(&[], kind, 0), None);
        }
    }

    #[test]
    fn puts_arm64_addends_in_their_own_record() {
        let encode = |kind, addend| Some(encode(Arch::Arm64, &[0; 8], (0, kind, addend))?.0);
        assert_eq!(encode(Branch26, 0), Some(vec![(0, 2, 1)]));
        assert_eq!(encode(Page21, 5), Some(vec![(0, 10, 5), (0, 3, 1)]));
        assert_eq!(
            encode(PageOffset12, -1),
            Some(vec![(0, 10, 0xff_ffff), (0, 4, 1)])
        );
        assert_eq!(encode(GotPage21, 0), Some(vec![(0, 5, 1)]));
        assert_eq!(encode(GotPage21, 8), None);
        assert_eq!(encode(Page21, 1 << 23), None);
        assert_eq!(encode(Branch19, 0), None);
        assert_eq!(
            encode(Relative64, 0),
            Some(vec![(0, 1, 0), (0, 0, 1)]),
            "subtracts the symbol before the field"
        );
    }

    #[test]
    fn merges_sections_and_orders_symbols() {
        let mut builder = Builder::new(Os::MacOs, Arch::X64);
        let part: Part = (b"\xc3", None);
        let zeroed = builder.section("__DATA,__bss", SectionKind::Zeroed, &[]);
        builder.0.sections[zeroed as usize].zeroed = 8;
        let first = builder.function(TEXT, "_first", Linkage::Global, &[part, part]);
        builder.define("_inside", (first, 1), Linkage::Local, SymbolKind::Function);
        let second = builder.function(TEXT, "_second", Linkage::Hidden, &[part]);
        let leader = builder.symbol("_second");
        builder.group(second, Group::Any(leader));
        let missing = builder.symbol("_missing");
        builder.0.symbols[missing as usize].linkage = Linkage::Weak;
        let out = write(&builder.0).unwrap();
        assert_eq!(read32(&out, 32 + 64), 2);
        assert_eq!(section_field(&out, 0, 40), 17);
        assert_eq!(section_field(&out, 1, 64), ZERO_FILL);
        let hidden = IN_SECTION | EXTERNAL | PRIVATE_EXTERNAL;
        assert_eq!(
            symbols(&out),
            [
                ("_inside".to_string(), IN_SECTION, 1, ALTERNATE_ENTRY, 1),
                (LINKER_LOCAL.to_string(), IN_SECTION, 2, 0, 32),
                ("_first".to_string(), IN_SECTION | EXTERNAL, 1, 0, 0),
                ("_second".to_string(), hidden, 1, WEAK_DEFINITION, 16),
                ("_missing".to_string(), EXTERNAL, 0, WEAK_REFERENCE, 0),
            ]
        );
    }

    #[test]
    fn describes_thread_locals() {
        let mut builder = Builder::new(Os::MacOs, Arch::Arm64);
        let name = "__DATA,__thread_data";
        let section = builder.section(name, SectionKind::ThreadData, &[(&[1; 8], None)]);
        builder.define("_a", (section, 0), Linkage::Global, SymbolKind::Thread);
        builder.define("_b", (section, 4), Linkage::Local, SymbolKind::Thread);
        let out = write(&builder.0).unwrap();
        assert_eq!(section_field(&out, 1, 40), 48);
        assert_eq!(section_field(&out, 1, 64), THREAD_DESCRIPTORS);
        let symbols = symbols(&out);
        let names = relocs(&out, 1).into_iter().map(|(at, kind, symbol)| {
            assert_eq!(kind, 0);
            (at, symbols[symbol as usize].0.as_str())
        });
        assert_eq!(
            names.collect::<Vec<_>>(),
            [
                (40, "_b$tlv$init"),
                (24, DESCRIPTOR_START),
                (16, "_a$tlv$init"),
                (0, DESCRIPTOR_START),
            ]
        );
        let descriptor = symbols.iter().find(|it| it.0 == "_b").unwrap();
        assert_eq!((descriptor.2, descriptor.4), (2, 8 + 24));
    }

    #[test]
    fn rejects_section_names_it_cannot_write() {
        for name in [".text", "__TEXT,__name_is_too_long", "__DATA,__x,regular"] {
            let mut builder = Builder::new(Os::MacOs, Arch::X64);
            builder.section(name, SectionKind::Data, &[]);
            assert!(write(&builder.0).unwrap_err().contains(name));
        }
    }

    #[test]
    fn holds_many_functions() {
        let names = [TEXT, "__DATA,__const"];
        let out = write(&many_functions(Os::MacOs, names, "_main", &[], &[])).unwrap();
        assert_eq!(read32(&out, 32 + 64), 2);
        assert_eq!(section_field(&out, 1, 60), 70_000);
    }

    fn unwind(builder: &mut Builder, compact: u32, registers: [&[u8]; 2]) {
        let [return_register, frame] = registers;
        let section = builder.section(
            "__TEXT,__eh_frame",
            SectionKind::Unwind,
            &[
                (b"\x14\0\0\0\0\0\0\0\x01zR\0\x01\x78", None),
                (return_register, None),
                (b"\x01\x10", None),
                (frame, None),
                (b"\x1c\0\0\0\x1c\0\0\0", None),
                (&[0; 8], Some((0, Relative64, "_private", 0))),
                (b"\x04\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0", None),
            ],
        );
        builder.0.sections[section as usize].align = 8;
        let details = [4, compact].map(u32::to_le_bytes).concat();
        let section = builder.section(
            "__LD,__compact_unwind",
            SectionKind::Unwind,
            &[
                (&[0; 8], Some((0, Absolute64, "_shared", 0))),
                (&details, None),
                (&[0; 16], None),
            ],
        );
        builder.0.sections[section as usize].align = 8;
    }

    fn sample_x64() -> [Object; 2] {
        let mut main = Builder::new(Os::MacOs, Arch::X64);
        let local = Linkage::Local;
        let data = SymbolKind::Data;
        main.function(
            TEXT,
            "_main",
            Linkage::Global,
            &[
                (b"\x53", None),
                (b"\x48\x8d\x3d\0\0\0\0", Some((3, Relative32, "_text", -4))),
                (b"\xe8\0\0\0\0", Some((1, Call32, "_strlen", -4))),
                (b"\x48\x8b\x05\0\0\0\0", Some((3, GotLoad32, "_shared", -4))),
                (b"\xff\x15\0\0\0\0", Some((2, GotLoad32, "_shared", -4))),
                (
                    b"\x48\x8b\x05\0\0\0\0",
                    Some((3, GotLoad32, "_imported_data", -4)),
                ),
                (b"\x80\x3d\0\0\0\0\x03", Some((2, Relative32, "_three", -5))),
                (
                    b"\x66\xc7\x05\0\0\0\0\x20\0",
                    Some((3, Relative32, "_zero", -6)),
                ),
                (
                    b"\xc7\x05\0\0\0\0\x20\0\0\0",
                    Some((2, Relative32, "_zero", -8)),
                ),
                (
                    b"\x48\x8b\x05\0\0\0\0",
                    Some((3, Relative32, "_pointer", 4)),
                ),
                (
                    b"\x48\x8b\x3d\0\0\0\0\xff\x17",
                    Some((3, ThreadGot32, "_thread", -4)),
                ),
                (
                    b"\x48\x8b\x3d\0\0\0\0\xff\x17",
                    Some((3, ThreadGot32, "_thread_zero", -4)),
                ),
                (b"\xe8\0\0\0\0", Some((1, Call32, "_chosen", -4))),
                (b"\xe8\0\0\0\0", Some((1, Call32, "_private", -4))),
                (b"\x48\x8d\x0d\0\0\0\0", Some((3, Relative32, "_table", -4))),
                (b"\x31\xc0\x5b\xc3", None),
            ],
        );
        let weak = Linkage::Weak;
        main.function(TEXT, "_chosen", weak, &[(b"\xb8\x01\0\0\0\xc3", None)]);
        main.function(TEXT, "_private", local, &[(b"\xb8\0\x02\0\0\xc3", None)]);
        main.function(TEXT, "_unused", local, &[(b"\xb8dead\xc3", None)]);
        let section = main.section(CONST, SectionKind::ReadOnly, &[(b"hello\0", None)]);
        main.define("_text", (section, 0), local, data);
        let numbers: Vec<u8> = [1u32, 64, 1024].map(u32::to_le_bytes).concat();
        let section = main.section(CONST, SectionKind::ReadOnly, &[(&numbers, None)]);
        main.define("_numbers", (section, 0), Linkage::Hidden, data);
        let section = main.section(
            CONST,
            SectionKind::ReadOnly,
            &[
                (&[0; 8], Some((0, Relative32, "_numbers", 8))),
                (&[0; 8], Some((0, Relative64, "_numbers", 0))),
            ],
        );
        main.define("_table", (section, 0), local, data);
        let section = main.section("__DATA,__data", SectionKind::Data, &[(&[9, 3], None)]);
        main.define("_three", (section, 1), Linkage::Global, data);
        let section = main.section(
            "__DATA,__const",
            SectionKind::ReadOnlyWithRelocs,
            &[
                (&[0; 8], Some((0, Absolute64, "_numbers", 4))),
                (&[0; 8], Some((0, Absolute64, "_missing", 0))),
            ],
        );
        main.define("_pointer", (section, 0), local, data);
        let missing = main.symbol("_missing");
        main.0.symbols[missing as usize].linkage = weak;
        let bytes = [9, 0, 0, 0, 128, 0, 0, 0];
        let name = "__DATA,__thread_data";
        let section = main.section(name, SectionKind::ThreadData, &[(&bytes, None)]);
        main.define("_thread", (section, 4), local, SymbolKind::Thread);
        for (name, kind, symbol, symbol_kind) in [
            ("__DATA,__bss", SectionKind::Zeroed, "_zero", data),
            (
                "__DATA,__thread_bss",
                SectionKind::ThreadZeroed,
                "_thread_zero",
                SymbolKind::Thread,
            ),
        ] {
            let section = main.section(name, kind, &[]);
            main.0.sections[section as usize].zeroed = 64;
            main.define(symbol, (section, 0), local, symbol_kind);
        }
        unwind(
            &mut main,
            0x0201_0000,
            [b"\x10", b"\x0c\x07\x08\x90\x01\0\0"],
        );
        let debug: Part = (&[0; 8], Some((0, Absolute64, "_main", 0)));
        main.section("__DWARF,__debug_example", SectionKind::Debug, &[debug]);

        let mut other = Builder::new(Os::MacOs, Arch::X64);
        other.function(
            TEXT,
            "_chosen",
            Linkage::Global,
            &[(b"\xb8\0\x01\0\0\xc3", None)],
        );
        for object in [&mut main, &mut other] {
            let code = object.function(
                TEXT,
                "_shared",
                Linkage::Global,
                &[(b"\xb8\x07\0\0\0\xc3", None)],
            );
            let leader = object.symbol("_shared");
            object.group(code, Group::Any(leader));
        }
        [main.0, other.0]
    }

    fn sample_arm64() -> Object {
        let mut main = Builder::new(Os::MacOs, Arch::Arm64);
        let ret: Instruction = (0xd65f_03c0, None);
        main.arm64(
            TEXT,
            "_main",
            &[
                (0xa9be_7bfd, None),
                (0x9400_0000, Some((Branch26, "_strlen", 0))),
                (0x9400_0000, Some((Branch26, "_shared", 0))),
                (0x9400_0000, Some((Branch26, "_private", 0))),
                (0x9400_0000, Some((Branch26, "_main", 4))),
                (0x9000_0000, Some((Page21, "_numbers", 0x1234))),
                (0x9100_0000, Some((PageOffset12, "_numbers", 0x1234))),
                (0x9000_0008, Some((Page21, "_numbers", 0x1010))),
                (0x3940_0109, Some((PageOffset12, "_numbers", 0x1011))),
                (0x7940_0109, Some((PageOffset12, "_numbers", 0x1012))),
                (0xb940_0109, Some((PageOffset12, "_numbers", 0x1014))),
                (0xf940_0109, Some((PageOffset12, "_numbers", 0x1018))),
                (0x3dc0_0100, Some((PageOffset12, "_numbers", 0x1020))),
                (0x9000_0008, Some((GotPage21, "_imported_data", 0))),
                (0xf940_0108, Some((GotPageOffset12, "_imported_data", 0))),
                (0x9000_0000, Some((ThreadPage21, "_thread", 0))),
                (0xf940_0000, Some((ThreadPageOffset12, "_thread", 0))),
                (0xf940_0008, None),
                (0xd63f_0100, None),
                (0x9000_0008, Some((Page21, "_table", 0))),
                (0xa8c2_7bfd, None),
                ret,
            ],
        );
        main.arm64(TEXT, "_private", &[ret]);
        let private = main.symbol("_private");
        main.0.symbols[private as usize].linkage = Linkage::Local;
        let section = main.arm64(TEXT, "_shared", &[ret]);
        let leader = main.symbol("_shared");
        main.group(section, Group::Any(leader));
        let data = SymbolKind::Data;
        let section = main.section("__DATA,__data", SectionKind::Data, &[(&[7; 0x2000], None)]);
        main.define("_numbers", (section, 0), Linkage::Global, data);
        let section = main.section(
            "__DATA,__const",
            SectionKind::ReadOnlyWithRelocs,
            &[
                (&[0; 8], Some((0, Absolute64, "_numbers", 4))),
                (&[0; 8], Some((0, Relative64, "_numbers", 8))),
                (&[0; 4], Some((0, Relative32, "_numbers", 12))),
                (&[0; 4], Some((0, GotLoad32, "_imported_data", 0))),
            ],
        );
        main.define("_table", (section, 0), Linkage::Local, data);
        let bytes = [9, 0, 0, 0, 128, 0, 0, 0];
        let name = "__DATA,__thread_data";
        let section = main.section(name, SectionKind::ThreadData, &[(&bytes, None)]);
        main.define("_thread", (section, 4), Linkage::Local, SymbolKind::Thread);
        unwind(&mut main, 0x0200_0000, [b"\x1e", b"\x0c\x1f\0\0\0\0\0"]);
        main.0
    }

    #[test]
    #[ignore = "links with lld from RUSHC_LLVM_TOOLS into RUSHC_OBJECTS"]
    fn lld_links_programs() {
        let [main, other] = sample_x64();
        let main = save("main_x64.macho.o", &main);
        let other = save("other_x64.macho.o", &other);
        let arm64 = save("arm64.macho.o", &sample_arm64());
        let names = [TEXT, "__DATA,__const"];
        let after: [Part; 1] = [(b"\xc3", None)];
        let object = many_functions(Os::MacOs, names, "_main", &[], &after);
        let many = save("many.macho.o", &object);
        let library = main.with_file_name("libSystem.tbd");
        let targets = "targets: [ x86_64-macos, arm64-macos ]";
        let imports = "_strlen, _imported_data, _missing, __tlv_bootstrap, dyld_stub_binder";
        let stub = format!(
            "--- !tapi-tbd\ntbd-version: 4\n{targets}\n\
             install-name: '/usr/lib/libSystem.B.dylib'\n\
             exports:\n  - {targets}\n    symbols: [ {imports} ]\n...\n"
        );
        std::fs::write(&library, stub).unwrap();
        for (arch, version, objects) in [
            ("x86_64", "10.12", &[&main, &other][..]),
            ("x86_64", "10.12", &[&many][..]),
            ("arm64", "11.0", &[&arm64][..]),
        ] {
            let program = objects[0].with_extension("out");
            run(llvm_tool("gcc-ld/ld64.lld.exe")
                .args([
                    "-arch",
                    arch,
                    "-platform_version",
                    "macos",
                    version,
                    version,
                ])
                .args(["-dead_strip", "-fatal_warnings", "-o"])
                .arg(&program)
                .args(objects)
                .arg(&library));
            let listing = run(llvm_tool("llvm-objdump.exe").arg("--syms").arg(&program));
            assert!(listing.contains("_main"));
            assert!(!listing.contains("_unused"));
        }
    }
}
