#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arch {
    X64,
    Arm64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Os {
    Windows,
    Linux,
    MacOs,
}

pub type SectionId = u32;
pub type SymbolId = u32;

#[derive(Debug)]
pub struct Object {
    pub arch: Arch,
    pub os: Os,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Debug)]
pub struct Section {
    pub name: String,
    pub kind: SectionKind,
    pub align: u32,
    pub data: Vec<u8>,
    pub zeroed: u64,
    pub relocs: Vec<Reloc>,
    pub group: Option<Group>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Group {
    Any(SymbolId),
    With(SectionId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Linkage {
    Local,
    Hidden,
    Global,
    Weak,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolKind {
    Function,
    Data,
    Thread,
}

#[derive(Debug)]
pub struct Symbol {
    pub name: String,
    pub place: Option<(SectionId, u64)>,
    pub size: u64,
    pub linkage: Linkage,
    pub kind: SymbolKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reloc {
    pub at: u64,
    pub kind: RelocKind,
    pub symbol: SymbolId,
    pub addend: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
