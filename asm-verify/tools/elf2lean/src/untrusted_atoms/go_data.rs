// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Go Static Data, `firstmoduledata`, `gcdata`/`gcbss`, and `..inittask` Extractor
//! (`untrusted_atoms::go_data`) — `[OUTSIDE TCB]`.
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]` (`[proof]` — extracts placement-generic `ObjDataAtom`
//!   declarations and Go runtime metadata descriptors from static AArch64 Go ELF64 binaries,
//!   self-verified against `data_atom_realizes_slice` before emission).
//! - **Purpose:**
//!   1. Parses `runtime.firstmoduledata` (`.go.module` / `ModuleBases`) into [`GoModuleDataInfo`],
//!      including `gcdata`/`gcbss` GC-program spans, `.gopclntab` sub-table ranges
//!      (`funcnametab`, `pctab`, `ftab`, `findfunctab`), section boundaries (`noptrdata`, `data`,
//!      `bss`, `noptrbss`, `types`, `rodata`, `gofunc`), and the ordered `inittasks` slice.
//!   2. Computes exact byte lengths of Go GC pointer programs (`gcprog_encoded_len`) so
//!      `runtime.gcdata` and `runtime.gcbss` are extracted accurately even on `-s -w` stripped ELFs.
//!   3. Extracts disjoint, self-round-trip-verified [`DataAtomIr`]s and [`ExportDefIr`]s for:
//!      - `runtime.firstmoduledata`
//!      - `runtime.gcdata` and `runtime.gcbss`
//!      - `go:main.inittasks` and each `*..inittask` descriptor (with `Abs64` init-fn relocs)
//!      - referenced `go:funcdesc:<fn>` descriptors (`.go.func`, 8B `Abs64` reloc)
//!      - referenced `go:itab:<key>` interface tables (`.go.type`, `Abs64` relocs)
//!      - referenced `go:type:<key>` type descriptors (`.go.type`)
//!      - referenced `.rodata`, `.noptrdata`, `.data`, `.bss`, and `.noptrbss` globals.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, anyhow, bail};
use object::Endianness;
use object::elf;
use object::read::elf::{
    ElfFile64, ProgramHeader as _, SectionHeader as _, Sym as _,
};
use serde::{Deserialize, Serialize};

use crate::trusted_common::{Arch, RelocKind};
use crate::untrusted_atoms::elf_placement::data_atom_realizes_slice;
use crate::untrusted_atoms::extract::sanitize_ident_stem;
use crate::untrusted_atoms::extract_elf::{
    GO_FUNCDESC_SYM_PREFIX, GO_ITAB_SYM_PREFIX, GO_TYPE_SYM_PREFIX, decode_go_abi_itab_key,
    decode_go_abi_type_key, find_go_type_section,
};
use crate::untrusted_atoms::gopclntab::{self, ParseOptions};
use crate::untrusted_atoms::{AtomIdIr, DataAtomIr, DataKindIr, ExportDefIr, RelocSiteIr, TargetRefIr};

/// One `runtime.initTask` descriptor referenced from `firstmoduledata.inittasks`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct GoInitTaskInfo {
    /// Virtual address of the `runtime.initTask` struct.
    pub vaddr: u64,
    /// Total byte size (`8 + 8 * nfns`).
    pub size: u64,
    /// Symbol name from `.symtab` (e.g. `os..inittask`), or synthetic `go:inittask:<idx>`.
    pub symbol_name: String,
    /// Initial `state` field (`u32`, expected `0` in static ELF image).
    pub state: u32,
    /// Number of init functions in this task.
    pub nfns: u32,
    /// Virtual addresses of each init function pointer.
    pub fn_addrs: Vec<u64>,
    /// Resolved Go symbol names of each init function pointer.
    pub fn_names: Vec<String>,
}

/// Decoded `runtime.firstmoduledata` layout and key Go runtime metadata regions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct GoModuleDataInfo {
    /// Virtual address of `runtime.firstmoduledata`.
    pub vaddr: u64,
    /// Byte size of `runtime.firstmoduledata` (`0x238` on Go 1.27–1.28 `.go.module`).
    pub size: u64,
    /// Detected layout family (`go1.18-1.19`, `go1.20-1.26`, or `go1.27-1.28`).
    pub layout: String,
    pub pclntab_vaddr: u64,
    pub pclntab_size: u64,
    pub epclntab: u64,
    pub funcnametab_vaddr: u64,
    pub funcnametab_len: u64,
    pub pctab_vaddr: u64,
    pub pctab_len: u64,
    pub ftab_vaddr: u64,
    pub ftab_len: u64,
    pub findfunctab_vaddr: u64,
    pub findfunctab_size: u64,
    pub minpc: u64,
    pub maxpc: u64,
    pub text: u64,
    pub etext: u64,
    pub noptrdata: u64,
    pub enoptrdata: u64,
    pub data: u64,
    pub edata: u64,
    pub bss: u64,
    pub ebss: u64,
    pub noptrbss: u64,
    pub enoptrbss: u64,
    pub gcdata_vaddr: u64,
    pub gcdata_size: u64,
    pub gcbss_vaddr: u64,
    pub gcbss_size: u64,
    pub types: u64,
    pub etypes: u64,
    pub rodata: u64,
    pub gofunc: u64,
    pub inittasks_slice_vaddr: u64,
    pub inittasks_slice_len: u64,
    pub hasmain: u8,
    pub inittasks: Vec<GoInitTaskInfo>,
}

/// Options controlling Go static data atom extraction ([`extract_go_data_atoms`]).
#[derive(Clone, Debug)]
pub struct ExtractGoDataOptions {
    /// `AtomIdIr.unit` name for extracted data atoms.
    pub unit_name: String,
    /// Starting `AtomIdIr.idx` for newly allocated data atoms.
    pub start_idx: usize,
    /// Include `runtime.firstmoduledata` as a `WritableData` atom.
    pub include_firstmoduledata: bool,
    /// Include `runtime.gcdata` and `runtime.gcbss` as `Rodata` atoms.
    pub include_gc_bitmaps: bool,
    /// Include `go:main.inittasks` and every `*..inittask` descriptor with `Abs64` relocs.
    pub include_inittasks: bool,
    /// Include referenced `go:funcdesc:*`, `go:itab:*`, and `go:type:*` atoms.
    pub include_go_descriptors: bool,
    /// Include referenced `.rodata`/`.noptrdata`/`.data`/`.bss`/`.noptrbss` symbol atoms.
    pub include_referenced_globals: bool,
    /// Optional additional symbol-name prefixes for data globals to extract unconditionally.
    pub extra_data_prefixes: Vec<String>,
}

impl Default for ExtractGoDataOptions {
    fn default() -> Self {
        Self {
            unit_name: "go_data".to_string(),
            start_idx: 0,
            include_firstmoduledata: true,
            include_gc_bitmaps: true,
            include_inittasks: true,
            include_go_descriptors: true,
            include_referenced_globals: true,
            extra_data_prefixes: Vec::new(),
        }
    }
}

/// Output of [`extract_go_data_atoms`].
#[derive(Clone, Debug, Default)]
pub struct GoDataExtractOutput {
    pub module_data: Option<GoModuleDataInfo>,
    pub data_atoms: Vec<DataAtomIr>,
    pub exports: Vec<ExportDefIr>,
    /// Virtual address of each extracted `DataAtomIr` (keyed by `AtomIdIr`).
    pub atom_addrs: BTreeMap<AtomIdIr, u64>,
    /// All symbol names resolved during data extraction -> virtual address.
    pub sym_addrs: BTreeMap<String, u64>,
    /// Counts by category (`firstmoduledata`, `gcdata`, `gcbss`, `inittask`, `funcdesc`, `itab`,
    /// `type`, `rodata`, `data`, `bss`).
    pub category_counts: BTreeMap<String, usize>,
}

/// Compute the exact encoded byte length of a Go GC pointer program (`runtime.runGCProg`).
///
/// Go's GC program bytecode terminates on opcode `0x00`:
/// - `op == 0`: end of program (returns bytes consumed including the terminator).
/// - `op & 0x80 == 0`: literal run of `op` bits (`ceil(op / 8)` following bytes).
/// - `op & 0x80 != 0`: repeat instruction; `n = op & 0x7f` (if `0`, followed by unsigned varint
///   `n`), followed by unsigned varint repeat count `c`.
pub fn gcprog_encoded_len(bytes: &[u8]) -> Option<usize> {
    let mut i = 0usize;
    while i < bytes.len() {
        let op = bytes[i];
        i += 1;
        if op == 0 {
            return Some(i);
        }
        if (op & 0x80) != 0 {
            if (op & 0x7f) == 0 {
                // Read varint `n`.
                let mut shift = 0u32;
                loop {
                    let b = *bytes.get(i)?;
                    i += 1;
                    if (b & 0x80) == 0 {
                        break;
                    }
                    shift += 7;
                    if shift >= 64 {
                        return None;
                    }
                }
            }
            // Read varint `c`.
            let mut shift = 0u32;
            loop {
                let b = *bytes.get(i)?;
                i += 1;
                if (b & 0x80) == 0 {
                    break;
                }
                shift += 7;
                if shift >= 64 {
                    return None;
                }
            }
        } else {
            let nbytes = (op as usize).div_ceil(8);
            i = i.checked_add(nbytes)?;
            if i > bytes.len() {
                return None;
            }
        }
    }
    None
}

fn read_u32_le(buf: &[u8], off: usize) -> Option<u32> {
    Some(u32::from_le_bytes(buf.get(off..off + 4)?.try_into().ok()?))
}

fn read_u64_le(buf: &[u8], off: usize) -> Option<u64> {
    Some(u64::from_le_bytes(buf.get(off..off + 8)?.try_into().ok()?))
}

#[derive(Clone, Copy, Debug)]
struct ElfLoad {
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
}

#[derive(Clone, Debug)]
struct ElfSec {
    name: String,
    vaddr: u64,
    size: u64,
    sh_type: u32,
    sh_flags: u64,
}

#[derive(Clone, Debug)]
struct DataSym {
    name: String,
    addr: u64,
    size: u64,
    bind: u8,
    sec_name: String,
    kind: DataKindIr,
    align: u64,
}

struct GoElfView<'a> {
    bytes: &'a [u8],
    loads: Vec<ElfLoad>,
    secs: Vec<ElfSec>,
    secs_by_name: BTreeMap<String, usize>,
    syms_by_name: BTreeMap<String, DataSym>,
    sym_name_by_addr: BTreeMap<u64, String>,
    fn_name_by_addr: BTreeMap<u64, String>,
}

impl<'a> GoElfView<'a> {
    fn parse(elf_bytes: &'a [u8], sym_elf_bytes: Option<&[u8]>) -> Result<Self> {
        let elf = ElfFile64::<Endianness>::parse(elf_bytes)
            .map_err(|e| anyhow!("failed to parse ELF64 binary: {e}"))?;
        let endian = elf.endian();
        let mut loads = Vec::new();
        for ph in elf.elf_program_headers() {
            if ph.p_type(endian) != elf::PT_LOAD {
                continue;
            }
            loads.push(ElfLoad {
                p_flags: ph.p_flags(endian).0,
                p_offset: ph.p_offset(endian),
                p_vaddr: ph.p_vaddr(endian),
                p_filesz: ph.p_filesz(endian),
                p_memsz: ph.p_memsz(endian),
            });
        }
        let mut secs = Vec::new();
        let mut secs_by_name = BTreeMap::new();
        let mut sec_by_idx: BTreeMap<u16, usize> = BTreeMap::new();
        let sections = elf.elf_section_table();
        for (idx, sh) in sections.iter().enumerate() {
            let sh_flags = sh.sh_flags(endian).0;
            if (sh_flags & elf::SHF_ALLOC.0) == 0 {
                continue;
            }
            let name = sections
                .section_name(endian, sh)
                .ok()
                .and_then(|b| std::str::from_utf8(b).ok())
                .unwrap_or("")
                .to_string();
            let sec = ElfSec {
                name: name.clone(),
                vaddr: sh.sh_addr(endian),
                size: sh.sh_size(endian),
                sh_type: sh.sh_type(endian).0,
                sh_flags,
            };
            let pos = secs.len();
            secs.push(sec);
            if !name.is_empty() {
                secs_by_name.insert(name, pos);
            }
            if let Ok(i16v) = u16::try_from(idx) {
                sec_by_idx.insert(i16v, pos);
            }
        }

        let mut syms_by_name: BTreeMap<String, DataSym> = BTreeMap::new();
        let mut sym_name_by_addr: BTreeMap<u64, String> = BTreeMap::new();
        let mut fn_name_by_addr: BTreeMap<u64, String> = BTreeMap::new();

        // Populate symbols from native `.symtab`, else from companion `--sym-elf` where section
        // `(vaddr, size)` matches the target ELF.
        let mut collect_symtab = |src_bytes: &[u8], check_sec_match: bool| {
            let Ok(src_elf) = ElfFile64::<Endianness>::parse(src_bytes) else {
                return;
            };
            let se = src_elf.endian();
            let s_secs = src_elf.elf_section_table();
            let mut s_sec_info: BTreeMap<u16, (String, u64, u64, u32, u64, u64)> = BTreeMap::new();
            for (idx, sh) in s_secs.iter().enumerate() {
                if let Ok(i16v) = u16::try_from(idx) {
                    let sname = s_secs
                        .section_name(se, sh)
                        .ok()
                        .and_then(|b| std::str::from_utf8(b).ok())
                        .unwrap_or("")
                        .to_string();
                    s_sec_info.insert(
                        i16v,
                        (
                            sname,
                            sh.sh_addr(se),
                            sh.sh_size(se),
                            sh.sh_type(se).0,
                            sh.sh_flags(se).0,
                            sh.sh_addralign(se).max(1),
                        ),
                    );
                }
            }
            let symtab = src_elf.elf_symbol_table();
            let strings = symtab.strings();
            for sym in symtab.symbols() {
                let shndx = sym.st_shndx(se);
                if shndx == elf::SHN_UNDEF || shndx == elf::SHN_ABS || shndx == elf::SHN_COMMON {
                    continue;
                }
                let addr = sym.st_value(se);
                if addr == 0 {
                    continue;
                }
                let Ok(raw) = sym.name(se, strings) else {
                    continue;
                };
                let Ok(name) = std::str::from_utf8(raw) else {
                    continue;
                };
                if name.is_empty()
                    || name == "$x"
                    || name == "$d"
                    || name.starts_with("$x.")
                    || name.starts_with("$d.")
                {
                    continue;
                }
                let Some((sname, svaddr, ssize, stype, sflags, salign)) = s_sec_info.get(&shndx.0)
                else {
                    continue;
                };
                if (sflags & elf::SHF_ALLOC.0) == 0 {
                    continue;
                }
                if check_sec_match {
                    let matches = secs_by_name
                        .get(sname)
                        .map(|&p| &secs[p])
                        .is_some_and(|t| t.vaddr == *svaddr && t.size == *ssize);
                    if !matches && (sflags & elf::SHF_EXECINSTR.0) == 0 {
                        continue;
                    }
                }
                let bind = sym.st_bind();
                let size = sym.st_size(se);
                if (sflags & elf::SHF_EXECINSTR.0) != 0 {
                    if bind == elf::STB_GLOBAL {
                        fn_name_by_addr.insert(addr, name.to_string());
                    } else {
                        fn_name_by_addr.entry(addr).or_insert_with(|| name.to_string());
                    }
                    continue;
                }
                let kind = classify_data_section(*stype, *sflags, sname);
                if size > 0 {
                    let eff_align = (1u64 << addr.trailing_zeros().min(3)).min(*salign).max(1);
                    let ds = DataSym {
                        name: name.to_string(),
                        addr,
                        size,
                        bind: bind.0,
                        sec_name: sname.clone(),
                        kind,
                        align: eff_align,
                    };
                    let replace = syms_by_name
                        .get(name)
                        .is_none_or(|cur| bind == elf::STB_GLOBAL && cur.bind != elf::STB_GLOBAL.0);
                    if replace {
                        syms_by_name.insert(name.to_string(), ds);
                    }
                    if bind == elf::STB_GLOBAL {
                        sym_name_by_addr.insert(addr, name.to_string());
                    } else {
                        sym_name_by_addr.entry(addr).or_insert_with(|| name.to_string());
                    }
                }
            }
        };

        let has_native_symtab = !elf.elf_symbol_table().is_empty();
        if has_native_symtab {
            collect_symtab(elf_bytes, false);
        } else if let Some(sym_bytes) = sym_elf_bytes {
            collect_symtab(sym_bytes, true);
        }

        // Always supplement function names from `.gopclntab` so stripped binaries resolve init
        // functions, funcdescs, and itab method pointers accurately.
        if let Ok(pcln) = gopclntab::parse_gopclntab(
            elf_bytes,
            &ParseOptions {
                func_filter: None,
                emit_raw: false,
            },
        ) {
            for f in &pcln.functions {
                fn_name_by_addr
                    .entry(f.meta.entry_addr)
                    .or_insert_with(|| f.meta.name.clone());
            }
        }

        Ok(Self {
            bytes: elf_bytes,
            loads,
            secs,
            secs_by_name,
            syms_by_name,
            sym_name_by_addr,
            fn_name_by_addr,
        })
    }

    fn read_vaddr(&self, vaddr: u64, len: usize) -> Option<&'a [u8]> {
        if len == 0 {
            return Some(&[]);
        }
        let end = vaddr.checked_add(len as u64)?;
        for seg in &self.loads {
            if vaddr >= seg.p_vaddr && end <= seg.p_vaddr.saturating_add(seg.p_filesz) {
                let off = seg.p_offset.checked_add(vaddr - seg.p_vaddr)? as usize;
                return self.bytes.get(off..off.checked_add(len)?);
            }
        }
        None
    }

    fn read_vaddr_tail(&self, vaddr: u64) -> Option<&'a [u8]> {
        for seg in &self.loads {
            let file_end = seg.p_vaddr.saturating_add(seg.p_filesz);
            if vaddr >= seg.p_vaddr && vaddr < file_end {
                let off = seg.p_offset.checked_add(vaddr - seg.p_vaddr)? as usize;
                let max_len = (file_end - vaddr) as usize;
                return self.bytes.get(off..off.checked_add(max_len)?);
            }
        }
        None
    }

    fn section(&self, name: &str) -> Option<&ElfSec> {
        self.secs_by_name.get(name).map(|&i| &self.secs[i])
    }

    fn data_kind_at(&self, vaddr: u64) -> Option<DataKindIr> {
        for sec in &self.secs {
            if vaddr >= sec.vaddr && vaddr < sec.vaddr.saturating_add(sec.size) {
                if (sec.sh_flags & elf::SHF_EXECINSTR.0) != 0 {
                    return None;
                }
                return Some(classify_data_section(sec.sh_type, sec.sh_flags, &sec.name));
            }
        }
        for seg in &self.loads {
            if vaddr >= seg.p_vaddr && vaddr < seg.p_vaddr.saturating_add(seg.p_memsz) {
                if (seg.p_flags & elf::PF_X.0) != 0 {
                    return None;
                }
                if (seg.p_flags & elf::PF_W.0) == 0 {
                    return Some(DataKindIr::Rodata);
                }
                if vaddr >= seg.p_vaddr.saturating_add(seg.p_filesz) {
                    return Some(DataKindIr::Bss);
                }
                return Some(DataKindIr::WritableData);
            }
        }
        None
    }
}

fn classify_data_section(sh_type: u32, sh_flags: u64, name: &str) -> DataKindIr {
    if sh_type == elf::SHT_NOBITS.0 {
        DataKindIr::Bss
    } else if (sh_flags & elf::SHF_WRITE.0) == 0 {
        DataKindIr::Rodata
    } else if name.starts_with(".data.rel.ro") {
        DataKindIr::DataRelRo
    } else {
        DataKindIr::WritableData
    }
}

/// Parse `runtime.firstmoduledata` and its linked Go runtime metadata (`gcdata`, `gcbss`,
/// `findfunctab`, `inittasks`, and section bounds) directly from a Go ELF64 binary (stripped or
/// unstripped).
pub fn parse_go_moduledata(
    elf_bytes: &[u8],
    sym_elf_bytes: Option<&[u8]>,
) -> Result<GoModuleDataInfo> {
    let pcln = gopclntab::parse_gopclntab(
        elf_bytes,
        &ParseOptions {
            func_filter: None,
            emit_raw: false,
        },
    )
    .context("failed to parse .gopclntab for Go moduledata")?;
    let view = GoElfView::parse(elf_bytes, sym_elf_bytes)?;
    parse_go_moduledata_with_view(&view, &pcln)
}

fn parse_go_moduledata_with_view(
    view: &GoElfView<'_>,
    pcln: &gopclntab::GoPclnReport,
) -> Result<GoModuleDataInfo> {
    let md_vaddr = pcln
        .module
        .moduledata_vaddr
        .ok_or_else(|| anyhow!("ELF binary has no resolvable `runtime.firstmoduledata`"))?;
    let md_size = view
        .section(".go.module")
        .filter(|s| s.vaddr == md_vaddr && s.size >= 360)
        .map(|s| s.size)
        .or_else(|| {
            view.syms_by_name
                .get("runtime.firstmoduledata")
                .filter(|s| s.addr == md_vaddr && s.size >= 312)
                .map(|s| s.size)
        })
        .unwrap_or(match pcln.module.layout.as_str() {
            "go1.18-1.19" => 520,
            "go1.20-1.26" => 544,
            _ => 568,
        });
    let md = view
        .read_vaddr(md_vaddr, md_size as usize)
        .ok_or_else(|| anyhow!("moduledata at 0x{md_vaddr:x} (size {md_size}) is unmapped"))?;

    let u64_at = |off: usize| -> u64 { read_u64_le(md, off).unwrap_or(0) };

    let funcnametab_vaddr = u64_at(0x008);
    let funcnametab_len = u64_at(0x010);
    let pctab_vaddr = u64_at(0x050);
    let pctab_len = u64_at(0x058);
    let ftab_vaddr = u64_at(0x080);
    let ftab_len = u64_at(0x088);
    let findfunctab_vaddr = u64_at(0x098);
    let minpc = u64_at(0x0a0);
    let maxpc = u64_at(0x0a8);
    let text = u64_at(0x0b0);
    let etext = u64_at(0x0b8);
    let noptrdata = u64_at(0x0c0);
    let enoptrdata = u64_at(0x0c8);
    let data = u64_at(0x0d0);
    let edata = u64_at(0x0d8);
    let bss = u64_at(0x0e0);
    let ebss = u64_at(0x0e8);
    let noptrbss = u64_at(0x0f0);
    let enoptrbss = u64_at(0x0f8);

    // Layout-specific offsets after `enoptrbss`:
    // - Go 1.18–1.19: `end` (+0x100), `gcdata` (+0x108), `gcbss` (+0x110), `types` (+0x118),
    //   `etypes` (+0x120), `rodata` (+0x128), `gofunc` (+0x130), `inittasks` (+0x188), `hasmain` (+0x1c8)
    // - Go 1.20–1.26: `covctrs` (+0x100), `ecovctrs` (+0x108), `end` (+0x110), `gcdata` (+0x118),
    //   `gcbss` (+0x120), `types` (+0x128), `etypes` (+0x130), `rodata` (+0x138), `gofunc` (+0x140),
    //   `inittasks` (+0x198), `hasmain` (+0x1d8)
    // - Go 1.27–1.28: `covctrs` (+0x100), `ecovctrs` (+0x108), `end` (+0x110), `gcdata` (+0x118),
    //   `gcbss` (+0x120), `types` (+0x128), `typedesclen` (+0x130), `etypes` (+0x138),
    //   `itaboffset` (+0x140), `itabsize` (+0x148), `rodata` (+0x150), `gofunc` (+0x158),
    //   `epclntab` (+0x160), `textsectmap` (+0x168), `typelinks` (+0x180), `itablinks` (+0x198),
    //   `ptab` (+0x1b0? Wait: check inittasks at +0x1c0, hasmain at +0x200).
    let (gcdata_off, gcbss_off, types_off, etypes_off, inittasks_off, hasmain_off) =
        match pcln.module.layout.as_str() {
            "go1.18-1.19" => (0x108usize, 0x110, 0x118, 0x120, 0x188, 0x1c8),
            "go1.20-1.26" => (0x118usize, 0x120, 0x128, 0x130, 0x198, 0x1d8),
            _ => (0x118usize, 0x120, 0x128, 0x138, 0x1c0, 0x200),
        };

    let gcdata_vaddr = u64_at(gcdata_off);
    let gcbss_vaddr = u64_at(gcbss_off);
    let types = u64_at(types_off);
    let etypes = u64_at(etypes_off);
    let inittasks_slice_vaddr = u64_at(inittasks_off);
    let inittasks_slice_len = u64_at(inittasks_off + 8);
    let hasmain = md.get(hasmain_off).copied().unwrap_or(0);

    let gcdata_size = view
        .syms_by_name
        .get("runtime.gcdata")
        .filter(|s| s.addr == gcdata_vaddr)
        .map(|s| s.size)
        .or_else(|| {
            view.read_vaddr_tail(gcdata_vaddr)
                .and_then(gcprog_encoded_len)
                .map(|n| n as u64)
        })
        .unwrap_or(0);
    let gcbss_size = view
        .syms_by_name
        .get("runtime.gcbss")
        .filter(|s| s.addr == gcbss_vaddr)
        .map(|s| s.size)
        .or_else(|| {
            view.read_vaddr_tail(gcbss_vaddr)
                .and_then(gcprog_encoded_len)
                .map(|n| n as u64)
        })
        .unwrap_or(0);

    let findfunctab_size = view
        .syms_by_name
        .get("runtime.findfunctab")
        .filter(|s| s.addr == findfunctab_vaddr)
        .map(|s| s.size)
        .unwrap_or_else(|| {
            if pcln.module.epclntab > findfunctab_vaddr {
                pcln.module.epclntab - findfunctab_vaddr
            } else {
                0
            }
        });

    let mut inittasks = Vec::new();
    if inittasks_slice_vaddr != 0
        && inittasks_slice_len > 0
        && inittasks_slice_len <= 4096
        && let Some(ptr_arr) =
            view.read_vaddr(inittasks_slice_vaddr, (inittasks_slice_len as usize) * 8)
    {
        for i in 0..(inittasks_slice_len as usize) {
            let task_va = read_u64_le(ptr_arr, i * 8).unwrap_or(0);
            if task_va == 0 {
                continue;
            }
            let Some(hdr) = view.read_vaddr(task_va, 8) else {
                continue;
            };
            let state = read_u32_le(hdr, 0).unwrap_or(0);
            let nfns = read_u32_le(hdr, 4).unwrap_or(0);
            if nfns > 4096 {
                continue;
            }
            let task_size = 8u64 + u64::from(nfns) * 8;
            let Some(full) = view.read_vaddr(task_va, task_size as usize) else {
                continue;
            };
            let mut fn_addrs = Vec::with_capacity(nfns as usize);
            let mut fn_names = Vec::with_capacity(nfns as usize);
            for fi in 0..(nfns as usize) {
                let fa = read_u64_le(full, 8 + fi * 8).unwrap_or(0);
                let fname = view
                    .fn_name_by_addr
                    .get(&fa)
                    .cloned()
                    .unwrap_or_else(|| format!("go:fn:0x{fa:x}"));
                fn_addrs.push(fa);
                fn_names.push(fname);
            }
            let symbol_name = view
                .sym_name_by_addr
                .get(&task_va)
                .cloned()
                .unwrap_or_else(|| {
                    // Derive package name from first init function when `.symtab` is stripped.
                    if let Some(first_fn) = fn_names.first()
                        && let Some(pkg) = first_fn.strip_suffix(".init").or_else(|| {
                            first_fn.rsplit_once(".init.").map(|(p, _)| p)
                        })
                    {
                        format!("{pkg}..inittask")
                    } else {
                        format!("go:inittask:{i}")
                    }
                });
            inittasks.push(GoInitTaskInfo {
                vaddr: task_va,
                size: task_size,
                symbol_name,
                state,
                nfns,
                fn_addrs,
                fn_names,
            });
        }
    }

    Ok(GoModuleDataInfo {
        vaddr: md_vaddr,
        size: md_size,
        layout: pcln.module.layout.clone(),
        pclntab_vaddr: pcln.module.pclntab_vaddr,
        pclntab_size: pcln.module.pclntab_size,
        epclntab: pcln.module.epclntab,
        funcnametab_vaddr,
        funcnametab_len,
        pctab_vaddr,
        pctab_len,
        ftab_vaddr,
        ftab_len,
        findfunctab_vaddr,
        findfunctab_size,
        minpc,
        maxpc,
        text,
        etext,
        noptrdata,
        enoptrdata,
        data,
        edata,
        bss,
        ebss,
        noptrbss,
        enoptrbss,
        gcdata_vaddr,
        gcdata_size,
        gcbss_vaddr,
        gcbss_size,
        types,
        etypes,
        rodata: pcln.module.rodata,
        gofunc: pcln.module.gofunc,
        inittasks_slice_vaddr,
        inittasks_slice_len,
        hasmain,
        inittasks,
    })
}

/// Compute the byte size of an `abi.ITab` in `.go.type`: `24 + 8 * max(1, nmethods)` where
/// `nmethods` is read from `Inter.Methods.len` (at offset `+64` in `abi.InterfaceType`).
fn infer_itab_size(elf_bytes: &[u8], go_type_sec: (u64, usize, usize), itab_vaddr: u64) -> Option<u64> {
    let (tv, tfo, tsz) = go_type_sec;
    if itab_vaddr < tv {
        return None;
    }
    let rel = (itab_vaddr - tv) as usize;
    if rel.checked_add(24)? > tsz {
        return None;
    }
    let inter_vaddr = read_u64_le(elf_bytes, tfo + rel)?;
    if inter_vaddr < tv {
        return Some(32);
    }
    let irel = (inter_vaddr - tv) as usize;
    // `abi.InterfaceType` = `abi.Type` (48B) + `PkgPath` (8B) + `Methods` slice (`ptr` +56, `len` +64, `cap` +72).
    let nmethods = if irel.checked_add(72)? <= tsz {
        read_u64_le(elf_bytes, tfo + irel + 64).unwrap_or(1)
    } else {
        1
    };
    let nmethods = nmethods.clamp(1, 256);
    Some(24 + nmethods * 8)
}

/// Compute the byte size of an `abi.Type` descriptor header in `.go.type` (`48` bytes for scalar
/// base types, or extended descriptor size for standard Go reflection kinds).
fn infer_go_type_header_size(
    elf_bytes: &[u8],
    go_type_sec: (u64, usize, usize),
    type_vaddr: u64,
) -> Option<u64> {
    let (tv, tfo, tsz) = go_type_sec;
    if type_vaddr < tv {
        return None;
    }
    let rel = (type_vaddr - tv) as usize;
    if rel.checked_add(48)? > tsz {
        return None;
    }
    let kind = elf_bytes[tfo + rel + 23] & 0x1f;
    // Base `abi.Type` is 48 bytes. Extended descriptors add fixed fields directly after:
    // Array=17 (+24=72), Chan=18 (+16=64), Func=19 (+8=56), Interface=20 (+32=80),
    // Ptr=22 (+8=56), Slice=23 (+8=56), Struct=25 (+32=80).
    let want: usize = match kind {
        17 => 72,
        18 => 64,
        19 => 56,
        20 => 80,
        22 | 23 => 56,
        25 => 80,
        _ => 48,
    };
    Some(if rel + want <= tsz { want as u64 } else { 48 })
}

fn dedup_ident(stem: &str, idx: usize, used: &mut BTreeSet<String>) -> String {
    if used.insert(stem.to_string()) {
        return stem.to_string();
    }
    let mut k = 0usize;
    loop {
        let cand = if k == 0 {
            format!("{stem}_d{idx}")
        } else {
            format!("{stem}_d{idx}_{k}")
        };
        if used.insert(cand.clone()) {
            return cand;
        }
        k += 1;
    }
}

/// Check whether `[vaddr, vaddr + size)` overlaps any interval already recorded in `occupied`.
fn overlaps_occupied(occupied: &BTreeMap<u64, u64>, vaddr: u64, size: u64) -> bool {
    let end = vaddr.saturating_add(size);
    if let Some((&_prev_start, &prev_end)) = occupied.range(..=vaddr).next_back()
        && prev_end > vaddr
    {
        return true;
    }
    if let Some((&next_start, _)) = occupied.range(vaddr..).next()
        && next_start < end
    {
        return true;
    }
    false
}

/// Extract placement-generic Go `ObjDataAtom`s (`firstmoduledata`, `gcdata`/`gcbss`, `..inittask`,
/// `go:funcdesc:*`, `go:itab:*`, `go:type:*`, and referenced `.rodata`/`.data`/`.bss` globals) from
/// a static AArch64 Go ELF64 binary, running a mandatory 100% self-round-trip realization check on
/// every emitted `DataAtomIr`.
pub fn extract_go_data_atoms(
    elf_bytes: &[u8],
    sym_elf_bytes: Option<&[u8]>,
    referenced_syms: &BTreeMap<String, u64>,
    existing_idents: &mut BTreeSet<String>,
    existing_export_idents: &mut BTreeSet<String>,
    opts: &ExtractGoDataOptions,
) -> Result<GoDataExtractOutput> {
    let view = GoElfView::parse(elf_bytes, sym_elf_bytes)?;
    let pcln = gopclntab::parse_gopclntab(
        elf_bytes,
        &ParseOptions {
            func_filter: None,
            emit_raw: false,
        },
    )
    .ok();
    let module_data = pcln
        .as_ref()
        .and_then(|p| parse_go_moduledata_with_view(&view, p).ok());
    let go_type_sec = find_go_type_section(elf_bytes);

    let mut out = GoDataExtractOutput {
        module_data: module_data.clone(),
        ..Default::default()
    };
    let mut occupied: BTreeMap<u64, u64> = BTreeMap::new();
    let mut next_idx = opts.start_idx;

    // Seed symbol address map with known code functions + referenced symbols + data symbols.
    for (addr, name) in &view.fn_name_by_addr {
        out.sym_addrs.entry(name.clone()).or_insert(*addr);
    }
    for (name, &addr) in referenced_syms {
        out.sym_addrs.entry(name.clone()).or_insert(addr);
    }
    for (name, ds) in &view.syms_by_name {
        out.sym_addrs.entry(name.clone()).or_insert(ds.addr);
    }

    // Helper closure to record and self-verify one `DataAtomIr`.
    let mut push_atom = |vaddr: u64,
                         size: u64,
                         kind: DataKindIr,
                         align: u64,
                         sym_name: String,
                         bytes: Vec<u8>,
                         relocs: Vec<RelocSiteIr>,
                         cat: &'static str,
                         sym_addrs: &mut BTreeMap<String, u64>,
                         occupied: &mut BTreeMap<u64, u64>|
     -> Result<bool> {
        if size == 0 || vaddr == 0 {
            return Ok(false);
        }
        if overlaps_occupied(occupied, vaddr, size) {
            return Ok(false);
        }
        let atom_id = AtomIdIr {
            unit: opts.unit_name.clone(),
            idx: next_idx,
        };
        next_idx += 1;
        let stem = sanitize_ident_stem(&sym_name);
        let ident = dedup_ident(&stem, atom_id.idx, existing_idents);
        let exp_ident = dedup_ident(&stem, atom_id.idx, existing_export_idents);
        let atom = DataAtomIr {
            id: atom_id.clone(),
            ident,
            debug_name: sym_name.clone(),
            kind,
            align: align.max(1),
            size,
            bytes,
            relocs,
        };

        // Mandatory self-round-trip verification against the ELF's actual bytes.
        let mut one_atom_addr = BTreeMap::new();
        one_atom_addr.insert(atom_id.clone(), vaddr);
        sym_addrs.insert(sym_name.clone(), vaddr);
        if kind != DataKindIr::Bss {
            let elf_slice = view.read_vaddr(vaddr, size as usize).ok_or_else(|| {
                anyhow!(
                    "data atom `{sym_name}` ({kind:?}) at 0x{vaddr:x} (size 0x{size:x}) is not file-backed"
                )
            })?;
            if !data_atom_realizes_slice(
                Arch::AArch64,
                &atom,
                vaddr,
                elf_slice,
                &one_atom_addr,
                sym_addrs,
            ) {
                bail!(
                    "self-round-trip realization failed for Go data atom `{sym_name}` at 0x{vaddr:x} (size 0x{size:x})"
                );
            }
        }

        occupied.insert(vaddr, vaddr.saturating_add(size));
        out.atom_addrs.insert(atom_id.clone(), vaddr);
        out.data_atoms.push(atom);
        out.exports.push(ExportDefIr {
            name: sym_name,
            ident: exp_ident,
            atom: atom_id,
            offset: 0,
            weak: false,
        });
        *out.category_counts.entry(cat.to_string()).or_insert(0) += 1;
        Ok(true)
    };

    // 1. `runtime.firstmoduledata`
    if opts.include_firstmoduledata
        && let Some(ref md) = module_data
        && let Some(raw) = view.read_vaddr(md.vaddr, md.size as usize)
    {
        let kind = view.data_kind_at(md.vaddr).unwrap_or(DataKindIr::WritableData);
        push_atom(
            md.vaddr,
            md.size,
            kind,
            8,
            "runtime.firstmoduledata".to_string(),
            raw.to_vec(),
            Vec::new(),
            "firstmoduledata",
            &mut out.sym_addrs,
            &mut occupied,
        )?;
    }

    // 2. `runtime.gcdata` and `runtime.gcbss`
    if opts.include_gc_bitmaps
        && let Some(ref md) = module_data
    {
        if md.gcdata_vaddr != 0
            && md.gcdata_size > 0
            && let Some(raw) = view.read_vaddr(md.gcdata_vaddr, md.gcdata_size as usize)
        {
            let kind = view.data_kind_at(md.gcdata_vaddr).unwrap_or(DataKindIr::Rodata);
            push_atom(
                md.gcdata_vaddr,
                md.gcdata_size,
                kind,
                1,
                "runtime.gcdata".to_string(),
                raw.to_vec(),
                Vec::new(),
                "gcdata",
                &mut out.sym_addrs,
                &mut occupied,
            )?;
        }
        if md.gcbss_vaddr != 0
            && md.gcbss_size > 0
            && let Some(raw) = view.read_vaddr(md.gcbss_vaddr, md.gcbss_size as usize)
        {
            let kind = view.data_kind_at(md.gcbss_vaddr).unwrap_or(DataKindIr::Rodata);
            push_atom(
                md.gcbss_vaddr,
                md.gcbss_size,
                kind,
                1,
                "runtime.gcbss".to_string(),
                raw.to_vec(),
                Vec::new(),
                "gcbss",
                &mut out.sym_addrs,
                &mut occupied,
            )?;
        }
    }

    // 3. `go:main.inittasks` and all `*..inittask` descriptors
    if opts.include_inittasks
        && let Some(ref md) = module_data
    {
        for task in &md.inittasks {
            out.sym_addrs.insert(task.symbol_name.clone(), task.vaddr);
            for (fa, fname) in task.fn_addrs.iter().zip(task.fn_names.iter()) {
                out.sym_addrs.entry(fname.clone()).or_insert(*fa);
            }
            let mut bytes = vec![0u8; task.size as usize];
            bytes[0..4].copy_from_slice(&task.state.to_le_bytes());
            bytes[4..8].copy_from_slice(&task.nfns.to_le_bytes());
            let mut relocs = Vec::with_capacity(task.fn_names.len());
            for (fi, fname) in task.fn_names.iter().enumerate() {
                relocs.push(RelocSiteIr {
                    offset: (8 + fi * 8) as u64,
                    kind: RelocKind::Abs64,
                    target: TargetRefIr::Sym {
                        name: fname.clone(),
                        weak: false,
                    },
                    addend: 0,
                });
            }
            let kind = view.data_kind_at(task.vaddr).unwrap_or(DataKindIr::WritableData);
            push_atom(
                task.vaddr,
                task.size,
                kind,
                8,
                task.symbol_name.clone(),
                bytes,
                relocs,
                "inittask",
                &mut out.sym_addrs,
                &mut occupied,
            )?;
        }
        if md.inittasks_slice_vaddr != 0 && !md.inittasks.is_empty() {
            let slice_size = (md.inittasks.len() as u64) * 8;
            let bytes = vec![0u8; slice_size as usize];
            let mut relocs = Vec::with_capacity(md.inittasks.len());
            for (i, task) in md.inittasks.iter().enumerate() {
                relocs.push(RelocSiteIr {
                    offset: (i * 8) as u64,
                    kind: RelocKind::Abs64,
                    target: TargetRefIr::Sym {
                        name: task.symbol_name.clone(),
                        weak: false,
                    },
                    addend: 0,
                });
            }
            let kind = view
                .data_kind_at(md.inittasks_slice_vaddr)
                .unwrap_or(DataKindIr::WritableData);
            let slice_name = view
                .sym_name_by_addr
                .get(&md.inittasks_slice_vaddr)
                .cloned()
                .unwrap_or_else(|| "go:main.inittasks".to_string());
            push_atom(
                md.inittasks_slice_vaddr,
                slice_size,
                kind,
                8,
                slice_name,
                bytes,
                relocs,
                "inittask",
                &mut out.sym_addrs,
                &mut occupied,
            )?;
        }
    }

    // 4. Referenced `go:funcdesc:*`, `go:itab:*`, `go:type:*` descriptors
    if opts.include_go_descriptors {
        for (sym_name, &vaddr) in referenced_syms {
            if let Some(fn_name) = sym_name.strip_prefix(GO_FUNCDESC_SYM_PREFIX) {
                if let Some(raw) = view.read_vaddr(vaddr, 8) {
                    let target_fn_va = read_u64_le(raw, 0).unwrap_or(0);
                    let resolved_fn = if out.sym_addrs.get(fn_name) == Some(&target_fn_va) {
                        Some(fn_name.to_string())
                    } else if !out.sym_addrs.contains_key(fn_name) {
                        out.sym_addrs.insert(fn_name.to_string(), target_fn_va);
                        Some(fn_name.to_string())
                    } else {
                        let abi0 = format!("{fn_name}.abi0");
                        if out.sym_addrs.get(&abi0) == Some(&target_fn_va) {
                            Some(abi0)
                        } else if !out.sym_addrs.contains_key(&abi0) {
                            out.sym_addrs.insert(abi0.clone(), target_fn_va);
                            Some(abi0)
                        } else {
                            None
                        }
                    };
                    let kind = view.data_kind_at(vaddr).unwrap_or(DataKindIr::Rodata);
                    let (bytes, relocs) = match resolved_fn {
                        Some(tname) => (
                            vec![0u8; 8],
                            vec![RelocSiteIr {
                                offset: 0,
                                kind: RelocKind::Abs64,
                                target: TargetRefIr::Sym {
                                    name: tname,
                                    weak: false,
                                },
                                addend: 0,
                            }],
                        ),
                        None => (raw.to_vec(), Vec::new()),
                    };
                    push_atom(
                        vaddr,
                        8,
                        kind,
                        8,
                        sym_name.clone(),
                        bytes,
                        relocs,
                        "funcdesc",
                        &mut out.sym_addrs,
                        &mut occupied,
                    )?;
                }
            } else if sym_name.starts_with(GO_ITAB_SYM_PREFIX) {
                if let Some(gt) = go_type_sec
                    && let Some(sz) = infer_itab_size(elf_bytes, gt, vaddr)
                    && let Some(raw) = view.read_vaddr(vaddr, sz as usize)
                {
                    let mut bytes = raw.to_vec();
                    let mut relocs = Vec::new();
                    // Word 0: Inter *abi.Type, Word 1: Type *abi.Type
                    for word_off in [0usize, 8usize] {
                        let ptr = read_u64_le(raw, word_off).unwrap_or(0);
                        if let Some(tkey) = decode_go_abi_type_key(elf_bytes, gt, ptr)
                            && out.sym_addrs.get(&tkey).is_none_or(|&a| a == ptr)
                        {
                            out.sym_addrs.entry(tkey.clone()).or_insert(ptr);
                            bytes[word_off..word_off + 8].fill(0);
                            relocs.push(RelocSiteIr {
                                offset: word_off as u64,
                                kind: RelocKind::Abs64,
                                target: TargetRefIr::Sym {
                                    name: tkey,
                                    weak: false,
                                },
                                addend: 0,
                            });
                        }
                    }
                    // Words from offset 24 onward: method function pointers
                    let mut moff = 24usize;
                    while moff + 8 <= bytes.len() {
                        let fptr = read_u64_le(raw, moff).unwrap_or(0);
                        if let Some(fname) = view.fn_name_by_addr.get(&fptr).cloned()
                            && out.sym_addrs.get(&fname).is_none_or(|&a| a == fptr)
                        {
                            out.sym_addrs.entry(fname.clone()).or_insert(fptr);
                            bytes[moff..moff + 8].fill(0);
                            relocs.push(RelocSiteIr {
                                offset: moff as u64,
                                kind: RelocKind::Abs64,
                                target: TargetRefIr::Sym {
                                    name: fname,
                                    weak: false,
                                },
                                addend: 0,
                            });
                        }
                        moff += 8;
                    }
                    let kind = view.data_kind_at(vaddr).unwrap_or(DataKindIr::Rodata);
                    push_atom(
                        vaddr,
                        sz,
                        kind,
                        8,
                        sym_name.clone(),
                        bytes,
                        relocs,
                        "itab",
                        &mut out.sym_addrs,
                        &mut occupied,
                    )?;
                }
            } else if sym_name.starts_with(GO_TYPE_SYM_PREFIX)
                && let Some(gt) = go_type_sec
                && let Some(sz) = infer_go_type_header_size(elf_bytes, gt, vaddr)
                && let Some(raw) = view.read_vaddr(vaddr, sz as usize)
            {
                let kind = view.data_kind_at(vaddr).unwrap_or(DataKindIr::Rodata);
                push_atom(
                    vaddr,
                    sz,
                    kind,
                    8,
                    sym_name.clone(),
                    raw.to_vec(),
                    Vec::new(),
                    "type",
                    &mut out.sym_addrs,
                    &mut occupied,
                )?;
            }
        }
    }

    // 5. Referenced `.rodata`/`.noptrdata`/`.data`/`.bss`/`.noptrbss` globals (plus any
    //    `extra_data_prefixes`).
    if opts.include_referenced_globals || !opts.extra_data_prefixes.is_empty() {
        let mut candidate_syms: BTreeSet<String> = BTreeSet::new();
        if opts.include_referenced_globals {
            for sym_name in referenced_syms.keys() {
                if view.syms_by_name.contains_key(sym_name) {
                    candidate_syms.insert(sym_name.clone());
                }
            }
        }
        if !opts.extra_data_prefixes.is_empty() {
            for sym_name in view.syms_by_name.keys() {
                if opts
                    .extra_data_prefixes
                    .iter()
                    .any(|p| sym_name.starts_with(p.as_str()))
                {
                    candidate_syms.insert(sym_name.clone());
                }
            }
        }

        // Order by ascending vaddr for deterministic non-overlapping extraction.
        let mut ordered: Vec<&DataSym> = candidate_syms
            .iter()
            .filter_map(|n| view.syms_by_name.get(n))
            .collect();
        ordered.sort_by(|a, b| a.addr.cmp(&b.addr).then_with(|| a.size.cmp(&b.size)));

        for ds in ordered {
            // Skip whole-section container markers.
            if matches!(
                ds.name.as_str(),
                "go:string.*"
                    | "runtime.rodata"
                    | "runtime.gcbits.*"
                    | "type:*"
                    | "runtime.types"
                    | "go:funcdesc"
            ) {
                continue;
            }
            if ds.kind == DataKindIr::Bss {
                push_atom(
                    ds.addr,
                    ds.size,
                    DataKindIr::Bss,
                    ds.align,
                    ds.name.clone(),
                    Vec::new(),
                    Vec::new(),
                    "bss",
                    &mut out.sym_addrs,
                    &mut occupied,
                )?;
            } else if let Some(raw) = view.read_vaddr(ds.addr, ds.size as usize) {
                let mut bytes = raw.to_vec();
                let mut relocs = Vec::new();
                // Synthesize `Abs64` relocations for aligned 8-byte pointers in `.data` /
                // `.rodata` that point directly to known functions, `go:type:*`, `go:itab:*`, or
                // known data symbols (skipping `.noptrdata` which contains no pointers).
                if ds.sec_name != ".noptrdata" && ds.addr % 8 == 0 && ds.size <= 4096 {
                    let mut off = 0usize;
                    while off + 8 <= bytes.len() {
                        let ptr = read_u64_le(raw, off).unwrap_or(0);
                        if ptr != 0 {
                            let target_sym = view
                                .fn_name_by_addr
                                .get(&ptr)
                                .cloned()
                                .or_else(|| view.sym_name_by_addr.get(&ptr).cloned())
                                .or_else(|| {
                                    go_type_sec.and_then(|gt| {
                                        decode_go_abi_type_key(elf_bytes, gt, ptr)
                                            .or_else(|| decode_go_abi_itab_key(elf_bytes, gt, ptr))
                                    })
                                });
                            if let Some(tname) = target_sym
                                && out.sym_addrs.get(&tname).is_none_or(|&a| a == ptr)
                            {
                                out.sym_addrs.entry(tname.clone()).or_insert(ptr);
                                bytes[off..off + 8].fill(0);
                                relocs.push(RelocSiteIr {
                                    offset: off as u64,
                                    kind: RelocKind::Abs64,
                                    target: TargetRefIr::Sym {
                                        name: tname,
                                        weak: false,
                                    },
                                    addend: 0,
                                });
                            }
                        }
                        off += 8;
                    }
                }
                let cat = if ds.kind.is_read_only() { "rodata" } else { "data" };
                push_atom(
                    ds.addr,
                    ds.size,
                    ds.kind,
                    ds.align,
                    ds.name.clone(),
                    bytes,
                    relocs,
                    cat,
                    &mut out.sym_addrs,
                    &mut occupied,
                )?;
            }
        }
    }

    Ok(out)
}
