// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Direct Static AArch64 ELF64 `CodeAtom` + Go `ObjDataAtom` Extractor & Differential Verifier
//! (`untrusted_atoms::extract_elf`) — `[OUTSIDE TCB]`.
//!
//! Extracts placement-generic [`CodeAtomIr`]s, Go [`DataAtomIr`]s, and [`ExportDefIr`]s directly
//! from a linked static AArch64 `ET_EXEC` ELF64 binary (both unstripped and `-s -w` stripped Go
//! executables via unified `.gopclntab` decoding), supports reachable call-graph cone slicing,
//! verifies 100% exact self-round-trip byte realization, and optionally cross-checks extracted
//! atoms against a second static ELF64 binary.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use anyhow::{Context, Result, bail};
use object::Endianness;
use object::elf;
use object::read::elf::{
    ElfFile64, FileHeader as _, ProgramHeader as _, SectionHeader as _, Sym as _,
};

use crate::trusted_common::RelocKind;
use crate::untrusted_atoms::aarch64_reloc::{
    decode_adr_target, decode_adrp_page, decode_branch26_target, decode_imm19_target,
    decode_lo12_scaled, decode_tstbr14_target, is_add_imm64, is_adr, is_adrp, is_bl,
    is_cond_branch_imm19, is_ldr_literal, is_ldst_unsigned_imm, is_tst_branch_imm14, is_uncond_b,
    ldst_reloc_kind_for_scale, ldst_unsigned_writes_gp_rt, mask_reloc_word, word_of_bytes_le,
};
use crate::untrusted_atoms::elf_placement::code_atom_realizes_slice;
use crate::untrusted_atoms::extract::sanitize_ident_stem;
use crate::untrusted_atoms::go_data::{
    ExtractGoDataOptions, GoModuleDataInfo, extract_go_data_atoms, parse_go_moduledata,
};
use crate::untrusted_atoms::gopclntab::{self, ParseOptions};
use crate::untrusted_atoms::{
    AtomBundle, AtomIdIr, CodeAtomIr, ExportDefIr, RelocSiteIr, TargetRefIr,
};

/// Prefix for synthetic placement-generic function-descriptor symbols in `.go.func`.
pub const GO_FUNCDESC_SYM_PREFIX: &str = "go:funcdesc:";
/// Prefix for synthetic placement-generic `abi.Type` symbols in `.go.type`.
pub const GO_TYPE_SYM_PREFIX: &str = "go:type:";
/// Prefix for synthetic placement-generic `abi.ITab` symbols in `.go.type`.
pub const GO_ITAB_SYM_PREFIX: &str = "go:itab:";
/// Prefix for synthetic placement-generic anonymous container/rodata target symbols.
pub const GO_ANON_SYM_PREFIX: &str = "go:anon:";

/// Configuration for [`extract_atoms_from_elf`].
#[derive(Clone, Debug)]
pub struct ExtractElfOptions {
    /// `AtomIdIr.unit` name for extracted atoms (typically the stem of the source ELF path).
    pub unit_name: String,
    /// Symbol-name prefix filters (empty selects all executable functions unless `roots` is set).
    pub prefixes: Vec<String>,
    /// Optional root function symbols (exact name or prefix ending in `.`) for reachable
    /// call-graph cone slicing.
    pub roots: Vec<String>,
    /// When `true` and `roots` is non-empty, restrict extracted functions to the transitive
    /// reachable call-graph cone from `roots` (discovered via `.gopclntab` direct calls and
    /// synthesized AArch64 relocations).
    pub cone_only: bool,
    /// Whether to rewrite unique strong intra-bundle symbol references to `TargetRefIr::Atom`.
    pub bind_strong_exports: bool,
    /// When `true`, also extract Go static `ObjDataAtom`s (`firstmoduledata`, `gcdata`/`gcbss`,
    /// `..inittask`, referenced `go:funcdesc`/`go:itab`/`go:type`, and `.rodata`/`.data`/`.bss`
    /// globals).
    pub extract_data: bool,
    /// Optional additional data-symbol prefixes extracted when `extract_data` is enabled.
    pub extra_data_prefixes: Vec<String>,
    /// Optional companion unstripped ELF supplying `.symtab` symbols when the input ELF is
    /// stripped (`-s -w`). Extraction still works when `None` via `.gopclntab` + `moduledata`.
    pub sym_elf_bytes: Option<Vec<u8>>,
}

impl Default for ExtractElfOptions {
    fn default() -> Self {
        Self {
            unit_name: "elf".to_string(),
            prefixes: Vec::new(),
            roots: Vec::new(),
            cone_only: false,
            bind_strong_exports: false,
            extract_data: false,
            extra_data_prefixes: Vec::new(),
            sym_elf_bytes: None,
        }
    }
}

/// Summary and output of [`extract_atoms_from_elf`].
#[derive(Clone, Debug)]
pub struct ElfExtractReport {
    pub bundle: AtomBundle,
    /// Total executable functions discovered in the ELF (`.symtab` or `.gopclntab`).
    pub total_text_funcs: usize,
    /// Number of functions extracted into `bundle.code`.
    pub selected_funcs: usize,
    /// Whether extraction fell back to `.gopclntab` because the input ELF had no `.symtab`.
    pub used_gopclntab_fallback: bool,
    /// Number of extracted code atoms that passed exact self-round-trip byte realization.
    pub self_matched: usize,
    /// Number of extracted code atoms that failed self-round-trip (always 0 on `Ok`).
    pub self_mismatched: usize,
    /// Relocation site counts grouped by relocation kind name.
    pub reloc_kind_counts: BTreeMap<String, usize>,
    /// Relocation target counts grouped by category (`symtab`, `go:funcdesc`, `go:type`, `go:itab`, `go:anon`).
    pub target_category_counts: BTreeMap<String, usize>,
    /// Extracted Go data atom counts grouped by category (populated when `extract_data = true`).
    pub data_category_counts: BTreeMap<String, usize>,
    /// Decoded `runtime.firstmoduledata` summary (when present in the ELF).
    pub module_data: Option<GoModuleDataInfo>,
    /// Number of out-of-atom conditional/test branches (`B.cond`/`CBZ`/`CBNZ`/`TBZ`/`TBNZ`).
    pub out_of_atom_cond_branches: usize,
    /// Resolved symbol address table from the source ELF (including synthetic `go:*` targets).
    pub sym_addrs: BTreeMap<String, u64>,
    /// Virtual address of every extracted atom (`CodeAtomIr` and `DataAtomIr`) in the source ELF.
    pub atom_addrs: BTreeMap<AtomIdIr, u64>,
}

/// Summary of 2-ELF differential relocation verification ([`verify_extracted_atoms_against_elf`]).
#[derive(Clone, Debug)]
pub struct DifferentialVerifyReport {
    /// Extracted functions present in both ELFs with identical byte lengths.
    pub common_same_size: usize,
    /// Extracted functions present in both ELFs with different byte lengths.
    pub common_diff_size: usize,
    /// Extracted functions absent from the second ELF.
    pub missing_in_second: usize,
    /// Common same-size functions whose synthesized relocations reproduce the second ELF's exact bytes.
    pub matched: usize,
    /// Common same-size functions that failed byte realization on the second ELF.
    pub mismatched: usize,
    /// Human-readable mismatch explanations (bounded to keep diagnostics concise).
    pub mismatches: Vec<String>,
}

/// Returns `true` if `name` is a synthetic placement-generic target emitted by [`extract_atoms_from_elf`].
pub fn is_synthetic_go_sym(name: &str) -> bool {
    name.starts_with(GO_FUNCDESC_SYM_PREFIX)
        || name.starts_with(GO_TYPE_SYM_PREFIX)
        || name.starts_with(GO_ITAB_SYM_PREFIX)
        || name.starts_with(GO_ANON_SYM_PREFIX)
}

#[derive(Clone, Debug)]
struct ElfSymInfo {
    addr: u64,
    size: u64,
    bind: u8,
    name: String,
}

#[derive(Clone, Copy, Debug)]
struct SecSlice {
    vaddr: u64,
    file_off: usize,
    size: usize,
    is_exec: bool,
}

#[derive(Clone, Copy, Debug)]
struct LoadRange {
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
}

struct ParsedGoElf<'a> {
    bytes: &'a [u8],
    loads: Vec<LoadRange>,
    secs_by_name: BTreeMap<String, SecSlice>,
    has_native_symtab: bool,
    /// Sized symbols (`size > 0`), sorted by `(addr, size, name)` for enclosing lookup.
    sized_syms: Vec<ElfSymInfo>,
    /// Exact address -> best non-container size-0 symbol.
    exact_size0_syms: BTreeMap<u64, ElfSymInfo>,
    /// Nearest preceding symbol (any size) for fallback naming.
    all_sym_addrs: Vec<(u64, String)>,
    /// Function name -> candidate `(addr, size)` entries.
    fn_by_name: BTreeMap<String, Vec<(u64, u64)>>,
    /// Function entry address -> canonical name.
    fn_by_addr: BTreeMap<u64, String>,
    /// Executable function spans `(addr, size) -> Vec<(name, is_global)>`.
    funcs_by_span: BTreeMap<(u64, u64), Vec<(String, bool)>>,
    /// All symbol names -> address (global preferred over local).
    sym_by_name: BTreeMap<String, u64>,
    /// `.go.func` entry addr -> `"go:funcdesc:<fn>"`.
    funcdesc_by_addr: BTreeMap<u64, String>,
    /// `"go:funcdesc:<fn>"` -> `.go.func` entry addr.
    funcdesc_by_name: BTreeMap<String, u64>,
    /// Parsed `.gopclntab` direct-call edges (`caller_addr -> Vec<callee_addr>`).
    pcln_direct_calls: BTreeMap<u64, Vec<u64>>,
    /// Decoded `runtime.firstmoduledata` summary (when available).
    module_data: Option<GoModuleDataInfo>,
}

fn is_mapping_symbol(name: &str) -> bool {
    name == "$x"
        || name == "$d"
        || name.starts_with("$x.")
        || name.starts_with("$d.")
}

/// Go pooled container symbols whose offset 0 is the first element of a merged pool (strings,
/// type descriptors, GC bitmaps, function descriptors) rather than a fixed-layout object.
fn is_pooled_container_symbol(name: &str) -> bool {
    matches!(
        name,
        "go:string.*"
            | "runtime.rodata"
            | "runtime.gcbits.*"
            | "type:*"
            | "runtime.types"
            | "go:funcdesc"
    )
}

fn is_section_boundary_marker(name: &str) -> bool {
    matches!(
        name,
        "runtime.text"
            | "runtime.etext"
            | "runtime.rodata"
            | "runtime.erodata"
            | "runtime.types"
            | "runtime.etypes"
            | "runtime.noptrdata"
            | "runtime.enoptrdata"
            | "runtime.data"
            | "runtime.edata"
            | "runtime.bss"
            | "runtime.ebss"
            | "runtime.noptrbss"
            | "runtime.enoptrbss"
            | "runtime.gcdata"
            | "runtime.egcdata"
            | "runtime.gcbss"
            | "runtime.egcbss"
    )
}

fn parse_go_elf<'a>(bytes: &'a [u8], sym_elf_bytes: Option<&[u8]>) -> Result<ParsedGoElf<'a>> {
    if bytes.len() < 64 || bytes[0..6] != [0x7f, b'E', b'L', b'F', 2, 1] {
        bail!("input is not a 64-bit little-endian ELF image");
    }
    let elf_file = ElfFile64::<Endianness>::parse(bytes)
        .map_err(|e| anyhow::anyhow!("failed to parse ELF64 binary: {e}"))?;
    let endian = elf_file.endian();
    let e_type = elf_file.elf_header().e_type(endian);
    let e_machine = elf_file.elf_header().e_machine(endian);
    if e_type != elf::ET_EXEC {
        bail!("expected static `ET_EXEC` ELF (e_type = 2), got e_type = {e_type}");
    }
    if e_machine != elf::EM_AARCH64 {
        bail!("expected `EM_AARCH64` ELF (e_machine = 183), got e_machine = {e_machine}");
    }

    let mut loads = Vec::new();
    for ph in elf_file.elf_program_headers() {
        if ph.p_type(endian) != elf::PT_LOAD {
            continue;
        }
        loads.push(LoadRange {
            p_flags: ph.p_flags(endian).0,
            p_offset: ph.p_offset(endian),
            p_vaddr: ph.p_vaddr(endian),
            p_filesz: ph.p_filesz(endian),
            p_memsz: ph.p_memsz(endian),
        });
    }

    let mut secs_by_idx = BTreeMap::new();
    let mut secs_by_name = BTreeMap::new();
    let mut sec_idx_by_name: BTreeMap<String, u16> = BTreeMap::new();
    let sections = elf_file.elf_section_table();
    for (idx, sh) in sections.iter().enumerate() {
        let sh_flags = sh.sh_flags(endian).0;
        if (sh_flags & elf::SHF_ALLOC.0) == 0 {
            continue;
        }
        let sh_size = sh.sh_size(endian) as usize;
        let sh_offset = sh.sh_offset(endian) as usize;
        let sh_vaddr = sh.sh_addr(endian);
        let is_nobits = sh.sh_type(endian) == elf::SHT_NOBITS;
        if !is_nobits && sh_offset.saturating_add(sh_size) > bytes.len() {
            continue;
        }
        let slice = SecSlice {
            vaddr: sh_vaddr,
            file_off: if is_nobits { 0 } else { sh_offset },
            size: sh_size,
            is_exec: (sh_flags & elf::SHF_EXECINSTR.0) != 0,
        };
        if let Ok(idx16) = u16::try_from(idx) {
            secs_by_idx.insert(idx16, slice);
            if let Ok(raw_name) = sections.section_name(endian, sh)
                && let Ok(name) = std::str::from_utf8(raw_name)
                && !name.is_empty()
            {
                secs_by_name.insert(name.to_string(), slice);
                sec_idx_by_name.insert(name.to_string(), idx16);
            }
        }
    }

    let rx_slice_of = |vaddr: u64, len: usize| -> Option<&'a [u8]> {
        let len_u64 = len as u64;
        for seg in &loads {
            if (seg.p_flags & elf::PF_X.0) == 0 {
                continue;
            }
            if vaddr >= seg.p_vaddr
                && vaddr.saturating_add(len_u64) <= seg.p_vaddr.saturating_add(seg.p_filesz)
            {
                let off = seg.p_offset.saturating_add(vaddr - seg.p_vaddr) as usize;
                let end = off.checked_add(len)?;
                return bytes.get(off..end);
            }
        }
        None
    };

    let mut syms = Vec::new();
    let mut sym_by_name: BTreeMap<String, u64> = BTreeMap::new();
    let mut fn_by_addr: BTreeMap<u64, String> = BTreeMap::new();
    let mut fn_by_name: BTreeMap<String, Vec<(u64, u64)>> = BTreeMap::new();
    let mut funcs_by_span: BTreeMap<(u64, u64), Vec<(String, bool)>> = BTreeMap::new();

    let symtab = elf_file.elf_symbol_table();
    let has_native_symtab = !symtab.is_empty();
    let strings = symtab.strings();
    for sym in symtab.symbols() {
        let shndx = sym.st_shndx(endian);
        if shndx == elf::SHN_UNDEF || shndx == elf::SHN_ABS || shndx == elf::SHN_COMMON {
            continue;
        }
        let addr = sym.st_value(endian);
        if addr == 0 {
            continue;
        }
        let Ok(raw) = sym.name(endian, strings) else {
            continue;
        };
        let Ok(name) = std::str::from_utf8(raw) else {
            continue;
        };
        if name.is_empty() || is_mapping_symbol(name) {
            continue;
        }
        let size = sym.st_size(endian);
        let bind = sym.st_bind();
        let st_type = sym.st_type();
        let info = ElfSymInfo {
            addr,
            size,
            bind: bind.0,
            name: name.to_string(),
        };
        if bind == elf::STB_GLOBAL {
            sym_by_name.insert(name.to_string(), addr);
        } else {
            sym_by_name.entry(name.to_string()).or_insert(addr);
        }
        if secs_by_idx.get(&shndx.0).is_some_and(|s| s.is_exec)
            && matches!(st_type, elf::STT_FUNC | elf::STT_NOTYPE)
            && size >= 4
            && size % 4 == 0
            && addr % 4 == 0
            && rx_slice_of(addr, size as usize).is_some()
        {
            fn_by_addr
                .entry(addr)
                .and_modify(|cur| {
                    if bind == elf::STB_GLOBAL {
                        *cur = name.to_string();
                    }
                })
                .or_insert_with(|| name.to_string());
            let entry = fn_by_name.entry(name.to_string()).or_default();
            if !entry.contains(&(addr, size)) {
                entry.push((addr, size));
            }
            funcs_by_span
                .entry((addr, size))
                .or_default()
                .push((name.to_string(), bind == elf::STB_GLOBAL));
        }
        syms.push(info);
    }

    // If stripped and a companion `--sym-elf` was supplied, import `.symtab` symbols whose
    // section `(vaddr, size)` matches the stripped binary.
    if !has_native_symtab
        && let Some(sym_bytes) = sym_elf_bytes
        && let Ok(sym_elf) = ElfFile64::<Endianness>::parse(sym_bytes)
    {
        let se = sym_elf.endian();
        let s_secs = sym_elf.elf_section_table();
        let mut s_sec_meta: BTreeMap<u16, (String, u64, usize, bool)> = BTreeMap::new();
        for (idx, sh) in s_secs.iter().enumerate() {
            if let Ok(idx16) = u16::try_from(idx) {
                let sname = s_secs
                    .section_name(se, sh)
                    .ok()
                    .and_then(|b| std::str::from_utf8(b).ok())
                    .unwrap_or("")
                    .to_string();
                let is_exec = (sh.sh_flags(se).0 & elf::SHF_EXECINSTR.0) != 0;
                s_sec_meta.insert(idx16, (sname, sh.sh_addr(se), sh.sh_size(se) as usize, is_exec));
            }
        }
        let s_symtab = sym_elf.elf_symbol_table();
        let s_strings = s_symtab.strings();
        for sym in s_symtab.symbols() {
            let shndx = sym.st_shndx(se);
            if shndx == elf::SHN_UNDEF || shndx == elf::SHN_ABS || shndx == elf::SHN_COMMON {
                continue;
            }
            let addr = sym.st_value(se);
            if addr == 0 {
                continue;
            }
            let Ok(raw) = sym.name(se, s_strings) else {
                continue;
            };
            let Ok(name) = std::str::from_utf8(raw) else {
                continue;
            };
            if name.is_empty() || is_mapping_symbol(name) {
                continue;
            }
            let Some((_, svaddr, ssize, is_exec)) = s_sec_meta.get(&shndx.0) else {
                continue;
            };
            let sname = &s_sec_meta.get(&shndx.0).unwrap().0;
            let sec_matches = secs_by_name
                .get(sname)
                .is_some_and(|t| t.vaddr == *svaddr && t.size == *ssize);
            if !*is_exec && !sec_matches {
                continue;
            }
            let size = sym.st_size(se);
            let bind = sym.st_bind();
            let st_type = sym.st_type();
            if bind == elf::STB_GLOBAL {
                sym_by_name.insert(name.to_string(), addr);
            } else {
                sym_by_name.entry(name.to_string()).or_insert(addr);
            }
            if *is_exec
                && matches!(st_type, elf::STT_FUNC | elf::STT_NOTYPE)
                && size >= 4
                && size % 4 == 0
                && addr % 4 == 0
                && rx_slice_of(addr, size as usize).is_some()
            {
                fn_by_addr
                    .entry(addr)
                    .and_modify(|cur| {
                        if bind == elf::STB_GLOBAL {
                            *cur = name.to_string();
                        }
                    })
                    .or_insert_with(|| name.to_string());
                let entry = fn_by_name.entry(name.to_string()).or_default();
                if !entry.contains(&(addr, size)) {
                    entry.push((addr, size));
                }
                funcs_by_span
                    .entry((addr, size))
                    .or_default()
                    .push((name.to_string(), bind == elf::STB_GLOBAL));
            }
            syms.push(ElfSymInfo {
                addr,
                size,
                bind: bind.0,
                name: name.to_string(),
            });
        }
    }

    // Parse `.gopclntab` via the unified hardened parser (`untrusted_atoms::gopclntab`) for:
    // (a) direct-call adjacency edges (reachable-only `BL` scanning skipping literal pools), and
    // (b) full function discovery when the ELF is stripped (`-s -w`, no `.symtab`).
    let mut pcln_direct_calls: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    let pcln_report = gopclntab::parse_gopclntab(
        bytes,
        &ParseOptions {
            func_filter: None,
            emit_raw: false,
        },
    )
    .ok();

    if let Some(ref pcln) = pcln_report {
        for f in &pcln.functions {
            let targets: Vec<u64> = f.calls.iter().map(|c| c.target_addr).collect();
            if !targets.is_empty() {
                pcln_direct_calls.insert(f.meta.entry_addr, targets);
            }
        }
    }

    let module_data = parse_go_moduledata(bytes, sym_elf_bytes).ok();

    if funcs_by_span.is_empty()
        && let Some(ref pcln) = pcln_report
    {
        let mut total_name_counts: BTreeMap<&str, usize> = BTreeMap::new();
        for f in &pcln.functions {
            *total_name_counts.entry(f.meta.name.as_str()).or_insert(0) += 1;
        }
        let mut seen_pcln_names: BTreeMap<String, usize> = BTreeMap::new();
        for f in &pcln.functions {
            let addr = f.meta.entry_addr;
            let span = f.meta.end_addr.saturating_sub(addr) & !3u64;
            if addr % 4 != 0 || span < 4 || rx_slice_of(addr, span as usize).is_none() {
                continue;
            }
            let base_name = f.meta.name.clone();
            let is_unique = total_name_counts.get(base_name.as_str()) == Some(&1);
            let occ = seen_pcln_names
                .entry(base_name.clone())
                .and_modify(|c| *c += 1)
                .or_insert(0);
            let name = match *occ {
                0 => base_name.clone(),
                1 => format!("{base_name}.abi0"),
                k => format!("{base_name}#dup{k}"),
            };
            fn_by_addr.entry(addr).or_insert_with(|| name.clone());
            let e = fn_by_name.entry(name.clone()).or_default();
            if !e.contains(&(addr, span)) {
                e.push((addr, span));
            }
            if is_unique {
                let abi0 = format!("{base_name}.abi0");
                let e_abi0 = fn_by_name.entry(abi0.clone()).or_default();
                if !e_abi0.contains(&(addr, span)) {
                    e_abi0.push((addr, span));
                }
                sym_by_name.entry(base_name.clone()).or_insert(addr);
                sym_by_name.entry(abi0).or_insert(addr);
            } else {
                // Index duplicate `.gopclntab` entries (e.g. ABIInternal + ABI0) under both
                // `base_name` and `base_name.abi0` in `fn_by_name` so template matching picks the
                // right candidate during differential verification, while keeping `sym_by_name`
                // unambiguous for `extract_atoms_from_elf`.
                let eb = fn_by_name.entry(base_name.clone()).or_default();
                if !eb.contains(&(addr, span)) {
                    eb.push((addr, span));
                }
                let ea = fn_by_name.entry(format!("{base_name}.abi0")).or_default();
                if !ea.contains(&(addr, span)) {
                    ea.push((addr, span));
                }
                sym_by_name.insert(name.clone(), addr);
            }
            funcs_by_span
                .entry((addr, span))
                .or_default()
                .push((name.clone(), true));
            syms.push(ElfSymInfo {
                addr,
                size: span,
                bind: elf::STB_GLOBAL.0,
                name,
            });
        }

        // Also seed well-known runtime data symbols from `firstmoduledata` on stripped ELFs so
        // `ADRP+ADD` references resolve to stable semantic names instead of `go:anon:*`.
        if let Some(ref md) = module_data {
            let mut seed_data_sym = |name: &str, addr: u64, size: u64| {
                if addr != 0 && !sym_by_name.contains_key(name) {
                    sym_by_name.insert(name.to_string(), addr);
                    syms.push(ElfSymInfo {
                        addr,
                        size,
                        bind: elf::STB_GLOBAL.0,
                        name: name.to_string(),
                    });
                }
            };
            seed_data_sym("runtime.firstmoduledata", md.vaddr, md.size);
            seed_data_sym("runtime.gcdata", md.gcdata_vaddr, md.gcdata_size);
            seed_data_sym("runtime.gcbss", md.gcbss_vaddr, md.gcbss_size);
            seed_data_sym("runtime.findfunctab", md.findfunctab_vaddr, md.findfunctab_size);
            if md.inittasks_slice_vaddr != 0 && !md.inittasks.is_empty() {
                seed_data_sym(
                    "go:main.inittasks",
                    md.inittasks_slice_vaddr,
                    (md.inittasks.len() as u64) * 8,
                );
                for task in &md.inittasks {
                    seed_data_sym(&task.symbol_name, task.vaddr, task.size);
                }
            }
        }
    }

    let mut sized_syms: Vec<ElfSymInfo> = syms.iter().filter(|s| s.size > 0).cloned().collect();
    sized_syms.sort_by(|a, b| {
        a.addr
            .cmp(&b.addr)
            .then_with(|| a.size.cmp(&b.size))
            .then_with(|| (b.bind == elf::STB_GLOBAL.0).cmp(&(a.bind == elf::STB_GLOBAL.0)))
            .then_with(|| a.name.cmp(&b.name))
    });

    let mut exact_size0_syms: BTreeMap<u64, ElfSymInfo> = BTreeMap::new();
    for s in syms.iter().filter(|s| s.size == 0) {
        if is_pooled_container_symbol(&s.name) {
            continue;
        }
        exact_size0_syms
            .entry(s.addr)
            .and_modify(|cur| {
                let s_prio = (!is_section_boundary_marker(&s.name), s.bind == elf::STB_GLOBAL.0);
                let c_prio = (
                    !is_section_boundary_marker(&cur.name),
                    cur.bind == elf::STB_GLOBAL.0,
                );
                if s_prio > c_prio {
                    *cur = s.clone();
                }
            })
            .or_insert_with(|| s.clone());
    }

    let mut all_by_addr: BTreeMap<u64, ElfSymInfo> = BTreeMap::new();
    for s in &syms {
        all_by_addr
            .entry(s.addr)
            .and_modify(|cur| {
                let s_prio = (
                    !is_section_boundary_marker(&s.name),
                    s.size > 0,
                    s.bind == elf::STB_GLOBAL.0,
                );
                let c_prio = (
                    !is_section_boundary_marker(&cur.name),
                    cur.size > 0,
                    cur.bind == elf::STB_GLOBAL.0,
                );
                if s_prio > c_prio {
                    *cur = s.clone();
                }
            })
            .or_insert_with(|| s.clone());
    }
    let all_sym_addrs: Vec<(u64, String)> =
        all_by_addr.into_iter().map(|(a, s)| (a, s.name)).collect();

    let funcdesc_by_name = parse_go_funcdesc_map(bytes, &fn_by_addr);
    let funcdesc_by_addr: BTreeMap<u64, String> = funcdesc_by_name
        .iter()
        .map(|(k, &v)| (v, k.clone()))
        .collect();

    Ok(ParsedGoElf {
        bytes,
        loads,
        secs_by_name,
        has_native_symtab,
        sized_syms,
        exact_size0_syms,
        all_sym_addrs,
        fn_by_name,
        fn_by_addr,
        funcs_by_span,
        sym_by_name,
        funcdesc_by_addr,
        funcdesc_by_name,
        pcln_direct_calls,
        module_data,
    })
}

impl<'a> ParsedGoElf<'a> {
    fn rx_slice(&self, vaddr: u64, len: usize) -> Option<&'a [u8]> {
        let len_u64 = len as u64;
        for seg in &self.loads {
            if (seg.p_flags & elf::PF_X.0) == 0 {
                continue;
            }
            if vaddr >= seg.p_vaddr
                && vaddr.saturating_add(len_u64) <= seg.p_vaddr.saturating_add(seg.p_filesz)
            {
                let off = seg.p_offset.saturating_add(vaddr - seg.p_vaddr) as usize;
                let end = off.checked_add(len)?;
                return self.bytes.get(off..end);
            }
        }
        None
    }

    fn vaddr_in_any_load(&self, vaddr: u64) -> bool {
        self.loads.iter().any(|seg| {
            vaddr >= seg.p_vaddr && vaddr < seg.p_vaddr.saturating_add(seg.p_memsz)
        })
    }

    fn go_type_sec(&self) -> Option<(u64, usize, usize)> {
        self.secs_by_name
            .get(".go.type")
            .map(|s| (s.vaddr, s.file_off, s.size))
    }

    /// Resolve virtual address `vaddr` to `(TargetRefIr, addend, resolved_sym_base, category)`.
    fn resolve_target(&self, vaddr: u64) -> (TargetRefIr, i64, u64, &'static str) {
        // 1. Strictly inside a sized symbol `[addr, addr + size)`.
        let idx = self.sized_syms.partition_point(|s| s.addr <= vaddr);
        let mut best_sized: Option<&ElfSymInfo> = None;
        let mut i = idx;
        while i > 0 {
            i -= 1;
            let s = &self.sized_syms[i];
            if s.addr <= vaddr && vaddr < s.addr.saturating_add(s.size) {
                if best_sized.is_none_or(|cur| s.size < cur.size) {
                    best_sized = Some(s);
                }
            } else if vaddr.saturating_sub(s.addr) > 0x10_0000 {
                break;
            }
        }
        if let Some(s) = best_sized {
            let addend = (vaddr - s.addr) as i64;
            return (
                TargetRefIr::Sym {
                    name: s.name.clone(),
                    weak: false,
                },
                addend,
                s.addr,
                "symtab",
            );
        }

        // 2. Exact address match on a non-container size-0 symbol.
        if let Some(s) = self.exact_size0_syms.get(&vaddr) {
            return (
                TargetRefIr::Sym {
                    name: s.name.clone(),
                    weak: false,
                },
                0,
                s.addr,
                "symtab",
            );
        }

        // 3. Go `.go.func` function descriptor entry (`go:funcdesc:<fn>`).
        if let Some(fd_name) = self.funcdesc_by_addr.get(&vaddr) {
            return (
                TargetRefIr::Sym {
                    name: fd_name.clone(),
                    weak: false,
                },
                0,
                vaddr,
                "go:funcdesc",
            );
        }

        // 4. Go `.go.type` descriptor (`go:type:...`) or interface table (`go:itab:...`).
        if let Some(gt) = self.go_type_sec()
            && vaddr >= gt.0
            && vaddr < gt.0.saturating_add(gt.2 as u64)
        {
            if let Some(key) = decode_go_abi_type_key(self.bytes, gt, vaddr) {
                return (
                    TargetRefIr::Sym {
                        name: key,
                        weak: false,
                    },
                    0,
                    vaddr,
                    "go:type",
                );
            }
            if let Some(key) = decode_go_abi_itab_key(self.bytes, gt, vaddr) {
                return (
                    TargetRefIr::Sym {
                        name: key,
                        weak: false,
                    },
                    0,
                    vaddr,
                    "go:itab",
                );
            }
        }

        // 5. Anonymous container/rodata/gap target: placement-generic per-address symbol.
        let anon_name = self.make_anon_sym_name(vaddr);
        (
            TargetRefIr::Sym {
                name: anon_name,
                weak: false,
            },
            0,
            vaddr,
            "go:anon",
        )
    }

    fn make_anon_sym_name(&self, vaddr: u64) -> String {
        let p = self.all_sym_addrs.partition_point(|(a, _)| *a <= vaddr);
        if p > 0 {
            let (base, ref sym_name) = self.all_sym_addrs[p - 1];
            let off = vaddr - base;
            return format!("{GO_ANON_SYM_PREFIX}{sym_name}+0x{off:x}");
        }
        for (sec_name, sec) in &self.secs_by_name {
            if vaddr >= sec.vaddr && vaddr < sec.vaddr.saturating_add(sec.size as u64) {
                return format!("{GO_ANON_SYM_PREFIX}{sec_name}+0x{:x}", vaddr - sec.vaddr);
            }
        }
        format!("{GO_ANON_SYM_PREFIX}0x{vaddr:x}")
    }
}

// ---------------------------------------------------------------------------
// Shared Go metadata section parsers (unified with `untrusted_atoms::gopclntab`)
// ---------------------------------------------------------------------------

/// Parse Go 1.18+ (`0xfffffff0`) / Go 1.20+ (`0xfffffff1`) `.gopclntab` function `(name, vaddr)`
/// entries from an ELF64 binary via [`gopclntab::parse_gopclntab`] (supporting stripped `-s -w`
/// ELFs, Go 1.18–1.28 layouts, `textsectmap`, and `ld.lld` PIE `.rela.dyn` overlays).
pub(crate) fn parse_gopclntab_entries(elf_bytes: &[u8]) -> Vec<(String, u64)> {
    let Ok(report) = gopclntab::parse_gopclntab(
        elf_bytes,
        &ParseOptions {
            func_filter: None,
            emit_raw: false,
        },
    ) else {
        return Vec::new();
    };
    report
        .functions
        .into_iter()
        .map(|f| (f.meta.name, f.meta.entry_addr))
        .collect()
}

/// Parse Go `.go.func` function-descriptor table mapping `"go:funcdesc:<fn>" -> descriptor vaddr`.
pub(crate) fn parse_go_funcdesc_map(
    elf_bytes: &[u8],
    fn_by_addr: &BTreeMap<u64, String>,
) -> BTreeMap<String, u64> {
    let mut out = BTreeMap::new();
    let Ok(elf_file) = ElfFile64::<Endianness>::parse(elf_bytes) else {
        return out;
    };
    let endian = elf_file.endian();
    let sections = elf_file.elf_section_table();
    let mut go_func: Option<(u64, usize, usize)> = None;
    for sh in sections.iter() {
        let Ok(raw_name) = sections.section_name(endian, sh) else {
            continue;
        };
        if raw_name == b".go.func" {
            let off = sh.sh_offset(endian) as usize;
            let sz = sh.sh_size(endian) as usize;
            if off.saturating_add(sz) <= elf_bytes.len() {
                go_func = Some((sh.sh_addr(endian), off, sz));
            }
            break;
        }
    }
    let Some((vaddr, file_off, sz)) = go_func else {
        return out;
    };
    let mut off = 0usize;
    while off + 8 <= sz {
        let ptr =
            u64::from_le_bytes(elf_bytes[file_off + off..file_off + off + 8].try_into().unwrap());
        if let Some(fn_name) = fn_by_addr.get(&ptr) {
            out.entry(format!("{GO_FUNCDESC_SYM_PREFIX}{fn_name}"))
                .or_insert(vaddr.wrapping_add(off as u64));
        }
        off += 8;
    }
    out
}

/// Find `(vaddr, file_off, size)` of the `.go.type` section in `elf_bytes`, if present.
pub(crate) fn find_go_type_section(elf_bytes: &[u8]) -> Option<(u64, usize, usize)> {
    let elf_file = ElfFile64::<Endianness>::parse(elf_bytes).ok()?;
    let endian = elf_file.endian();
    let sections = elf_file.elf_section_table();
    for sh in sections.iter() {
        let Ok(raw_name) = sections.section_name(endian, sh) else {
            continue;
        };
        if raw_name == b".go.type" {
            let off = sh.sh_offset(endian) as usize;
            let sz = sh.sh_size(endian) as usize;
            if off.saturating_add(sz) <= elf_bytes.len() {
                return Some((sh.sh_addr(endian), off, sz));
            }
        }
    }
    None
}

/// Decode a Go 64-bit `abi.Type` header at virtual address `addr` inside `.go.type` into a
/// placement-generic key `"go:type:<name>#h<hash8>:k<kind>:s<size>"`.
pub(crate) fn decode_go_abi_type_key(
    elf_bytes: &[u8],
    go_type_sec: (u64, usize, usize),
    addr: u64,
) -> Option<String> {
    let (vaddr, file_off, sz) = go_type_sec;
    if addr < vaddr {
        return None;
    }
    let rel = (addr - vaddr) as usize;
    if rel.checked_add(48)? > sz {
        return None;
    }
    let base = file_off.checked_add(rel)?;
    let b = elf_bytes.get(base..base + 48)?;
    let size_ = u64::from_le_bytes(b[0..8].try_into().ok()?);
    let hash = u32::from_le_bytes(b[16..20].try_into().ok()?);
    let kind_ = b[23];
    let str_off = i32::from_le_bytes(b[40..44].try_into().ok()?);
    let base_kind = kind_ & 0x1f;
    if !(1..=26).contains(&base_kind) || str_off <= 0 || (str_off as usize) >= sz {
        return None;
    }
    let noff = file_off.checked_add(str_off as usize)?;
    // Go `abi.Name`: byte 0 = flags, followed by unsigned LEB128 length, followed by UTF-8 name.
    let mut pos = noff.checked_add(1)?;
    let mut nlen: usize = 0;
    let mut shift: u32 = 0;
    loop {
        let byte = *elf_bytes.get(pos)?;
        pos += 1;
        nlen |= ((byte & 0x7f) as usize) << shift;
        if (byte & 0x80) == 0 {
            break;
        }
        shift += 7;
        if shift >= 28 {
            return None;
        }
    }
    if nlen == 0 || nlen > 512 {
        return None;
    }
    let raw_name = elf_bytes.get(pos..pos.checked_add(nlen)?)?;
    let tname = std::str::from_utf8(raw_name).ok()?;
    if !tname.bytes().all(|c| (0x20..0x7f).contains(&c)) {
        return None;
    }
    Some(format!(
        "{GO_TYPE_SYM_PREFIX}{tname}#h{hash:08x}:k{kind_}:s{size_}"
    ))
}

/// Decode a Go 64-bit `abi.ITab` header `{inter, type, hash, ...}` at `addr` inside `.go.type`
/// into a placement-generic key `"go:itab:<typeKey>|<interKey>#h<hash8>"`.
pub(crate) fn decode_go_abi_itab_key(
    elf_bytes: &[u8],
    go_type_sec: (u64, usize, usize),
    addr: u64,
) -> Option<String> {
    let (vaddr, file_off, sz) = go_type_sec;
    if addr < vaddr {
        return None;
    }
    let rel = (addr - vaddr) as usize;
    if rel.checked_add(24)? > sz {
        return None;
    }
    let base = file_off.checked_add(rel)?;
    let b = elf_bytes.get(base..base + 24)?;
    let inter = u64::from_le_bytes(b[0..8].try_into().ok()?);
    let typ = u64::from_le_bytes(b[8..16].try_into().ok()?);
    let hash = u32::from_le_bytes(b[16..20].try_into().ok()?);
    let inter_key = decode_go_abi_type_key(elf_bytes, go_type_sec, inter)?;
    let typ_key = decode_go_abi_type_key(elf_bytes, go_type_sec, typ)?;
    Some(format!("{GO_ITAB_SYM_PREFIX}{typ_key}|{inter_key}#h{hash:08x}"))
}

// ---------------------------------------------------------------------------
// Call-graph cone reachability & AArch64 relocation synthesis
// ---------------------------------------------------------------------------

fn matches_prefixes(name: &str, prefixes: &[String]) -> bool {
    if prefixes.is_empty() {
        return true;
    }
    prefixes.iter().any(|p| name.starts_with(p.as_str()))
}

fn matches_root(name: &str, root: &str) -> bool {
    if let Some(pfx) = root.strip_suffix('*') {
        name.starts_with(pfx)
    } else if root.ends_with('.') {
        name.starts_with(root)
    } else {
        name == root
    }
}

/// Scan a function's instructions for direct branch/call/ADRP+ADD targets into `.text` or
/// `.go.func` (funcdesc) so call-graph cone BFS captures tail calls, closure function pointers,
/// and direct calls even when `.gopclntab` is absent or incomplete.
fn scan_function_code_edges(parsed: &ParsedGoElf<'_>, func_addr: u64, slice: &[u8]) -> Vec<u64> {
    let mut out = Vec::new();
    let func_end = func_addr.saturating_add(slice.len() as u64);
    if let Some(pcln_tgts) = parsed.pcln_direct_calls.get(&func_addr) {
        out.extend_from_slice(pcln_tgts);
    }
    let leaders = collect_intra_branch_targets(func_addr, slice);
    let mut active_adrp: [Option<u64>; 31] = [None; 31];
    let mut off = 0usize;
    while off + 4 <= slice.len() {
        if leaders.contains(&off) {
            active_adrp = [None; 31];
        }
        let w = word_of_bytes_le(slice, off);
        let pc = func_addr.wrapping_add(off as u64);
        if is_adrp(w) {
            let rd = (w & 0x1f) as usize;
            if rd < 31 {
                active_adrp[rd] = decode_adrp_page(pc, w);
            }
        } else if is_add_imm64(w) {
            let rn = ((w >> 5) & 0x1f) as usize;
            let rd = (w & 0x1f) as usize;
            if rn < 31
                && let Some(page) = active_adrp[rn]
            {
                let tgt = page.wrapping_add(decode_lo12_scaled(w, 0));
                if parsed.fn_by_addr.contains_key(&tgt) {
                    out.push(tgt);
                } else if let Some(fd_name) = parsed.funcdesc_by_addr.get(&tgt)
                    && let Some(fn_name) = fd_name.strip_prefix(GO_FUNCDESC_SYM_PREFIX)
                    && let Some(&fn_addr) = parsed.sym_by_name.get(fn_name)
                {
                    out.push(fn_addr);
                }
            }
            if rd < 31 {
                active_adrp[rd] = None;
            }
        } else if is_bl(w) || is_uncond_b(w) {
            if let Some(tgt) = decode_branch26_target(pc, w)
                && (tgt < func_addr || tgt >= func_end)
            {
                out.push(tgt);
            }
            active_adrp = [None; 31];
        } else if is_cond_branch_imm19(w) {
            if let Some(tgt) = decode_imm19_target(pc, w)
                && (tgt < func_addr || tgt >= func_end)
            {
                out.push(tgt);
            }
            active_adrp = [None; 31];
        } else if is_tst_branch_imm14(w) {
            if let Some(tgt) = decode_tstbr14_target(pc, w)
                && (tgt < func_addr || tgt >= func_end)
            {
                out.push(tgt);
            }
            active_adrp = [None; 31];
        } else if is_block_ending_control_flow(w) {
            active_adrp = [None; 31];
        } else {
            let rd = (w & 0x1f) as usize;
            if rd < 31 {
                active_adrp[rd] = None;
            }
        }
        off += 4;
    }
    out
}

/// Compute the set of `(addr, size)` function spans reachable from `roots` via transitive
/// call-graph traversal.
fn compute_call_graph_cone(parsed: &ParsedGoElf<'_>, roots: &[String]) -> BTreeSet<(u64, u64)> {
    let mut addr_to_spans: BTreeMap<u64, Vec<(u64, u64)>> = BTreeMap::new();
    for &(addr, sz) in parsed.funcs_by_span.keys() {
        addr_to_spans.entry(addr).or_default().push((addr, sz));
    }

    let mut visited: BTreeSet<(u64, u64)> = BTreeSet::new();
    let mut queue: VecDeque<(u64, u64)> = VecDeque::new();

    for (&span, names) in &parsed.funcs_by_span {
        if names
            .iter()
            .any(|(n, _)| roots.iter().any(|r| matches_root(n, r)))
            && visited.insert(span)
        {
            queue.push_back(span);
        }
    }

    while let Some((addr, sz)) = queue.pop_front() {
        let Some(slice) = parsed.rx_slice(addr, sz as usize) else {
            continue;
        };
        for tgt in scan_function_code_edges(parsed, addr, slice) {
            if let Some(spans) = addr_to_spans.get(&tgt) {
                for &sp in spans {
                    if visited.insert(sp) {
                        queue.push_back(sp);
                    }
                }
            }
        }
    }

    visited
}

fn collect_intra_branch_targets(func_addr: u64, slice: &[u8]) -> BTreeSet<usize> {
    let mut leaders = BTreeSet::new();
    let func_end = func_addr.saturating_add(slice.len() as u64);
    let mut off = 0usize;
    while off + 4 <= slice.len() {
        let w = word_of_bytes_le(slice, off);
        let pc = func_addr.wrapping_add(off as u64);
        let tgt = if is_uncond_b(w) {
            decode_branch26_target(pc, w)
        } else if is_cond_branch_imm19(w) {
            decode_imm19_target(pc, w)
        } else if is_tst_branch_imm14(w) {
            decode_tstbr14_target(pc, w)
        } else {
            None
        };
        if let Some(t) = tgt
            && t >= func_addr
            && t < func_end
            && (t - func_addr) % 4 == 0
        {
            leaders.insert((t - func_addr) as usize);
        }
        off += 4;
    }
    leaders
}

/// Returns `true` if instruction word `w` is an AArch64 control-flow terminator/call that ends
/// intra-block `ADRP` tracking.
fn is_block_ending_control_flow(w: u32) -> bool {
    is_bl(w)
        || is_uncond_b(w)
        || is_cond_branch_imm19(w)
        || is_tst_branch_imm14(w)
        || (w & 0xffff_fc1f) == 0xd61f_0000 // BR Xn
        || (w & 0xffff_fc1f) == 0xd63f_0000 // BLR Xn
        || (w & 0xffff_fc1f) == 0xd65f_0000 // RET Xn
        || (w & 0xffe0_001f) == 0xd400_0001 // SVC #imm16
}

/// Extract placement-generic `CodeAtomIr`s (and optionally Go `DataAtomIr`s) and `ExportDefIr`s
/// directly from a static AArch64 `ET_EXEC` ELF64 binary (stripped or unstripped), running a
/// mandatory 100% self-round-trip realization check.
pub fn extract_atoms_from_elf(
    elf_bytes: &[u8],
    opts: &ExtractElfOptions,
) -> Result<ElfExtractReport> {
    let parsed = parse_go_elf(elf_bytes, opts.sym_elf_bytes.as_deref())?;
    let used_gopclntab_fallback = !parsed.has_native_symtab && opts.sym_elf_bytes.is_none();
    if parsed.funcs_by_span.is_empty() {
        bail!(
            "ELF binary has neither `.symtab` executable functions nor a parseable `.gopclntab`"
        );
    }

    let total_text_funcs = parsed.funcs_by_span.len();

    // Optional reachable call-graph cone selection.
    let cone_spans: Option<BTreeSet<(u64, u64)>> = if !opts.roots.is_empty() {
        let cone = compute_call_graph_cone(&parsed, &opts.roots);
        if cone.is_empty() {
            bail!(
                "none of the requested `--root` functions matched any function in the ELF: {:?}",
                opts.roots
            );
        }
        Some(cone)
    } else {
        None
    };

    let mut bundle = AtomBundle::default();
    let mut used_idents: BTreeSet<String> = BTreeSet::new();
    let mut used_export_idents: BTreeSet<String> = BTreeSet::new();
    let mut reloc_kind_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut target_category_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut out_of_atom_cond_branches: usize = 0;
    let mut sym_addrs: BTreeMap<String, u64> = parsed.sym_by_name.clone();
    for (k, &v) in &parsed.funcdesc_by_name {
        sym_addrs.insert(k.clone(), v);
    }
    let mut referenced_data_syms: BTreeMap<String, u64> = BTreeMap::new();

    let mut next_idx: usize = 0;
    let mut atom_addr: BTreeMap<AtomIdIr, u64> = BTreeMap::new();
    let mut atom_orig_slices: Vec<(usize, u64, &[u8])> = Vec::new();

    for (&(func_addr, func_size), raw_names) in &parsed.funcs_by_span {
        let mut names = raw_names.clone();
        // Put global symbols first, then lexicographical order for determinism.
        names.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        names.dedup_by(|a, b| a.0 == b.0);

        let selected = match (&cone_spans, opts.prefixes.is_empty()) {
            (Some(cone), true) => cone.contains(&(func_addr, func_size)),
            (Some(cone), false) if opts.cone_only => {
                cone.contains(&(func_addr, func_size))
                    && names.iter().any(|(n, _)| matches_prefixes(n, &opts.prefixes))
            }
            (Some(cone), false) => {
                cone.contains(&(func_addr, func_size))
                    || names.iter().any(|(n, _)| matches_prefixes(n, &opts.prefixes))
            }
            (None, _) => names.iter().any(|(n, _)| matches_prefixes(n, &opts.prefixes)),
        };
        if !selected {
            continue;
        }

        let primary_name = names
            .iter()
            .find(|(n, _)| !opts.prefixes.is_empty() && matches_prefixes(n, &opts.prefixes))
            .map(|(n, _)| n.clone())
            .unwrap_or_else(|| names[0].0.clone());
        let slice = parsed
            .rx_slice(func_addr, func_size as usize)
            .with_context(|| format!("missing RX slice for `{primary_name}` at 0x{func_addr:x}"))?;
        let func_end = func_addr.saturating_add(func_size);

        let mut masked_bytes = slice.to_vec();
        let mut relocs_by_off: BTreeMap<u64, RelocSiteIr> = BTreeMap::new();
        let leaders = collect_intra_branch_targets(func_addr, slice);

        // Per-register active `ADRP` tracking: `active_adrp[reg] = Some((adrp_off, page_vaddr))`.
        let mut active_adrp: [Option<(usize, u64)>; 31] = [None; 31];
        let mut seen_adrps: Vec<(usize, u64)> = Vec::new();
        let mut paired_adrp_offs: BTreeSet<usize> = BTreeSet::new();

        let mut record_reloc = |off: usize,
                                kind: RelocKind,
                                target: TargetRefIr,
                                addend: i64,
                                resolved_base: u64,
                                cat: &'static str,
                                masked: &mut [u8]| {
            if let TargetRefIr::Sym { ref name, .. } = target {
                sym_addrs.entry(name.clone()).or_insert(resolved_base);
                referenced_data_syms
                    .entry(name.clone())
                    .or_insert(resolved_base);
            }
            let w_orig = word_of_bytes_le(slice, off);
            let w_masked = mask_reloc_word(kind, w_orig);
            masked[off..off + 4].copy_from_slice(&w_masked.to_le_bytes());
            if relocs_by_off
                .insert(
                    off as u64,
                    RelocSiteIr {
                        offset: off as u64,
                        kind,
                        target,
                        addend,
                    },
                )
                .is_none()
            {
                *reloc_kind_counts
                    .entry(kind.lean_name().to_string())
                    .or_insert(0) += 1;
                *target_category_counts.entry(cat.to_string()).or_insert(0) += 1;
            }
        };

        let mut off = 0usize;
        while off + 4 <= slice.len() {
            if leaders.contains(&off) {
                active_adrp = [None; 31];
            }
            let w = word_of_bytes_le(slice, off);
            let pc = func_addr.wrapping_add(off as u64);

            if is_adrp(w) {
                if let Some(page) = decode_adrp_page(pc, w) {
                    let rd = (w & 0x1f) as usize;
                    seen_adrps.push((off, page));
                    if rd < 31 {
                        active_adrp[rd] = Some((off, page));
                    }
                }
                off += 4;
                continue;
            }

            if is_add_imm64(w) {
                let rn = ((w >> 5) & 0x1f) as usize;
                let rd = (w & 0x1f) as usize;
                if rn < 31
                    && let Some((adrp_off, page)) = active_adrp[rn]
                {
                    let target_vaddr = page.wrapping_add(decode_lo12_scaled(w, 0));
                    let (tref, addend, base, cat) = parsed.resolve_target(target_vaddr);
                    if paired_adrp_offs.insert(adrp_off) {
                        record_reloc(
                            adrp_off,
                            RelocKind::AdrpHi21,
                            tref.clone(),
                            addend,
                            base,
                            cat,
                            &mut masked_bytes,
                        );
                    }
                    record_reloc(
                        off,
                        RelocKind::AddLo12,
                        tref,
                        addend,
                        base,
                        cat,
                        &mut masked_bytes,
                    );
                }
                if rd < 31 {
                    active_adrp[rd] = None;
                }
                off += 4;
                continue;
            }

            if let Some(scale) = is_ldst_unsigned_imm(w) {
                let rn = ((w >> 5) & 0x1f) as usize;
                let rt = (w & 0x1f) as usize;
                if rn < 31
                    && let Some((adrp_off, page)) = active_adrp[rn]
                {
                    let target_vaddr = page.wrapping_add(decode_lo12_scaled(w, scale));
                    let (tref, addend, base, cat) = parsed.resolve_target(target_vaddr);
                    let lo_kind = ldst_reloc_kind_for_scale(scale);
                    if paired_adrp_offs.insert(adrp_off) {
                        record_reloc(
                            adrp_off,
                            RelocKind::AdrpHi21,
                            tref.clone(),
                            addend,
                            base,
                            cat,
                            &mut masked_bytes,
                        );
                    }
                    record_reloc(off, lo_kind, tref, addend, base, cat, &mut masked_bytes);
                }
                if ldst_unsigned_writes_gp_rt(w) && rt < 31 {
                    active_adrp[rt] = None;
                }
                off += 4;
                continue;
            }

            if is_bl(w) || is_uncond_b(w) {
                if let Some(target_vaddr) = decode_branch26_target(pc, w)
                    && (target_vaddr < func_addr || target_vaddr >= func_end)
                {
                    let kind = if is_bl(w) {
                        RelocKind::Call26
                    } else {
                        RelocKind::Jump26
                    };
                    let (tref, addend, base, cat) = parsed.resolve_target(target_vaddr);
                    record_reloc(off, kind, tref, addend, base, cat, &mut masked_bytes);
                }
                active_adrp = [None; 31];
                off += 4;
                continue;
            }

            if is_adr(w) {
                if let Some(target_vaddr) = decode_adr_target(pc, w)
                    && (target_vaddr < func_addr || target_vaddr >= func_end)
                {
                    let (tref, addend, base, cat) = parsed.resolve_target(target_vaddr);
                    record_reloc(
                        off,
                        RelocKind::AdrPrelLo21,
                        tref,
                        addend,
                        base,
                        cat,
                        &mut masked_bytes,
                    );
                }
                let rd = (w & 0x1f) as usize;
                if rd < 31 {
                    active_adrp[rd] = None;
                }
                off += 4;
                continue;
            }

            if is_ldr_literal(w) {
                if let Some(target_vaddr) = decode_imm19_target(pc, w)
                    && (target_vaddr < func_addr || target_vaddr >= func_end)
                {
                    let (tref, addend, base, cat) = parsed.resolve_target(target_vaddr);
                    record_reloc(
                        off,
                        RelocKind::LdPrelLo19,
                        tref,
                        addend,
                        base,
                        cat,
                        &mut masked_bytes,
                    );
                }
                let v = (w >> 26) & 1;
                let opc = (w >> 30) & 3;
                let rt = (w & 0x1f) as usize;
                if v == 0 && opc != 3 && rt < 31 {
                    active_adrp[rt] = None;
                }
                off += 4;
                continue;
            }

            if is_cond_branch_imm19(w) {
                if let Some(target_vaddr) = decode_imm19_target(pc, w)
                    && (target_vaddr < func_addr || target_vaddr >= func_end)
                {
                    out_of_atom_cond_branches += 1;
                    let (tref, addend, base, cat) = parsed.resolve_target(target_vaddr);
                    record_reloc(
                        off,
                        RelocKind::Condbr19,
                        tref,
                        addend,
                        base,
                        cat,
                        &mut masked_bytes,
                    );
                }
                active_adrp = [None; 31];
                off += 4;
                continue;
            }

            if is_tst_branch_imm14(w) {
                if let Some(target_vaddr) = decode_tstbr14_target(pc, w)
                    && (target_vaddr < func_addr || target_vaddr >= func_end)
                {
                    out_of_atom_cond_branches += 1;
                    let (tref, addend, base, cat) = parsed.resolve_target(target_vaddr);
                    record_reloc(
                        off,
                        RelocKind::Tstbr14,
                        tref,
                        addend,
                        base,
                        cat,
                        &mut masked_bytes,
                    );
                }
                active_adrp = [None; 31];
                off += 4;
                continue;
            }

            if is_block_ending_control_flow(w) {
                active_adrp = [None; 31];
            } else {
                let rd = (w & 0x1f) as usize;
                if rd < 31 {
                    active_adrp[rd] = None;
                }
                // GP `LDP` also writes `Rt2 = bits[14:10]`.
                if (w & 0x3a40_0000) == 0x2840_0000 {
                    let rt2 = ((w >> 10) & 0x1f) as usize;
                    if rt2 < 31 {
                        active_adrp[rt2] = None;
                    }
                }
            }
            off += 4;
        }

        // Handle any unpaired `ADRP` instruction by emitting an `AdrpHi21` targeting its page.
        for (adrp_off, page) in seen_adrps {
            if !paired_adrp_offs.contains(&adrp_off) {
                let (tref, addend, base, cat) = parsed.resolve_target(page);
                record_reloc(
                    adrp_off,
                    RelocKind::AdrpHi21,
                    tref,
                    addend,
                    base,
                    cat,
                    &mut masked_bytes,
                );
            }
        }

        let atom_id = AtomIdIr {
            unit: opts.unit_name.clone(),
            idx: next_idx,
        };
        next_idx += 1;
        let stem = sanitize_ident_stem(&primary_name);
        let ident = dedup_ident(&stem, next_idx - 1, &mut used_idents);
        let relocs: Vec<RelocSiteIr> = relocs_by_off.into_values().collect();

        atom_addr.insert(atom_id.clone(), func_addr);
        atom_orig_slices.push((bundle.code.len(), func_addr, slice));
        bundle.code.push(CodeAtomIr {
            id: atom_id.clone(),
            ident,
            debug_name: primary_name.clone(),
            align: 4,
            bytes: masked_bytes,
            relocs,
        });

        for (alias_name, _is_global) in &names {
            let exp_stem = sanitize_ident_stem(alias_name);
            let exp_ident = dedup_ident(&exp_stem, next_idx - 1, &mut used_export_idents);
            bundle.exports.push(ExportDefIr {
                name: alias_name.clone(),
                ident: exp_ident,
                atom: atom_id.clone(),
                offset: 0,
                weak: false,
            });
        }
    }

    // Optional Go static data atom extraction (`firstmoduledata`, `gcdata`/`gcbss`, `..inittask`,
    // referenced `go:funcdesc`/`go:itab`/`go:type`, and `.rodata`/`.data`/`.bss` globals).
    let mut data_category_counts = BTreeMap::new();
    let mut module_data = parsed.module_data.clone();
    if opts.extract_data {
        let data_out = extract_go_data_atoms(
            elf_bytes,
            opts.sym_elf_bytes.as_deref(),
            &referenced_data_syms,
            &mut used_idents,
            &mut used_export_idents,
            &ExtractGoDataOptions {
                unit_name: opts.unit_name.clone(),
                start_idx: next_idx,
                extra_data_prefixes: opts.extra_data_prefixes.clone(),
                ..ExtractGoDataOptions::default()
            },
        )?;
        if data_out.module_data.is_some() {
            module_data = data_out.module_data;
        }
        bundle.data.extend(data_out.data_atoms);
        bundle.exports.extend(data_out.exports);
        for (id, va) in data_out.atom_addrs {
            atom_addr.insert(id, va);
        }
        for (sym, va) in data_out.sym_addrs {
            sym_addrs.entry(sym).or_insert(va);
        }
        data_category_counts = data_out.category_counts;
    }

    if opts.bind_strong_exports {
        bundle.bind_strong_exports();
    }

    // Mandatory 100% self-round-trip check using `code_atom_realizes_slice`.
    let empty_weak = BTreeSet::new();
    let empty_got = BTreeMap::new();
    let empty_veneer = BTreeMap::new();
    let mut self_matched = 0usize;
    let self_mismatched = 0usize;
    for (atom_vec_idx, func_addr, orig_slice) in atom_orig_slices {
        let atom = &bundle.code[atom_vec_idx];
        let ok = code_atom_realizes_slice(
            atom,
            func_addr,
            orig_slice,
            &atom_addr,
            &sym_addrs,
            &empty_weak,
            &empty_got,
            &empty_veneer,
        );
        if ok {
            self_matched += 1;
        } else {
            bail!(
                "self-round-trip realization failed for extracted function `{}` at 0x{func_addr:x}",
                atom.debug_name
            );
        }
    }

    let selected_funcs = bundle.code.len();
    Ok(ElfExtractReport {
        bundle,
        total_text_funcs,
        selected_funcs,
        used_gopclntab_fallback,
        self_matched,
        self_mismatched,
        reloc_kind_counts,
        target_category_counts,
        data_category_counts,
        module_data,
        out_of_atom_cond_branches,
        sym_addrs,
        atom_addrs: atom_addr,
    })
}

// ---------------------------------------------------------------------------
// 2-ELF Differential Relocation Verification
// ---------------------------------------------------------------------------

/// Decode the target address implied by a single relocation site `r` (or paired `ADRP`+`lo12`) in
/// `slice` placed at `base`.
pub(crate) fn infer_reloc_site_target(
    c: &CodeAtomIr,
    base: u64,
    slice: &[u8],
    r: &RelocSiteIr,
) -> Option<u64> {
    let off = r.offset as usize;
    let pc = base.wrapping_add(r.offset);
    let w = word_of_bytes_le(slice, off);
    match r.kind {
        RelocKind::Call26 | RelocKind::Jump26 => decode_branch26_target(pc, w),
        RelocKind::AdrPrelLo21 => decode_adr_target(pc, w),
        RelocKind::Condbr19 | RelocKind::LdPrelLo19 => decode_imm19_target(pc, w),
        RelocKind::Tstbr14 => decode_tstbr14_target(pc, w),
        RelocKind::AdrpHi21 | RelocKind::AdrpHi21Nc => {
            let page = decode_adrp_page(pc, w)?;
            let lo = c.relocs.iter().find(|r2| {
                r2.offset > r.offset
                    && r2.target == r.target
                    && r2.addend == r.addend
                    && lo12_scale_for_reloc(r2.kind).is_some()
            })?;
            let scale = lo12_scale_for_reloc(lo.kind)?;
            let w_lo = word_of_bytes_le(slice, lo.offset as usize);
            Some(page.wrapping_add(decode_lo12_scaled(w_lo, scale)))
        }
        _ => None,
    }
}

pub(crate) fn lo12_scale_for_reloc(kind: RelocKind) -> Option<u32> {
    match kind {
        RelocKind::AddLo12 | RelocKind::Ldst8Lo12 => Some(0),
        RelocKind::Ldst16Lo12 => Some(1),
        RelocKind::Ldst32Lo12 => Some(2),
        RelocKind::Ldst64Lo12 => Some(3),
        RelocKind::Ldst128Lo12 => Some(4),
        _ => None,
    }
}

/// Cross-check every extracted function in `report` against a second static ELF64 `elf2_bytes`.
pub fn verify_extracted_atoms_against_elf(
    report: &ElfExtractReport,
    elf2_bytes: &[u8],
) -> Result<DifferentialVerifyReport> {
    let parsed2 = parse_go_elf(elf2_bytes, None)?;
    let go_type2 = parsed2.go_type_sec();

    let mut common_same_size = 0usize;
    let mut common_diff_size = 0usize;
    let mut missing_in_second = 0usize;

    let elf2_is_stripped = !parsed2.has_native_symtab;
    let mut placed: Vec<(&CodeAtomIr, u64, &[u8])> = Vec::new();
    let mut atom_addr2: BTreeMap<AtomIdIr, u64> = BTreeMap::new();
    let mut sym_addrs2: BTreeMap<String, u64> = if elf2_is_stripped {
        // On stripped `elf2`, omit ambiguous duplicate `.gopclntab` function names (ABIInternal vs
        // `.abi0`) from pre-seeded `sym_addrs2` so `inferred_candidates` binds each relocation
        // to its exact target address.
        parsed2
            .sym_by_name
            .iter()
            .filter(|(k, _)| parsed2.fn_by_name.get(*k).is_none_or(|v| v.len() <= 1))
            .map(|(k, &v)| (k.clone(), v))
            .collect()
    } else {
        parsed2.sym_by_name.clone()
    };
    for (k, &v) in &parsed2.funcdesc_by_name {
        sym_addrs2.insert(k.clone(), v);
    }

    for atom in &report.bundle.code {
        let Some(cands) = parsed2.fn_by_name.get(&atom.debug_name) else {
            missing_in_second += 1;
            continue;
        };
        let reloc_offs: BTreeSet<usize> = atom.relocs.iter().map(|r| r.offset as usize).collect();
        let template_matches = |slice: &[u8]| -> bool {
            if slice.len() != atom.bytes.len() {
                return false;
            }
            let mut off = 0usize;
            while off + 4 <= atom.bytes.len() {
                if !reloc_offs.contains(&off)
                    && word_of_bytes_le(slice, off) != word_of_bytes_le(&atom.bytes, off)
                {
                    return false;
                }
                off += 4;
            }
            true
        };
        let same_size_cands: Vec<(u64, &[u8])> = cands
            .iter()
            .filter(|&&(_, sz)| {
                if elf2_is_stripped {
                    sz as usize >= atom.bytes.len()
                } else {
                    sz as usize == atom.bytes.len()
                }
            })
            .filter_map(|&(a, _)| parsed2.rx_slice(a, atom.bytes.len()).map(|sl| (a, sl)))
            .collect();
        if same_size_cands.is_empty() {
            common_diff_size += 1;
            continue;
        }
        let (addr2, slice2) = same_size_cands
            .iter()
            .copied()
            .find(|&(_, sl)| template_matches(sl))
            .unwrap_or(same_size_cands[0]);
        common_same_size += 1;
        atom_addr2.insert(atom.id.clone(), addr2);
        sym_addrs2.insert(atom.debug_name.clone(), addr2);
        placed.push((atom, addr2, slice2));
    }

    let mut inferred_candidates: BTreeMap<String, BTreeSet<u64>> = BTreeMap::new();
    for &(atom, addr2, slice2) in &placed {
        for r in &atom.relocs {
            let TargetRefIr::Sym { ref name, .. } = r.target else {
                continue;
            };
            if sym_addrs2.contains_key(name) {
                continue;
            }
            let allow_infer = name.starts_with(GO_TYPE_SYM_PREFIX)
                || name.starts_with(GO_ITAB_SYM_PREFIX)
                || name.starts_with(GO_ANON_SYM_PREFIX)
                || elf2_is_stripped;
            if !allow_infer {
                continue;
            }
            let Some(target2) = infer_reloc_site_target(atom, addr2, slice2, r) else {
                continue;
            };
            let sym_base2 = target2.wrapping_sub(r.addend as u64);
            if name.starts_with(GO_TYPE_SYM_PREFIX) {
                let valid = go_type2.is_some_and(|gt| {
                    decode_go_abi_type_key(elf2_bytes, gt, sym_base2).as_deref()
                        == Some(name.as_str())
                });
                if !valid {
                    continue;
                }
            } else if name.starts_with(GO_ITAB_SYM_PREFIX) {
                let valid = go_type2.is_some_and(|gt| {
                    decode_go_abi_itab_key(elf2_bytes, gt, sym_base2).as_deref()
                        == Some(name.as_str())
                });
                if !valid {
                    continue;
                }
            } else if !parsed2.vaddr_in_any_load(sym_base2) {
                continue;
            }
            inferred_candidates
                .entry(name.clone())
                .or_default()
                .insert(sym_base2);
        }
    }
    for (name, cands) in &inferred_candidates {
        if cands.len() == 1 {
            sym_addrs2.insert(name.clone(), *cands.iter().next().unwrap());
        }
    }

    let empty_weak = BTreeSet::new();
    let empty_got = BTreeMap::new();
    let empty_veneer = BTreeMap::new();
    let mut matched = 0usize;
    let mut mismatched = 0usize;
    let mut mismatches = Vec::new();

    for &(atom, addr2, slice2) in &placed {
        let ok = code_atom_realizes_slice(
            atom,
            addr2,
            slice2,
            &atom_addr2,
            &sym_addrs2,
            &empty_weak,
            &empty_got,
            &empty_veneer,
        );
        if ok {
            matched += 1;
        } else {
            mismatched += 1;
            if mismatches.len() < 30 {
                let reason =
                    diagnose_atom_mismatch(atom, addr2, slice2, &sym_addrs2, &inferred_candidates);
                mismatches.push(format!("`{}` (0x{addr2:x}): {reason}", atom.debug_name));
            }
        }
    }

    Ok(DifferentialVerifyReport {
        common_same_size,
        common_diff_size,
        missing_in_second,
        matched,
        mismatched,
        mismatches,
    })
}

fn diagnose_atom_mismatch(
    atom: &CodeAtomIr,
    addr2: u64,
    slice2: &[u8],
    sym_addrs2: &BTreeMap<String, u64>,
    inferred_candidates: &BTreeMap<String, BTreeSet<u64>>,
) -> String {
    for r in &atom.relocs {
        if let TargetRefIr::Sym { ref name, .. } = r.target
            && !sym_addrs2.contains_key(name)
        {
            if let Some(cands) = inferred_candidates.get(name)
                && cands.len() > 1
            {
                return format!(
                    "+0x{:x} ({}) symbol `{name}` has {} conflicting inferred addresses in elf2",
                    r.offset,
                    r.kind.lean_name(),
                    cands.len()
                );
            }
            return format!(
                "+0x{:x} ({}) unresolved symbol `{name}` in elf2",
                r.offset,
                r.kind.lean_name()
            );
        }
    }
    let reloc_offs: BTreeSet<usize> = atom.relocs.iter().map(|r| r.offset as usize).collect();
    let mut off = 0usize;
    while off + 4 <= atom.bytes.len() {
        let w0 = word_of_bytes_le(&atom.bytes, off);
        let w2 = word_of_bytes_le(slice2, off);
        if !reloc_offs.contains(&off) && w0 != w2 {
            return format!(
                "+0x{off:x} non-relocated word differs: atom=0x{w0:08x}, elf2=0x{w2:08x}"
            );
        }
        off += 4;
    }
    format!(
        "relocation word mismatch at base 0x{addr2:x} (likely shifted target or out-of-range encoding)"
    )
}

fn dedup_ident(stem: &str, idx: usize, used: &mut BTreeSet<String>) -> String {
    if used.insert(stem.to_string()) {
        return stem.to_string();
    }
    let mut k = 0usize;
    loop {
        let cand = if k == 0 {
            format!("{stem}_f{idx}")
        } else {
            format!("{stem}_f{idx}_{k}")
        };
        if used.insert(cand.clone()) {
            return cand;
        }
        k += 1;
    }
}
