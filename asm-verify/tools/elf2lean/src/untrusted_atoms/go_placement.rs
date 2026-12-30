// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Go Static ELF64 Placement & Data-Split Witness Emitter (`untrusted_atoms::go_placement`) —
//! `[OUTSIDE TCB]`.
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]` (`[proof]` — matches placement-generic Go `CodeAtom` and
//!   `ObjDataAtom` bundles against a static AArch64 Go ELF64 binary, carves disjoint Go runtime
//!   read-only metadata slices, and emits a standard Lean 4 `StaticElfConfig` placement module
//!   plus pure `firstmoduledata` / `..inittask` / section-bound metadata constants).
//! - **Purpose:** Replaces manual per-binary Lean meta ELF carvers and hand-transcribed
//!   `DataSplit` modules with one deterministic `elf2lean place-go-elf` step.

use std::fmt::Write as _;

use anyhow::{Result, anyhow, bail};
use object::Endianness;
use object::elf;
use object::read::elf::{ElfFile64, ProgramHeader as _};

use crate::trusted_common::{ObjObject, lean_string_lit};
use crate::untrusted_atoms::elf_placement::{
    ElfPlacementOptions, ElfPlacementWitness, ElfRawRoSliceWitness, emit_elf_placement_module,
    match_elf_placement_with_sym_elf, verify_disjoint_static_intervals,
};
use crate::untrusted_atoms::go_data::{GoModuleDataInfo, parse_go_moduledata};
use crate::untrusted_atoms::AtomBundle;

/// Configuration for [`place_go_elf`] and [`emit_go_elf_placement_module`].
#[derive(Clone, Debug)]
pub struct GoPlacementOptions {
    /// Carve `.gopclntab` `findfunctab` and `pcHeader` as disjoint `.rawRoSlice` entries when not
    /// already covered by placed `DataAtomIr`s.
    pub carve_gopclntab: bool,
    /// Carve `runtime.gcdata` and `runtime.gcbss` as disjoint `.rawRoSlice` entries when not
    /// already covered by placed `DataAtomIr`s.
    pub carve_gc_bitmaps: bool,
    /// Emit `<p>GoInitTasks` ordered `runtime.initTask` witness constants.
    pub emit_inittask_witness: bool,
    /// Emit `<p>GoModuleData` / section-bound metadata constants (`firstmoduledata`, `gcdata`,
    /// `gcbss`, `findfunctab`, `noptrdata`/`data`/`bss`/`noptrbss`, `types`, `rodata`, `gofunc`).
    pub emit_data_split: bool,
    /// Also carve C/C++ unwind tables (`.eh_frame_hdr`, `.eh_frame`, `.gcc_except_table`).
    pub carve_unwind_tables: bool,
}

impl Default for GoPlacementOptions {
    fn default() -> Self {
        Self {
            carve_gopclntab: true,
            carve_gc_bitmaps: true,
            emit_inittask_witness: true,
            emit_data_split: true,
            carve_unwind_tables: false,
        }
    }
}

/// Verified Go ELF64 placement witness together with parsed `firstmoduledata` and carved metadata
/// summary.
#[derive(Clone, Debug)]
pub struct GoElfPlacementResult {
    pub witness: ElfPlacementWitness,
    pub module_data: Option<GoModuleDataInfo>,
    /// Names of Go runtime raw read-only slices added to `witness.unwind_slices`.
    pub carved_go_slices: Vec<String>,
}

fn find_ro_file_slice<'a>(
    elf_bytes: &'a [u8],
    vaddr: u64,
    size: u64,
) -> Option<(u64, &'a [u8])> {
    if size == 0 || vaddr == 0 {
        return None;
    }
    let elf = ElfFile64::<Endianness>::parse(elf_bytes).ok()?;
    let endian = elf.endian();
    let end = vaddr.checked_add(size)?;
    if end > 0x0000_7000_0000_0000 {
        return None;
    }
    for ph in elf.elf_program_headers() {
        if ph.p_type(endian) != elf::PT_LOAD {
            continue;
        }
        let flags = ph.p_flags(endian).0;
        // Strict RO segment: PF_R set, PF_W clear.
        if (flags & elf::PF_R.0) == 0 || (flags & elf::PF_W.0) != 0 {
            continue;
        }
        let seg_va = ph.p_vaddr(endian);
        let seg_filesz = ph.p_filesz(endian);
        if vaddr >= seg_va && end <= seg_va.saturating_add(seg_filesz) {
            let file_off = ph.p_offset(endian).checked_add(vaddr - seg_va)?;
            let start = file_off as usize;
            let stop = start.checked_add(size as usize)?;
            let slice = elf_bytes.get(start..stop)?;
            return Some((file_off, slice));
        }
    }
    None
}

fn interval_is_free(witness: &ElfPlacementWitness, vaddr: u64, size: u64) -> bool {
    let end = vaddr.saturating_add(size);
    let phdr_len = (56 * witness.e_phnum) as u64;
    if witness.phdr_mapped_ro {
        let pe = witness.phdr_vaddr.saturating_add(phdr_len);
        if !(end <= witness.phdr_vaddr || pe <= vaddr) {
            return false;
        }
    }
    if witness
        .placed_atoms
        .iter()
        .any(|aw| aw.in_static_entries && !(end <= aw.vaddr || aw.vaddr.saturating_add(aw.size) <= vaddr))
    {
        return false;
    }
    if witness
        .got_slots
        .iter()
        .any(|gw| !(end <= gw.vaddr || gw.vaddr.saturating_add(8) <= vaddr))
    {
        return false;
    }
    if let Some(ref tls) = witness.pt_tls_init
        && !(end <= tls.vaddr || tls.vaddr.saturating_add(tls.size) <= vaddr)
    {
        return false;
    }
    if witness
        .unwind_slices
        .iter()
        .any(|uw| !(end <= uw.vaddr || uw.vaddr.saturating_add(uw.size) <= vaddr))
    {
        return false;
    }
    true
}

/// Match `bundle` against a static AArch64 Go ELF64 binary (stripped or unstripped), parse
/// `firstmoduledata` + `..inittask` metadata, and carve disjoint Go read-only runtime slices
/// (`gcdata`, `gcbss`, `findfunctab`, `pcHeader`) into `StaticEntries`.
pub fn place_go_elf(
    bundle: &AtomBundle,
    units: &[(String, &ObjObject)],
    elf_bytes: &[u8],
    sym_elf_bytes: Option<&[u8]>,
    required_exports: &[String],
    opts: &GoPlacementOptions,
) -> Result<GoElfPlacementResult> {
    let mut witness = match_elf_placement_with_sym_elf(
        bundle,
        units,
        elf_bytes,
        sym_elf_bytes,
        required_exports,
        opts.carve_unwind_tables,
    )?;

    let module_data = parse_go_moduledata(elf_bytes, sym_elf_bytes).ok();
    let mut carved_go_slices = Vec::new();

    if let Some(ref md) = module_data {
        let mut try_carve_ro = |lean_stem: &str,
                                thm_stem: &str,
                                sec_name: &str,
                                vaddr: u64,
                                size: u64| {
            if size == 0 || !interval_is_free(&witness, vaddr, size) {
                return;
            }
            if let Some((file_off, slice)) = find_ro_file_slice(elf_bytes, vaddr, size) {
                witness.unwind_slices.push(ElfRawRoSliceWitness {
                    lean_stem: lean_stem.to_string(),
                    thm_stem: thm_stem.to_string(),
                    section_name: sec_name.to_string(),
                    vaddr,
                    file_off,
                    size,
                    is_rw: false,
                    slice_bytes: slice.to_vec(),
                });
                carved_go_slices.push(sec_name.to_string());
            }
        };

        if opts.carve_gc_bitmaps {
            try_carve_ro(
                "GoGcData",
                "go_gcdata",
                "runtime.gcdata",
                md.gcdata_vaddr,
                md.gcdata_size,
            );
            try_carve_ro(
                "GoGcBss",
                "go_gcbss",
                "runtime.gcbss",
                md.gcbss_vaddr,
                md.gcbss_size,
            );
        }

        if opts.carve_gopclntab {
            // 72-byte `runtime.pcHeader` at the start of `.gopclntab`.
            try_carve_ro(
                "GoPcHeader",
                "go_pc_header",
                ".gopclntab.pcHeader",
                md.pclntab_vaddr,
                72,
            );
            try_carve_ro(
                "GoFindFuncTab",
                "go_findfunctab",
                "runtime.findfunctab",
                md.findfunctab_vaddr,
                md.findfunctab_size,
            );
        }
    }

    let phdr_len = (56 * witness.e_phnum) as u64;
    verify_disjoint_static_intervals(
        witness.phdr_mapped_ro,
        witness.phdr_vaddr,
        phdr_len,
        &witness.placed_atoms,
        &witness.got_slots,
        witness.pt_tls_init.as_ref(),
        &witness.unwind_slices,
    )
    .map_err(|e| anyhow!("Go placement interval verification failed: {e}"))?;

    Ok(GoElfPlacementResult {
        witness,
        module_data,
        carved_go_slices,
    })
}

fn render_go_metadata_defs(
    prefix: &str,
    md: &GoModuleDataInfo,
    opts: &GoPlacementOptions,
) -> String {
    let mut out = String::new();
    let p = prefix;

    if opts.emit_data_split {
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "/-! ## Go `firstmoduledata` & Runtime Section Bounds (layout `{}`) -/",
            md.layout
        );
        let _ = writeln!(out);
        let fields: &[(&str, u64)] = &[
            ("FirstModuleDataVaddr", md.vaddr),
            ("FirstModuleDataSize", md.size),
            ("PclntabVaddr", md.pclntab_vaddr),
            ("PclntabSize", md.pclntab_size),
            ("EpclntabVaddr", md.epclntab),
            ("FuncNameTabVaddr", md.funcnametab_vaddr),
            ("FuncNameTabLen", md.funcnametab_len),
            ("PcTabVaddr", md.pctab_vaddr),
            ("PcTabLen", md.pctab_len),
            ("FTabVaddr", md.ftab_vaddr),
            ("FTabLen", md.ftab_len),
            ("FindFuncTabVaddr", md.findfunctab_vaddr),
            ("FindFuncTabSize", md.findfunctab_size),
            ("MinPc", md.minpc),
            ("MaxPc", md.maxpc),
            ("TextVaddr", md.text),
            ("ETextVaddr", md.etext),
            ("NoPtrDataVaddr", md.noptrdata),
            ("ENoPtrDataVaddr", md.enoptrdata),
            ("DataVaddr", md.data),
            ("EDataVaddr", md.edata),
            ("BssVaddr", md.bss),
            ("EBssVaddr", md.ebss),
            ("NoPtrBssVaddr", md.noptrbss),
            ("ENoPtrBssVaddr", md.enoptrbss),
            ("GcDataVaddr", md.gcdata_vaddr),
            ("GcDataSize", md.gcdata_size),
            ("GcBssVaddr", md.gcbss_vaddr),
            ("GcBssSize", md.gcbss_size),
            ("TypesVaddr", md.types),
            ("ETypesVaddr", md.etypes),
            ("RodataVaddr", md.rodata),
            ("GoFuncVaddr", md.gofunc),
            ("InitTasksSliceVaddr", md.inittasks_slice_vaddr),
            ("InitTasksSliceLen", md.inittasks_slice_len),
        ];
        for (name, val) in fields {
            if name.ends_with("Size") || name.ends_with("Len") {
                let _ = writeln!(out, "@[expose] def {p}GoMd{name} : Nat := 0x{val:x}");
            } else {
                let _ = writeln!(out, "@[expose] def {p}GoMd{name} : BitVec 64 := 0x{val:x}#64");
            }
        }
        let _ = writeln!(out, "@[expose] def {p}GoMdHasMain : Nat := {}", md.hasmain);
    }

    if opts.emit_inittask_witness {
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "/-! ## Ordered Go `inittasks` Witness (`{}`, {} tasks) -/",
            if md.inittasks_slice_vaddr != 0 {
                format!("0x{:x}", md.inittasks_slice_vaddr)
            } else {
                "none".to_string()
            },
            md.inittasks.len()
        );
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "@[expose] def {p}GoInitTasks : List (String × BitVec 64 × List (String × BitVec 64)) := ["
        );
        for (ti, task) in md.inittasks.iter().enumerate() {
            let comma = if ti + 1 < md.inittasks.len() { "," } else { "" };
            let fns: Vec<String> = task
                .fn_names
                .iter()
                .zip(task.fn_addrs.iter())
                .map(|(n, a)| format!("({}, 0x{a:x}#64)", lean_string_lit(n)))
                .collect();
            let _ = writeln!(
                out,
                "  ({}, 0x{:x}#64, [{}]){comma}",
                lean_string_lit(&task.symbol_name),
                task.vaddr,
                fns.join(", ")
            );
        }
        let _ = writeln!(out, "]");
    }

    out
}

/// Emit a complete Lean 4 placement witness module (`StaticElfConfig` + `FastElf` / `FastPlacement`
/// `PT_LOAD` slice proofs + Go `firstmoduledata` / `inittasks` / `DataSplit` constants) directly
/// consumable by `elab_static_carve`.
pub fn emit_go_elf_placement_module(
    emit_opts: &ElfPlacementOptions,
    bundle: &AtomBundle,
    result: &GoElfPlacementResult,
    go_opts: &GoPlacementOptions,
) -> Result<String> {
    let base_src = emit_elf_placement_module(emit_opts, bundle, &result.witness);
    let Some(ref md) = result.module_data else {
        return Ok(base_src);
    };
    if !go_opts.emit_data_split && !go_opts.emit_inittask_witness {
        return Ok(base_src);
    }
    let extra = render_go_metadata_defs(&emit_opts.prefix, md, go_opts);

    // Insert Go metadata constants inside the namespace and `public section` right before closing.
    let closing = match emit_opts.namespace.as_deref().filter(|s| !s.is_empty()) {
        Some(ns) => format!("end {ns}\nend\n"),
        None => "end\n".to_string(),
    };
    if let Some(stripped) = base_src.strip_suffix(&closing) {
        Ok(format!("{stripped}{extra}\n{closing}"))
    } else {
        bail!("unexpected placement module closing trailer while appending Go metadata");
    }
}
