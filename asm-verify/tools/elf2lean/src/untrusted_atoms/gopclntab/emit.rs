// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Lean 4 `module` and summary renderer for parsed Go `.gopclntab` metadata (`[OUTSIDE TCB]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]` (`[proof]` — emits untrusted Lean 4 `@[expose] def` constants
//!   matching `ProofLib.Arm64.Go.StackMapTV`).
//! - **Purpose:** Formats a [`GoPclnReport`] (optionally merged with [`GoVerifyHint`] entries) as a
//!   standalone Lean 4 `module` file, and formats human-readable `--summary` reports.
//!
//! # When to Read This File
//! - Read this file when updating the emitted Lean 4 syntax or field names to match
//!   `ProofLib.Arm64.Go.StackMapTV`.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use anyhow::Result;

use crate::trusted_common::lean_string_lit;
use crate::trusted_extractor::doc_safe;
use crate::untrusted_atoms::emit::{default_apache_header_lines, render_int_lit};

use super::abi::{GoFuncAbiMeta, render_go_abi_lean_decls};
use super::{
    AbsState, BlockInv, CalleeAbi, CalleeKind, GoFuncEntry, GoPclnReport, GoVerifyHint, GoWordTy,
    HintMap, HintRegTy, HintSlotTy, PcRange, RawGoFuncBytes, StackMap, StackObjectRecord, WbRegion,
    merge_callees, resolve_report_hints,
};

/// Options controlling [`emit_lean_module`].
#[derive(Clone, Debug)]
pub struct EmitLeanOptions {
    /// Lean namespace wrapping the emitted declarations.
    pub namespace: String,
    /// Whether to emit `<ident>_raw : RawGoFuncBytes` (requires `GoFuncEntry::raw` to be present).
    pub emit_raw: bool,
    /// Optional human-readable source label recorded in the module docstring.
    pub source_label: Option<String>,
}

impl Default for EmitLeanOptions {
    fn default() -> Self {
        Self {
            namespace: "GoPcln".to_string(),
            emit_raw: false,
            source_label: None,
        }
    }
}

/// Sanitize a Go symbol name into a valid, non-empty Lean identifier stem.
pub fn sanitize_go_ident(name: &str) -> String {
    let mut out = String::with_capacity(name.len() + 4);
    for c in name.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            out.push(c);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || !out.as_bytes()[0].is_ascii_alphabetic() {
        out.insert_str(0, "fn_");
    }
    out
}

fn unique_ident(name: &str, used: &mut BTreeSet<String>) -> String {
    let base = sanitize_go_ident(name);
    if used.insert(base.clone()) {
        return base;
    }
    let mut idx = 2usize;
    loop {
        let cand = format!("{base}_{idx}");
        if used.insert(cand.clone()) {
            return cand;
        }
        idx += 1;
    }
}

fn render_u8_list(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "[]".to_string();
    }
    let mut out = String::with_capacity(bytes.len() * 6 + 2);
    out.push('[');
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "0x{b:02x}");
    }
    out.push(']');
    out
}

fn render_u8_list_of_lists(lists: &[Vec<u8>]) -> String {
    if lists.is_empty() {
        return "[]".to_string();
    }
    let mut out = String::from("[");
    for (i, bs) in lists.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&render_u8_list(bs));
    }
    out.push(']');
    out
}

fn render_nat_list(vals: &[u64]) -> String {
    if vals.is_empty() {
        return "[]".to_string();
    }
    let mut out = String::from("[");
    for (i, v) in vals.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{v}");
    }
    out.push(']');
    out
}

fn render_pc_ranges(ranges: &[PcRange], indent: &str) -> String {
    if ranges.is_empty() {
        return "[]".to_string();
    }
    let mut out = String::from("[\n");
    for (i, r) in ranges.iter().enumerate() {
        let comma = if i + 1 < ranges.len() { "," } else { "" };
        let _ = writeln!(
            out,
            "{indent}  {{ startOff := {}, endOff := {}, val := {} }}{comma}",
            r.start_off,
            r.end_off,
            render_int_lit(i64::from(r.val))
        );
    }
    let _ = write!(out, "{indent}]");
    out
}

fn render_stack_map(sm: Option<&StackMap>) -> String {
    match sm {
        None => "none".to_string(),
        Some(m) => format!(
            "some {{ n := {}, nbit := {}, bytedata := {} }}",
            render_int_lit(i64::from(m.n)),
            render_int_lit(i64::from(m.nbit)),
            render_u8_list(&m.bytedata)
        ),
    }
}

fn render_stack_objects(objs: &[StackObjectRecord], indent: &str) -> String {
    if objs.is_empty() {
        return "[]".to_string();
    }
    let mut out = String::from("[\n");
    for (i, o) in objs.iter().enumerate() {
        let comma = if i + 1 < objs.len() { "," } else { "" };
        let _ = writeln!(
            out,
            "{indent}  {{ off := {}, size := {}, ptrBytes := {}, gcdataOff := {:#x}, gcbits := {} }}{comma}",
            render_int_lit(i64::from(o.off)),
            render_int_lit(i64::from(o.size)),
            render_int_lit(i64::from(o.ptr_bytes)),
            o.gcdata_off,
            render_u8_list(&o.gcbits)
        );
    }
    let _ = write!(out, "{indent}]");
    out
}

/// Render a [`GoWordTy`] as a Lean 4 constructor literal.
pub fn render_word_ty(ty: GoWordTy) -> String {
    match ty {
        GoWordTy::Uninit => ".uninit".to_string(),
        GoWordTy::Dead => ".dead".to_string(),
        GoWordTy::Scalar => ".scalar".to_string(),
        GoWordTy::Ptr => ".ptr".to_string(),
        GoWordTy::GlobalPtr => ".globalPtr".to_string(),
        GoWordTy::Zero => ".zero".to_string(),
        GoWordTy::StackPtr(off) => format!(".stackPtr {}", render_int_lit(off)),
        GoWordTy::DerivedPtr(base) => format!(".derivedPtr {}", render_int_lit(base)),
    }
}

fn render_callee_kind(kind: CalleeKind) -> &'static str {
    match kind {
        CalleeKind::Normal => ".normal",
        CalleeKind::Morestack => ".morestack",
        CalleeKind::NoGc => ".noGc",
        CalleeKind::GcWriteBarrier => ".gcWriteBarrier",
    }
}

fn render_reg_tys(regs: &[HintRegTy]) -> String {
    if regs.is_empty() {
        return "[]".to_string();
    }
    let mut out = String::from("[");
    for (i, r) in regs.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "({}, {})", r.reg, render_word_ty(r.ty));
    }
    out.push(']');
    out
}

fn render_slot_tys(slots: &[HintSlotTy]) -> String {
    if slots.is_empty() {
        return "[]".to_string();
    }
    let mut out = String::from("[");
    for (i, s) in slots.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "({}, {})", render_int_lit(s.off), render_word_ty(s.ty));
    }
    out.push(']');
    out
}

/// Render an [`AbsState`] as a Lean 4 structure literal.
pub fn render_abs_state(state: &AbsState) -> String {
    format!(
        "{{ regs := {}, slots := {} }}",
        render_reg_tys(&state.regs),
        render_slot_tys(&state.slots)
    )
}

/// Render a [`BlockInv`] as a Lean 4 structure literal.
pub fn render_block_inv(inv: &BlockInv) -> String {
    format!(
        "{{ pcOff := {}, state := {} }}",
        inv.pc_off,
        render_abs_state(&inv.state)
    )
}

fn render_words(words: &[u32]) -> String {
    if words.is_empty() {
        return "[]".to_string();
    }
    let mut out = String::from("[\n");
    for (chunk_idx, chunk) in words.chunks(8).enumerate() {
        out.push_str("  ");
        for (j, w) in chunk.iter().enumerate() {
            let global = chunk_idx * 8 + j;
            let comma = if global + 1 < words.len() { "," } else { "" };
            if j > 0 {
                out.push(' ');
            }
            let _ = write!(out, "0x{w:08x}#32{comma}");
        }
        out.push('\n');
    }
    out.push(']');
    out
}

fn render_callees(callees: &[CalleeAbi]) -> String {
    if callees.is_empty() {
        return "[]".to_string();
    }
    let mut out = String::from("[\n");
    for (i, c) in callees.iter().enumerate() {
        let comma = if i + 1 < callees.len() { "," } else { "" };
        let target = match c.target {
            Some(addr) => format!("some {addr:#x}"),
            None => "none".to_string(),
        };
        let comment = match &c.target_name {
            Some(name) => format!("  -- {}", name.replace(['\n', '\r'], " ")),
            None => String::new(),
        };
        let _ = writeln!(
            out,
            "  {{ pcOff := {}, target := {target}, kind := {}, inRegs := {}, outRegs := {} }}{comma}{comment}",
            c.pc_off,
            render_callee_kind(c.kind),
            render_reg_tys(&c.in_regs),
            render_reg_tys(&c.out_regs)
        );
    }
    out.push(']');
    out
}

fn render_wb_regions(regions: &[WbRegion]) -> String {
    let mut spans: Vec<(u64, u64, u64)> = Vec::new();
    for r in regions {
        if r.unsafe_ranges.is_empty() {
            spans.push((r.load_off, r.unsafe_start, r.unsafe_end));
        } else {
            for &[s, e] in &r.unsafe_ranges {
                spans.push((r.load_off, s, e));
            }
        }
    }
    if spans.is_empty() {
        return "[]".to_string();
    }
    let mut out = String::from("[\n");
    for (i, (load_off, start, end)) in spans.iter().enumerate() {
        let comma = if i + 1 < spans.len() { "," } else { "" };
        let _ = writeln!(
            out,
            "  {{ loadOff := {load_off}, unsafeStart := {start}, unsafeEnd := {end} }}{comma}"
        );
    }
    out.push(']');
    out
}

fn render_opt_u8_list(bytes: Option<&[u8]>) -> String {
    match bytes {
        None => "none".to_string(),
        Some(bs) => format!("some {}", render_u8_list(bs)),
    }
}

fn write_raw_def(out: &mut String, ident: &str, raw: &RawGoFuncBytes) {
    let _ = writeln!(out, "@[expose] def {ident}_raw : RawGoFuncBytes := {{");
    let _ = writeln!(out, "  pcspBytes := {}", render_u8_list(&raw.pcsp_bytes));
    let _ = writeln!(
        out,
        "  unsafePointBytes := {}",
        render_u8_list(&raw.unsafe_point_bytes)
    );
    let _ = writeln!(
        out,
        "  stackMapIdxBytes := {}",
        render_u8_list(&raw.stack_map_idx_bytes)
    );
    let _ = writeln!(
        out,
        "  argsMapBytes := {}",
        render_opt_u8_list(raw.args_map_bytes.as_deref())
    );
    let _ = writeln!(
        out,
        "  localsMapBytes := {}",
        render_opt_u8_list(raw.locals_map_bytes.as_deref())
    );
    let _ = writeln!(
        out,
        "  stackObjectsBytes := {}",
        render_opt_u8_list(raw.stack_objects_bytes.as_deref())
    );
    let _ = writeln!(
        out,
        "  stkObjGcbits := {}",
        render_u8_list_of_lists(&raw.stk_obj_gcbits)
    );
    let _ = writeln!(out, "}}\n");
}

fn write_func_defs(
    out: &mut String,
    ident: &str,
    func: &GoFuncEntry,
    hint: Option<&GoVerifyHint>,
    emit_raw: bool,
) {
    let m = &func.meta;
    let _ = writeln!(out, "@[expose] def {ident}_meta : DecodedGoFuncMeta := {{");
    let _ = writeln!(out, "  name := {}", lean_string_lit(&m.name));
    let _ = writeln!(out, "  entryAddr := {:#x}", m.entry_addr);
    let _ = writeln!(out, "  endAddr := {:#x}", m.end_addr);
    let _ = writeln!(
        out,
        "  argsSize := {}",
        render_int_lit(i64::from(m.args_size))
    );
    let _ = writeln!(out, "  deferReturn := {}", m.defer_return);
    let _ = writeln!(out, "  funcId := {}", m.func_id);
    let _ = writeln!(out, "  flags := {}", m.flags);
    let _ = writeln!(out, "  pcsp := {}", render_pc_ranges(&m.pcsp, "  "));
    let _ = writeln!(
        out,
        "  unsafePoint := {}",
        render_pc_ranges(&m.unsafe_point, "  ")
    );
    let _ = writeln!(
        out,
        "  stackMapIdx := {}",
        render_pc_ranges(&m.stack_map_idx, "  ")
    );
    let _ = writeln!(
        out,
        "  argsMap := {}",
        render_stack_map(m.args_map.as_ref())
    );
    let _ = writeln!(
        out,
        "  localsMap := {}",
        render_stack_map(m.locals_map.as_ref())
    );
    let _ = writeln!(
        out,
        "  stackObjects := {}",
        render_stack_objects(&m.stack_objects, "  ")
    );
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(
        out,
        "@[expose] def {ident}_words : List (BitVec 32) := {}\n",
        render_words(&func.words)
    );

    if emit_raw && let Some(raw) = &func.raw {
        write_raw_def(out, ident, raw);
    }

    let _ = writeln!(
        out,
        "@[expose] def {ident}_reachable : List Nat := {}\n",
        render_nat_list(&func.reachable)
    );

    let callees = merge_callees(&func.calls, hint);
    let _ = writeln!(
        out,
        "@[expose] def {ident}_callees : List CalleeAbi := {}\n",
        render_callees(&callees)
    );

    let wb = hint.map(|h| h.wb_regions.as_slice()).unwrap_or(&[]);
    let _ = writeln!(
        out,
        "@[expose] def {ident}_wbRegions : List WbRegion := {}\n",
        render_wb_regions(wb)
    );

    let _ = writeln!(
        out,
        "@[expose] def {ident}_morestackStarts : List Nat := {}\n",
        render_nat_list(&func.morestack_starts)
    );

    if let Some(h) = hint {
        let entry_state = AbsState {
            regs: h.entry_regs.clone(),
            slots: h.entry_slots.clone(),
        };
        let _ = writeln!(
            out,
            "@[expose] def {ident}_entryState : AbsState := {}\n",
            render_abs_state(&entry_state)
        );
        let _ = writeln!(
            out,
            "@[expose] def {ident}_retRegs : List (Nat × GoWordTy) := {}\n",
            render_reg_tys(&h.ret_regs)
        );
        let hint_objs: Vec<StackObjectRecord> = h
            .stk_objs
            .iter()
            .map(|o| {
                // `gcdataOff` is a link-time `rodata` offset absent from compile-time hints;
                // copy it from the matching `off` entry while keeping `off`/`size`/`ptrBytes`/
                // `gcbits` from the hint so mismatches are still rejected by `beqStackObjects`.
                let fallback = m
                    .stack_objects
                    .iter()
                    .find(|p| p.off == o.off)
                    .map_or(0, |p| p.gcdata_off);
                o.to_record_with_gcdata_off(fallback)
            })
            .collect();
        let _ = writeln!(
            out,
            "@[expose] def {ident}_hintStkObjs : List StackObjectRecord := {}\n",
            render_stack_objects(&hint_objs, "")
        );
    }
}

/// Emit a Lean 4 `module` containing `ProofLib.Arm64.Go` declarations for `report`, resolving
/// per-function candidates from `hints`.
pub fn emit_lean_module(
    report: &GoPclnReport,
    hints: &HintMap,
    opts: &EmitLeanOptions,
) -> Result<String> {
    let mut warnings = Vec::new();
    let resolved = resolve_report_hints(report, hints, &mut warnings)?;
    Ok(emit_lean_module_resolved(report, &resolved, opts))
}

/// Emit a Lean 4 `module` using pre-resolved per-function hints aligned with `report.functions`.
pub fn emit_lean_module_resolved(
    report: &GoPclnReport,
    resolved_hints: &[Option<&GoVerifyHint>],
    opts: &EmitLeanOptions,
) -> String {
    emit_lean_module_with_abi(report, resolved_hints, None, opts)
}

/// Emit a Lean 4 `module` using pre-resolved per-function hints and optional Go `ABIInternal` /
/// `ABI0`, `morestack`, and `gcWriteBarrier` metadata (`abi`, aligned with `report.functions`).
pub fn emit_lean_module_with_abi(
    report: &GoPclnReport,
    resolved_hints: &[Option<&GoVerifyHint>],
    abi: Option<&[GoFuncAbiMeta]>,
    opts: &EmitLeanOptions,
) -> String {
    let mut out = String::new();
    out.push_str("/-\n");
    for line in default_apache_header_lines() {
        if line.is_empty() {
            out.push('\n');
        } else {
            let _ = writeln!(out, "{line}");
        }
    }
    out.push_str("-/\n\nmodule\n\n");
    out.push_str("public import ProofLib.Arm64.Go.StackMapTV\n\n");
    out.push_str("/-!\n# Extracted Go `.gopclntab` Stack-Map Metadata (`[OUTSIDE TCB]`)\n\n");
    out.push_str("Generated by `elf2lean gopclntab`.\n");
    if let Some(src) = &opts.source_label {
        let safe = doc_safe(src);
        let _ = writeln!(out, "- **Source**: `{safe}`");
    }
    let _ = writeln!(
        out,
        "- **pcHeader**: magic `{:#010x}`, minLC `{}`, ptrSize `{}`, nfunc `{}`",
        report.header.magic, report.header.min_lc, report.header.ptr_size, report.header.nfunc
    );
    let _ = writeln!(
        out,
        "- **Module bases**: text `{:#x}`, rodata `{:#x}`, gofunc `{:#x}`, epclntab `{:#x}`",
        report.module.text, report.module.rodata, report.module.gofunc, report.module.epclntab
    );
    out.push_str("-/\n\n");
    out.push_str("set_option autoImplicit false\n\n");
    let has_ns = !opts.namespace.is_empty();
    if has_ns {
        let _ = writeln!(out, "namespace {}\n", opts.namespace);
    }
    out.push_str("open ProofLib.Arm64.Go\n\n");
    out.push_str("public section\n\n");

    let mut used = BTreeSet::new();
    let mut idents = Vec::with_capacity(report.functions.len());
    for (idx, func) in report.functions.iter().enumerate() {
        let ident = unique_ident(&func.meta.name, &mut used);
        let hint = resolved_hints.get(idx).copied().flatten();
        write_func_defs(&mut out, &ident, func, hint, opts.emit_raw);
        idents.push(ident);
    }

    if let Some(abi_entries) = abi {
        out.push_str(&render_go_abi_lean_decls(abi_entries, &idents));
    }

    out.push_str("end\n");
    if has_ns {
        let _ = writeln!(out, "\nend {}", opts.namespace);
    }
    out
}

/// Render a human-readable summary of `report`.
pub fn render_summary(report: &GoPclnReport) -> String {
    let s = report.summary();
    let m = &report.module;
    let mut out = String::new();
    let _ = writeln!(
        out,
        "pcHeader: magic={:#010x} minLC={} ptrSize={} nfunc={} nfiles={}",
        report.header.magic,
        report.header.min_lc,
        report.header.ptr_size,
        report.header.nfunc,
        report.header.nfiles
    );
    let md_str = m
        .moduledata_vaddr
        .map_or_else(|| "none".to_string(), |a| format!("{a:#x}"));
    let _ = writeln!(
        out,
        "moduledata: source={:?} layout={} addr={md_str} text={:#x}..{:#x} rodata={:#x} gofunc={:#x} epclntab={:#x} textsects={}",
        m.source,
        m.layout,
        m.text,
        m.etext,
        m.rodata,
        m.gofunc,
        m.epclntab,
        m.text_sects.len()
    );
    let _ = writeln!(
        out,
        "functions: {} (module total: {})",
        s.funcs, s.module_total_funcs
    );
    let _ = writeln!(
        out,
        "  with argsMap: {}  localsMap: {}  stackObjects: {} ({} records)",
        s.with_args_map, s.with_locals_map, s.with_stack_objects, s.total_stack_objects
    );
    let _ = writeln!(
        out,
        "  with unsafePoint: {}  stackMapIdx: {}  pcsp ranges: {}",
        s.with_unsafe_point, s.with_stack_map_idx, s.total_pcsp_ranges
    );
    let _ = writeln!(
        out,
        "  unsafePoint ranges: unsafe={} restart1={} restart2={} restartAtEntry={}",
        s.unsafe_ranges, s.restart1_ranges, s.restart2_ranges, s.restart_at_entry_ranges
    );
    let _ = writeln!(
        out,
        "  direct BL calls: {} (morestack={}, gcWriteBarrier={}, noGc={}, unresolved={})  funcs with morestackStarts: {}",
        s.total_direct_calls,
        s.morestack_calls,
        s.gc_write_barrier_calls,
        s.no_gc_calls,
        s.unresolved_direct_calls,
        s.with_morestack_starts
    );
    let _ = writeln!(out, "  warnings: {}", s.warnings);
    for w in &report.warnings {
        let _ = writeln!(out, "  warning: {w}");
    }
    out
}
