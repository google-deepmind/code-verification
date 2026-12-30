// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` ProofLib V4 instruction-weighted liftability census for `EM_X86_64` ELFs.
//!
//! Parses relocatable `.o` objects or linked `ET_EXEC`/`ET_DYN` ELF binaries via `object`,
//! extracts defined `STT_FUNC` symbols and their section relocations, runs `decode_x86_stream`,
//! `lift_x86_v4`, and `V4Fn::check_wf`, and reports instruction-weighted liftability,
//! whole-function fallbacks, `Op::IsaRaw` island fraction (with `.classicCt` `RawTiming` breakdown),
//! `Op::Assert` fraction, and ranked unlifted/blocker opcode families.

use crate::decode::{decode_x86_insn, decode_x86_stream};
use crate::lift_x86_v4;
use anyhow::{Context, Result, bail};
use object::elf;
use object::{
    Architecture, File, Object, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget,
    SectionKind, SymbolKind,
};
use serde::Serialize;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use vdec_core::call_conv::CallConvRegistry;
use vdec_core::ir::{Op, RawTiming, Term};
use vdec_core::isa::{RelocInfo, RelocKind, V4LiftConfig};
use vdec_core::leak::LeakModel;

/// Options controlling an x86-64 V4 ELF census run.
#[derive(Debug, Clone)]
pub struct X86CensusOptions {
    /// Optional substring filter applied to function symbol names.
    pub filter: Option<String>,
    /// Leakage model passed to `lift_x86_v4` (`Erased` or `Traced`).
    pub leak_model: LeakModel,
    /// Number of top blockers to include in formatted output (default `20`).
    pub top_blockers: usize,
}

impl Default for X86CensusOptions {
    fn default() -> Self {
        Self {
            filter: None,
            leak_model: LeakModel::Erased,
            top_blockers: 20,
        }
    }
}

/// Aggregated blocker statistics for one unlifted opcode family or lifting failure category.
#[derive(Debug, Clone, Default, Serialize)]
pub struct X86BlockerStats {
    pub key: String,
    pub blocked_insns: usize,
    pub blocked_fns: usize,
    pub example_fn: String,
    pub example_bytes: String,
    pub example_error: String,
}

/// Complete instruction-weighted V4 liftability census report for one `EM_X86_64` ELF.
#[derive(Debug, Clone, Default, Serialize)]
pub struct X86CensusReport {
    pub input_path: String,
    pub leak_model: String,
    pub filter: Option<String>,
    pub total_fns: usize,
    pub lifted_fns: usize,
    pub fallback_fns: usize,
    pub total_insns: usize,
    /// Strict whole-function lifted instruction count (any failing function contributes `0`).
    pub lifted_insns: usize,
    /// Instruction-weighted liftability percentage (`100.0 * lifted_insns / total_insns`).
    pub liftability_pct: f64,
    /// `Op::IsaRaw` island count across all lifted L1 functions.
    pub island_ops: usize,
    pub island_dit_safe: usize,
    pub island_leak_inputs: usize,
    pub island_var_time: usize,
    pub fns_with_islands: usize,
    /// `Op::IsaRaw` count as a percentage of lifted machine instructions.
    pub island_fraction_pct: f64,
    /// `Op::Assert` count across all lifted L1 functions.
    pub assert_ops: usize,
    pub fns_with_asserts: usize,
    /// `Op::Assert` count as a percentage of lifted machine instructions.
    pub assert_fraction_pct: f64,
    /// Number of `Term::Switch` terminators in lifted functions.
    pub switch_terms: usize,
    /// Per-`RawId` name histogram across lifted functions.
    pub island_by_name: BTreeMap<String, usize>,
    /// Ranked blocker opcode/failure families (sorted by `blocked_insns` desc, `blocked_fns` desc).
    pub blockers: Vec<X86BlockerStats>,
}

/// Extracted x86-64 function slice from an ELF object/executable.
#[derive(Debug, Clone)]
struct ExtractedFn {
    name: String,
    bytes: Vec<u8>,
    relocs: Vec<RelocInfo>,
}

fn map_elf_x86_reloc_kind(r_type: u32) -> RelocKind {
    match elf::RelocationType(r_type) {
        elf::R_X86_64_PC32 => RelocKind::Pc32,
        elf::R_X86_64_PLT32 => RelocKind::Plt32,
        elf::R_X86_64_GOTPCREL => RelocKind::GotPcRel,
        elf::R_X86_64_GOTPCRELX | elf::R_X86_64_REX_GOTPCRELX => RelocKind::GotPcRelX,
        elf::R_X86_64_32 | elf::R_X86_64_32S => RelocKind::Abs32,
        elf::R_X86_64_64 => RelocKind::Abs64,
        _ => RelocKind::Generic,
    }
}

fn extract_x86_elf_functions(file: &File<'_>, filter: Option<&str>) -> Result<Vec<ExtractedFn>> {
    if file.architecture() != Architecture::X86_64 {
        bail!(
            "expected EM_X86_64 ELF binary, got {:?}",
            file.architecture()
        );
    }

    // Pre-collect per-section relocations keyed by section index (`usize`).
    let mut sec_relocs: BTreeMap<usize, Vec<(u64, RelocInfo)>> = BTreeMap::new();
    for sec in file.sections() {
        let mut list = Vec::new();
        for (r_off, rel) in sec.relocations() {
            let kind = match rel.flags() {
                RelocationFlags::Elf { r_type } => map_elf_x86_reloc_kind(r_type.0),
                _ => RelocKind::Generic,
            };
            let (sym_name, is_local_atom) = match rel.target() {
                RelocationTarget::Symbol(sym_idx) => match file.symbol_by_index(sym_idx) {
                    Ok(sym) => {
                        let name = sym
                            .name()
                            .ok()
                            .filter(|s| !s.is_empty())
                            .map(str::to_string)
                            .or_else(|| {
                                sym.section_index().and_then(|si| {
                                    file.section_by_index(si)
                                        .ok()
                                        .and_then(|s| s.name().ok().map(str::to_string))
                                })
                            })
                            .unwrap_or_else(|| format!("sym_{}", sym_idx.0));
                        let is_local = sym.section_index().is_some();
                        (name, is_local)
                    }
                    Err(_) => (format!("sym_{}", sym_idx.0), false),
                },
                RelocationTarget::Section(si) => {
                    let name = file
                        .section_by_index(si)
                        .ok()
                        .and_then(|s| s.name().ok().map(str::to_string))
                        .unwrap_or_else(|| format!("sec_{}", si.0));
                    (name, true)
                }
                RelocationTarget::Absolute => ("abs".to_string(), false),
                _ => ("reloc".to_string(), false),
            };
            list.push((
                r_off,
                RelocInfo {
                    offset: r_off,
                    sym_name,
                    addend: rel.addend(),
                    is_local_atom,
                    kind,
                },
            ));
        }
        if !list.is_empty() {
            sec_relocs.insert(sec.index().0, list);
        }
    }

    // Deduplicate aliased function symbols at the exact same `(section, sec_off, size)`.
    type SpanKey = (usize, u64, u64);
    type SpanEntry = (bool, String, Vec<u8>, Vec<RelocInfo>);
    let mut by_span: BTreeMap<SpanKey, SpanEntry> = BTreeMap::new();

    for sym in file.symbols() {
        if sym.kind() != SymbolKind::Text || sym.size() == 0 {
            continue;
        }
        let Some(sec_idx) = sym.section_index() else {
            continue;
        };
        let Ok(sec) = file.section_by_index(sec_idx) else {
            continue;
        };
        let Ok(sec_data) = sec.data() else {
            continue;
        };
        let sym_addr = sym.address();
        let sec_addr = sec.address();
        let rel_off = if sym_addr >= sec_addr {
            sym_addr - sec_addr
        } else {
            continue;
        };
        let start = rel_off as usize;
        let end = start.saturating_add(sym.size() as usize);
        if end > sec_data.len() {
            continue;
        }
        let name = sym
            .name()
            .ok()
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .unwrap_or_else(|| format!("fn_0x{:x}", sym_addr));

        let is_global = sym.is_global();
        let key = (sec_idx.0, rel_off, sym.size());
        let should_insert = match by_span.get(&key) {
            None => true,
            Some((prev_global, prev_name, _, _)) => {
                (!*prev_global && is_global)
                    || (*prev_global == is_global && name.len() < prev_name.len())
            }
        };
        if !should_insert {
            continue;
        }

        let mut relocs = Vec::new();
        if let Some(list) = sec_relocs.get(&sec_idx.0) {
            let fn_end = rel_off.saturating_add(sym.size());
            for (r_off, r) in list {
                // Handle both section-relative relocation offsets (`.o`) and VA offsets.
                let adjusted_off = if *r_off >= rel_off && *r_off < fn_end {
                    Some(*r_off - rel_off)
                } else if *r_off >= sym_addr && *r_off < sym_addr.saturating_add(sym.size()) {
                    Some(*r_off - sym_addr)
                } else {
                    None
                };
                if let Some(local_off) = adjusted_off {
                    let mut r_local = r.clone();
                    r_local.offset = local_off;
                    relocs.push(r_local);
                }
            }
        }

        by_span.insert(
            key,
            (is_global, name, sec_data[start..end].to_vec(), relocs),
        );
    }

    // Fallback: if an object contains executable text sections without `STT_FUNC` symbols,
    // treat each non-empty `SectionKind::Text` section as one entry.
    if by_span.is_empty() {
        for sec in file.sections() {
            if sec.kind() != SectionKind::Text {
                continue;
            }
            let Ok(sec_data) = sec.data() else {
                continue;
            };
            if sec_data.is_empty() {
                continue;
            }
            let name = sec
                .name()
                .ok()
                .filter(|s| !s.is_empty())
                .unwrap_or(".text")
                .to_string();
            let relocs = sec_relocs
                .get(&sec.index().0)
                .map(|list| list.iter().map(|(_, r)| r.clone()).collect())
                .unwrap_or_default();
            by_span.insert(
                (sec.index().0, 0, sec_data.len() as u64),
                (true, name, sec_data.to_vec(), relocs),
            );
        }
    }

    let mut out = Vec::with_capacity(by_span.len());
    for (_, (_, name, bytes, relocs)) in by_span {
        if let Some(substr) = filter
            && !name.contains(substr)
        {
            continue;
        }
        out.push(ExtractedFn {
            name,
            bytes,
            relocs,
        });
    }
    Ok(out)
}

/// Classify the leading unlifted x86-64 opcode family at `slice` into a normalized blocker key.
fn classify_decode_blocker(slice: &[u8], err: &str) -> String {
    let mut i = 0usize;
    let mut has_66 = false;
    let mut rep = "";
    let mut has_lock = false;
    while i < slice.len() && i < 15 {
        match slice[i] {
            0xF0 => {
                has_lock = true;
                i += 1;
            }
            0xF2 => {
                rep = "F2 ";
                i += 1;
            }
            0xF3 => {
                rep = "F3 ";
                i += 1;
            }
            0x66 => {
                has_66 = true;
                i += 1;
            }
            0x67 | 0x64 | 0x65 | 0x2E | 0x3E | 0x26 | 0x36 | 0x40..=0x4F => {
                i += 1;
            }
            _ => break,
        }
    }
    let pfx_tag = if has_lock {
        "LOCK "
    } else if !rep.is_empty() {
        rep
    } else if has_66 {
        "66 "
    } else {
        ""
    };
    if i >= slice.len() {
        return format!("decode:truncated ({err})");
    }
    let op = slice[i];
    if op == 0xC4 || op == 0xC5 {
        return format!("decode:VEX(0x{op:02X})");
    }
    if op == 0x62 {
        return "decode:EVEX(0x62)".to_string();
    }
    if op == 0x0F && i + 1 < slice.len() {
        let op2 = slice[i + 1];
        if (op2 == 0x38 || op2 == 0x3A) && i + 2 < slice.len() {
            let op3 = slice[i + 2];
            return format!("decode:{pfx_tag}0F {op2:02X} {op3:02X}");
        }
        return format!("decode:{pfx_tag}0F {op2:02X}");
    }
    format!("decode:{pfx_tag}{op:02X}")
}

/// Normalize a lifting / `check_wf` error message into a stable blocker family key.
fn classify_lift_blocker(err: &str) -> String {
    let base = err.lines().next().unwrap_or(err).trim();
    // Strip trailing ` at 0x...` or function-specific names in backticks.
    let mut cleaned = String::with_capacity(base.len());
    let mut in_backticks = false;
    let bytes = base.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'`' {
            in_backticks = !in_backticks;
            if !in_backticks {
                cleaned.push_str("`<fn>`");
            }
            i += 1;
            continue;
        }
        if !in_backticks {
            if base[i..].starts_with("0x") {
                cleaned.push_str("0x<off>");
                i += 2;
                while i < bytes.len() && bytes[i].is_ascii_hexdigit() {
                    i += 1;
                }
                continue;
            }
            cleaned.push(bytes[i] as char);
        }
        i += 1;
    }
    format!("lift:{cleaned}")
}

fn format_hex_prefix(bytes: &[u8]) -> String {
    let take = bytes.len().min(10);
    bytes[..take]
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<Vec<_>>()
        .join(" ")
}

/// Run the V4 liftability census over raw bytes of an `EM_X86_64` ELF object or executable.
pub fn run_x86_v4_census_bytes(
    label: &str,
    data: &[u8],
    opts: &X86CensusOptions,
) -> Result<X86CensusReport> {
    let file = File::parse(data).with_context(|| format!("failed to parse ELF `{label}`"))?;
    let fns = extract_x86_elf_functions(&file, opts.filter.as_deref())?;

    let cc_reg = CallConvRegistry::new();
    let lift_cfg = V4LiftConfig {
        leak_model: opts.leak_model,
        ..V4LiftConfig::default()
    };

    let mut report = X86CensusReport {
        input_path: label.to_string(),
        leak_model: match opts.leak_model {
            LeakModel::Erased => "erased".to_string(),
            LeakModel::Traced => "traced".to_string(),
        },
        filter: opts.filter.clone(),
        ..X86CensusReport::default()
    };
    let mut blocker_map: BTreeMap<String, X86BlockerStats> = BTreeMap::new();

    for f in &fns {
        report.total_fns += 1;

        match decode_x86_stream(&f.bytes) {
            Err(_) => {
                // Walk until the exact failing instruction to classify the blocker accurately.
                let mut pos = 0usize;
                let mut decoded_cnt = 0usize;
                let mut fail_key = "decode:unknown".to_string();
                let mut fail_bytes = String::new();
                let mut fail_err = String::new();
                while pos < f.bytes.len() {
                    match decode_x86_insn(&f.bytes[pos..], pos as u64) {
                        Ok(ins) => {
                            decoded_cnt += 1;
                            pos += (ins.len as usize).max(1);
                        }
                        Err(e) => {
                            let err_str = e.to_string();
                            fail_key = classify_decode_blocker(&f.bytes[pos..], &err_str);
                            fail_bytes = format_hex_prefix(&f.bytes[pos..]);
                            fail_err = err_str;
                            break;
                        }
                    }
                }
                let rem_bytes = f.bytes.len().saturating_sub(pos);
                let est_insns = decoded_cnt + (rem_bytes / 4).max(1);
                report.total_insns += est_insns;
                report.fallback_fns += 1;
                let entry = blocker_map
                    .entry(fail_key.clone())
                    .or_insert_with(|| X86BlockerStats {
                        key: fail_key,
                        blocked_insns: 0,
                        blocked_fns: 0,
                        example_fn: f.name.clone(),
                        example_bytes: fail_bytes,
                        example_error: fail_err,
                    });
                entry.blocked_insns += est_insns;
                entry.blocked_fns += 1;
            }
            Ok(decoded) => {
                let n_insns = decoded.len();
                report.total_insns += n_insns;
                let lift_res =
                    lift_x86_v4(&f.name, &f.bytes, 0, &f.relocs, None, &cc_reg, None, &lift_cfg)
                        .and_then(|out| {
                            out.l1_fn.check_wf()?;
                            out.l2_fn.check_wf()?;
                            Ok(out)
                        });
                match lift_res {
                    Ok(out) => {
                        report.lifted_fns += 1;
                        report.lifted_insns += n_insns;
                        let raw_by_id: BTreeMap<u32, (&str, RawTiming)> = out
                            .l1_fn
                            .raw_table
                            .iter()
                            .map(|r| (r.id, (r.name.as_str(), r.timing)))
                            .collect();
                        let mut fn_islands = 0usize;
                        let mut fn_asserts = 0usize;
                        for blk in &out.l1_fn.blocks {
                            for stmt in &blk.stmts {
                                match &stmt.op {
                                    Op::IsaRaw { id, .. } => {
                                        fn_islands += 1;
                                        report.island_ops += 1;
                                        if let Some(&(name, timing)) = raw_by_id.get(id) {
                                            *report
                                                .island_by_name
                                                .entry(name.to_string())
                                                .or_insert(0) += 1;
                                            match timing {
                                                RawTiming::DitSafe => report.island_dit_safe += 1,
                                                RawTiming::LeakInputs => {
                                                    report.island_leak_inputs += 1
                                                }
                                                RawTiming::VarTime => report.island_var_time += 1,
                                            }
                                        }
                                    }
                                    Op::Assert { .. } => {
                                        fn_asserts += 1;
                                        report.assert_ops += 1;
                                    }
                                    _ => {}
                                }
                            }
                            if matches!(blk.term, Term::Switch { .. }) {
                                report.switch_terms += 1;
                            }
                        }
                        if fn_islands > 0 {
                            report.fns_with_islands += 1;
                        }
                        if fn_asserts > 0 {
                            report.fns_with_asserts += 1;
                        }
                    }
                    Err(e) => {
                        report.fallback_fns += 1;
                        let err_str = e.to_string();
                        let key = classify_lift_blocker(&err_str);
                        let entry =
                            blocker_map
                                .entry(key.clone())
                                .or_insert_with(|| X86BlockerStats {
                                    key,
                                    blocked_insns: 0,
                                    blocked_fns: 0,
                                    example_fn: f.name.clone(),
                                    example_bytes: format_hex_prefix(&f.bytes),
                                    example_error: err_str,
                                });
                        entry.blocked_insns += n_insns;
                        entry.blocked_fns += 1;
                    }
                }
            }
        }
    }

    report.liftability_pct = if report.total_insns == 0 {
        100.0
    } else {
        100.0 * (report.lifted_insns as f64) / (report.total_insns as f64)
    };
    report.island_fraction_pct = if report.lifted_insns == 0 {
        0.0
    } else {
        100.0 * (report.island_ops as f64) / (report.lifted_insns as f64)
    };
    report.assert_fraction_pct = if report.lifted_insns == 0 {
        0.0
    } else {
        100.0 * (report.assert_ops as f64) / (report.lifted_insns as f64)
    };

    let mut blockers: Vec<X86BlockerStats> = blocker_map.into_values().collect();
    blockers.sort_by(|a, b| {
        b.blocked_insns
            .cmp(&a.blocked_insns)
            .then_with(|| b.blocked_fns.cmp(&a.blocked_fns))
            .then_with(|| a.key.cmp(&b.key))
    });
    report.blockers = blockers;
    Ok(report)
}

/// Run the V4 liftability census over an `EM_X86_64` ELF file on disk.
pub fn run_x86_v4_census(path: &Path, opts: &X86CensusOptions) -> Result<X86CensusReport> {
    let data = fs::read(path).with_context(|| format!("failed to read `{}`", path.display()))?;
    run_x86_v4_census_bytes(&path.display().to_string(), &data, opts)
}

/// Format an [`X86CensusReport`] as a concise human-readable text report.
pub fn format_x86_v4_census_text(report: &X86CensusReport, top_n: usize) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "=== x86-64 V4 Liftability Census ===");
    let _ = writeln!(out, "Input:              {}", report.input_path);
    let _ = writeln!(out, "Leak model:         {}", report.leak_model);
    if let Some(f) = &report.filter {
        let _ = writeln!(out, "Filter:             {f}");
    }
    let _ = writeln!(
        out,
        "Functions:          {} total ({} lifted, {} whole-fn fallback)",
        report.total_fns, report.lifted_fns, report.fallback_fns
    );
    let _ = writeln!(
        out,
        "Instructions:       {} total ({} lifted, {:.2}% instruction-weighted liftability)",
        report.total_insns, report.lifted_insns, report.liftability_pct
    );
    let _ = writeln!(
        out,
        "Op.isaRaw islands:  {} ops ({:.2}% of lifted insns; {} fns; DitSafe={}, LeakInputs={}, VarTime={})",
        report.island_ops,
        report.island_fraction_pct,
        report.fns_with_islands,
        report.island_dit_safe,
        report.island_leak_inputs,
        report.island_var_time
    );
    let _ = writeln!(
        out,
        "Op.assert guards:   {} ops ({:.2}% of lifted insns; {} fns)",
        report.assert_ops, report.assert_fraction_pct, report.fns_with_asserts
    );
    if report.switch_terms > 0 {
        let _ = writeln!(out, "Term.switch tables: {}", report.switch_terms);
    }

    if !report.island_by_name.is_empty() {
        let mut islands: Vec<(&String, &usize)> = report.island_by_name.iter().collect();
        islands.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));
        let _ = writeln!(out, "\nTop Op.isaRaw islands:");
        for (name, cnt) in islands.into_iter().take(top_n) {
            let _ = writeln!(out, "  {cnt:>7}  {name}");
        }
    }

    if report.blockers.is_empty() {
        let _ = writeln!(out, "\nTop unlifted/blocker opcode families: (none)");
    } else {
        let _ = writeln!(
            out,
            "\nTop {} unlifted/blocker opcode families:",
            top_n.min(report.blockers.len())
        );
        for (idx, b) in report.blockers.iter().take(top_n).enumerate() {
            let _ = writeln!(
                out,
                "  {:>2}. {:<28}  blocked_insns={:<6}  blocked_fns={:<4}  example={} [{}]",
                idx + 1,
                b.key,
                b.blocked_insns,
                b.blocked_fns,
                b.example_fn,
                b.example_bytes
            );
        }
    }
    out
}
