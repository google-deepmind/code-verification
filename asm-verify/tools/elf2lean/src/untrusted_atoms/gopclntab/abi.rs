// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Go `ABIInternal` / `ABI0`, `morestack`, and `gcWriteBarrier` Metadata Analyzer
//! (`untrusted_atoms::gopclntab::abi`) — `[OUTSIDE TCB]`.
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]` (`[proof]` — derives structured Go ABI, stack-growth
//!   prologue, write-barrier, and panic-call metadata from parsed `.gopclntab` entries and
//!   optional DWARF signatures to feed Lean 4 Go verification bridges).
//! - **Purpose:**
//!   1. Classifies each function as `ABIInternal` (register-based `x0..x15` / `v0..v15`,
//!      `x28 = g`, `x26 = ctxt`) or `ABI0` (stack-based / runtime assembly).
//!   2. Classifies stack-growth prologues (`None` / `SmallFrame` / `MediumFrame` / `LargeFrame` /
//!      `Custom`) and pinpoints `morestack` guard + call PC offsets.
//!   3. Identifies `runtime.gcWriteBarrier*` call sites (with slot count `1..=8`) and
//!      `runtime.panic*` / `runtime.gopanic` / `runtime.throw` call sites.
//!   4. When DWARF is available (either in the binary or a companion `--sym-elf`), computes
//!      `ABIInternal` integer/FP register counts (`x0..x15`, `v0..v15`) and stack-spill byte
//!      counts for input parameters and return values (`~r*`).

use std::collections::BTreeSet;
use std::fmt::Write as _;

use serde::{Deserialize, Serialize};

use crate::trusted_common::lean_string_lit;
use crate::untrusted_atoms::extract::sanitize_ident_stem;
use crate::untrusted_dwarf::{DwarfObject, read_elf_dwarf};

use super::{CalleeKind, GoFuncEntry, GoPclnReport, UNSAFE_POINT_UNSAFE};

/// Go calling convention classification on Linux AArch64.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum GoAbiKind {
    /// Register-based Go 1.17+ ABI (`x0..x15` int/ptr args/rets, `v0..v15` FP, `x28 = g`, `x26 = ctxt`).
    AbiInternal,
    /// Stack-based / assembly runtime ABI (`ABI0`).
    Abi0,
}

impl GoAbiKind {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            Self::AbiInternal => ".abiInternal",
            Self::Abi0 => ".abi0",
        }
    }
}

/// Classification of a Go ARM64 function's stack-growth guard prologue.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum MorestackGuardKind {
    /// No stack-growth check (`//go:nosplit` or assembly).
    None,
    /// Small frame (`<= 128` bytes): `CMP SP, X16; BLS morestack`.
    SmallFrame,
    /// Medium frame (`129..=4096` bytes): `SUB X17, SP, #N; CMP X17, X16; BLS morestack`.
    MediumFrame,
    /// Large frame (`> 4096` bytes): `SUBS X17, SP, X16` or multi-instruction guard.
    LargeFrame,
    /// Calls `runtime.morestack*` via a non-standard guard sequence.
    Custom,
}

impl MorestackGuardKind {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            Self::None => ".none",
            Self::SmallFrame => ".smallFrame",
            Self::MediumFrame => ".mediumFrame",
            Self::LargeFrame => ".largeFrame",
            Self::Custom => ".custom",
        }
    }
}

/// One `runtime.morestack*` call site inside a function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct MorestackSite {
    /// Byte offset of the `BL runtime.morestack*` instruction.
    pub call_pc_off: u64,
    /// Target symbol (`runtime.morestack_noctxt`, `runtime.morestack`, `runtime.morestackc`, ...).
    pub target_name: String,
    /// Whether this site preserves closure context `X26` (`morestack` vs `morestack_noctxt`).
    pub preserves_ctxt: bool,
}

/// One `runtime.gcWriteBarrier*` call site inside a function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct WriteBarrierSite {
    /// Byte offset of the `BL runtime.gcWriteBarrier*` instruction.
    pub call_pc_off: u64,
    /// Target symbol (`runtime.gcWriteBarrier1` .. `runtime.gcWriteBarrier8` or `gcWriteBarrier`).
    pub target_name: String,
    /// Number of buffered pointer slots requested (`1..=8`, or `0` for generic `gcWriteBarrier`).
    pub slots: u8,
    /// Whether the call PC lies inside a `PCDATA_UnsafePoint == -2` (`UnsafePointUnsafe`) region.
    pub in_unsafe_region: bool,
}

/// One direct call to a Go panic/throw runtime helper.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PanicCallSite {
    pub call_pc_off: u64,
    pub target_name: String,
}

/// Unified Go ABI, stack-growth, write-barrier, and `CodeAtom` binding metadata for one function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct GoFuncAbiMeta {
    pub func_name: String,
    /// Canonical deduplicated Lean identifier stem (`<atom_ident>_abi` / `<atom_ident>Atom`).
    pub atom_ident: String,
    pub entry_addr: u64,
    pub size_bytes: u64,
    pub abi_kind: GoAbiKind,
    /// Maximum `pcsp` frame depth in bytes.
    pub frame_size: u64,
    /// `true` when `frame_size == 0` (leaf / frameless function).
    pub is_frameless: bool,
    /// `true` when the function contains no `runtime.morestack*` call.
    pub is_nosplit: bool,
    /// `true` when the entry block reads `X26` (Go closure context register) before writing it.
    pub uses_ctxt_reg: bool,
    /// `true` when the function reads `X28` (Go `g` pointer register).
    pub uses_g_reg: bool,
    /// Number of `ABIInternal` integer argument registers (`x0..x15`) inferred from DWARF, if available.
    pub int_arg_regs: Option<u8>,
    /// Number of `ABIInternal` integer return registers (`x0..x15`) inferred from DWARF, if available.
    pub int_ret_regs: Option<u8>,
    /// Number of `ABIInternal` FP argument registers (`v0..v15`) inferred from DWARF, if available.
    pub fp_arg_regs: Option<u8>,
    /// Number of `ABIInternal` FP return registers (`v0..v15`) inferred from DWARF, if available.
    pub fp_ret_regs: Option<u8>,
    /// Stack-spilled argument bytes inferred from DWARF, if available.
    pub stack_arg_bytes: Option<u64>,
    pub morestack_kind: MorestackGuardKind,
    pub morestack_sites: Vec<MorestackSite>,
    pub write_barrier_sites: Vec<WriteBarrierSite>,
    pub panic_call_sites: Vec<PanicCallSite>,
}

fn is_known_abi0_symbol(name: &str) -> bool {
    name.ends_with(".abi0")
        || matches!(
            name,
            "_rt0_arm64_linux"
                | "_rt0_arm64_linux_lib"
                | "runtime.rt0_go"
                | "runtime.gogo"
                | "runtime.mcall"
                | "runtime.systemstack"
                | "runtime.systemstack_switch"
                | "runtime.morestack"
                | "runtime.morestack_noctxt"
                | "runtime.morestackc"
                | "runtime.asmcgocall"
                | "runtime.asyncPreempt"
                | "runtime.asyncPreempt2"
                | "runtime.sigtramp"
                | "runtime.sigfwd"
                | "runtime.sigreturn__sigaction"
                | "runtime.clone"
                | "runtime.futex"
                | "runtime.exit"
                | "runtime.exitThread"
                | "runtime.usleep"
                | "runtime.nanotime1"
                | "runtime.walltime"
                | "runtime.osyield"
                | "runtime.procyield"
                | "runtime.goexit"
                | "runtime.jmpdefer"
                | "runtime.getcallerpc"
                | "runtime.getcallersp"
                | "internal/runtime/syscall.Syscall6"
        )
}

fn is_panic_or_throw_callee(name: &str) -> bool {
    name.starts_with("runtime.panic")
        || name == "runtime.gopanic"
        || name == "runtime.throw"
        || name == "runtime.fatal"
        || name == "runtime.goPanicIndex"
        || name == "runtime.goPanicIndexU"
        || name == "runtime.goPanicSliceAlen"
        || name == "runtime.goPanicSliceAlenU"
        || name == "runtime.goPanicSliceAcap"
        || name == "runtime.goPanicSliceAcapU"
        || name == "runtime.goPanicSliceB"
        || name == "runtime.goPanicSliceBU"
        || name == "runtime.goPanicSlice3Alen"
        || name == "runtime.goPanicSlice3Acap"
        || name == "runtime.goPanicSlice3B"
        || name == "runtime.goPanicSlice3C"
        || name == "runtime.goPanicExtendAcap"
        || name == "runtime.goPanicExtendAlen"
        || name == "runtime.goPanicExtendB"
}

fn wb_slot_count(name: &str) -> u8 {
    let base = name.strip_suffix(".abi0").unwrap_or(name);
    if let Some(rest) = base.strip_prefix("runtime.gcWriteBarrier")
        && let Ok(n) = rest.parse::<u8>()
    {
        return n;
    }
    0
}

fn is_cmp_sp_x16(w: u32) -> bool {
    // `CMP SP, X16` = `SUBS XZR, SP, X16, UXTX #0` (`0xeb30_63ff`) or `CMP X16, SP` variants.
    w == 0xeb30_63ff || (w & 0xffe0_fc1f) == 0xeb20_63ff && ((w >> 16) & 0x1f) == 16
}

fn is_sub_x17_sp_imm(w: u32) -> bool {
    // `SUB X17, SP, #imm` (`0xd100_03f1` .. `0xd1ff_fff1` with Rn=31, Rd=17).
    (w & 0xff00_03ff) == 0xd100_03f1
}

fn is_cmp_x17_x16(w: u32) -> bool {
    // `CMP X17, X16` = `SUBS XZR, X17, X16` (`0xeb10_023f`).
    w == 0xeb10_023f
}

fn is_subs_x17_sp_x16(w: u32) -> bool {
    // `SUBS X17, SP, X16, UXTX #0` (`0xeb30_63f1`).
    w == 0xeb30_63f1
}

fn classify_morestack_guard(words: &[u32], has_morestack_call: bool) -> MorestackGuardKind {
    if !has_morestack_call {
        return MorestackGuardKind::None;
    }
    let scan_len = words.len().min(20);
    let prefix = &words[..scan_len];
    if prefix.iter().any(|&w| is_subs_x17_sp_x16(w)) {
        return MorestackGuardKind::LargeFrame;
    }
    if prefix.iter().any(|&w| is_sub_x17_sp_imm(w)) && prefix.iter().any(|&w| is_cmp_x17_x16(w)) {
        return MorestackGuardKind::MediumFrame;
    }
    if prefix.iter().any(|&w| is_cmp_sp_x16(w)) {
        return MorestackGuardKind::SmallFrame;
    }
    MorestackGuardKind::Custom
}

/// Conservative AArch64 check for whether an instruction reads register `reg` (`0..=30`) in `Rn`,
/// `Rm`, or store `Rt`.
fn insn_reads_reg(w: u32, reg: u32) -> bool {
    let rn = (w >> 5) & 0x1f;
    let rm = (w >> 16) & 0x1f;
    let rt = w & 0x1f;
    // LDR/STR unsigned imm, pre/post-index, LDP/STP: Rn is base pointer; STR/STP also reads Rt.
    let op_hi = w & 0x3b00_0000;
    if op_hi == 0x3900_0000 || op_hi == 0x3800_0000 {
        if rn == reg {
            return true;
        }
        let opc = (w >> 22) & 0x3;
        if opc == 0 && rt == reg {
            return true;
        }
        return false;
    }
    // Load/store pair (STP/LDP)
    if (w & 0x3a00_0000) == 0x2800_0000 {
        if rn == reg {
            return true;
        }
        let is_store = ((w >> 22) & 1) == 0;
        let rt2 = (w >> 10) & 0x1f;
        return is_store && (rt == reg || rt2 == reg);
    }
    // Data processing immediate (ADD/SUB/AND/ORR/EOR/BFM/EXTR): reads Rn (except MOVZ/MOVN/ADR/ADRP).
    if (w & 0x1f00_0000) == 0x1100_0000 || (w & 0x1f80_0000) == 0x1200_0000 {
        return rn == reg;
    }
    // Data processing register (ADD/SUB/AND/ORR/EOR/MOV reg): reads Rn and Rm.
    if (w & 0x0f00_0000) == 0x0b00_0000 || (w & 0x0f00_0000) == 0x0a00_0000 {
        return rn == reg || rm == reg;
    }
    // CBZ/CBNZ/TBZ/TBNZ: reads Rt.
    if (w & 0x7e00_0000) == 0x3400_0000 || (w & 0x7e00_0000) == 0x3600_0000 {
        return rt == reg;
    }
    false
}

/// Conservative AArch64 check for whether an instruction overwrites GP register `reg` (`0..=30`).
fn insn_writes_reg(w: u32, reg: u32) -> bool {
    let rd = w & 0x1f;
    // Ignore branches, stores, and CMP/CMN (Rd == 31).
    if rd != reg {
        return false;
    }
    if (w & 0x7c00_0000) == 0x1400_0000
        || (w & 0xfe00_0000) == 0x5400_0000
        || (w & 0x7e00_0000) == 0x3400_0000
        || (w & 0x7e00_0000) == 0x3600_0000
    {
        return false;
    }
    // Unsigned/unscaled STR
    if ((w & 0x3b00_0000) == 0x3900_0000 || (w & 0x3b00_0000) == 0x3800_0000)
        && ((w >> 22) & 0x3) == 0
    {
        return false;
    }
    // STP
    if (w & 0x3a00_0000) == 0x2800_0000 && ((w >> 22) & 1) == 0 {
        return false;
    }
    true
}

fn entry_uses_ctxt_reg(words: &[u32]) -> bool {
    // Check first 32 instructions (entry block up to first unconditional branch/ret) for X26 read
    // before overwrite.
    for &w in words.iter().take(32) {
        if insn_reads_reg(w, 26) {
            return true;
        }
        if insn_writes_reg(w, 26) {
            return false;
        }
        // Stop at RET / B / BLR / BR
        if (w & 0xffff_fc1f) == 0xd65f_0000
            || (w & 0xfc00_0000) == 0x1400_0000
            || (w & 0xffff_fc1f) == 0xd61f_0000
        {
            break;
        }
    }
    false
}

fn lookup_unsafe_at(entry: &GoFuncEntry, pc_off: u64) -> Option<i32> {
    for r in &entry.meta.unsafe_point {
        if pc_off >= r.start_off && pc_off < r.end_off {
            return Some(r.val);
        }
    }
    None
}

fn is_fp_go_type(c_type: &str) -> bool {
    matches!(c_type.trim(), "float32" | "float64")
}

/// Compute Go ARM64 `ABIInternal` register counts `(int_args, int_rets, fp_args, fp_rets,
/// stack_arg_bytes)` from a DWARF function's parameter list (`~r*` denotes Go return values).
fn infer_dwarf_abi_regs(dwarf: &DwarfObject, func_name: &str) -> Option<(u8, u8, u8, u8, u64)> {
    let f = dwarf.find_function(func_name)?;
    let mut int_args: u8 = 0;
    let mut int_rets: u8 = 0;
    let mut fp_args: u8 = 0;
    let mut fp_rets: u8 = 0;
    let mut stack_arg_bytes: u64 = 0;

    for p in &f.info.params {
        let is_ret = p.name.starts_with("~r");
        let sz = p.byte_size.unwrap_or(8);
        if sz == 0 {
            continue;
        }
        let fp = is_fp_go_type(&p.c_type);
        let words = sz.div_ceil(8) as u8;
        if is_ret {
            if fp && fp_rets.saturating_add(1) <= 16 {
                fp_rets += 1;
            } else if !fp && int_rets.saturating_add(words) <= 16 {
                int_rets += words;
            }
        } else if fp && fp_args.saturating_add(1) <= 16 {
            fp_args += 1;
        } else if !fp && int_args.saturating_add(words) <= 16 {
            int_args += words;
        } else {
            stack_arg_bytes = stack_arg_bytes.saturating_add(sz.next_multiple_of(8));
        }
    }

    Some((int_args, int_rets, fp_args, fp_rets, stack_arg_bytes))
}

/// Analyze Go `ABIInternal` / `ABI0`, `morestack`, `gcWriteBarrier`, and panic-call metadata for
/// every function in `report` (optionally enriched with DWARF parameter signatures from `elf_bytes`
/// or `sym_elf_bytes`).
pub fn analyze_go_abi_metadata(
    report: &GoPclnReport,
    elf_bytes: &[u8],
    sym_elf_bytes: Option<&[u8]>,
) -> Vec<GoFuncAbiMeta> {
    let dwarf = sym_elf_bytes
        .and_then(|b| read_elf_dwarf(b).ok())
        .filter(|d| !d.functions.is_empty())
        .or_else(|| read_elf_dwarf(elf_bytes).ok().filter(|d| !d.functions.is_empty()));

    let mut out = Vec::with_capacity(report.functions.len());
    let mut used_atom_idents: BTreeSet<String> = BTreeSet::new();
    for f in &report.functions {
        let name = &f.meta.name;
        let frame_size = f
            .meta
            .pcsp
            .iter()
            .filter_map(|r| u64::try_from(r.val).ok())
            .max()
            .unwrap_or(0);
        let is_frameless = frame_size == 0;

        let mut morestack_sites = Vec::new();
        let mut write_barrier_sites = Vec::new();
        let mut panic_call_sites = Vec::new();

        for call in &f.calls {
            let tname = call.target_name.as_deref().unwrap_or("");
            match call.kind {
                CalleeKind::Morestack => {
                    morestack_sites.push(MorestackSite {
                        call_pc_off: call.pc_off,
                        target_name: tname.to_string(),
                        preserves_ctxt: !tname.contains("noctxt"),
                    });
                }
                CalleeKind::GcWriteBarrier => {
                    let in_unsafe_region =
                        lookup_unsafe_at(f, call.pc_off) == Some(UNSAFE_POINT_UNSAFE);
                    write_barrier_sites.push(WriteBarrierSite {
                        call_pc_off: call.pc_off,
                        target_name: tname.to_string(),
                        slots: wb_slot_count(tname),
                        in_unsafe_region,
                    });
                }
                CalleeKind::Normal | CalleeKind::NoGc => {
                    if is_panic_or_throw_callee(tname) {
                        panic_call_sites.push(PanicCallSite {
                            call_pc_off: call.pc_off,
                            target_name: tname.to_string(),
                        });
                    }
                }
            }
        }

        let is_nosplit = morestack_sites.is_empty();
        let morestack_kind = classify_morestack_guard(&f.words, !is_nosplit);
        let abi_kind = if is_known_abi0_symbol(name) {
            GoAbiKind::Abi0
        } else {
            GoAbiKind::AbiInternal
        };
        let uses_ctxt_reg =
            entry_uses_ctxt_reg(&f.words) || morestack_sites.iter().any(|m| m.preserves_ctxt);
        let uses_g_reg = f.words.iter().any(|&w| insn_reads_reg(w, 28));

        let (int_arg_regs, int_ret_regs, fp_arg_regs, fp_ret_regs, stack_arg_bytes) = dwarf
            .as_ref()
            .and_then(|d| infer_dwarf_abi_regs(d, name))
            .map(|(ia, ir, fa, fr, sb)| (Some(ia), Some(ir), Some(fa), Some(fr), Some(sb)))
            .unwrap_or((None, None, None, None, None));

        let base_stem = sanitize_ident_stem(name);
        let atom_ident = if used_atom_idents.insert(base_stem.clone()) {
            base_stem
        } else {
            let mut k = 2usize;
            loop {
                let cand = format!("{base_stem}_{k}");
                if used_atom_idents.insert(cand.clone()) {
                    break cand;
                }
                k += 1;
            }
        };

        out.push(GoFuncAbiMeta {
            func_name: name.clone(),
            atom_ident,
            entry_addr: f.meta.entry_addr,
            size_bytes: f.meta.end_addr.saturating_sub(f.meta.entry_addr),
            abi_kind,
            frame_size,
            is_frameless,
            is_nosplit,
            uses_ctxt_reg,
            uses_g_reg,
            int_arg_regs,
            int_ret_regs,
            fp_arg_regs,
            fp_ret_regs,
            stack_arg_bytes,
            morestack_kind,
            morestack_sites,
            write_barrier_sites,
            panic_call_sites,
        });
    }
    out
}

/// Render Lean 4 helper types (`GoAbiKind`, `MorestackGuardKind`, `GoFuncAbiSummary`) and
/// `@[expose] def <ident>_abi : GoFuncAbiSummary` declarations for `entries`.
pub fn render_go_abi_lean_decls(entries: &[GoFuncAbiMeta], idents: &[String]) -> String {
    let mut out = String::new();
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "/-! ## Go `ABIInternal` / `ABI0`, `morestack`, and `gcWriteBarrier` Metadata -/"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "inductive GoAbiKind where");
    let _ = writeln!(out, "  | abiInternal");
    let _ = writeln!(out, "  | abi0");
    let _ = writeln!(out, "  deriving Repr, DecidableEq, BEq");
    let _ = writeln!(out);
    let _ = writeln!(out, "inductive MorestackGuardKind where");
    let _ = writeln!(out, "  | none");
    let _ = writeln!(out, "  | smallFrame");
    let _ = writeln!(out, "  | mediumFrame");
    let _ = writeln!(out, "  | largeFrame");
    let _ = writeln!(out, "  | custom");
    let _ = writeln!(out, "  deriving Repr, DecidableEq, BEq");
    let _ = writeln!(out);
    let _ = writeln!(out, "structure GoFuncAbiSummary where");
    let _ = writeln!(out, "  funcName : String");
    let _ = writeln!(out, "  atomIdent : String");
    let _ = writeln!(out, "  abiKind : GoAbiKind");
    let _ = writeln!(out, "  frameSize : Nat");
    let _ = writeln!(out, "  isFrameless : Bool");
    let _ = writeln!(out, "  isNosplit : Bool");
    let _ = writeln!(out, "  usesCtxtReg : Bool");
    let _ = writeln!(out, "  usesGReg : Bool");
    let _ = writeln!(out, "  intArgRegs : Option Nat");
    let _ = writeln!(out, "  intRetRegs : Option Nat");
    let _ = writeln!(out, "  morestackKind : MorestackGuardKind");
    let _ = writeln!(out, "  morestackCallOffs : List (Nat × String)");
    let _ = writeln!(out, "  wbCallOffs : List (Nat × String × Nat)");
    let _ = writeln!(out, "  panicCallOffs : List (Nat × String)");
    let _ = writeln!(out, "  deriving Repr, DecidableEq, BEq");
    let _ = writeln!(out);

    let mut used = BTreeSet::new();
    for (m, ident) in entries.iter().zip(idents.iter()) {
        let mut stem = ident.clone();
        if !used.insert(stem.clone()) {
            let mut k = 2usize;
            while !used.insert(format!("{ident}_{k}")) {
                k += 1;
            }
            stem = format!("{ident}_{k}");
        }
        let opt_nat = |v: Option<u8>| match v {
            Some(n) => format!("some {n}"),
            None => "none".to_string(),
        };
        let ms: Vec<String> = m
            .morestack_sites
            .iter()
            .map(|s| format!("(0x{:x}, {})", s.call_pc_off, lean_string_lit(&s.target_name)))
            .collect();
        let wbs: Vec<String> = m
            .write_barrier_sites
            .iter()
            .map(|s| {
                format!(
                    "(0x{:x}, {}, {})",
                    s.call_pc_off,
                    lean_string_lit(&s.target_name),
                    s.slots
                )
            })
            .collect();
        let panics: Vec<String> = m
            .panic_call_sites
            .iter()
            .map(|s| format!("(0x{:x}, {})", s.call_pc_off, lean_string_lit(&s.target_name)))
            .collect();

        let _ = writeln!(out, "@[expose] def {stem}_abi : GoFuncAbiSummary where");
        let _ = writeln!(out, "  funcName := {}", lean_string_lit(&m.func_name));
        let _ = writeln!(out, "  atomIdent := {}", lean_string_lit(&m.atom_ident));
        let _ = writeln!(out, "  abiKind := {}", m.abi_kind.lean_ctor());
        let _ = writeln!(out, "  frameSize := 0x{:x}", m.frame_size);
        let _ = writeln!(out, "  isFrameless := {}", m.is_frameless);
        let _ = writeln!(out, "  isNosplit := {}", m.is_nosplit);
        let _ = writeln!(out, "  usesCtxtReg := {}", m.uses_ctxt_reg);
        let _ = writeln!(out, "  usesGReg := {}", m.uses_g_reg);
        let _ = writeln!(out, "  intArgRegs := {}", opt_nat(m.int_arg_regs));
        let _ = writeln!(out, "  intRetRegs := {}", opt_nat(m.int_ret_regs));
        let _ = writeln!(out, "  morestackKind := {}", m.morestack_kind.lean_ctor());
        let _ = writeln!(out, "  morestackCallOffs := [{}]", ms.join(", "));
        let _ = writeln!(out, "  wbCallOffs := [{}]", wbs.join(", "));
        let _ = writeln!(out, "  panicCallOffs := [{}]", panics.join(", "));
        let _ = writeln!(out);
    }

    out
}
