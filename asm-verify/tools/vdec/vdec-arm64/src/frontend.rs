// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Thin ARM64 [`IsaFrontend`] implementation lifting AArch64 instructions into
//! ProofLib V4 Core IR (`vdec_core`).
//!
//! Highlights:
//! - Exploded `bool` flags (`FlagN`, `FlagZ`, `FlagC`, `FlagV`); zero `IsaFlags`.
//! - Fixed-polarity carry ops: `ADCS` emits `Adc`/`AdcCarry`/`AdcOvf`; `SBCS` inserts one
//!   `CorePureOp::BoolNot` on `FlagC` before `Sbb`/`SbbBorrow`/`SbbOvf` and negates borrow-out
//!   back into ARM `C` (`C = !borrow`).
//! - Multi-effect splitting: `Ldp`/`Stp` and `PreIndex`/`PostIndex` writebacks emit clean
//!   sequences of core `Load`/`Store` + address update ops.
//! - `Stxr` lowers to `Op::StoreExcl`; `Svc #0` lowers to whitelisted 6-arg `Op::Syscall`;
//!   `Mrs x_d, tpidr_el0` lowers to `CorePureOp::TlsBase`; `Udf`/`Brk` lower to `Term::Unreachable`.
//! - Pure crypto/FP instructions (`aese`, `aesmc`, `fdiv`, `fsqrt`, ...) lower to table-driven
//!   `Op::IsaRaw` with `RawTiming`.

use crate::call_conv::{
    aapcs64_call_conv, aapcs64_default, aapcs64_from_locs, go_internal_call_conv,
    go_internal_from_locs, scan_multi_sp_prologue,
};
use crate::decode::{
    AddSubOp, AddrMode, AtomicOp, BitfieldOp, CondCode, CondSelectOp, DataProc1Op, DataProc2Op,
    DataProc3Op, ExtendType, Instr, LogicalOp, MemWidth, MoveWideOp, Reg, RegWidth, ShiftType,
    SimdMemSize, decode_cond, decode_leaf_word,
};
use crate::loc::Arm64Loc;
use crate::raw_islands::{
    RAW_ID_FMOV_D_D, RAW_ID_FMOV_S_S, RAW_ID_PRESERVE_LOW64, arm64_raw_island_table,
    classify_arm64_crypto_word, classify_arm64_fp_word,
    classify_arm64_raw_word, fmov_gpr_vec_spec,
    simd_across_lanes_spec, simd_addp_scalar_spec, simd_deinterleave_spec, simd_dup_scalar_spec,
    simd_ext_spec, simd_imm_shift_spec, simd_ins_dup_lane_info, simd_ins_dup_spec,
    simd_interleave_spec, simd_lane_extract_spec, simd_lane_insert_spec, simd_mod_imm_rmw_spec,
    simd_permute_spec, simd_replicate_spec, simd_tbl_spec, simd_three_diff_spec,
    simd_three_same_spec, simd_two_reg_misc_spec, v128_from_scalar_spec, v128_to_scalar_spec,
};
use anyhow::{Result, bail};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use vdec_core::call_conv::{
    AbiFlavor, CallConv, CallConvRegistry, CallConvSource, InferredCallConv,
};
use vdec_core::ir::{
    AllocaId, AllocaSlot, BinOp, BlockId, CmpPred, CorePureOp, MemOrder, MemW, Op, OvfPred, RawId,
    RawOpSpec, RawTiming, RmwOp, Term, Ty, UnOp, V4Fn, VarId, W,
};
use vdec_core::isa::{
    BlockCert1Hint, FrameChunkSpec, InsnEffect, IsaFrontend, IsaKind, LowerCtx, MachBlock, MachCfg,
    RelocInfo, RelocKind, SpillSlotDesc,
};
use vdec_core::leak::LeakModel;

/// Decoded AArch64 instruction wrapper for ProofLib V4 (adds `SVC`, `MRS TPIDR_EL0`,
/// inline traps `UDF`/`BRK`, and pure `Arm64Raw` islands without mutating `decode_leaf_word`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Arm64V4Insn {
    Leaf {
        off: u64,
        word: u32,
        instr: Instr,
    },
    /// `svc #imm16` (Linux AArch64 `svc #0`: `x8` = nr, `x0..x5` = args -> `x0` = result).
    Svc {
        off: u64,
        word: u32,
        imm16: u16,
    },
    /// `mrs x_d, tpidr_el0` -> `CorePureOp::TlsBase`.
    MrsTpidrEl0 {
        off: u64,
        word: u32,
        rd: u8,
    },
    /// Inline trap (`udf #imm16` or `brk #imm16`) -> `Term::Unreachable`.
    Trap {
        off: u64,
        word: u32,
    },
    /// Scalar FP register move (`fmov Dd, Dn` or `fmov Sd, Sn`) -> `InsertLane128` from `0`.
    FmovReg {
        off: u64,
        word: u32,
        is_f64: bool,
        rn: u8,
        rd: u8,
    },
    /// Scalar FP conditional select (`fcsel Sd, Sn, Sm, cond` or `fcsel Dd, Dn, Dm, cond`).
    FpCondSelect {
        off: u64,
        word: u32,
        is_f64: bool,
        rm: u8,
        cond: CondCode,
        rn: u8,
        rd: u8,
    },
    /// Pure-only `Arm64Raw` island (`aese`, `aesmc`, `fdiv`, `fsqrt`, ...).
    RawIsland {
        off: u64,
        word: u32,
        raw_id: RawId,
        reads: Vec<Arm64Loc>,
        writes: Vec<Arm64Loc>,
    },
    /// Dynamically registered pure `Arm64Raw` island (`sha256su0`, `sha256h2`, `sha256su1`,
    /// `sha512h`, `sha512h2`, `sha512su0`, `sha512su1`, `rax1`, ...).
    DynamicRawIsland {
        off: u64,
        word: u32,
        spec: RawOpSpec,
        reads: Vec<Arm64Loc>,
        writes: Vec<Arm64Loc>,
    },
    /// Head of a fused 5-instruction LLVM inline stack-probe loop (`sub x_lim, sp, #K, lsl #12;
    /// loop: sub sp, sp, #step, lsl #12; cmp sp, x_lim; str xzr, [sp]; b.ne loop`, or with
    /// `str`/`cmp` swapped when `str_before_cmp` is true). Followed by 4 `StackProbeLoopTail`
    /// placeholders so `blk.insns.len()` stays equal to the 4-byte instruction word count.
    StackProbeLoop {
        off: u64,
        word: u32,
        lim_reg: u8,
        total_pages: u16,
        step_pages: u16,
        str_before_cmp: bool,
    },
    /// Placeholder word (`+4`, `+8`, `+12`, `+16`) inside a fused `StackProbeLoop`.
    StackProbeLoopTail {
        off: u64,
        word: u32,
    },
}

impl Arm64V4Insn {
    pub const fn offset(&self) -> u64 {
        match self {
            Arm64V4Insn::Leaf { off, .. }
            | Arm64V4Insn::Svc { off, .. }
            | Arm64V4Insn::MrsTpidrEl0 { off, .. }
            | Arm64V4Insn::Trap { off, .. }
            | Arm64V4Insn::FmovReg { off, .. }
            | Arm64V4Insn::FpCondSelect { off, .. }
            | Arm64V4Insn::RawIsland { off, .. }
            | Arm64V4Insn::DynamicRawIsland { off, .. }
            | Arm64V4Insn::StackProbeLoop { off, .. }
            | Arm64V4Insn::StackProbeLoopTail { off, .. } => *off,
        }
    }

    pub const fn word(&self) -> u32 {
        match self {
            Arm64V4Insn::Leaf { word, .. }
            | Arm64V4Insn::Svc { word, .. }
            | Arm64V4Insn::MrsTpidrEl0 { word, .. }
            | Arm64V4Insn::Trap { word, .. }
            | Arm64V4Insn::FmovReg { word, .. }
            | Arm64V4Insn::FpCondSelect { word, .. }
            | Arm64V4Insn::RawIsland { word, .. }
            | Arm64V4Insn::DynamicRawIsland { word, .. }
            | Arm64V4Insn::StackProbeLoop { word, .. }
            | Arm64V4Insn::StackProbeLoopTail { word, .. } => *word,
        }
    }

    pub fn is_terminator(&self) -> bool {
        match self {
            Arm64V4Insn::Leaf { instr, .. } => instr.is_terminator(),
            Arm64V4Insn::Trap { .. } => true,
            _ => false,
        }
    }
}

/// Decode one 32-bit little-endian AArch64 word into an [`Arm64V4Insn`].
pub fn decode_v4_word(word: u32, off: u64) -> Result<Arm64V4Insn> {
    // `udf #imm16`: bits [31:16] == 0x0000
    if (word >> 16) == 0 {
        return Ok(Arm64V4Insn::Trap { off, word });
    }
    // `brk #imm16`: 0xd420_0000 .. 0xd43f_ffe0
    if (word & 0xffe0_001f) == 0xd420_0000 {
        return Ok(Arm64V4Insn::Trap { off, word });
    }
    // `svc #imm16`: 0xd400_0001 .. 0xd41f_ffe1
    if (word & 0xffe0_001f) == 0xd400_0001 {
        let imm16 = ((word >> 5) & 0xffff) as u16;
        return Ok(Arm64V4Insn::Svc { off, word, imm16 });
    }
    // `mrs Xt, tpidr_el0`: 0xd53b_d040 | Rt
    if (word & 0xffff_ffe0) == 0xd53b_d040 {
        let rd = (word & 0x1f) as u8;
        return Ok(Arm64V4Insn::MrsTpidrEl0 { off, word, rd });
    }
    // `fmov Dd, Dn`: 0x1e60_4000 | (Rn << 5) | Rd
    if (word & 0xffff_fc00) == 0x1e60_4000 {
        return Ok(Arm64V4Insn::FmovReg {
            off,
            word,
            is_f64: true,
            rn: ((word >> 5) & 0x1f) as u8,
            rd: (word & 0x1f) as u8,
        });
    }
    // `fmov Sd, Sn`: 0x1e20_4000 | (Rn << 5) | Rd
    if (word & 0xffff_fc00) == 0x1e20_4000 {
        return Ok(Arm64V4Insn::FmovReg {
            off,
            word,
            is_f64: false,
            rn: ((word >> 5) & 0x1f) as u8,
            rd: (word & 0x1f) as u8,
        });
    }
    // `fcsel Sd/Dd, Sn/Dn, Sm/Dm, cond`: `00011110:ftype:1:Rm:cond:11:Rn:Rd` (`ftype ∈ {0, 1}`)
    if (word & 0xff20_0c00) == 0x1e20_0c00 {
        let ftype = ((word >> 22) & 0x3) as u8;
        if ftype <= 1 {
            return Ok(Arm64V4Insn::FpCondSelect {
                off,
                word,
                is_f64: ftype == 1,
                rm: ((word >> 16) & 0x1f) as u8,
                cond: decode_cond((word >> 12) & 0xf),
                rn: ((word >> 5) & 0x1f) as u8,
                rd: (word & 0x1f) as u8,
            });
        }
    }
    if let Some((raw_id, reads, writes)) = classify_arm64_raw_word(word) {
        return Ok(Arm64V4Insn::RawIsland {
            off,
            word,
            raw_id,
            reads,
            writes,
        });
    }
    if let Some((spec, reads, writes)) = classify_arm64_crypto_word(word) {
        return Ok(Arm64V4Insn::DynamicRawIsland {
            off,
            word,
            spec,
            reads,
            writes,
        });
    }
    if let Some((spec, reads, writes)) = classify_arm64_fp_word(word) {
        return Ok(Arm64V4Insn::DynamicRawIsland {
            off,
            word,
            spec,
            reads,
            writes,
        });
    }
    let instr = decode_leaf_word(word, off as usize)?;
    Ok(Arm64V4Insn::Leaf { off, word, instr })
}

/// Dense jump-table dispatch metadata attached to an AArch64 `BR` instruction for `Term::Switch`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm64SwitchTable {
    /// Architectural location holding the dense `0..arms.len()-1` switch selector at the `BR`.
    pub idx_loc: Arm64Loc,
    /// Ordered target byte offsets within the function (`arms[k]` is the destination for index `k`).
    pub arms: Vec<u64>,
    /// Optional raw 16-bit signed-offset table entries recovered from `.rodata` for fused
    /// 6-instruction `jumpTablesExt` dispatch (`ADRP+ADD+LDRH+ADR+ADD(SXTH)+BR`).
    pub ext_entries: Option<Vec<u16>>,
}

impl Arm64SwitchTable {
    pub fn new(idx_loc: Arm64Loc, arms: Vec<u64>) -> Self {
        Self {
            idx_loc,
            arms,
            ext_entries: None,
        }
    }
}

/// Optional per-offset and default arity / `sret` overrides for indirect calls (`BLR`) and
/// indirect tail calls (`BR`) in [`Arm64Frontend`].
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Arm64IndirectSigs {
    /// Per-offset `BLR` `(n_args, n_rets)` GPR arities keyed by instruction byte offset.
    pub blr_by_off: BTreeMap<u64, (usize, usize)>,
    /// Per-offset `BLR` AAPCS64 `sret` (`x8` indirect-result pointer) flag keyed by instruction byte offset.
    pub blr_sret_by_off: BTreeMap<u64, bool>,
    /// Per-offset `BLR` `(v_args, v_rets)` SIMD/FP arities keyed by instruction byte offset.
    pub blr_v_by_off: BTreeMap<u64, (usize, usize)>,
    /// Default `BLR` `(n_args, n_rets)` GPR arity when an offset is not in `blr_by_off`.
    /// Falls back to `(2, 1)` when `None`.
    pub blr_default: Option<(usize, usize)>,
    /// Default `BLR` `sret` (`x8`) flag when an offset is not in `blr_by_off` or `blr_sret_by_off`.
    pub blr_default_sret: Option<bool>,
    /// Default `BLR` `(v_args, v_rets)` SIMD/FP arity when an offset is not in `blr_by_off`.
    pub blr_v_default: Option<(usize, usize)>,
    /// Per-offset `BR` indirect tail-call `n_args` GPR arity keyed by instruction byte offset.
    pub tail_br_by_off: BTreeMap<u64, usize>,
    /// Default `BR` indirect tail-call `n_args` GPR arity when an offset is not in `tail_br_by_off`.
    /// When `None`, `BR` indirect tail calls reuse the enclosing function's `entry_cc`.
    pub tail_br_default: Option<usize>,
}

impl Arm64IndirectSigs {
    pub fn lookup_blr(&self, off: u64) -> (usize, usize) {
        self.blr_by_off
            .get(&off)
            .copied()
            .or(self.blr_default)
            .unwrap_or((2, 1))
    }

    pub fn lookup_blr_sret(&self, off: u64) -> bool {
        if let Some(&sret) = self.blr_sret_by_off.get(&off) {
            sret
        } else if self.blr_by_off.contains_key(&off) {
            false
        } else {
            self.blr_default_sret.unwrap_or(false)
        }
    }

    pub fn lookup_blr_v(&self, off: u64) -> (usize, usize) {
        if let Some(&v) = self.blr_v_by_off.get(&off) {
            v
        } else if self.blr_by_off.contains_key(&off) {
            (0, 0)
        } else {
            self.blr_v_default.unwrap_or((0, 0))
        }
    }

    pub fn lookup_tail_br(&self, off: u64) -> Option<usize> {
        self.tail_br_by_off
            .get(&off)
            .copied()
            .or(self.tail_br_default)
    }
}

/// Canonical symbol key for self-atom intra-atom `ADR` and jump-table switch addresses.
const SELF_ATOM_SYM_KEY: &str = "__arm64_self_atom__";

/// Fused 6-instruction relative jump-table (`ADRP+ADD+LDRH+ADR+ADD(SXTH)+BR`) detected on a
/// block tail in `atom_bridge` mode, matching `ProofLib.Arm64.V4.checkArm64AtomJumpTable`.
#[derive(Debug, Clone)]
struct FusedJumpTableExt {
    adrp_off: u64,
    idx_loc: Arm64Loc,
    clobber_locs: [Arm64Loc; 4],
    reloc_sym_name: String,
    reloc_addend: i64,
    reloc_is_local_atom: bool,
    entries: Vec<u16>,
    arms: Vec<u64>,
}

/// Precomputed per-CFG analysis for [`Arm64Frontend`], built once per CFG shape via
/// [`IsaFrontend::prepare_cfg_analysis`] and reused across all per-instruction and per-block
/// lowering and hint-extraction hooks.
#[derive(Debug, Clone)]
pub struct Arm64CfgAnalysis {
    entry_off: u64,
    frame_plan: Arm64FramePlan,
    reloc_by_off: BTreeMap<u64, RelocInfo>,
    off_to_blk: BTreeMap<u64, BlockId>,
    fused_jt_ext_by_adrp: BTreeMap<u64, FusedJumpTableExt>,
    fused_jt_ext_by_br: BTreeMap<u64, FusedJumpTableExt>,
    fused_jt_ext_skip_offs: BTreeSet<u64>,
}

/// Thin ARM64 V4 ISA frontend.
#[derive(Debug, Default, Clone)]
pub struct Arm64Frontend {
    jump_tables: BTreeMap<u64, Arm64SwitchTable>,
    /// Optional straight-line basic-block cap (`0` disables synthetic block splitting).
    max_block_insns: usize,
    /// Placement-generic `Arm64AtomBridge` mode: reachability-only CFG discovery, dead-block
    /// elision, single-slot `allocaAddr 0` normalization, `ADRP+ADD` zero-addend `SymAddr`,
    /// and AAPCS64 `FnSpecAt` call-surviving register kills.
    atom_bridge: bool,
    /// Byte offsets marked as unreachable cold blocks (`dead := true`, `insnsLen := 0`).
    dead_offsets: BTreeSet<u64>,
    /// Optional indirect call (`BLR`) and indirect tail-call (`BR`) arity overrides.
    indirect_sigs: Arm64IndirectSigs,
    /// When `true` alongside `atom_bridge`, intern distinct `SymId`s for `.jump26` tail calls in
    /// frames with `.localAlloca` chunks so they can be split into `hints.tailAllocCallees`
    /// independently of regular `Op.call` sites to the same target.
    tail_alloc_callees: bool,
    /// Active calling-convention ABI flavor (`.sysv`, `.fixedX18`, `.goInternal`).
    abi_flavor: AbiFlavor,
    /// Optional override for automatic Go write-barrier cold-block pruning (`None` defaults to
    /// `true` when `abi_flavor == AbiFlavor::GoInternal` and `false` otherwise).
    go_wb_cold: Option<bool>,
}

impl Arm64Frontend {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_jump_tables(jump_tables: BTreeMap<u64, Arm64SwitchTable>) -> Self {
        Self {
            jump_tables,
            max_block_insns: 0,
            atom_bridge: false,
            dead_offsets: BTreeSet::new(),
            indirect_sigs: Arm64IndirectSigs::default(),
            tail_alloc_callees: false,
            abi_flavor: AbiFlavor::Sysv,
            go_wb_cold: None,
        }
    }

    pub fn with_max_block_insns(mut self, max_block_insns: usize) -> Self {
        self.max_block_insns = max_block_insns;
        self
    }

    pub fn with_atom_bridge(mut self, atom_bridge: bool) -> Self {
        self.atom_bridge = atom_bridge;
        self
    }

    pub fn with_dead_offsets(mut self, dead_offsets: BTreeSet<u64>) -> Self {
        self.dead_offsets = dead_offsets;
        self
    }

    pub fn with_indirect_sigs(mut self, indirect_sigs: Arm64IndirectSigs) -> Self {
        self.indirect_sigs = indirect_sigs;
        self
    }

    pub fn with_tail_alloc_callees(mut self, tail_alloc_callees: bool) -> Self {
        self.tail_alloc_callees = tail_alloc_callees;
        self
    }

    pub fn with_abi_flavor(mut self, abi_flavor: AbiFlavor) -> Self {
        self.abi_flavor = abi_flavor;
        self
    }

    pub fn with_go_wb_cold(mut self, go_wb_cold: bool) -> Self {
        self.go_wb_cold = Some(go_wb_cold);
        self
    }

    fn effective_go_wb_cold(&self) -> bool {
        self.go_wb_cold
            .unwrap_or(self.abi_flavor == AbiFlavor::GoInternal)
    }

    fn resolve_blr_call_conv(&self, off: u64) -> CallConv<Arm64Loc> {
        let (n_args, n_rets) = self.indirect_sigs.lookup_blr(off);
        let (v_args, v_rets) = self.indirect_sigs.lookup_blr_v(off);
        let uses_sret = self.indirect_sigs.lookup_blr_sret(off);
        if self.abi_flavor == AbiFlavor::GoInternal {
            let mut name = format!("go_internal_ind_{n_args}_{n_rets}");
            if v_args > 0 || v_rets > 0 {
                name.push_str(&format!("_v{v_args}_{v_rets}"));
            }
            return go_internal_call_conv(name, n_args, n_rets, v_args, v_rets, false, false, false);
        }
        let mut name = format!("aapcs64_ind_{n_args}_{n_rets}");
        if v_args > 0 || v_rets > 0 {
            name.push_str(&format!("_v{v_args}_{v_rets}"));
        }
        if uses_sret {
            name.push_str("_sret");
        }
        aapcs64_call_conv(name, n_args, n_rets, v_args, v_rets, uses_sret)
    }

    fn resolve_tail_br_call_conv(
        &self,
        off: u64,
        entry_cc: &CallConv<Arm64Loc>,
    ) -> CallConv<Arm64Loc> {
        if let Some(n_args) = self.indirect_sigs.lookup_tail_br(off) {
            if self.abi_flavor == AbiFlavor::GoInternal {
                let arg_locs: Vec<Arm64Loc> = (0..n_args.min(16))
                    .map(|i| Arm64Loc::X(i as u8))
                    .collect();
                let name = format!(
                    "go_internal_tail_ind_{}_{}",
                    arg_locs.len(),
                    entry_cc.ret_locs.len()
                );
                return go_internal_from_locs(name, arg_locs, entry_cc.ret_locs.clone());
            }
            let mut arg_locs: Vec<Arm64Loc> = (0..n_args.min(8))
                .map(|i| Arm64Loc::X(i as u8))
                .collect();
            let has_sret = entry_cc.sret_loc.is_some();
            if let Some(sret_loc) = entry_cc.sret_loc {
                if !arg_locs.contains(&sret_loc) {
                    arg_locs.push(sret_loc);
                }
            }
            let name = if has_sret {
                format!(
                    "aapcs64_tail_ind_{}_{}_sret",
                    n_args.min(8),
                    entry_cc.ret_locs.len()
                )
            } else {
                format!(
                    "aapcs64_tail_ind_{}_{}",
                    arg_locs.len(),
                    entry_cc.ret_locs.len()
                )
            };
            aapcs64_from_locs(name, arg_locs, entry_cc.ret_locs.clone())
        } else {
            entry_cc.clone()
        }
    }

    /// Reachability-only CFG discovery from `entry_off`, stopping at configured `dead_offsets`
    /// (emitted as empty cold blocks with `insnsLen = 0`) and pruning unreachable code/padding.
    fn decode_cfg_reachable(
        &self,
        fn_name: &str,
        bytes: &[u8],
        entry_off: u64,
        relocs: &[RelocInfo],
        reloc_by_off: &BTreeMap<u64, &RelocInfo>,
        cc_registry: &CallConvRegistry<Arm64Loc>,
    ) -> Result<MachCfg<Arm64V4Insn, Arm64Loc>> {
        let total_len = bytes.len() as u64;
        let is_noreturn_bl = |off: u64| -> bool {
            let sym_name = reloc_by_off
                .get(&off)
                .map(|r| r.sym_name.as_str())
                .unwrap_or("");
            if sym_name.is_empty() {
                false
            } else {
                resolve_bl_call_conv_for(sym_name, cc_registry, self.abi_flavor).is_noreturn
            }
        };
        let decode_at = |off: u64| -> Result<Arm64V4Insn> {
            let i = off as usize;
            if i + 4 > bytes.len() || !off.is_multiple_of(4) {
                bail!("ARM64 function `{fn_name}` out-of-bounds offset 0x{off:x}");
            }
            let word = u32::from_le_bytes([bytes[i], bytes[i + 1], bytes[i + 2], bytes[i + 3]]);
            decode_v4_word(word, off)
        };

        let mut effective_dead = self.dead_offsets.clone();
        if self.abi_flavor == AbiFlavor::GoInternal {
            let auto_cold = find_go_cold_block_offsets(
                bytes,
                entry_off,
                reloc_by_off,
                &self.jump_tables,
                &effective_dead,
                self.effective_go_wb_cold(),
            );
            effective_dead.extend(auto_cold);
        }

        let stack_probes = find_v4_stack_probe_loops(
            bytes,
            entry_off,
            reloc_by_off,
            &self.jump_tables,
            &effective_dead,
        );
        let word_at = |off: u64| -> u32 {
            let i = off as usize;
            u32::from_le_bytes([bytes[i], bytes[i + 1], bytes[i + 2], bytes[i + 3]])
        };
        let mut decoded_map: BTreeMap<u64, Arm64V4Insn> = BTreeMap::new();
        let mut leaders: BTreeSet<u64> = BTreeSet::new();
        leaders.insert(entry_off);
        let mut visited: BTreeSet<u64> = BTreeSet::new();
        let mut work: VecDeque<u64> = VecDeque::from([entry_off]);

        while let Some(off) = work.pop_front() {
            if effective_dead.contains(&off) {
                leaders.insert(off);
                continue;
            }
            if !visited.insert(off) {
                continue;
            }
            if let Some(&m) = stack_probes.get(&off) {
                decoded_map.insert(
                    off,
                    Arm64V4Insn::StackProbeLoop {
                        off,
                        word: word_at(off),
                        lim_reg: m.lim_reg,
                        total_pages: m.total_pages,
                        step_pages: m.step_pages,
                        str_before_cmp: m.str_before_cmp,
                    },
                );
                for k in 1..=4u64 {
                    let toff = off + 4 * k;
                    visited.insert(toff);
                    decoded_map.insert(
                        toff,
                        Arm64V4Insn::StackProbeLoopTail {
                            off: toff,
                            word: word_at(toff),
                        },
                    );
                }
                let after = off + 20;
                if after < total_len {
                    work.push_back(after);
                }
                continue;
            }
            let insn = decode_at(off)?;
            let next_off = off + 4;
            match &insn {
                Arm64V4Insn::Trap { .. } => {}
                Arm64V4Insn::Leaf { instr, .. } => match *instr {
                    Instr::B(imm) => {
                        if !reloc_by_off.contains_key(&off) {
                            let target = (off as i64).wrapping_add(imm as i64) as u64;
                            if target < total_len {
                                leaders.insert(target);
                                work.push_back(target);
                            }
                        }
                    }
                    Instr::BCond(_, imm)
                    | Instr::Cbz { imm, .. }
                    | Instr::Tbz { imm, .. } => {
                        let target = (off as i64).wrapping_add(imm as i64) as u64;
                        if target < total_len {
                            leaders.insert(target);
                            work.push_back(target);
                        }
                        if next_off < total_len {
                            leaders.insert(next_off);
                            work.push_back(next_off);
                        }
                    }
                    Instr::Ret(_) => {}
                    Instr::Br(_) => {
                        if let Some(jt) = self.jump_tables.get(&off) {
                            for &tgt in &jt.arms {
                                if tgt < total_len {
                                    leaders.insert(tgt);
                                    work.push_back(tgt);
                                }
                            }
                        }
                    }
                    Instr::Bl(_) => {
                        if !is_noreturn_bl(off) && next_off < total_len {
                            work.push_back(next_off);
                        }
                    }
                    _ => {
                        if next_off < total_len {
                            work.push_back(next_off);
                        }
                    }
                },
                _ => {
                    if next_off < total_len {
                        work.push_back(next_off);
                    }
                }
            }
            decoded_map.insert(off, insn);
        }

        if self.max_block_insns > 0 {
            let natural_leaders: Vec<u64> = leaders.iter().copied().collect();
            for (li, &start_off) in natural_leaders.iter().enumerate() {
                if effective_dead.contains(&start_off) {
                    continue;
                }
                let end_off = natural_leaders.get(li + 1).copied().unwrap_or(total_len);
                let mut chunk_count = 0usize;
                let mut cur_off = start_off;
                while cur_off < end_off && visited.contains(&cur_off) {
                    if chunk_count >= self.max_block_insns {
                        let prev_is_adrp = cur_off >= 4
                            && matches!(
                                decoded_map.get(&(cur_off - 4)),
                                Some(Arm64V4Insn::Leaf {
                                    instr: Instr::Adr { .. },
                                    ..
                                })
                            );
                        let is_probe_tail = matches!(
                            decoded_map.get(&cur_off),
                            Some(Arm64V4Insn::StackProbeLoopTail { .. })
                        );
                        let in_jt_seq = self
                            .jump_tables
                            .keys()
                            .any(|&br_off| br_off >= cur_off && br_off <= cur_off + 20);
                        let in_go_frame_seq = self.abi_flavor == AbiFlavor::GoInternal
                            && is_go_fused_frame_continuation(decoded_map.get(&cur_off));
                        if !prev_is_adrp && !is_probe_tail && !in_jt_seq && !in_go_frame_seq {
                            leaders.insert(cur_off);
                            chunk_count = 0;
                        }
                    }
                    chunk_count += 1;
                    if decoded_map
                        .get(&cur_off)
                        .is_some_and(|i| i.is_terminator() || is_noreturn_bl(cur_off))
                    {
                        break;
                    }
                    cur_off += 4;
                }
            }
        }

        let leader_vec: Vec<u64> = leaders.into_iter().collect();
        let off_to_blk: BTreeMap<u64, BlockId> = leader_vec
            .iter()
            .enumerate()
            .map(|(i, &off)| (off, i as BlockId))
            .collect();

        let mut blocks = Vec::with_capacity(leader_vec.len());
        for (bi, &start_off) in leader_vec.iter().enumerate() {
            if effective_dead.contains(&start_off) {
                blocks.push(MachBlock {
                    id: bi as BlockId,
                    start_off,
                    insns: Vec::new(),
                    succs: Vec::new(),
                    is_exit: false,
                    is_cold: true,
                    static_pcs: Vec::new(),
                });
                continue;
            }
            let end_off = leader_vec.get(bi + 1).copied().unwrap_or(total_len);
            let mut insns = Vec::new();
            let mut static_pcs = Vec::new();
            let mut cur = start_off;
            while cur < end_off {
                let Some(insn) = decoded_map.get(&cur) else {
                    break;
                };
                static_pcs.push(cur);
                let is_nr = matches!(
                    insn,
                    Arm64V4Insn::Leaf {
                        instr: Instr::Bl(_),
                        ..
                    }
                ) && is_noreturn_bl(cur);
                let is_term = insn.is_terminator() || is_nr;
                insns.push(insn.clone());
                if is_term {
                    break;
                }
                cur += 4;
            }

            let mut succs = Vec::new();
            let mut is_exit = false;
            let mut is_cold = false;
            if let Some(last) = insns.last() {
                let off = last.offset();
                let fallthrough = off + 4;
                match last {
                    Arm64V4Insn::Trap { .. } => {
                        is_cold = true;
                    }
                    Arm64V4Insn::Leaf { instr, .. } => match *instr {
                        Instr::Ret(_) => is_exit = true,
                        Instr::Br(_) => {
                            if let Some(jt) = self.jump_tables.get(&off) {
                                for &tgt in &jt.arms {
                                    if let Some(&tb) = off_to_blk.get(&tgt)
                                        && !succs.contains(&tb)
                                    {
                                        succs.push(tb);
                                    }
                                }
                            } else {
                                is_exit = true;
                            }
                        }
                        Instr::Bl(_) if is_noreturn_bl(off) => {
                            is_cold = true;
                        }
                        Instr::B(imm) => {
                            if reloc_by_off.contains_key(&off) {
                                is_exit = true;
                            } else {
                                let target = (off as i64).wrapping_add(imm as i64) as u64;
                                if let Some(&tb) = off_to_blk.get(&target) {
                                    succs.push(tb);
                                } else {
                                    is_exit = true;
                                }
                            }
                        }
                        Instr::BCond(_, imm)
                        | Instr::Cbz { imm, .. }
                        | Instr::Tbz { imm, .. } => {
                            let target = (off as i64).wrapping_add(imm as i64) as u64;
                            if let Some(&tb) = off_to_blk.get(&target) {
                                succs.push(tb);
                            }
                            if let Some(&fb) = off_to_blk.get(&fallthrough)
                                && !succs.contains(&fb)
                            {
                                succs.push(fb);
                            }
                        }
                        _ => {
                            if let Some(&fb) = off_to_blk.get(&fallthrough) {
                                succs.push(fb);
                            }
                        }
                    },
                    _ => {
                        if let Some(&fb) = off_to_blk.get(&fallthrough) {
                            succs.push(fb);
                        }
                    }
                }
            }

            blocks.push(MachBlock {
                id: bi as BlockId,
                start_off,
                insns,
                succs,
                is_exit,
                is_cold,
                static_pcs,
            });
        }

        let entry_id = off_to_blk[&entry_off];
        let entry_leaf_prefix: Vec<Instr> = blocks[entry_id as usize]
            .insns
            .iter()
            .map_while(|i| match i {
                Arm64V4Insn::Leaf { instr, .. } => Some(*instr),
                _ => None,
            })
            .collect();
        let prologue = scan_multi_sp_prologue(&entry_leaf_prefix);

        Ok(MachCfg {
            name: fn_name.to_string(),
            entry: entry_id,
            blocks,
            prologue,
            allocas: Vec::new(),
            relocs: relocs.to_vec(),
        })
    }
}

impl IsaFrontend for Arm64Frontend {
    type Loc = Arm64Loc;
    type Insn = Arm64V4Insn;
    type CfgAnalysis = Arm64CfgAnalysis;

    fn prepare_cfg_analysis(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
    ) -> Self::CfgAnalysis {
        let frame_plan = analyze_arm64_frame_states_with_mode(
            cfg,
            entry_cc,
            self.atom_bridge,
            self.abi_flavor,
        );
        let reloc_by_off: BTreeMap<u64, RelocInfo> = cfg
            .relocs
            .iter()
            .map(|r| (r.offset, r.clone()))
            .collect();
        let off_to_blk: BTreeMap<u64, BlockId> =
            cfg.blocks.iter().map(|b| (b.start_off, b.id)).collect();
        let entry_off = cfg
            .blocks
            .iter()
            .find(|b| b.id == cfg.entry)
            .map(|b| b.start_off)
            .unwrap_or(0);
        let mut fused_jt_ext_by_adrp = BTreeMap::new();
        let mut fused_jt_ext_by_br = BTreeMap::new();
        let mut fused_jt_ext_skip_offs = BTreeSet::new();
        if self.atom_bridge && !self.jump_tables.is_empty() {
            for (bi, blk) in cfg.blocks.iter().enumerate() {
                if let Some(Arm64V4Insn::Leaf {
                    off: br_off,
                    instr: Instr::Br(_),
                    ..
                }) = blk.insns.last()
                    && let Some(jt) = self.jump_tables.get(br_off)
                    && let Some(fused) = detect_fused_jump_table_ext(
                        blk,
                        frame_plan.block_exit_states.get(bi).and_then(|s| s.as_ref()),
                        entry_cc,
                        &reloc_by_off,
                        jt,
                    )
                {
                    for delta in (0u64..20).step_by(4) {
                        fused_jt_ext_skip_offs.insert(fused.adrp_off + delta);
                    }
                    fused_jt_ext_by_adrp.insert(fused.adrp_off, fused.clone());
                    fused_jt_ext_by_br.insert(*br_off, fused);
                }
            }
        }
        Arm64CfgAnalysis {
            entry_off,
            frame_plan,
            reloc_by_off,
            off_to_blk,
            fused_jt_ext_by_adrp,
            fused_jt_ext_by_br,
            fused_jt_ext_skip_offs,
        }
    }

    fn on_block_split(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        blk_idx: usize,
        new_blk_idx: usize,
        analysis: &mut Self::CfgAnalysis,
    ) {
        if let Some(new_blk) = cfg.blocks.get(new_blk_idx) {
            analysis.off_to_blk.insert(new_blk.start_off, new_blk.id);
        }
        let plan = &mut analysis.frame_plan;
        if plan.block_entry_states.len() != new_blk_idx
            || plan.block_exit_states.len() != new_blk_idx
        {
            *analysis = self.prepare_cfg_analysis(cfg, entry_cc);
            return;
        }
        let orig_exit = plan.block_exit_states[blk_idx].clone();
        let mid_state = plan.block_entry_states[blk_idx].clone().map(|mut cur| {
            step_arm64_frame_state_slice(
                entry_cc,
                &mut cur,
                &cfg.blocks[blk_idx].insns,
                self.atom_bridge,
                self.abi_flavor,
            );
            cur
        });
        plan.block_exit_states[blk_idx] = mid_state.clone();
        plan.block_entry_states.push(mid_state);
        plan.block_exit_states.push(orig_exit);
    }

    fn isa_kind(&self) -> IsaKind {
        IsaKind::Arm64
    }

    fn lean_arch_module(&self) -> &'static str {
        "ProofLib.Arm64.V4"
    }

    fn lean_arch_instance(&self) -> &'static str {
        "arm64V4Arch"
    }

    fn lean_insn_type(&self) -> &'static str {
        "BitVec 32"
    }

    fn insn_to_lean(&self, insn: &Self::Insn) -> String {
        format!("0x{:08x}#32", insn.word())
    }

    fn loc_ty(&self, loc: Self::Loc) -> Ty {
        loc.ty()
    }

    fn loc_lean_name(&self, loc: Self::Loc) -> String {
        loc.lean_name()
    }

    fn all_tracked_locs(&self) -> Vec<Self::Loc> {
        Arm64Loc::all_tracked()
    }

    fn default_call_conv(&self) -> CallConv<Self::Loc> {
        if self.abi_flavor == AbiFlavor::GoInternal {
            go_internal_call_conv("go_internal_default", 2, 1, 0, 0, false, false, false)
        } else {
            aapcs64_default()
        }
    }

    fn raw_island_table(&self) -> Vec<RawOpSpec> {
        arm64_raw_island_table()
    }

    fn decode_cfg(
        &self,
        fn_name: &str,
        bytes: &[u8],
        entry_off: u64,
        relocs: &[RelocInfo],
    ) -> Result<MachCfg<Self::Insn, Self::Loc>> {
        self.decode_cfg_with_cc(fn_name, bytes, entry_off, relocs, &CallConvRegistry::new())
    }

    fn decode_cfg_with_cc(
        &self,
        fn_name: &str,
        bytes: &[u8],
        entry_off: u64,
        relocs: &[RelocInfo],
        cc_registry: &CallConvRegistry<Self::Loc>,
    ) -> Result<MachCfg<Self::Insn, Self::Loc>> {
        let is_noreturn_bl = |off: u64, reloc_by_off: &BTreeMap<u64, &RelocInfo>| -> bool {
            let sym_name = reloc_by_off
                .get(&off)
                .map(|r| r.sym_name.as_str())
                .unwrap_or("");
            if sym_name.is_empty() {
                false
            } else {
                resolve_bl_call_conv_for(sym_name, cc_registry, self.abi_flavor).is_noreturn
            }
        };
        if bytes.is_empty() || !bytes.len().is_multiple_of(4) {
            bail!(
                "ARM64 function `{}` byte length {} must be a positive multiple of 4",
                fn_name,
                bytes.len()
            );
        }
        let total_len = bytes.len() as u64;
        if entry_off >= total_len || !entry_off.is_multiple_of(4) {
            bail!(
                "ARM64 function `{}` invalid entry offset 0x{:x}",
                fn_name,
                entry_off
            );
        }

        let reloc_by_off: BTreeMap<u64, &RelocInfo> =
            relocs.iter().map(|r| (r.offset, r)).collect();

        if self.atom_bridge
            || !self.dead_offsets.is_empty()
            || self.abi_flavor == AbiFlavor::GoInternal
        {
            return self.decode_cfg_reachable(
                fn_name,
                bytes,
                entry_off,
                relocs,
                &reloc_by_off,
                cc_registry,
            );
        }

        let stack_probes = find_v4_stack_probe_loops(
            bytes,
            entry_off,
            &reloc_by_off,
            &self.jump_tables,
            &self.dead_offsets,
        );
        let word_at = |off: u64| -> u32 {
            let i = off as usize;
            u32::from_le_bytes([bytes[i], bytes[i + 1], bytes[i + 2], bytes[i + 3]])
        };
        let mut decoded = Vec::with_capacity(bytes.len() / 4);
        let mut wi = 0usize;
        let nwords = bytes.len() / 4;
        while wi < nwords {
            let off = (wi * 4) as u64;
            if let Some(&m) = stack_probes.get(&off) {
                decoded.push(Arm64V4Insn::StackProbeLoop {
                    off,
                    word: word_at(off),
                    lim_reg: m.lim_reg,
                    total_pages: m.total_pages,
                    step_pages: m.step_pages,
                    str_before_cmp: m.str_before_cmp,
                });
                for k in 1..=4u64 {
                    let toff = off + 4 * k;
                    decoded.push(Arm64V4Insn::StackProbeLoopTail {
                        off: toff,
                        word: word_at(toff),
                    });
                }
                wi += 5;
            } else {
                decoded.push(decode_v4_word(word_at(off), off)?);
                wi += 1;
            }
        }

        // Collect basic-block leader byte offsets.
        let mut leaders: BTreeSet<u64> = BTreeSet::new();
        leaders.insert(entry_off);

        for insn in &decoded {
            let off = insn.offset();
            let next_off = off + 4;
            match insn {
                Arm64V4Insn::Leaf { instr, .. } => match *instr {
                    Instr::B(imm) => {
                        if !reloc_by_off.contains_key(&off) {
                            let target = (off as i64).wrapping_add(imm as i64) as u64;
                            if target < total_len {
                                leaders.insert(target);
                            }
                        }
                        if next_off < total_len {
                            leaders.insert(next_off);
                        }
                    }
                    Instr::BCond(_, imm)
                    | Instr::Cbz { imm, .. }
                    | Instr::Tbz { imm, .. } => {
                        let target = (off as i64).wrapping_add(imm as i64) as u64;
                        if target < total_len {
                            leaders.insert(target);
                        }
                        if next_off < total_len {
                            leaders.insert(next_off);
                        }
                    }
                    Instr::Ret(_) => {
                        if next_off < total_len {
                            leaders.insert(next_off);
                        }
                    }
                    Instr::Br(_) => {
                        if let Some(jt) = self.jump_tables.get(&off) {
                            for &tgt in &jt.arms {
                                if tgt < total_len {
                                    leaders.insert(tgt);
                                }
                            }
                        }
                        if next_off < total_len {
                            leaders.insert(next_off);
                        }
                    }
                    Instr::Bl(_) => {
                        if is_noreturn_bl(off, &reloc_by_off) && next_off < total_len {
                            leaders.insert(next_off);
                        }
                    }
                    _ => {}
                },
                Arm64V4Insn::Trap { .. } => {
                    if next_off < total_len {
                        leaders.insert(next_off);
                    }
                }
                _ => {}
            }
        }

        // Optionally split long straight-line blocks into bounded fallthrough chunks so large
        // unrolled functions stay below Lean's RSS and recursion budgets when Cert 1 is sharded.
        if self.max_block_insns > 0 {
            let natural_leaders: Vec<u64> = leaders.iter().copied().collect();
            for (li, &start_off) in natural_leaders.iter().enumerate() {
                let end_off = natural_leaders.get(li + 1).copied().unwrap_or(total_len);
                let mut chunk_count = 0usize;
                let mut cur_off = start_off;
                while cur_off < end_off {
                    let idx = (cur_off / 4) as usize;
                    if chunk_count >= self.max_block_insns {
                        let prev_is_adrp = idx > 0
                            && matches!(
                                decoded.get(idx - 1),
                                Some(Arm64V4Insn::Leaf {
                                    instr: Instr::Adr { .. },
                                    ..
                                })
                            );
                        let is_probe_tail = matches!(
                            decoded.get(idx),
                            Some(Arm64V4Insn::StackProbeLoopTail { .. })
                        );
                        let in_jt_seq = self
                            .jump_tables
                            .keys()
                            .any(|&br_off| br_off >= cur_off && br_off <= cur_off + 20);
                        if !prev_is_adrp && !is_probe_tail && !in_jt_seq {
                            leaders.insert(cur_off);
                            chunk_count = 0;
                        }
                    }
                    chunk_count += 1;
                    cur_off += 4;
                }
            }
        }

        let leader_vec: Vec<u64> = leaders.into_iter().collect();
        let off_to_blk: BTreeMap<u64, BlockId> = leader_vec
            .iter()
            .enumerate()
            .map(|(i, &off)| (off, i as BlockId))
            .collect();

        let mut blocks = Vec::with_capacity(leader_vec.len());
        for (bi, &start_off) in leader_vec.iter().enumerate() {
            let end_off = leader_vec.get(bi + 1).copied().unwrap_or(total_len);
            let mut insns = Vec::new();
            let mut static_pcs = Vec::new();
            for insn in &decoded {
                let off = insn.offset();
                if off >= start_off && off < end_off {
                    static_pcs.push(off);
                    let is_nr = matches!(
                        insn,
                        Arm64V4Insn::Leaf {
                            instr: Instr::Bl(_),
                            ..
                        }
                    ) && is_noreturn_bl(off, &reloc_by_off);
                    let is_term = insn.is_terminator() || is_nr;
                    insns.push(insn.clone());
                    if is_term {
                        break;
                    }
                }
            }

            let mut succs = Vec::new();
            let mut is_exit = false;
            let mut is_cold = false;
            if let Some(last) = insns.last() {
                let off = last.offset();
                let fallthrough = off + 4;
                match last {
                    Arm64V4Insn::Trap { .. } => {
                        is_cold = true;
                    }
                    Arm64V4Insn::Leaf { instr, .. } => match *instr {
                        Instr::Ret(_) => is_exit = true,
                        Instr::Br(_) => {
                            if let Some(jt) = self.jump_tables.get(&off) {
                                for &tgt in &jt.arms {
                                    if let Some(&tb) = off_to_blk.get(&tgt)
                                        && !succs.contains(&tb)
                                    {
                                        succs.push(tb);
                                    }
                                }
                            } else {
                                is_exit = true;
                            }
                        }
                        Instr::Bl(_) if is_noreturn_bl(off, &reloc_by_off) => {
                            is_cold = true;
                        }
                        Instr::B(imm) => {
                            if reloc_by_off.contains_key(&off) {
                                is_exit = true;
                            } else {
                                let target = (off as i64).wrapping_add(imm as i64) as u64;
                                if let Some(&tb) = off_to_blk.get(&target) {
                                    succs.push(tb);
                                } else {
                                    is_exit = true;
                                }
                            }
                        }
                        Instr::BCond(_, imm)
                        | Instr::Cbz { imm, .. }
                        | Instr::Tbz { imm, .. } => {
                            let target = (off as i64).wrapping_add(imm as i64) as u64;
                            if let Some(&tb) = off_to_blk.get(&target) {
                                succs.push(tb);
                            }
                            if let Some(&fb) = off_to_blk.get(&fallthrough)
                                && !succs.contains(&fb)
                            {
                                succs.push(fb);
                            }
                        }
                        _ => {
                            if let Some(&fb) = off_to_blk.get(&fallthrough) {
                                succs.push(fb);
                            }
                        }
                    },
                    _ => {
                        if let Some(&fb) = off_to_blk.get(&fallthrough) {
                            succs.push(fb);
                        }
                    }
                }
            }

            blocks.push(MachBlock {
                id: bi as BlockId,
                start_off,
                insns,
                succs,
                is_exit,
                is_cold,
                static_pcs,
            });
        }

        let entry_id = off_to_blk[&entry_off];
        // Stop at the first non-`Leaf` instruction (`MrsTpidrEl0`, `RawIsland`, `Svc`, `Trap`)
        // so `SpAdjustStep.insn_offset` stays 1-to-1 with `blocks[entry].insns` and Lean's
        // `ProofLib.Arm64.V4.scanMultiSpPrologue`.
        let entry_leaf_prefix: Vec<Instr> = blocks[entry_id as usize]
            .insns
            .iter()
            .map_while(|i| match i {
                Arm64V4Insn::Leaf { instr, .. } => Some(*instr),
                _ => None,
            })
            .collect();
        let prologue = scan_multi_sp_prologue(&entry_leaf_prefix);

        Ok(MachCfg {
            name: fn_name.to_string(),
            entry: entry_id,
            blocks,
            prologue,
            allocas: Vec::new(),
            relocs: relocs.to_vec(),
        })
    }

    fn insn_effect(&self, insn: &Self::Insn) -> InsnEffect<Self::Loc> {
        let mut eff = InsnEffect::default();
        let push_reg_r = |r: Reg, reads: &mut Vec<Arm64Loc>| {
            if let Some(loc) = Arm64Loc::from_reg(r) {
                reads.push(loc);
            }
        };
        let push_reg_w = |r: Reg, writes: &mut Vec<Arm64Loc>| {
            if let Some(loc) = Arm64Loc::from_reg(r) {
                writes.push(loc);
            }
        };

        match insn {
            Arm64V4Insn::Trap { .. } => {}
            Arm64V4Insn::FmovReg { rn, rd, .. } => {
                eff.reads.push(Arm64Loc::V(*rn));
                eff.writes.push(Arm64Loc::V(*rd));
            }
            Arm64V4Insn::FpCondSelect {
                rm, cond, rn, rd, ..
            } => {
                eff.reads.extend(cond_read_flags(*cond));
                eff.reads.push(Arm64Loc::V(*rn));
                eff.reads.push(Arm64Loc::V(*rm));
                eff.writes.push(Arm64Loc::V(*rd));
                eff.raw_timing = Some(RawTiming::VarTime);
            }
            Arm64V4Insn::MrsTpidrEl0 { rd, .. } => {
                if *rd < 31 {
                    eff.writes.push(Arm64Loc::X(*rd));
                }
            }
            Arm64V4Insn::Svc { .. } => {
                eff.reads.push(Arm64Loc::X(8));
                for i in 0..6 {
                    eff.reads.push(Arm64Loc::X(i));
                }
                eff.writes.push(Arm64Loc::X(0));
            }
            Arm64V4Insn::RawIsland {
                raw_id,
                reads,
                writes,
                ..
            } => {
                eff.reads.extend(reads.iter().copied());
                eff.writes.extend(writes.iter().copied());
                eff.raw_timing = arm64_raw_island_table()
                    .iter()
                    .find(|r| r.id == *raw_id)
                    .map(|r| r.timing);
            }
            Arm64V4Insn::DynamicRawIsland {
                spec,
                reads,
                writes,
                ..
            } => {
                eff.reads.extend(reads.iter().copied());
                eff.writes.extend(writes.iter().copied());
                eff.raw_timing = Some(spec.timing);
            }
            Arm64V4Insn::StackProbeLoop { lim_reg, .. } => {
                eff.kills.push(Arm64Loc::X(*lim_reg));
                eff.kills.push(Arm64Loc::Sp);
                eff.kills.extend_from_slice(&Arm64Loc::ALL_FLAGS);
            }
            Arm64V4Insn::StackProbeLoopTail { .. } => {}
            Arm64V4Insn::Leaf { instr, .. } => match *instr {
                Instr::Nop
                | Instr::Hint { .. }
                | Instr::Barrier { .. }
                | Instr::Prfm { .. }
                | Instr::PrfmLit { .. } => {}
                Instr::Adr { rd, .. } => push_reg_w(rd, &mut eff.writes),
                Instr::AddSubImm { op, rd, rn, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_w(rd, &mut eff.writes);
                    if matches!(op, AddSubOp::ADDS | AddSubOp::SUBS) {
                        eff.writes.extend_from_slice(&Arm64Loc::ALL_FLAGS);
                    }
                }
                Instr::AddSubShift { op, rd, rn, rm, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_r(rm, &mut eff.reads);
                    push_reg_w(rd, &mut eff.writes);
                    if matches!(op, AddSubOp::ADDS | AddSubOp::SUBS) {
                        eff.writes.extend_from_slice(&Arm64Loc::ALL_FLAGS);
                    }
                }
                Instr::AddSubExt {
                    set_flags,
                    rd,
                    rn,
                    rm,
                    ..
                } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_r(rm, &mut eff.reads);
                    push_reg_w(rd, &mut eff.writes);
                    if set_flags {
                        eff.writes.extend_from_slice(&Arm64Loc::ALL_FLAGS);
                    }
                }
                Instr::AddSubCarry { op, rd, rn, rm, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_r(rm, &mut eff.reads);
                    eff.reads.push(Arm64Loc::FlagC);
                    push_reg_w(rd, &mut eff.writes);
                    if matches!(op, AddSubOp::ADDS | AddSubOp::SUBS) {
                        eff.writes.extend_from_slice(&Arm64Loc::ALL_FLAGS);
                    }
                }
                Instr::LogicalImm { op, rd, rn, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_w(rd, &mut eff.writes);
                    if matches!(op, LogicalOp::ANDS | LogicalOp::BICS) {
                        eff.writes.extend_from_slice(&Arm64Loc::ALL_FLAGS);
                    }
                }
                Instr::LogicalShift { op, rd, rn, rm, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_r(rm, &mut eff.reads);
                    push_reg_w(rd, &mut eff.writes);
                    if matches!(op, LogicalOp::ANDS | LogicalOp::BICS) {
                        eff.writes.extend_from_slice(&Arm64Loc::ALL_FLAGS);
                    }
                }
                Instr::MoveWide { op, rd, .. } => {
                    if op == MoveWideOp::MOVK {
                        push_reg_r(rd, &mut eff.reads);
                    }
                    push_reg_w(rd, &mut eff.writes);
                }
                Instr::Bitfield { op, rd, rn, .. } => {
                    if op == BitfieldOp::BFM {
                        push_reg_r(rd, &mut eff.reads);
                    }
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_w(rd, &mut eff.writes);
                }
                Instr::CondSelect {
                    rd, rn, rm, cond, ..
                } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_r(rm, &mut eff.reads);
                    eff.reads.extend(cond_read_flags(cond));
                    push_reg_w(rd, &mut eff.writes);
                }
                Instr::CondCompareImm { rn, cond, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    eff.reads.extend(cond_read_flags(cond));
                    eff.writes.extend_from_slice(&Arm64Loc::ALL_FLAGS);
                }
                Instr::CondCompareReg { rn, rm, cond, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_r(rm, &mut eff.reads);
                    eff.reads.extend(cond_read_flags(cond));
                    eff.writes.extend_from_slice(&Arm64Loc::ALL_FLAGS);
                }
                Instr::Extr { rd, rn, rm, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_r(rm, &mut eff.reads);
                    push_reg_w(rd, &mut eff.writes);
                }
                Instr::LdrSimd { vt, addr, .. } => {
                    addr_mode_effects(addr, &mut eff.reads, &mut eff.writes, &mut eff.split_micro_ops);
                    eff.writes.push(Arm64Loc::V(vt));
                }
                Instr::StrSimd { vt, addr, .. } => {
                    addr_mode_effects(addr, &mut eff.reads, &mut eff.writes, &mut eff.split_micro_ops);
                    eff.reads.push(Arm64Loc::V(vt));
                }
                Instr::LdpSimd {
                    vt1, vt2, addr, ..
                } => {
                    addr_mode_effects(addr, &mut eff.reads, &mut eff.writes, &mut eff.split_micro_ops);
                    eff.split_micro_ops += 1;
                    eff.writes.push(Arm64Loc::V(vt1));
                    eff.writes.push(Arm64Loc::V(vt2));
                }
                Instr::StpSimd {
                    vt1, vt2, addr, ..
                } => {
                    addr_mode_effects(addr, &mut eff.reads, &mut eff.writes, &mut eff.split_micro_ops);
                    eff.split_micro_ops += 1;
                    eff.reads.push(Arm64Loc::V(vt1));
                    eff.reads.push(Arm64Loc::V(vt2));
                }
                Instr::FmovGprVec {
                    sf,
                    ftype,
                    rmode,
                    opcode,
                    rn,
                    rd,
                } => {
                    if let Some((spec, reads, writes)) =
                        fmov_gpr_vec_spec(sf, ftype, rmode, opcode, rn, rd)
                    {
                        eff.reads.extend(reads);
                        eff.writes.extend(writes);
                        eff.raw_timing = Some(spec.timing);
                    }
                }
                Instr::SimdImmShift {
                    q,
                    op,
                    immh,
                    immb,
                    opcode,
                    rn,
                    rd,
                } => {
                    if immh == 0 {
                        if decode_simd_mod_imm_const(q, op, immb, opcode, rn).is_some() {
                            eff.writes.push(Arm64Loc::V(rd));
                        } else if let Some((spec, reads, writes)) =
                            simd_mod_imm_rmw_spec(q, op, immb, opcode, rn, rd)
                        {
                            eff.reads.extend(reads);
                            eff.writes.extend(writes);
                            eff.raw_timing = Some(spec.timing);
                        }
                    } else if let Some((spec, reads, writes)) =
                        simd_imm_shift_spec(q, op, immh, immb, opcode, rn, rd)
                    {
                        eff.reads.extend(reads);
                        eff.writes.extend(writes);
                        eff.raw_timing = Some(spec.timing);
                    }
                }
                Instr::SimdThreeSame {
                    q,
                    u,
                    size,
                    rm,
                    opcode,
                    rn,
                    rd,
                } => {
                    if !u && size == 2 && opcode == 3 && rn == rm {
                        eff.reads.push(Arm64Loc::V(rn));
                        eff.writes.push(Arm64Loc::V(rd));
                    } else if u && size == 0 && opcode == 3 && rn == rm {
                        eff.writes.push(Arm64Loc::V(rd));
                    } else if let Some((spec, reads, writes)) =
                        simd_three_same_spec(q, u, size, rm, opcode, rn, rd)
                    {
                        eff.reads.extend(reads);
                        eff.writes.extend(writes);
                        eff.raw_timing = Some(spec.timing);
                    }
                }
                Instr::SimdTwoRegMisc {
                    q,
                    u,
                    size,
                    opcode,
                    rn,
                    rd,
                } => {
                    if let Some((spec, reads, writes)) =
                        simd_two_reg_misc_spec(q, u, size, opcode, rn, rd)
                    {
                        eff.reads.extend(reads);
                        eff.writes.extend(writes);
                        eff.raw_timing = Some(spec.timing);
                    }
                }
                Instr::SimdAcrossLanes {
                    q,
                    u,
                    size,
                    opcode,
                    rn,
                    rd,
                } => {
                    if let Some((spec, reads, writes)) =
                        simd_across_lanes_spec(q, u, size, opcode, rn, rd)
                    {
                        eff.reads.extend(reads);
                        eff.writes.extend(writes);
                        eff.raw_timing = Some(spec.timing);
                    }
                }
                Instr::SimdPermute {
                    q,
                    size,
                    rm,
                    opcode,
                    rn,
                    rd,
                } => {
                    if let Some((spec, reads, writes)) =
                        simd_permute_spec(q, size, rm, opcode, rn, rd)
                    {
                        eff.reads.extend(reads);
                        eff.writes.extend(writes);
                        eff.raw_timing = Some(spec.timing);
                    }
                }
                Instr::SimdExt {
                    q,
                    rm,
                    imm4,
                    rn,
                    rd,
                } => {
                    if let Some((spec, reads, writes)) = simd_ext_spec(q, rm, imm4, rn, rd) {
                        eff.reads.extend(reads);
                        eff.writes.extend(writes);
                        eff.raw_timing = Some(spec.timing);
                    }
                }
                Instr::SimdAddpScalar { rn, rd } => {
                    let (spec, reads, writes) = simd_addp_scalar_spec(rn, rd);
                    eff.reads.extend(reads);
                    eff.writes.extend(writes);
                    eff.raw_timing = Some(spec.timing);
                }
                Instr::SimdTbl {
                    q,
                    rm,
                    len,
                    is_tbx,
                    rn,
                    rd,
                } => {
                    let (spec, reads, writes) = simd_tbl_spec(q, rm, len, is_tbx, rn, rd);
                    eff.reads.extend(reads);
                    eff.writes.extend(writes);
                    eff.raw_timing = Some(spec.timing);
                }
                Instr::SimdDupScalar { imm5, rn, rd } => {
                    if let Some((spec, reads, writes)) = simd_dup_scalar_spec(imm5, rn, rd) {
                        eff.reads.extend(reads);
                        eff.writes.extend(writes);
                        eff.raw_timing = Some(spec.timing);
                    }
                }
                Instr::SimdThreeDiff {
                    q,
                    u,
                    size,
                    rm,
                    opcode,
                    rn,
                    rd,
                } => {
                    if let Some((spec, reads, writes)) =
                        simd_three_diff_spec(q, u, size, rm, opcode, rn, rd)
                    {
                        eff.reads.extend(reads);
                        eff.writes.extend(writes);
                        eff.raw_timing = Some(spec.timing);
                    }
                }
                Instr::SimdLd1r {
                    rn,
                    post_idx,
                    rm,
                    vt,
                    ..
                } => {
                    if let Reg::Gpr(rn_idx) = rn {
                        eff.reads.push(Arm64Loc::X(rn_idx));
                        eff.writes.push(Arm64Loc::V(vt));
                        if post_idx {
                            if rm < 31 {
                                eff.reads.push(Arm64Loc::X(rm));
                            }
                            eff.writes.push(Arm64Loc::X(rn_idx));
                            eff.split_micro_ops += 1;
                        }
                    }
                }
                Instr::SimdLdSt1Single {
                    is_load,
                    q,
                    post_idx,
                    rm,
                    opcode,
                    s_bit,
                    size,
                    rn,
                    vt,
                } => {
                    if let Reg::Gpr(rn_idx) = rn {
                        if decode_simd_ldst1_single(q, opcode, s_bit, size).is_some() {
                            eff.reads.push(Arm64Loc::X(rn_idx));
                            eff.reads.push(Arm64Loc::V(vt));
                            if is_load {
                                eff.writes.push(Arm64Loc::V(vt));
                            }
                            if post_idx {
                                if rm < 31 {
                                    eff.reads.push(Arm64Loc::X(rm));
                                }
                                eff.writes.push(Arm64Loc::X(rn_idx));
                                eff.split_micro_ops += 1;
                            }
                        }
                    }
                }
                Instr::St1SinglePost {
                    q,
                    rm,
                    opcode,
                    s_bit,
                    size,
                    rn,
                    vt,
                } => {
                    if let Reg::Gpr(rn_idx) = rn {
                        if decode_simd_ldst1_single(q, opcode, s_bit, size).is_some() {
                            eff.reads.push(Arm64Loc::X(rn_idx));
                            eff.reads.push(Arm64Loc::V(vt));
                            if rm < 31 {
                                eff.reads.push(Arm64Loc::X(rm));
                            }
                            eff.writes.push(Arm64Loc::X(rn_idx));
                            eff.split_micro_ops += 1;
                        }
                    }
                }
                Instr::SimdLdSt1Multi {
                    is_load,
                    nregs,
                    rn,
                    post_idx,
                    rm,
                    vt,
                    ..
                } => {
                    if let Reg::Gpr(rn_idx) = rn {
                        if (1..=4).contains(&nregs) {
                            eff.reads.push(Arm64Loc::X(rn_idx));
                            eff.split_micro_ops += nregs - 1;
                            for i in 0..nregs {
                                let vreg = Arm64Loc::V((vt + i as u8) & 31);
                                if is_load {
                                    eff.writes.push(vreg);
                                } else {
                                    eff.reads.push(vreg);
                                }
                            }
                            if post_idx {
                                if rm < 31 {
                                    eff.reads.push(Arm64Loc::X(rm));
                                }
                                eff.writes.push(Arm64Loc::X(rn_idx));
                                eff.split_micro_ops += 1;
                            }
                        }
                    }
                }
                Instr::SimdLdStMulti {
                    is_load,
                    q,
                    size,
                    selem,
                    rn,
                    post_idx,
                    rm,
                    vt,
                } => {
                    if let Reg::Gpr(rn_idx) = rn {
                        if !(size == 3 && !q) && (2..=4).contains(&selem) {
                            eff.reads.push(Arm64Loc::X(rn_idx));
                            eff.split_micro_ops += selem - 1;
                            for i in 0..selem {
                                let vreg = Arm64Loc::V((vt + i as u8) & 31);
                                if is_load {
                                    eff.writes.push(vreg);
                                } else {
                                    eff.reads.push(vreg);
                                }
                            }
                            if post_idx {
                                if rm < 31 {
                                    eff.reads.push(Arm64Loc::X(rm));
                                }
                                eff.writes.push(Arm64Loc::X(rn_idx));
                                eff.split_micro_ops += 1;
                            }
                        }
                    }
                }
                Instr::SimdInsDup {
                    q,
                    op,
                    imm5,
                    imm4,
                    rn,
                    rd,
                } => {
                    if q && op && decode_simd_ins_elem_zero(imm5, imm4).is_some() {
                        eff.reads.push(Arm64Loc::V(rd));
                        eff.reads.push(Arm64Loc::V(rn));
                        eff.writes.push(Arm64Loc::V(rd));
                    } else if let Some((esize, _)) = simd_ins_dup_lane_info(imm5) {
                        if !op && imm4 == 1 && !(esize == 64 && !q) && rn == 31 {
                            eff.writes.push(Arm64Loc::V(rd));
                        } else if q && !op && imm4 == 3 && rn == 31 {
                            eff.reads.push(Arm64Loc::V(rd));
                            eff.writes.push(Arm64Loc::V(rd));
                        } else if (!op && imm4 == 7 && ((q && esize == 64) || (!q && esize < 64)) && rd == 31)
                            || (!op && imm4 == 5 && ((q && esize < 64) || (!q && esize < 32)) && rd == 31)
                        {
                            // UMOV/SMOV targeting XZR is a pure no-op.
                        } else if let Some((spec, reads, writes)) =
                            simd_ins_dup_spec(q, op, imm5, imm4, rn, rd)
                        {
                            eff.reads.extend(reads);
                            eff.writes.extend(writes);
                            eff.raw_timing = Some(spec.timing);
                        }
                    }
                }
                Instr::DataProc1 { rd, rn, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_w(rd, &mut eff.writes);
                }
                Instr::DataProc2 { rd, rn, rm, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_r(rm, &mut eff.reads);
                    push_reg_w(rd, &mut eff.writes);
                }
                Instr::DataProc3 { op, rd, rn, rm, ra, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_r(rm, &mut eff.reads);
                    if !matches!(op, DataProc3Op::SMULH | DataProc3Op::UMULH) {
                        push_reg_r(ra, &mut eff.reads);
                    }
                    push_reg_w(rd, &mut eff.writes);
                }
                Instr::Ldr { rt, addr, .. } => {
                    addr_mode_effects(addr, &mut eff.reads, &mut eff.writes, &mut eff.split_micro_ops);
                    push_reg_w(rt, &mut eff.writes);
                }
                Instr::Str { rt, addr, .. } => {
                    addr_mode_effects(addr, &mut eff.reads, &mut eff.writes, &mut eff.split_micro_ops);
                    push_reg_r(rt, &mut eff.reads);
                }
                Instr::Ldp { rt1, rt2, addr, .. } => {
                    addr_mode_effects(addr, &mut eff.reads, &mut eff.writes, &mut eff.split_micro_ops);
                    eff.split_micro_ops += 1;
                    push_reg_w(rt1, &mut eff.writes);
                    push_reg_w(rt2, &mut eff.writes);
                }
                Instr::Stp { rt1, rt2, addr, .. } => {
                    addr_mode_effects(addr, &mut eff.reads, &mut eff.writes, &mut eff.split_micro_ops);
                    eff.split_micro_ops += 1;
                    push_reg_r(rt1, &mut eff.reads);
                    push_reg_r(rt2, &mut eff.reads);
                }
                Instr::LdarStlr {
                    is_load, rn, rt, ..
                } => {
                    push_reg_r(rn, &mut eff.reads);
                    if is_load {
                        push_reg_w(rt, &mut eff.writes);
                    } else {
                        push_reg_r(rt, &mut eff.reads);
                    }
                }
                Instr::Ldxr { rn, rt, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_w(rt, &mut eff.writes);
                }
                Instr::Stxr { rs, rn, rt, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_r(rt, &mut eff.reads);
                    push_reg_w(rs, &mut eff.writes);
                }
                Instr::AtomicRmw { rs, rn, rt, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_r(rs, &mut eff.reads);
                    push_reg_w(rt, &mut eff.writes);
                }
                Instr::Cas { rs, rn, rt, .. } => {
                    push_reg_r(rn, &mut eff.reads);
                    push_reg_r(rs, &mut eff.reads);
                    push_reg_r(rt, &mut eff.reads);
                    push_reg_w(rs, &mut eff.writes);
                }
                Instr::Bl(_) => {
                    for i in 0..8 {
                        eff.reads.push(Arm64Loc::X(i));
                        eff.reads.push(Arm64Loc::V(i));
                    }
                    let preserved = Arm64Loc::aapcs64_preserved();
                    for loc in Arm64Loc::all_tracked() {
                        if !preserved.contains(&loc) {
                            eff.kills.push(loc);
                        }
                    }
                    eff.writes.push(Arm64Loc::X(0));
                }
                Instr::Blr(rn) => {
                    push_reg_r(rn, &mut eff.reads);
                    for i in 0..8 {
                        eff.reads.push(Arm64Loc::X(i));
                        eff.reads.push(Arm64Loc::V(i));
                    }
                    let preserved = Arm64Loc::aapcs64_preserved();
                    for loc in Arm64Loc::all_tracked() {
                        if !preserved.contains(&loc) {
                            eff.kills.push(loc);
                        }
                    }
                    eff.writes.push(Arm64Loc::X(0));
                }
                Instr::BCond(cond, _) => {
                    eff.reads.extend(cond_read_flags(cond));
                }
                Instr::Cbz { rt, .. } | Instr::Tbz { rt, .. } => {
                    push_reg_r(rt, &mut eff.reads);
                }
                Instr::Ret(_) | Instr::B(_) => {}
                Instr::Br(rn) => push_reg_r(rn, &mut eff.reads),
                _ => {}
            },
        }
        eff
    }

    fn insn_effect_in_cfg(
        &self,
        insn: &Self::Insn,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        cc_registry: &CallConvRegistry<Self::Loc>,
    ) -> InsnEffect<Self::Loc> {
        let analysis = self.prepare_cfg_analysis(cfg, entry_cc);
        self.insn_effect_in_cfg_with_analysis(insn, cfg, entry_cc, cc_registry, &analysis)
    }

    fn insn_effect_in_cfg_with_analysis(
        &self,
        insn: &Self::Insn,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        cc_registry: &CallConvRegistry<Self::Loc>,
        analysis: &Self::CfgAnalysis,
    ) -> InsnEffect<Self::Loc> {
        let frame_plan = &analysis.frame_plan;
        let reloc_by_off = &analysis.reloc_by_off;
        if let Arm64V4Insn::Leaf { off, instr, .. } = insn {
            if analysis.fused_jt_ext_skip_offs.contains(off)
                || frame_plan.go_fused_skip_offs.contains(off)
            {
                return InsnEffect::default();
            }
            if let Some(fused) = frame_plan.go_fused_frame_offs.get(off) {
                let mut eff = InsnEffect::default();
                eff.kills.extend(fused.kill_locs());
                return eff;
            }
            if frame_plan.go_fp_setup_offs.contains(off) {
                let mut eff = InsnEffect::default();
                eff.kills.push(Arm64Loc::X(29));
                return eff;
            }
            if frame_plan.sp_adjust_offs.contains(off) {
                let mut eff = InsnEffect::default();
                eff.kills.push(Arm64Loc::Sp);
                return eff;
            }
            if let Some(&is_pre) = frame_plan.prologue_stp_offs.get(off) {
                let mut eff = InsnEffect::default();
                if is_pre {
                    eff.kills.push(Arm64Loc::Sp);
                }
                return eff;
            }
            if let Some(&(l1, l2, is_post)) = frame_plan.epilogue_ldp_offs.get(off) {
                let mut eff = InsnEffect::default();
                eff.kills.push(l1);
                eff.kills.push(l2);
                if is_post {
                    eff.kills.push(Arm64Loc::Sp);
                }
                return eff;
            }
            if let Some(&is_pre) = frame_plan.prologue_str_offs.get(off) {
                let mut eff = InsnEffect::default();
                if is_pre {
                    eff.kills.push(Arm64Loc::Sp);
                }
                return eff;
            }
            if let Some(&(loc, is_post)) = frame_plan.epilogue_ldr_offs.get(off) {
                let mut eff = InsnEffect::default();
                eff.kills.push(loc);
                if is_post {
                    eff.kills.push(Arm64Loc::Sp);
                }
                return eff;
            }
            if let Some(&is_pre) = frame_plan.prologue_d64_stp_offs.get(off) {
                let mut eff = InsnEffect::default();
                if is_pre {
                    eff.kills.push(Arm64Loc::Sp);
                }
                return eff;
            }
            if let Some(&(l1, l2, is_post)) = frame_plan.epilogue_d64_ldp_offs.get(off) {
                let mut eff = InsnEffect::default();
                eff.kills.push(l1);
                eff.kills.push(l2);
                if is_post {
                    eff.kills.push(Arm64Loc::Sp);
                }
                return eff;
            }
            if let Some(&is_pre) = frame_plan.prologue_d64_str_offs.get(off) {
                let mut eff = InsnEffect::default();
                if is_pre {
                    eff.kills.push(Arm64Loc::Sp);
                }
                return eff;
            }
            if let Some(&(loc, is_post)) = frame_plan.epilogue_d64_ldr_offs.get(off) {
                let mut eff = InsnEffect::default();
                eff.kills.push(loc);
                if is_post {
                    eff.kills.push(Arm64Loc::Sp);
                }
                return eff;
            }
            if let Some(&info) = frame_plan.mixed_stp_offs.get(off) {
                let mut eff = InsnEffect::default();
                if let Some(loc) = Arm64Loc::from_reg(info.local_reg) {
                    eff.reads.push(loc);
                }
                if info.is_pre {
                    eff.kills.push(Arm64Loc::Sp);
                }
                return eff;
            }
            if let Some(&info) = frame_plan.mixed_ldp_offs.get(off) {
                let mut eff = InsnEffect::default();
                eff.kills.push(info.saved_loc);
                if info.is_post {
                    eff.kills.push(Arm64Loc::Sp);
                }
                if let Some(loc) = Arm64Loc::from_reg(info.local_reg) {
                    eff.writes.push(loc);
                }
                return eff;
            }
            match *instr {
                Instr::AddSubImm {
                    w: RegWidth::W64,
                    op: op @ (AddSubOp::ADD | AddSubOp::SUB),
                    rd,
                    rn: Reg::Sp,
                    imm12,
                    shift12,
                } if rd != Reg::Sp => {
                    let imm = (imm12 as i64) << if shift12 { 12 } else { 0 };
                    let signed_imm = if matches!(op, AddSubOp::SUB) { -imm } else { imm };
                    if try_sp_alloca_addr(&frame_plan, *off, signed_imm).is_some() {
                        let mut eff = InsnEffect::default();
                        if let Some(loc) = Arm64Loc::from_reg(rd) {
                            eff.writes.push(loc);
                        }
                        return eff;
                    }
                }
                Instr::AddSubImm {
                    w: RegWidth::W64,
                    op: AddSubOp::ADDS | AddSubOp::SUBS,
                    rd,
                    rn: Reg::Sp,
                    ..
                } if rd != Reg::Sp && try_sp_alloca_base(&frame_plan, *off).is_some() => {
                    let mut eff = self.insn_effect(insn);
                    eff.reads.retain(|&l| l != Arm64Loc::Sp);
                    return eff;
                }
                Instr::AddSubExt {
                    w: RegWidth::W64,
                    rd,
                    rn: Reg::Sp,
                    ..
                } if rd != Reg::Sp && try_sp_alloca_base(&frame_plan, *off).is_some() => {
                    let mut eff = self.insn_effect(insn);
                    eff.reads.retain(|&l| l != Arm64Loc::Sp);
                    return eff;
                }
                Instr::Str { addr, .. } => {
                    if let Some(access_bytes) = mem_access_bytes(instr) {
                        if try_sp_alloca_mem(&frame_plan, *off, addr, access_bytes).is_some() {
                            let mut eff = self.insn_effect(insn);
                            eff.reads.retain(|&l| l != Arm64Loc::Sp);
                            return eff;
                        } else if try_sp_alloca_str_post(&frame_plan, *off, addr, access_bytes)
                            .is_some()
                        {
                            let mut eff = self.insn_effect(insn);
                            eff.reads.retain(|&l| l != Arm64Loc::Sp);
                            eff.writes.retain(|&l| l != Arm64Loc::Sp);
                            eff.kills.push(Arm64Loc::Sp);
                            return eff;
                        }
                    }
                }
                Instr::Ldr { addr, .. }
                | Instr::Ldp { addr, .. }
                | Instr::Stp { addr, .. }
                | Instr::LdrSimd { addr, .. }
                | Instr::StrSimd { addr, .. }
                | Instr::LdpSimd { addr, .. }
                | Instr::StpSimd { addr, .. } => {
                    if let Some(access_bytes) = mem_access_bytes(instr)
                        && try_sp_alloca_mem(&frame_plan, *off, addr, access_bytes).is_some()
                    {
                        let mut eff = self.insn_effect(insn);
                        eff.reads.retain(|&l| l != Arm64Loc::Sp);
                        return eff;
                    }
                }
                Instr::Bl(disp) => {
                    let mut eff = InsnEffect::default();
                    let rel = reloc_by_off.get(off);
                    let is_reloc_call = rel.is_some();
                    let is_self_call =
                        is_unrelocated_self_bl(*off, disp, reloc_by_off, analysis.entry_off);
                    let (arg_locs, ret_locs, preserved_locs): (
                        Vec<Arm64Loc>,
                        Vec<Arm64Loc>,
                        Vec<Arm64Loc>,
                    ) = if is_self_call {
                        (
                            entry_cc.arg_locs.clone(),
                            entry_cc.ret_locs.clone(),
                            entry_cc.preserved_locs.clone(),
                        )
                    } else {
                        let sym_name = rel
                            .map(|r| r.sym_name.clone())
                            .unwrap_or_else(|| format!("sub_0x{:x}", off));
                        let inferred =
                            resolve_bl_call_conv_for(&sym_name, cc_registry, self.abi_flavor);
                        (
                            inferred.cc.arg_locs,
                            inferred.cc.ret_locs,
                            inferred.cc.preserved_locs,
                        )
                    };
                    eff.reads.extend(arg_locs.iter().copied());
                    for loc in Arm64Loc::all_tracked() {
                        let survives = if self.atom_bridge {
                            arm64_atom_call_surviving_loc_for(self.abi_flavor, loc)
                                || (self.abi_flavor != AbiFlavor::GoInternal
                                    && is_reloc_call
                                    && matches!(loc, Arm64Loc::V(8..=15)))
                        } else {
                            preserved_locs.contains(&loc)
                        };
                        if !survives {
                            eff.kills.push(loc);
                        }
                    }
                    eff.writes.extend(ret_locs.iter().copied());
                    return eff;
                }
                Instr::Blr(rn) => {
                    let mut eff = InsnEffect::default();
                    if let Some(loc) = Arm64Loc::from_reg(rn) {
                        eff.reads.push(loc);
                    }
                    let cc = self.resolve_blr_call_conv(*off);
                    eff.reads.extend(cc.arg_locs.iter().copied());
                    for loc in Arm64Loc::all_tracked() {
                        let survives = if self.atom_bridge {
                            arm64_atom_call_surviving_loc_for(self.abi_flavor, loc)
                        } else {
                            cc.preserved_locs.contains(&loc)
                        };
                        if !survives {
                            eff.kills.push(loc);
                        }
                    }
                    eff.writes.extend(cc.ret_locs.iter().copied());
                    return eff;
                }
                Instr::B(_) => {
                    let mut eff = InsnEffect::default();
                    if let Some(rel) = reloc_by_off.get(off) {
                        let callee_cc = resolve_tail_call_conv_for(
                            &rel.sym_name,
                            entry_cc,
                            cc_registry,
                            self.abi_flavor,
                        );
                        eff.reads.extend(callee_cc.arg_locs.iter().copied());
                    }
                    return eff;
                }
                Instr::Br(rn) => {
                    let mut eff = InsnEffect::default();
                    if let Some(jt_ext) = analysis.fused_jt_ext_by_br.get(off) {
                        eff.reads.push(jt_ext.idx_loc);
                        eff.kills.extend(jt_ext.clobber_locs);
                    } else if let Some(jt) = self.jump_tables.get(off) {
                        eff.reads.push(jt.idx_loc);
                        if self.atom_bridge
                            && let Some(loc) = Arm64Loc::from_reg(rn)
                        {
                            eff.reads.push(loc);
                        }
                    } else {
                        if let Some(loc) = Arm64Loc::from_reg(rn) {
                            eff.reads.push(loc);
                        }
                        let callee_cc = self.resolve_tail_br_call_conv(*off, entry_cc);
                        eff.reads.extend(callee_cc.arg_locs.iter().copied());
                    }
                    return eff;
                }
                _ => {}
            }
        }
        self.insn_effect(insn)
    }

    fn exit_live_out(
        &self,
        blk: &MachBlock<Self::Insn>,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<Self::Loc> {
        if !blk.is_exit || blk.is_cold {
            return Vec::new();
        }
        // Only `RET` exits consume `entry_cc.ret_locs`; tail calls (`B reloc` / `BR`)
        // already report their `entry_cc.arg_locs` reads via `insn_effect_in_cfg`.
        if matches!(
            blk.insns.last(),
            Some(Arm64V4Insn::Leaf {
                instr: Instr::Ret(_),
                ..
            })
        ) {
            entry_cc.ret_locs.clone()
        } else {
            Vec::new()
        }
    }

    fn lower_block(
        &self,
        blk: &MachBlock<Self::Insn>,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        cc_registry: &CallConvRegistry<Self::Loc>,
        ctx: &mut LowerCtx<Self::Loc>,
    ) -> Result<Term> {
        let analysis = self.prepare_cfg_analysis(cfg, entry_cc);
        self.lower_block_with_analysis(blk, cfg, entry_cc, cc_registry, ctx, &analysis)
    }

    fn lower_block_with_analysis(
        &self,
        blk: &MachBlock<Self::Insn>,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        cc_registry: &CallConvRegistry<Self::Loc>,
        ctx: &mut LowerCtx<Self::Loc>,
        analysis: &Self::CfgAnalysis,
    ) -> Result<Term> {
        let reloc_by_off = &analysis.reloc_by_off;
        let off_to_blk = &analysis.off_to_blk;
        let frame_plan = &analysis.frame_plan;

        let mut insn_idx = 0usize;
        while insn_idx < blk.insns.len() {
            // Fuse 6-instruction relative jump-table dispatch
            // (`ADRP+ADD+LDRH+ADR+ADD(SXTH)+BR`) into a zero-op `Term::Switch` matching
            // `ProofLib.Arm64.V4.checkArm64AtomJumpTable` (`hints.jumpTablesExt`).
            if insn_idx + 6 == blk.insns.len()
                && let Some(Arm64V4Insn::Leaf { off: adrp_off, .. }) = blk.insns.get(insn_idx)
                && let Some(jt_ext) = analysis.fused_jt_ext_by_adrp.get(adrp_off)
            {
                let idx = ctx.read_loc(jt_ext.idx_loc);
                for loc in jt_ext.clobber_locs {
                    ctx.kill_loc(loc);
                }
                let tbl_sym =
                    ctx.intern_sym(jt_ext.reloc_sym_name.clone(), jt_ext.reloc_is_local_atom);
                ctx.record_data_ref_site(
                    tbl_sym,
                    jt_ext.reloc_sym_name.clone(),
                    jt_ext.adrp_off,
                    jt_ext.reloc_addend,
                    jt_ext.reloc_addend,
                );
                let mut arms = Vec::with_capacity(jt_ext.arms.len());
                let mut arm_blk_ids = Vec::with_capacity(jt_ext.arms.len());
                for &tgt_off in &jt_ext.arms {
                    let tgt_blk = *off_to_blk.get(&tgt_off).ok_or_else(|| {
                        anyhow::anyhow!("missing switch arm target block at 0x{:x}", tgt_off)
                    })?;
                    let args = ctx.edge_args(tgt_blk);
                    arm_blk_ids.push(tgt_blk);
                    arms.push((tgt_blk, args));
                }
                ctx.record_jump_table_ext_site(
                    jt_ext.adrp_off,
                    tbl_sym,
                    jt_ext.reloc_addend,
                    jt_ext.entries.clone(),
                    arm_blk_ids,
                );
                return Ok(Term::Switch { idx, arms });
            }

            // Fuse relocated 2-instruction `ADRP Xd1, sym` + `ADD Xd2, Xd1, :lo12:sym` pairs into
            // a single `CorePureOp::SymAddr { sym, addend }` (matching `checkArm64AdrpAddPairReloc`).
            if let (
                Some(Arm64V4Insn::Leaf {
                    off: off1,
                    instr: Instr::Adr { is_page: true, rd: rd1, .. },
                    ..
                }),
                Some(Arm64V4Insn::Leaf {
                    off: off2,
                    instr:
                        Instr::AddSubImm {
                            w: RegWidth::W64,
                            op: AddSubOp::ADD,
                            rd: rd2,
                            rn: rn2,
                            shift12: false,
                            ..
                        },
                    ..
                }),
            ) = (blk.insns.get(insn_idx), blk.insns.get(insn_idx + 1))
                && *off2 == *off1 + 4
                && *rd1 == *rn2
                && *rd2 != Reg::Sp
                && let Some(loc1) = Arm64Loc::from_reg(*rd1)
                && loc1 != Arm64Loc::Sp
                && let (Some(r1), Some(r2)) = (reloc_by_off.get(off1), reloc_by_off.get(off2))
                && matches!(r1.kind, RelocKind::Generic | RelocKind::PageHi)
                && matches!(r2.kind, RelocKind::Generic | RelocKind::PageLoAdd)
                && r1.sym_name == r2.sym_name
                && r1.addend == r2.addend
                && (*rd1 == *rd2
                    || !is_loc_read_after(
                        &blk.insns[insn_idx + 2..],
                        blk,
                        self,
                        cfg,
                        entry_cc,
                        cc_registry,
                        analysis,
                        ctx,
                        loc1,
                    ))
            {
                let (sym, op_addend) = if self.atom_bridge {
                    let sym_key = if r1.addend == 0 {
                        r1.sym_name.clone()
                    } else {
                        format!("{}__add_{}", r1.sym_name, r1.addend)
                    };
                    let sym = ctx.intern_sym(sym_key, r1.is_local_atom);
                    ctx.record_sym_site(sym, r1.sym_name.clone(), *off1, r1.addend);
                    (sym, 0)
                } else {
                    let sym = ctx.intern_sym(r1.sym_name.clone(), r1.is_local_atom);
                    (sym, r1.addend)
                };
                let val = ctx.emit_pure(
                    CorePureOp::SymAddr {
                        sym,
                        addend: op_addend,
                    },
                    vec![],
                );
                if *rd1 != *rd2 {
                    ctx.kill_loc(loc1);
                }
                write_reg(ctx, *rd2, W::W64, val);
                insn_idx += 2;
                continue;
            }
            // Fuse relaxable 2-instruction `ADRP Xd, :got:sym` + `LDR Xd, [Xd, :got_lo12:sym]`
            // pairs matching `relaxableGotPairAt` / `checkArm64AtomGotPair` (adjacent, same GPR
            // `rd == rn == rt`, zero addend, same symbol). Non-adjacent or `rt != rn` GOT pairs
            // stay standalone and lower via `checkArm64AtomSingleAdrp` + `checkArm64AtomLdstLo12Ext`.
            if let (
                Some(Arm64V4Insn::Leaf {
                    off: off1,
                    instr: Instr::Adr { is_page: true, rd: rd1, .. },
                    ..
                }),
                Some(Arm64V4Insn::Leaf {
                    off: off2,
                    instr:
                        Instr::Ldr {
                            rw: RegWidth::W64,
                            mw: MemWidth::X64,
                            signed: false,
                            rt: rt2,
                            addr: AddrMode::Offset(rn2, _),
                        },
                    ..
                }),
            ) = (blk.insns.get(insn_idx), blk.insns.get(insn_idx + 1))
                && *off2 == *off1 + 4
                && *rd1 == *rn2
                && *rd1 == *rt2
                && let Some(loc1) = Arm64Loc::from_reg(*rd1)
                && loc1 != Arm64Loc::Sp
                && let (Some(r1), Some(r2)) = (reloc_by_off.get(off1), reloc_by_off.get(off2))
                && r1.kind == RelocKind::GotPage
                && r2.kind == RelocKind::GotLoLoad
                && r1.addend == 0
                && r2.addend == 0
                && r1.sym_name == r2.sym_name
                && r1.is_local_atom == r2.is_local_atom
            {
                let sym = ctx.intern_sym(
                    got_pair_sym_key(&r1.sym_name, 0, r1.is_local_atom),
                    r1.is_local_atom,
                );
                if self.atom_bridge {
                    ctx.record_got_pair_site(sym, r1.sym_name.clone(), *off1, 0, 0);
                }
                let slot_addr = ctx.emit_pure(
                    CorePureOp::SymAddr { sym, addend: 0 },
                    vec![],
                );
                let val = ctx.emit_op(
                    vec![Ty::Int(W::W64)],
                    Op::Load {
                        w: MemW::W64,
                        addr: slot_addr,
                    },
                )[0];
                write_reg(ctx, *rd1, W::W64, val);
                insn_idx += 2;
                continue;
            }
            let insn = &blk.insns[insn_idx];
            insn_idx += 1;
            match insn {
                Arm64V4Insn::Trap { .. } => return Ok(Term::Unreachable),
                Arm64V4Insn::FmovReg {
                    is_f64, rn, rd, ..
                } => {
                    if self.atom_bridge {
                        let (id, name) = if *is_f64 {
                            (RAW_ID_FMOV_D_D, "arm64.fmov_d_d")
                        } else {
                            (RAW_ID_FMOV_S_S, "arm64.fmov_s_s")
                        };
                        let spec = RawOpSpec {
                            id,
                            name: name.to_string(),
                            effect: vdec_core::ir::RawEffect::PureDet,
                            timing: RawTiming::VarTime,
                            arg_tys: vec![Ty::V128],
                            ret_tys: vec![Ty::V128],
                        };
                        emit_dynamic_raw_island(
                            ctx,
                            spec,
                            &[Arm64Loc::V(*rn)],
                            &[Arm64Loc::V(*rd)],
                        );
                    } else {
                        let zero = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                        let src = ctx.read_loc(Arm64Loc::V(*rn));
                        let width = if *is_f64 { 64 } else { 32 };
                        let res = ctx.emit_pure(
                            CorePureOp::InsertLane128 { lo: 0, width },
                            vec![zero, src],
                        );
                        ctx.write_loc(Arm64Loc::V(*rd), res);
                    }
                }
                Arm64V4Insn::FpCondSelect {
                    off,
                    is_f64,
                    rm,
                    cond,
                    rn,
                    rd,
                    ..
                } => {
                    if ctx.leak_model() == LeakModel::Traced {
                        bail!(
                            "Arm64Frontend V4 lowering: scalar FCSEL at +0x{off:x} is VarTime and rejected fail-closed under LeakModel::Traced"
                        );
                    }
                    let c = eval_cond(ctx, *cond, self.atom_bridge);
                    let t_val = ctx.read_loc(Arm64Loc::V(*rn));
                    let f_val = ctx.read_loc(Arm64Loc::V(*rm));
                    let sel = ctx.emit_pure(CorePureOp::Select(Ty::V128), vec![c, t_val, f_val]);
                    let lane_w = if *is_f64 { W::W64 } else { W::W32 };
                    let to_spec = v128_to_scalar_spec(lane_w);
                    let from_spec = v128_from_scalar_spec(lane_w);
                    let to_id = to_spec.id;
                    let from_id = from_spec.id;
                    let to_ret = to_spec.ret_tys.clone();
                    let from_ret = from_spec.ret_tys.clone();
                    ctx.register_raw_op(to_spec);
                    ctx.register_raw_op(from_spec);
                    let scalar = ctx.emit_op(
                        to_ret,
                        Op::IsaRaw {
                            id: to_id,
                            args: vec![sel],
                        },
                    )[0];
                    let res = ctx.emit_op(
                        from_ret,
                        Op::IsaRaw {
                            id: from_id,
                            args: vec![scalar],
                        },
                    )[0];
                    ctx.write_loc(Arm64Loc::V(*rd), res);
                }
                Arm64V4Insn::MrsTpidrEl0 { rd, .. } => {
                    let v = ctx.emit_pure(CorePureOp::TlsBase, vec![]);
                    if *rd < 31 {
                        ctx.write_loc(Arm64Loc::X(*rd), v);
                    }
                }
                Arm64V4Insn::Svc { .. } => {
                    let nr = ctx.read_loc(Arm64Loc::X(8));
                    let args: Vec<VarId> = (0..6).map(|i| ctx.read_loc(Arm64Loc::X(i))).collect();
                    let res = ctx.emit_op(vec![Ty::Int(W::W64)], Op::Syscall { nr, args })[0];
                    ctx.write_loc(Arm64Loc::X(0), res);
                }
                Arm64V4Insn::RawIsland {
                    raw_id,
                    reads,
                    writes,
                    ..
                } => {
                    let arg_vars: Vec<VarId> = reads.iter().map(|&l| ctx.read_loc(l)).collect();
                    let ret_tys = ctx
                        .raw_table()
                        .iter()
                        .find(|r| r.id == *raw_id)
                        .map(|r| r.ret_tys.clone())
                        .unwrap_or_else(|| vec![Ty::V128]);
                    let res = ctx.emit_op(
                        ret_tys,
                        Op::IsaRaw {
                            id: *raw_id,
                            args: arg_vars,
                        },
                    );
                    for (loc, v) in writes.iter().zip(res.into_iter()) {
                        ctx.write_loc(*loc, v);
                    }
                }
                Arm64V4Insn::DynamicRawIsland {
                    spec,
                    reads,
                    writes,
                    ..
                } => {
                    emit_dynamic_raw_island(ctx, spec.clone(), reads, writes);
                }
                Arm64V4Insn::StackProbeLoop {
                    off,
                    lim_reg,
                    total_pages,
                    step_pages,
                    ..
                } => {
                    if !frame_plan.all_uniform {
                        bail!(
                            "Arm64Frontend V4 stack probe loop at +0x{off:x} requires uniform frame layout"
                        );
                    }
                    let sp_before = *frame_plan.sp_at_insn.get(off).ok_or_else(|| {
                        anyhow::anyhow!(
                            "Arm64Frontend V4 stack probe loop at +0x{off:x} missing sp_at_insn"
                        )
                    })?;
                    let step_bytes = (*step_pages as i64) * 4096;
                    let iters = (*total_pages / *step_pages) as i64;
                    for i in 1..=iters {
                        let probe_off = sp_before - i * step_bytes;
                        let probe_end = probe_off + 8;
                        let (slot, alloca_off) = frame_plan
                            .alloca_regions
                            .iter()
                            .find_map(|r| {
                                if r.size == 0 {
                                    return None;
                                }
                                let r_end = r.offset_from_entry_sp.checked_add(r.size as i64)?;
                                if r.offset_from_entry_sp <= probe_off && probe_end <= r_end {
                                    if frame_plan.atom_bridge {
                                        let local_base_off = frame_plan.local_base_off?;
                                        Some((0, probe_off.checked_sub(local_base_off)?))
                                    } else {
                                        Some((r.slot, probe_off - r.offset_from_entry_sp))
                                    }
                                } else {
                                    None
                                }
                            })
                            .ok_or_else(|| {
                                anyhow::anyhow!(
                                    "Arm64Frontend V4 stack probe loop at +0x{off:x} probe [{probe_off}, {probe_end}) outside local alloca regions"
                                )
                            })?;
                        let ea = ctx.emit_pure(
                            CorePureOp::AllocaAddr {
                                slot,
                                off: alloca_off,
                            },
                            vec![],
                        );
                        let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                        ctx.emit_op(
                            vec![],
                            Op::Store {
                                w: MemW::W64,
                                addr: ea,
                                val: zero,
                            },
                        );
                    }
                    ctx.kill_loc(Arm64Loc::X(*lim_reg));
                    ctx.kill_loc(Arm64Loc::Sp);
                    for f in Arm64Loc::ALL_FLAGS {
                        ctx.kill_loc(f);
                    }
                }
                Arm64V4Insn::StackProbeLoopTail { .. } => {}
                Arm64V4Insn::Leaf { off, instr, .. } => {
                    if frame_plan.go_fused_skip_offs.contains(off) {
                        continue;
                    }
                    if let Some(fused) = frame_plan.go_fused_frame_offs.get(off) {
                        for &loc in fused.kill_locs() {
                            ctx.kill_loc(loc);
                        }
                        continue;
                    }
                    if frame_plan.go_fp_setup_offs.contains(off) {
                        ctx.kill_loc(Arm64Loc::X(29));
                        continue;
                    }
                    match *instr {
                    Instr::Nop
                | Instr::Hint { .. }
                | Instr::Barrier { .. }
                | Instr::Prfm { .. }
                | Instr::PrfmLit { .. } => {}
                    Instr::Adr { is_page, rd, imm } => {
                        let val = if let Some(rel) = reloc_by_off.get(off)
                            && (!is_page
                                || matches!(
                                    rel.kind,
                                    RelocKind::Generic | RelocKind::PageHi | RelocKind::GotPage
                                ))
                        {
                            let is_got = is_page && rel.kind == RelocKind::GotPage;
                            let sym = if is_got {
                                ctx.intern_sym(
                                    got_pair_sym_key(&rel.sym_name, rel.addend, rel.is_local_atom),
                                    rel.is_local_atom,
                                )
                            } else {
                                ctx.intern_sym(rel.sym_name.clone(), rel.is_local_atom)
                            };
                            if self.atom_bridge && is_page {
                                if is_got {
                                    ctx.record_got_pair_site(
                                        sym,
                                        rel.sym_name.clone(),
                                        *off,
                                        rel.addend,
                                        rel.addend,
                                    );
                                } else {
                                    ctx.record_data_ref_site(
                                        sym,
                                        rel.sym_name.clone(),
                                        *off,
                                        rel.addend,
                                        rel.addend,
                                    );
                                }
                                let sym_v = ctx.emit_pure(
                                    CorePureOp::SymAddr {
                                        sym,
                                        addend: rel.addend,
                                    },
                                    vec![],
                                );
                                let mask_v = ctx.emit_pure(
                                    CorePureOp::Const(W::W64, 0xffff_ffff_ffff_f000),
                                    vec![],
                                );
                                ctx.emit_pure(
                                    CorePureOp::Bin(BinOp::And, W::W64),
                                    vec![sym_v, mask_v],
                                )
                            } else {
                                ctx.emit_pure(
                                    CorePureOp::SymAddr {
                                        sym,
                                        addend: rel.addend,
                                    },
                                    vec![],
                                )
                            }
                        } else if self.atom_bridge && !is_page {
                            let self_sym = ctx.intern_sym(SELF_ATOM_SYM_KEY.to_string(), true);
                            ctx.record_self_data_ref_site(
                                self_sym,
                                SELF_ATOM_SYM_KEY.to_string(),
                                *off,
                            );
                            let target_addend = (*off as i64).wrapping_add(imm);
                            ctx.emit_pure(
                                CorePureOp::SymAddr {
                                    sym: self_sym,
                                    addend: target_addend,
                                },
                                vec![],
                            )
                        } else {
                            let base = if is_page { *off & !0xfffu64 } else { *off };
                            let target_addr = (base as i64).wrapping_add(imm) as u64;
                            ctx.emit_pure(CorePureOp::Const(W::W64, target_addr), vec![])
                        };
                        write_reg(ctx, rd, W::W64, val);
                    }
                    Instr::AddSubImm {
                        w,
                        op,
                        rd,
                        rn,
                        imm12,
                        shift12,
                    } => {
                        if frame_plan.sp_adjust_offs.contains(off) {
                            ctx.kill_loc(Arm64Loc::Sp);
                        } else if w == RegWidth::W64
                            && matches!(op, AddSubOp::ADD | AddSubOp::SUB)
                            && rn == Reg::Sp
                            && rd != Reg::Sp
                            && let Some((slot, alloca_off)) = {
                                let imm = (imm12 as i64) << if shift12 { 12 } else { 0 };
                                let signed_imm =
                                    if matches!(op, AddSubOp::SUB) { -imm } else { imm };
                                try_sp_alloca_addr(&frame_plan, *off, signed_imm)
                            }
                        {
                            let val = ctx.emit_pure(
                                CorePureOp::AllocaAddr {
                                    slot,
                                    off: alloca_off,
                                },
                                vec![],
                            );
                            write_reg(ctx, rd, W::W64, val);
                        } else if self.atom_bridge
                            && w == RegWidth::W64
                            && matches!(op, AddSubOp::ADD)
                            && !shift12
                            && rd != Reg::Sp
                            && rd != Reg::Xzr
                            && rn != Reg::Sp
                            && rn != Reg::Xzr
                            && let Some(rel) = reloc_by_off.get(off)
                            && matches!(rel.kind, RelocKind::Generic | RelocKind::PageLoAdd)
                        {
                            let rn_v = read_reg(ctx, rn, W::W64);
                            let sym = ctx.intern_sym(rel.sym_name.clone(), rel.is_local_atom);
                            ctx.record_data_ref_site(
                                sym,
                                rel.sym_name.clone(),
                                *off,
                                rel.addend,
                                rel.addend,
                            );
                            let sym_v = ctx.emit_pure(
                                CorePureOp::SymAddr {
                                    sym,
                                    addend: rel.addend,
                                },
                                vec![],
                            );
                            let mask_v = ctx.emit_pure(CorePureOp::Const(W::W64, 0xfff), vec![]);
                            let lo_v = ctx.emit_pure(
                                CorePureOp::Bin(BinOp::And, W::W64),
                                vec![sym_v, mask_v],
                            );
                            let res = ctx.emit_pure(
                                CorePureOp::Bin(BinOp::Add, W::W64),
                                vec![rn_v, lo_v],
                            );
                            write_reg(ctx, rd, W::W64, res);
                        } else {
                            let iw = reg_width_to_w(w);
                            let lhs = if w == RegWidth::W64
                                && rn == Reg::Sp
                                && rd != Reg::Sp
                                && let Some((slot, alloca_off)) =
                                    try_sp_alloca_base(&frame_plan, *off)
                            {
                                ctx.emit_pure(
                                    CorePureOp::AllocaAddr {
                                        slot,
                                        off: alloca_off,
                                    },
                                    vec![],
                                )
                            } else {
                                read_reg(ctx, rn, iw)
                            };
                            let imm_val = (imm12 as u64) << if shift12 { 12 } else { 0 };
                            let rhs = ctx.emit_pure(CorePureOp::Const(iw, imm_val), vec![]);
                            emit_add_sub(ctx, iw, op, rd, lhs, rhs);
                        }
                    }
                    Instr::AddSubShift {
                        w,
                        op,
                        rd,
                        rn,
                        rm,
                        sh,
                        amt,
                    } => {
                        let iw = reg_width_to_w(w);
                        let lhs = read_reg(ctx, rn, iw);
                        let rhs_raw = read_reg(ctx, rm, iw);
                        let rhs = apply_shift(ctx, iw, rhs_raw, sh, amt);
                        emit_add_sub(ctx, iw, op, rd, lhs, rhs);
                    }
                    Instr::AddSubExt {
                        w,
                        op,
                        set_flags,
                        rd,
                        rn,
                        rm,
                        ext,
                        shift,
                    } => {
                        let iw = reg_width_to_w(w);
                        let lhs = if w == RegWidth::W64
                            && rn == Reg::Sp
                            && rd != Reg::Sp
                            && let Some((slot, alloca_off)) = try_sp_alloca_base(&frame_plan, *off)
                        {
                            ctx.emit_pure(
                                CorePureOp::AllocaAddr {
                                    slot,
                                    off: alloca_off,
                                },
                                vec![],
                            )
                        } else {
                            read_reg(ctx, rn, iw)
                        };
                        let ext_val = extend_reg(ctx, rm, ext, iw);
                        let rhs = apply_shift(ctx, iw, ext_val, ShiftType::LSL, shift);
                        let eff_op = match (
                            matches!(op, AddSubOp::SUB | AddSubOp::SUBS),
                            set_flags || matches!(op, AddSubOp::ADDS | AddSubOp::SUBS),
                        ) {
                            (false, false) => AddSubOp::ADD,
                            (false, true) => AddSubOp::ADDS,
                            (true, false) => AddSubOp::SUB,
                            (true, true) => AddSubOp::SUBS,
                        };
                        emit_add_sub(ctx, iw, eff_op, rd, lhs, rhs);
                    }
                    Instr::AddSubCarry { w, op, rd, rn, rm } => {
                        let iw = reg_width_to_w(w);
                        let lhs = read_reg(ctx, rn, iw);
                        let rhs = read_reg(ctx, rm, iw);
                        let c_in = ctx.read_loc(Arm64Loc::FlagC);
                        let is_sub = matches!(op, AddSubOp::SUB | AddSubOp::SUBS);
                        let sets_flags = matches!(op, AddSubOp::ADDS | AddSubOp::SUBS);
                        if !is_sub {
                            let res = ctx.emit_pure(CorePureOp::Adc(iw), vec![lhs, rhs, c_in]);
                            write_reg(ctx, rd, iw, res);
                            if sets_flags {
                                let c_out =
                                    ctx.emit_pure(CorePureOp::AdcCarry(iw), vec![lhs, rhs, c_in]);
                                let v_out =
                                    ctx.emit_pure(CorePureOp::AdcOvf(iw), vec![lhs, rhs, c_in]);
                                emit_nz_flags(ctx, iw, res);
                                ctx.write_loc(Arm64Loc::FlagC, c_out);
                                ctx.write_loc(Arm64Loc::FlagV, v_out);
                            }
                        } else {
                            // Fixed-polarity `sbb`: ARM `sbcs` inserts one `boolNot` on `C` at L1!
                            let borrow_in = ctx.emit_pure(CorePureOp::BoolNot, vec![c_in]);
                            let res =
                                ctx.emit_pure(CorePureOp::Sbb(iw), vec![lhs, rhs, borrow_in]);
                            write_reg(ctx, rd, iw, res);
                            if sets_flags {
                                let borrow_out = ctx.emit_pure(
                                    CorePureOp::SbbBorrow(iw),
                                    vec![lhs, rhs, borrow_in],
                                );
                                let c_out = ctx.emit_pure(CorePureOp::BoolNot, vec![borrow_out]);
                                let v_out = ctx.emit_pure(
                                    CorePureOp::SbbOvf(iw),
                                    vec![lhs, rhs, borrow_in],
                                );
                                emit_nz_flags(ctx, iw, res);
                                ctx.write_loc(Arm64Loc::FlagC, c_out);
                                ctx.write_loc(Arm64Loc::FlagV, v_out);
                            }
                        }
                    }
                    Instr::LogicalImm { w, op, rd, rn, mask } => {
                        let iw = reg_width_to_w(w);
                        let lhs = read_reg(ctx, rn, iw);
                        let rhs = ctx.emit_pure(CorePureOp::Const(iw, mask), vec![]);
                        emit_logical(ctx, iw, op, rd, lhs, rhs);
                    }
                    Instr::LogicalShift {
                        w,
                        op,
                        rd,
                        rn,
                        rm,
                        sh,
                        amt,
                    } => {
                        let iw = reg_width_to_w(w);
                        let lhs = read_reg(ctx, rn, iw);
                        let rhs_raw = read_reg(ctx, rm, iw);
                        let rhs = apply_shift(ctx, iw, rhs_raw, sh, amt);
                        emit_logical(ctx, iw, op, rd, lhs, rhs);
                    }
                    Instr::MoveWide {
                        w,
                        op,
                        rd,
                        imm16,
                        hw,
                    } => {
                        let iw = reg_width_to_w(w);
                        let shift = hw as u32;
                        let val = match op {
                            MoveWideOp::MOVZ => {
                                let c = (imm16 as u64) << shift;
                                ctx.emit_pure(CorePureOp::Const(iw, c), vec![])
                            }
                            MoveWideOp::MOVN => {
                                let c = !((imm16 as u64) << shift);
                                ctx.emit_pure(CorePureOp::Const(iw, c), vec![])
                            }
                            MoveWideOp::MOVK => {
                                let base = read_reg(ctx, rd, iw);
                                let piece =
                                    ctx.emit_pure(CorePureOp::Const(iw, imm16 as u64), vec![]);
                                ctx.emit_pure(
                                    CorePureOp::InsertBits {
                                        w: iw,
                                        lo: shift,
                                        width: 16,
                                    },
                                    vec![base, piece],
                                )
                            }
                        };
                        write_reg(ctx, rd, iw, val);
                    }
                    Instr::Bitfield {
                        w,
                        op,
                        rd,
                        rn,
                        immr,
                        imms,
                    } => {
                        let iw = reg_width_to_w(w);
                        let bits = iw.bits();
                        let r = (immr as u32) % bits;
                        let s = (imms as u32) % bits;
                        let res = match op {
                            BitfieldOp::UBFM => {
                                let src = read_reg(ctx, rn, iw);
                                if s + 1 == bits {
                                    let c = ctx.emit_pure(CorePureOp::Const(iw, r as u64), vec![]);
                                    ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, iw), vec![src, c])
                                } else if r > s && s + 1 == r {
                                    let c = ctx.emit_pure(
                                        CorePureOp::Const(iw, (bits - r) as u64),
                                        vec![],
                                    );
                                    ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, iw), vec![src, c])
                                } else if s >= r {
                                    let width = s - r + 1;
                                    let shifted = if r == 0 {
                                        src
                                    } else {
                                        let c = ctx.emit_pure(CorePureOp::Const(iw, r as u64), vec![]);
                                        ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, iw), vec![src, c])
                                    };
                                    let mask_val = (1u64 << width) - 1;
                                    let m = ctx.emit_pure(CorePureOp::Const(iw, mask_val), vec![]);
                                    ctx.emit_pure(CorePureOp::Bin(BinOp::And, iw), vec![shifted, m])
                                } else {
                                    let width = s + 1;
                                    let mask_val = (1u64 << width) - 1;
                                    let m = ctx.emit_pure(CorePureOp::Const(iw, mask_val), vec![]);
                                    let masked =
                                        ctx.emit_pure(CorePureOp::Bin(BinOp::And, iw), vec![src, m]);
                                    let lsh = ctx.emit_pure(
                                        CorePureOp::Const(iw, (bits - r) as u64),
                                        vec![],
                                    );
                                    ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, iw), vec![masked, lsh])
                                }
                            }
                            BitfieldOp::SBFM => {
                                let src = read_reg(ctx, rn, iw);
                                if s + 1 == bits {
                                    let c = ctx.emit_pure(CorePureOp::Const(iw, r as u64), vec![]);
                                    ctx.emit_pure(CorePureOp::Bin(BinOp::AShr, iw), vec![src, c])
                                } else {
                                    let shl_amt = bits - 1 - s;
                                    let ashr_amt = if s >= r {
                                        bits - (s - r + 1)
                                    } else {
                                        r - s - 1
                                    };
                                    let c1 = ctx.emit_pure(
                                        CorePureOp::Const(iw, shl_amt as u64),
                                        vec![],
                                    );
                                    let lshifted =
                                        ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, iw), vec![src, c1]);
                                    let c2 = ctx.emit_pure(
                                        CorePureOp::Const(iw, ashr_amt as u64),
                                        vec![],
                                    );
                                    ctx.emit_pure(
                                        CorePureOp::Bin(BinOp::AShr, iw),
                                        vec![lshifted, c2],
                                    )
                                }
                            }
                            BitfieldOp::BFM => {
                                // Match `aluBfmOps`: read destination `rd` before source `rn`.
                                let base = read_reg(ctx, rd, iw);
                                let src = read_reg(ctx, rn, iw);
                                if s >= r {
                                    let width = s - r + 1;
                                    let extracted = if r == 0 {
                                        src
                                    } else {
                                        let c = ctx.emit_pure(CorePureOp::Const(iw, r as u64), vec![]);
                                        ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, iw), vec![src, c])
                                    };
                                    ctx.emit_pure(
                                        CorePureOp::InsertBits {
                                            w: iw,
                                            lo: 0,
                                            width,
                                        },
                                        vec![base, extracted],
                                    )
                                } else {
                                    ctx.emit_pure(
                                        CorePureOp::InsertBits {
                                            w: iw,
                                            lo: bits - r,
                                            width: s + 1,
                                        },
                                        vec![base, src],
                                    )
                                }
                            }
                        };
                        write_reg(ctx, rd, iw, res);
                    }
                    Instr::CondSelect {
                        w,
                        op,
                        rd,
                        rn,
                        rm,
                        cond,
                    } => {
                        let iw = reg_width_to_w(w);
                        let c = eval_cond(ctx, cond, self.atom_bridge);
                        let t_val = read_reg(ctx, rn, iw);
                        let mut f_val = read_reg(ctx, rm, iw);
                        match op {
                            CondSelectOp::CSEL => {}
                            CondSelectOp::CSINC => {
                                let one = ctx.emit_pure(CorePureOp::Const(iw, 1), vec![]);
                                f_val =
                                    ctx.emit_pure(CorePureOp::Bin(BinOp::Add, iw), vec![f_val, one]);
                            }
                            CondSelectOp::CSINV => {
                                f_val = ctx.emit_pure(CorePureOp::Un(UnOp::Not, iw), vec![f_val]);
                            }
                            CondSelectOp::CSNEG => {
                                f_val = ctx.emit_pure(CorePureOp::Un(UnOp::Neg, iw), vec![f_val]);
                            }
                        }
                        let sel = ctx.emit_pure(
                            CorePureOp::Select(Ty::Int(iw)),
                            vec![c, t_val, f_val],
                        );
                        write_reg(ctx, rd, iw, sel);
                    }
                    Instr::CondCompareImm {
                        w,
                        is_sub,
                        rn,
                        imm5,
                        nzcv,
                        cond,
                    } => {
                        let iw = reg_width_to_w(w);
                        let c = eval_cond(ctx, cond, self.atom_bridge);
                        let lhs = read_reg(ctx, rn, iw);
                        let rhs = ctx.emit_pure(CorePureOp::Const(iw, imm5 as u64), vec![]);
                        emit_cond_compare(ctx, iw, is_sub, c, lhs, rhs, nzcv);
                    }
                    Instr::CondCompareReg {
                        w,
                        is_sub,
                        rn,
                        rm,
                        nzcv,
                        cond,
                    } => {
                        let iw = reg_width_to_w(w);
                        let c = eval_cond(ctx, cond, self.atom_bridge);
                        let lhs = read_reg(ctx, rn, iw);
                        let rhs = read_reg(ctx, rm, iw);
                        emit_cond_compare(ctx, iw, is_sub, c, lhs, rhs, nzcv);
                    }
                    Instr::Extr {
                        w,
                        rd,
                        rn,
                        rm,
                        lsb,
                    } => {
                        let iw = reg_width_to_w(w);
                        let bits = iw.bits();
                        let k = (lsb as u32) % bits;
                        let res = if k == 0 {
                            let m = read_reg(ctx, rm, iw);
                            let c0 = ctx.emit_pure(CorePureOp::Const(iw, 0), vec![]);
                            ctx.emit_pure(CorePureOp::Bin(BinOp::RotR, iw), vec![m, c0])
                        } else if rn == rm {
                            let n = read_reg(ctx, rn, iw);
                            let sh = ctx.emit_pure(CorePureOp::Const(iw, k as u64), vec![]);
                            ctx.emit_pure(CorePureOp::Bin(BinOp::RotR, iw), vec![n, sh])
                        } else {
                            let n = read_reg(ctx, rn, iw);
                            let m = read_reg(ctx, rm, iw);
                            let sh_r = ctx.emit_pure(CorePureOp::Const(iw, k as u64), vec![]);
                            let lo =
                                ctx.emit_pure(CorePureOp::Bin(BinOp::LShr, iw), vec![m, sh_r]);
                            let sh_l =
                                ctx.emit_pure(CorePureOp::Const(iw, (bits - k) as u64), vec![]);
                            let hi =
                                ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, iw), vec![n, sh_l]);
                            ctx.emit_pure(CorePureOp::Bin(BinOp::Or, iw), vec![lo, hi])
                        };
                        write_reg(ctx, rd, iw, res);
                    }
                    Instr::LdrSimd { sz, vt, addr } => {
                        if let Some(&(loc, is_post)) = frame_plan.epilogue_d64_ldr_offs.get(off) {
                            ctx.kill_loc(loc);
                            if is_post {
                                ctx.kill_loc(Arm64Loc::Sp);
                            }
                        } else {
                            let (eff_addr, post_wb) = if self.atom_bridge
                                && let AddrMode::Offset(rn, _) = addr
                                && rn != Reg::Sp
                                && rn != Reg::Xzr
                                && let Some(rel) = reloc_by_off.get(off)
                                && matches!(rel.kind, RelocKind::Generic | RelocKind::PageLoMem)
                            {
                                (emit_atom_bridge_lo12_ea(ctx, *off, rn, rel), None)
                            } else {
                                compute_addr_in_frame(
                                    ctx,
                                    &frame_plan,
                                    *off,
                                    addr,
                                    simd_mem_size_bytes(sz) as i64,
                                )
                            };
                            let v = emit_simd_load_val(ctx, sz, eff_addr);
                            ctx.write_loc(Arm64Loc::V(vt), v);
                            apply_post_wb(ctx, post_wb);
                        }
                    }
                    Instr::StrSimd { sz, vt, addr } => {
                        if let Some(&is_pre) = frame_plan.prologue_d64_str_offs.get(off) {
                            if is_pre {
                                ctx.kill_loc(Arm64Loc::Sp);
                            }
                        } else {
                            let (eff_addr, post_wb) = if self.atom_bridge
                                && let AddrMode::Offset(rn, _) = addr
                                && rn != Reg::Sp
                                && rn != Reg::Xzr
                                && let Some(rel) = reloc_by_off.get(off)
                                && matches!(rel.kind, RelocKind::Generic | RelocKind::PageLoMem)
                            {
                                (emit_atom_bridge_lo12_ea(ctx, *off, rn, rel), None)
                            } else {
                                compute_addr_in_frame(
                                    ctx,
                                    &frame_plan,
                                    *off,
                                    addr,
                                    simd_mem_size_bytes(sz) as i64,
                                )
                            };
                            let v = ctx.read_loc(Arm64Loc::V(vt));
                            emit_simd_store_val(ctx, sz, eff_addr, v);
                            apply_post_wb(ctx, post_wb);
                        }
                    }
                    Instr::LdpSimd { sz, vt1, vt2, addr } => {
                        if let Some(&(l1, l2, is_post)) = frame_plan.epilogue_d64_ldp_offs.get(off) {
                            ctx.kill_loc(l1);
                            ctx.kill_loc(l2);
                            if is_post {
                                ctx.kill_loc(Arm64Loc::Sp);
                            }
                        } else {
                            let (eff_addr, post_wb) = compute_addr_in_frame(
                                ctx,
                                &frame_plan,
                                *off,
                                addr,
                                (simd_mem_size_bytes(sz) * 2) as i64,
                            );
                            let v1 = emit_simd_load_val(ctx, sz, eff_addr);
                            let off_v = ctx.emit_pure(
                                CorePureOp::Const(W::W64, simd_mem_size_bytes(sz)),
                                vec![],
                            );
                            let addr2 = ctx.emit_pure(
                                CorePureOp::Bin(BinOp::Add, W::W64),
                                vec![eff_addr, off_v],
                            );
                            let v2 = emit_simd_load_val(ctx, sz, addr2);
                            ctx.write_loc(Arm64Loc::V(vt1), v1);
                            ctx.write_loc(Arm64Loc::V(vt2), v2);
                            apply_post_wb(ctx, post_wb);
                        }
                    }
                    Instr::StpSimd { sz, vt1, vt2, addr } => {
                        if let Some(&is_pre) = frame_plan.prologue_d64_stp_offs.get(off) {
                            if is_pre {
                                ctx.kill_loc(Arm64Loc::Sp);
                            }
                        } else {
                            let (eff_addr, post_wb) = compute_addr_in_frame(
                                ctx,
                                &frame_plan,
                                *off,
                                addr,
                                (simd_mem_size_bytes(sz) * 2) as i64,
                            );
                            let v1 = ctx.read_loc(Arm64Loc::V(vt1));
                            let v2 = ctx.read_loc(Arm64Loc::V(vt2));
                            emit_simd_store_val(ctx, sz, eff_addr, v1);
                            let off_v = ctx.emit_pure(
                                CorePureOp::Const(W::W64, simd_mem_size_bytes(sz)),
                                vec![],
                            );
                            let addr2 = ctx.emit_pure(
                                CorePureOp::Bin(BinOp::Add, W::W64),
                                vec![eff_addr, off_v],
                            );
                            emit_simd_store_val(ctx, sz, addr2, v2);
                            apply_post_wb(ctx, post_wb);
                        }
                    }
                    Instr::FmovGprVec {
                        sf,
                        ftype,
                        rmode,
                        opcode,
                        rn,
                        rd,
                    } => {
                        if let Some((spec, reads, writes)) =
                            fmov_gpr_vec_spec(sf, ftype, rmode, opcode, rn, rd)
                        {
                            emit_dynamic_raw_island(ctx, spec, &reads, &writes);
                        } else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        }
                    }
                    Instr::SimdImmShift {
                        q,
                        op,
                        immh,
                        immb,
                        opcode,
                        rn,
                        rd,
                    } => {
                        if immh == 0 {
                            if let Some(val) = decode_simd_mod_imm_const(q, op, immb, opcode, rn) {
                                let v = ctx.emit_pure(CorePureOp::Const128(val), vec![]);
                                ctx.write_loc(Arm64Loc::V(rd), v);
                            } else if let Some((spec, reads, writes)) =
                                simd_mod_imm_rmw_spec(q, op, immb, opcode, rn, rd)
                            {
                                emit_dynamic_raw_island(ctx, spec, &reads, &writes);
                            } else {
                                bail!(
                                    "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                    instr
                                );
                            }
                        } else if let Some((spec, reads, writes)) =
                            simd_imm_shift_spec(q, op, immh, immb, opcode, rn, rd)
                        {
                            emit_dynamic_raw_island(ctx, spec, &reads, &writes);
                        } else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        }
                    }
                    Instr::SimdThreeSame {
                        q,
                        u,
                        size,
                        rm,
                        opcode,
                        rn,
                        rd,
                    } => {
                        if !self.atom_bridge && !u && size == 2 && opcode == 3 && rn == rm {
                            let src = ctx.read_loc(Arm64Loc::V(rn));
                            let res = if q {
                                src
                            } else {
                                let zero = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                                ctx.emit_pure(
                                    CorePureOp::InsertLane128 { lo: 0, width: 64 },
                                    vec![zero, src],
                                )
                            };
                            ctx.write_loc(Arm64Loc::V(rd), res);
                        } else if !self.atom_bridge && u && size == 0 && opcode == 3 && rn == rm {
                            let zero = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                            ctx.write_loc(Arm64Loc::V(rd), zero);
                        } else if let Some((spec, reads, writes)) =
                            simd_three_same_spec(q, u, size, rm, opcode, rn, rd)
                        {
                            emit_dynamic_raw_island(ctx, spec, &reads, &writes);
                        } else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        }
                    }
                    Instr::SimdTwoRegMisc {
                        q,
                        u,
                        size,
                        opcode,
                        rn,
                        rd,
                    } => {
                        if let Some((spec, reads, writes)) =
                            simd_two_reg_misc_spec(q, u, size, opcode, rn, rd)
                        {
                            emit_dynamic_raw_island(ctx, spec, &reads, &writes);
                        } else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        }
                    }
                    Instr::SimdAcrossLanes {
                        q,
                        u,
                        size,
                        opcode,
                        rn,
                        rd,
                    } => {
                        if let Some((spec, reads, writes)) =
                            simd_across_lanes_spec(q, u, size, opcode, rn, rd)
                        {
                            emit_dynamic_raw_island(ctx, spec, &reads, &writes);
                        } else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        }
                    }
                    Instr::SimdPermute {
                        q,
                        size,
                        rm,
                        opcode,
                        rn,
                        rd,
                    } => {
                        if let Some((spec, reads, writes)) =
                            simd_permute_spec(q, size, rm, opcode, rn, rd)
                        {
                            emit_dynamic_raw_island(ctx, spec, &reads, &writes);
                        } else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        }
                    }
                    Instr::SimdExt {
                        q,
                        rm,
                        imm4,
                        rn,
                        rd,
                    } => {
                        if let Some((spec, reads, writes)) = simd_ext_spec(q, rm, imm4, rn, rd) {
                            emit_dynamic_raw_island(ctx, spec, &reads, &writes);
                        } else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        }
                    }
                    Instr::SimdAddpScalar { rn, rd } => {
                        let (spec, reads, writes) = simd_addp_scalar_spec(rn, rd);
                        emit_dynamic_raw_island(ctx, spec, &reads, &writes);
                    }
                    Instr::SimdTbl {
                        q,
                        rm,
                        len,
                        is_tbx,
                        rn,
                        rd,
                    } => {
                        let (spec, reads, writes) = simd_tbl_spec(q, rm, len, is_tbx, rn, rd);
                        emit_dynamic_raw_island(ctx, spec, &reads, &writes);
                    }
                    Instr::SimdDupScalar { imm5, rn, rd } => {
                        if let Some((spec, reads, writes)) = simd_dup_scalar_spec(imm5, rn, rd) {
                            emit_dynamic_raw_island(ctx, spec, &reads, &writes);
                        } else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        }
                    }
                    Instr::SimdThreeDiff {
                        q,
                        u,
                        size,
                        rm,
                        opcode,
                        rn,
                        rd,
                    } => {
                        if let Some((spec, reads, writes)) =
                            simd_three_diff_spec(q, u, size, rm, opcode, rn, rd)
                        {
                            emit_dynamic_raw_island(ctx, spec, &reads, &writes);
                        } else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        }
                    }
                    Instr::SimdLd1r {
                        q,
                        size,
                        rn,
                        post_idx,
                        rm,
                        vt,
                    } => {
                        let Reg::Gpr(rn_idx) = rn else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        };
                        let (mw, bytes) = match size & 3 {
                            0 => (MemW::W8, 1u64),
                            1 => (MemW::W16, 2u64),
                            2 => (MemW::W32, 4u64),
                            _ => (MemW::W64, 8u64),
                        };
                        let ea_var = ctx.read_loc(Arm64Loc::X(rn_idx));
                        let raw = ctx.emit_op(
                            vec![mw.val_ty()],
                            Op::Load {
                                w: mw,
                                addr: ea_var,
                            },
                        )[0];
                        let spec = simd_replicate_spec(q, size);
                        let id = spec.id;
                        ctx.register_raw_op(spec);
                        let vec_val = ctx.emit_op(vec![Ty::V128], Op::IsaRaw { id, args: vec![raw] })[0];
                        ctx.write_loc(Arm64Loc::V(vt), vec_val);
                        if post_idx {
                            emit_simd_post_idx(ctx, rn_idx, ea_var, rm, bytes);
                        }
                    }
                    Instr::SimdLdSt1Single {
                        is_load,
                        q,
                        post_idx,
                        rm,
                        opcode,
                        s_bit,
                        size,
                        rn,
                        vt,
                    } => {
                        let Reg::Gpr(rn_idx) = rn else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        };
                        let Some((mw, w, idx, bytes)) =
                            decode_simd_ldst1_single(q, opcode, s_bit, size)
                        else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        };
                        let ea_var = ctx.read_loc(Arm64Loc::X(rn_idx));
                        if is_load {
                            let old_vt = ctx.read_loc(Arm64Loc::V(vt));
                            let raw = ctx.emit_op(
                                vec![mw.val_ty()],
                                Op::Load {
                                    w: mw,
                                    addr: ea_var,
                                },
                            )[0];
                            let spec = simd_lane_insert_spec(w, idx);
                            let id = spec.id;
                            ctx.register_raw_op(spec);
                            let new_vt = ctx.emit_op(
                                vec![Ty::V128],
                                Op::IsaRaw {
                                    id,
                                    args: vec![old_vt, raw],
                                },
                            )[0];
                            ctx.write_loc(Arm64Loc::V(vt), new_vt);
                        } else {
                            let vt_val = ctx.read_loc(Arm64Loc::V(vt));
                            let spec = simd_lane_extract_spec(w, idx);
                            let id = spec.id;
                            ctx.register_raw_op(spec);
                            let lane = ctx.emit_op(
                                vec![Ty::Int(w)],
                                Op::IsaRaw {
                                    id,
                                    args: vec![vt_val],
                                },
                            )[0];
                            ctx.emit_op(
                                vec![],
                                Op::Store {
                                    w: mw,
                                    addr: ea_var,
                                    val: lane,
                                },
                            );
                        }
                        if post_idx {
                            emit_simd_post_idx(ctx, rn_idx, ea_var, rm, bytes);
                        }
                    }
                    Instr::St1SinglePost {
                        q,
                        rm,
                        opcode,
                        s_bit,
                        size,
                        rn,
                        vt,
                    } => {
                        let Reg::Gpr(rn_idx) = rn else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        };
                        let Some((mw, w, idx, bytes)) =
                            decode_simd_ldst1_single(q, opcode, s_bit, size)
                        else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        };
                        let ea_var = ctx.read_loc(Arm64Loc::X(rn_idx));
                        let vt_val = ctx.read_loc(Arm64Loc::V(vt));
                        let spec = simd_lane_extract_spec(w, idx);
                        let id = spec.id;
                        ctx.register_raw_op(spec);
                        let lane = ctx.emit_op(
                            vec![Ty::Int(w)],
                            Op::IsaRaw {
                                id,
                                args: vec![vt_val],
                            },
                        )[0];
                        ctx.emit_op(
                            vec![],
                            Op::Store {
                                w: mw,
                                addr: ea_var,
                                val: lane,
                            },
                        );
                        emit_simd_post_idx(ctx, rn_idx, ea_var, rm, bytes);
                    }
                    Instr::SimdLdSt1Multi {
                        is_load,
                        q,
                        nregs,
                        rn,
                        post_idx,
                        rm,
                        vt,
                        ..
                    } => {
                        let Reg::Gpr(rn_idx) = rn else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        };
                        if !(1..=4).contains(&nregs) {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        }
                        let (sz, step) = if q {
                            (SimdMemSize::Q128, 16u64)
                        } else {
                            (SimdMemSize::D64, 8u64)
                        };
                        let ea_var = ctx.read_loc(Arm64Loc::X(rn_idx));
                        if is_load {
                            for i in 0..nregs {
                                let addr = emit_simd_struct_addr(ctx, ea_var, (i as u64) * step);
                                let val = emit_simd_load_val(ctx, sz, addr);
                                ctx.write_loc(Arm64Loc::V((vt + i as u8) & 31), val);
                            }
                        } else {
                            let vals: Vec<VarId> = (0..nregs)
                                .map(|i| ctx.read_loc(Arm64Loc::V((vt + i as u8) & 31)))
                                .collect();
                            for (i, &val) in vals.iter().enumerate() {
                                let addr = emit_simd_struct_addr(ctx, ea_var, (i as u64) * step);
                                emit_simd_store_val(ctx, sz, addr, val);
                            }
                        }
                        if post_idx {
                            emit_simd_post_idx(ctx, rn_idx, ea_var, rm, (nregs as u64) * step);
                        }
                    }
                    Instr::SimdLdStMulti {
                        is_load,
                        q,
                        size,
                        selem,
                        rn,
                        post_idx,
                        rm,
                        vt,
                    } => {
                        let Reg::Gpr(rn_idx) = rn else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        };
                        if (size == 3 && !q) || !(2..=4).contains(&selem) {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        }
                        let (sz, step) = if q {
                            (SimdMemSize::Q128, 16u64)
                        } else {
                            (SimdMemSize::D64, 8u64)
                        };
                        let ea_var = ctx.read_loc(Arm64Loc::X(rn_idx));
                        if is_load {
                            let mut chunks = Vec::with_capacity(selem);
                            for i in 0..selem {
                                let addr = emit_simd_struct_addr(ctx, ea_var, (i as u64) * step);
                                chunks.push(emit_simd_load_val(ctx, sz, addr));
                            }
                            for r in 0..selem {
                                let spec =
                                    simd_deinterleave_spec(q, size, selem as u8, r as u8);
                                let id = spec.id;
                                ctx.register_raw_op(spec);
                                let v = ctx.emit_op(
                                    vec![Ty::V128],
                                    Op::IsaRaw {
                                        id,
                                        args: chunks.clone(),
                                    },
                                )[0];
                                ctx.write_loc(Arm64Loc::V((vt + r as u8) & 31), v);
                            }
                        } else {
                            let regs: Vec<VarId> = (0..selem)
                                .map(|r| ctx.read_loc(Arm64Loc::V((vt + r as u8) & 31)))
                                .collect();
                            let mut chunks = Vec::with_capacity(selem);
                            for c in 0..selem {
                                let spec =
                                    simd_interleave_spec(q, size, selem as u8, c as u8);
                                let id = spec.id;
                                ctx.register_raw_op(spec);
                                chunks.push(
                                    ctx.emit_op(
                                        vec![Ty::V128],
                                        Op::IsaRaw {
                                            id,
                                            args: regs.clone(),
                                        },
                                    )[0],
                                );
                            }
                            for (c, &chunk) in chunks.iter().enumerate() {
                                let addr = emit_simd_struct_addr(ctx, ea_var, (c as u64) * step);
                                emit_simd_store_val(ctx, sz, addr, chunk);
                            }
                        }
                        if post_idx {
                            emit_simd_post_idx(ctx, rn_idx, ea_var, rm, (selem as u64) * step);
                        }
                    }
                    Instr::SimdInsDup {
                        q,
                        op,
                        imm5,
                        imm4,
                        rn,
                        rd,
                    } => {
                        if q && op && decode_simd_ins_elem_zero(imm5, imm4).is_some() {
                            let (lo, width) = decode_simd_ins_elem_zero(imm5, imm4).unwrap();
                            let dst_v = ctx.read_loc(Arm64Loc::V(rd));
                            let src_v = ctx.read_loc(Arm64Loc::V(rn));
                            let res = ctx.emit_pure(
                                CorePureOp::InsertLane128 { lo, width },
                                vec![dst_v, src_v],
                            );
                            ctx.write_loc(Arm64Loc::V(rd), res);
                        } else if let Some((esize, dst_idx)) = simd_ins_dup_lane_info(imm5) {
                            if !op && imm4 == 1 && !(esize == 64 && !q) && rn == 31 {
                                let zero = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                                ctx.write_loc(Arm64Loc::V(rd), zero);
                            } else if q && !op && imm4 == 3 && rn == 31 {
                                let dst_v = ctx.read_loc(Arm64Loc::V(rd));
                                let zero = ctx.emit_pure(CorePureOp::Const128(0), vec![]);
                                let res = ctx.emit_pure(
                                    CorePureOp::InsertLane128 {
                                        lo: dst_idx * esize,
                                        width: esize,
                                    },
                                    vec![dst_v, zero],
                                );
                                ctx.write_loc(Arm64Loc::V(rd), res);
                            } else if (!op
                                && imm4 == 7
                                && ((q && esize == 64) || (!q && esize < 64))
                                && rd == 31)
                                || (!op
                                    && imm4 == 5
                                    && ((q && esize < 64) || (!q && esize < 32))
                                    && rd == 31)
                            {
                                // UMOV/SMOV targeting XZR is a pure no-op.
                            } else if let Some((spec, reads, writes)) =
                                simd_ins_dup_spec(q, op, imm5, imm4, rn, rd)
                            {
                                emit_dynamic_raw_island(ctx, spec, &reads, &writes);
                            } else {
                                bail!(
                                    "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                    instr
                                );
                            }
                        } else {
                            bail!(
                                "Arm64Frontend V4 lowering unsupported leaf instruction: {:?}",
                                instr
                            );
                        }
                    }
                    Instr::DataProc1 { w, op, rd, rn } => {
                        let iw = reg_width_to_w(w);
                        let v = read_reg(ctx, rn, iw);
                        let res = match op {
                            DataProc1Op::RBIT => {
                                ctx.emit_pure(CorePureOp::Un(UnOp::Rbit, iw), vec![v])
                            }
                            DataProc1Op::CLZ => {
                                ctx.emit_pure(CorePureOp::Un(UnOp::Clz, iw), vec![v])
                            }
                            DataProc1Op::CLS => {
                                // Exact `CountLeadingSignBits(v) = clz(v ^ (v ashr 1)) - 1`.
                                let one = ctx.emit_pure(CorePureOp::Const(iw, 1), vec![]);
                                let ashr1 =
                                    ctx.emit_pure(CorePureOp::Bin(BinOp::AShr, iw), vec![v, one]);
                                let xored =
                                    ctx.emit_pure(CorePureOp::Bin(BinOp::Xor, iw), vec![v, ashr1]);
                                let lz = ctx.emit_pure(CorePureOp::Un(UnOp::Clz, iw), vec![xored]);
                                ctx.emit_pure(CorePureOp::Bin(BinOp::Sub, iw), vec![lz, one])
                            }
                            DataProc1Op::REV => {
                                ctx.emit_pure(CorePureOp::Un(UnOp::Bswap, iw), vec![v])
                            }
                            DataProc1Op::REV32 => match iw {
                                W::W32 => ctx.emit_pure(CorePureOp::Un(UnOp::Bswap, W::W32), vec![v]),
                                W::W64 => {
                                    // Byte-swap each 32-bit lane independently without swapping halves.
                                    let lo32 = ctx.emit_pure(
                                        CorePureOp::Trunc {
                                            src: W::W64,
                                            dst: W::W32,
                                        },
                                        vec![v],
                                    );
                                    let lo_sw =
                                        ctx.emit_pure(CorePureOp::Un(UnOp::Bswap, W::W32), vec![lo32]);
                                    let c32 = ctx.emit_pure(CorePureOp::Const(W::W64, 32), vec![]);
                                    let hi64 = ctx.emit_pure(
                                        CorePureOp::Bin(BinOp::LShr, W::W64),
                                        vec![v, c32],
                                    );
                                    let hi32 = ctx.emit_pure(
                                        CorePureOp::Trunc {
                                            src: W::W64,
                                            dst: W::W32,
                                        },
                                        vec![hi64],
                                    );
                                    let hi_sw =
                                        ctx.emit_pure(CorePureOp::Un(UnOp::Bswap, W::W32), vec![hi32]);
                                    let lo_ext = ctx.emit_pure(
                                        CorePureOp::Zext {
                                            src: W::W32,
                                            dst: W::W64,
                                        },
                                        vec![lo_sw],
                                    );
                                    let hi_ext = ctx.emit_pure(
                                        CorePureOp::Zext {
                                            src: W::W32,
                                            dst: W::W64,
                                        },
                                        vec![hi_sw],
                                    );
                                    ctx.emit_pure(
                                        CorePureOp::InsertBits {
                                            w: W::W64,
                                            lo: 32,
                                            width: 32,
                                        },
                                        vec![lo_ext, hi_ext],
                                    )
                                }
                                _ => bail!("unsupported REV32 width {:?}", iw),
                            },
                            DataProc1Op::REV16 => {
                                // Byte-swap each 16-bit halfword independently:
                                // `((v & 0x00ff_00ff...) << 8) | ((v >> 8) & 0x00ff_00ff...)`.
                                let mask_val: u64 = match iw {
                                    W::W32 => 0x00ff_00ff,
                                    W::W64 => 0x00ff_00ff_00ff_00ff,
                                    _ => bail!("unsupported REV16 width {:?}", iw),
                                };
                                let mask = ctx.emit_pure(CorePureOp::Const(iw, mask_val), vec![]);
                                let eight = ctx.emit_pure(CorePureOp::Const(iw, 8), vec![]);
                                let lo_bytes =
                                    ctx.emit_pure(CorePureOp::Bin(BinOp::And, iw), vec![v, mask]);
                                let lo_shl = ctx.emit_pure(
                                    CorePureOp::Bin(BinOp::Shl, iw),
                                    vec![lo_bytes, eight],
                                );
                                let hi_shr = ctx.emit_pure(
                                    CorePureOp::Bin(BinOp::LShr, iw),
                                    vec![v, eight],
                                );
                                let hi_bytes = ctx.emit_pure(
                                    CorePureOp::Bin(BinOp::And, iw),
                                    vec![hi_shr, mask],
                                );
                                ctx.emit_pure(
                                    CorePureOp::Bin(BinOp::Or, iw),
                                    vec![lo_shl, hi_bytes],
                                )
                            }
                        };
                        write_reg(ctx, rd, iw, res);
                    }
                    Instr::DataProc2 { w, op, rd, rn, rm } => {
                        let iw = reg_width_to_w(w);
                        let lhs = read_reg(ctx, rn, iw);
                        let rhs = read_reg(ctx, rm, iw);
                        let bop = match op {
                            DataProc2Op::UDIV => BinOp::UDiv,
                            DataProc2Op::SDIV => BinOp::SDiv,
                            DataProc2Op::LSLV => BinOp::Shl,
                            DataProc2Op::LSRV => BinOp::LShr,
                            DataProc2Op::ASRV => BinOp::AShr,
                            DataProc2Op::RORV => BinOp::RotR,
                        };
                        let res = ctx.emit_pure(CorePureOp::Bin(bop, iw), vec![lhs, rhs]);
                        write_reg(ctx, rd, iw, res);
                    }
                    Instr::DataProc3 {
                        w,
                        op,
                        rd,
                        rn,
                        rm,
                        ra,
                    } => {
                        let (dst_w, res) = match op {
                            DataProc3Op::MADD | DataProc3Op::MSUB => {
                                let iw = reg_width_to_w(w);
                                let n = read_reg(ctx, rn, iw);
                                let m = read_reg(ctx, rm, iw);
                                let a = read_reg(ctx, ra, iw);
                                let prod =
                                    ctx.emit_pure(CorePureOp::Bin(BinOp::Mul, iw), vec![n, m]);
                                let bop = if matches!(op, DataProc3Op::MSUB) {
                                    BinOp::Sub
                                } else {
                                    BinOp::Add
                                };
                                let r = ctx.emit_pure(CorePureOp::Bin(bop, iw), vec![a, prod]);
                                (iw, r)
                            }
                            DataProc3Op::SMADDL
                            | DataProc3Op::SMSUBL
                            | DataProc3Op::UMADDL
                            | DataProc3Op::UMSUBL => {
                                let signed =
                                    matches!(op, DataProc3Op::SMADDL | DataProc3Op::SMSUBL);
                                let is_sub =
                                    matches!(op, DataProc3Op::SMSUBL | DataProc3Op::UMSUBL);
                                let n32 = read_reg(ctx, rn, W::W32);
                                let m32 = read_reg(ctx, rm, W::W32);
                                let ext_op = if signed {
                                    CorePureOp::Sext {
                                        src: W::W32,
                                        dst: W::W64,
                                    }
                                } else {
                                    CorePureOp::Zext {
                                        src: W::W32,
                                        dst: W::W64,
                                    }
                                };
                                let n64 = ctx.emit_pure(ext_op.clone(), vec![n32]);
                                let m64 = ctx.emit_pure(ext_op, vec![m32]);
                                let a64 = read_reg(ctx, ra, W::W64);
                                let prod = ctx.emit_pure(
                                    CorePureOp::Bin(BinOp::Mul, W::W64),
                                    vec![n64, m64],
                                );
                                let bop = if is_sub { BinOp::Sub } else { BinOp::Add };
                                let r =
                                    ctx.emit_pure(CorePureOp::Bin(bop, W::W64), vec![a64, prod]);
                                (W::W64, r)
                            }
                            DataProc3Op::SMULH | DataProc3Op::UMULH => {
                                let n64 = read_reg(ctx, rn, W::W64);
                                let m64 = read_reg(ctx, rm, W::W64);
                                let bop = if matches!(op, DataProc3Op::SMULH) {
                                    BinOp::MulhS
                                } else {
                                    BinOp::MulhU
                                };
                                let r = ctx.emit_pure(CorePureOp::Bin(bop, W::W64), vec![n64, m64]);
                                (W::W64, r)
                            }
                        };
                        write_reg(ctx, rd, dst_w, res);
                    }
                    Instr::Ldr {
                        rw,
                        mw,
                        signed,
                        rt,
                        addr,
                    } => {
                        if let Some(&(loc, is_post)) = frame_plan.epilogue_ldr_offs.get(off) {
                            ctx.kill_loc(loc);
                            if is_post {
                                ctx.kill_loc(Arm64Loc::Sp);
                            }
                        } else if self.atom_bridge
                            && let AddrMode::Offset(rn, _) = addr
                            && rn != Reg::Sp
                            && rn != Reg::Xzr
                            && let Some(rel) = reloc_by_off.get(off)
                            && matches!(
                                rel.kind,
                                RelocKind::Generic | RelocKind::PageLoMem | RelocKind::GotLoLoad
                            )
                        {
                            let mem_w = mem_width_to_memw(mw);
                            let rn_v = read_reg(ctx, rn, W::W64);
                            let is_got = rel.kind == RelocKind::GotLoLoad;
                            let sym = if is_got {
                                ctx.intern_sym(
                                    got_pair_sym_key(&rel.sym_name, rel.addend, rel.is_local_atom),
                                    rel.is_local_atom,
                                )
                            } else {
                                ctx.intern_sym(rel.sym_name.clone(), rel.is_local_atom)
                            };
                            if is_got {
                                ctx.record_got_pair_site(
                                    sym,
                                    rel.sym_name.clone(),
                                    *off,
                                    rel.addend,
                                    rel.addend,
                                );
                            } else {
                                ctx.record_data_ref_site(
                                    sym,
                                    rel.sym_name.clone(),
                                    *off,
                                    rel.addend,
                                    rel.addend,
                                );
                            }
                            let sym_v = ctx.emit_pure(
                                CorePureOp::SymAddr {
                                    sym,
                                    addend: rel.addend,
                                },
                                vec![],
                            );
                            let mask_v = ctx.emit_pure(CorePureOp::Const(W::W64, 0xfff), vec![]);
                            let lo_v = ctx.emit_pure(
                                CorePureOp::Bin(BinOp::And, W::W64),
                                vec![sym_v, mask_v],
                            );
                            let eff_addr = ctx.emit_pure(
                                CorePureOp::Bin(BinOp::Add, W::W64),
                                vec![rn_v, lo_v],
                            );
                            let raw = ctx.emit_op(
                                vec![mem_w.val_ty()],
                                Op::Load {
                                    w: mem_w,
                                    addr: eff_addr,
                                },
                            )[0];
                            let val64 = widen_loaded_to_u64(ctx, rw, mw, signed, raw);
                            write_reg(ctx, rt, W::W64, val64);
                        } else {
                            let mem_w = mem_width_to_memw(mw);
                            let (eff_addr, post_wb) = if self.atom_bridge
                                && let AddrMode::Offset(rn, _) = addr
                                && rn != Reg::Sp
                                && rn != Reg::Xzr
                                && let Some(rel) = reloc_by_off.get(off)
                            {
                                (emit_atom_bridge_lo12_ea(ctx, *off, rn, rel), None)
                            } else {
                                compute_addr_in_frame(
                                    ctx,
                                    &frame_plan,
                                    *off,
                                    addr,
                                    mem_w.bytes() as i64,
                                )
                            };
                            let raw = ctx.emit_op(
                                vec![mem_w.val_ty()],
                                Op::Load {
                                    w: mem_w,
                                    addr: eff_addr,
                                },
                            )[0];
                            let val64 = widen_loaded_to_u64(ctx, rw, mw, signed, raw);
                            apply_post_wb(ctx, post_wb);
                            write_reg(ctx, rt, W::W64, val64);
                        }
                    }
                    Instr::Str { mw, rt, addr } => {
                        if let Some(&is_pre) = frame_plan.prologue_str_offs.get(off) {
                            if is_pre {
                                ctx.kill_loc(Arm64Loc::Sp);
                            }
                        } else if self.atom_bridge
                            && let AddrMode::Offset(rn, _) = addr
                            && rn != Reg::Sp
                            && rn != Reg::Xzr
                            && rt != Reg::Sp
                            && let Some(rel) = reloc_by_off.get(off)
                            && matches!(rel.kind, RelocKind::Generic | RelocKind::PageLoMem)
                        {
                            let mem_w = mem_width_to_memw(mw);
                            let rn_v = read_reg(ctx, rn, W::W64);
                            let sym = ctx.intern_sym(rel.sym_name.clone(), rel.is_local_atom);
                            ctx.record_data_ref_site(
                                sym,
                                rel.sym_name.clone(),
                                *off,
                                rel.addend,
                                rel.addend,
                            );
                            let sym_v = ctx.emit_pure(
                                CorePureOp::SymAddr {
                                    sym,
                                    addend: rel.addend,
                                },
                                vec![],
                            );
                            let mask_v = ctx.emit_pure(CorePureOp::Const(W::W64, 0xfff), vec![]);
                            let lo_v = ctx.emit_pure(
                                CorePureOp::Bin(BinOp::And, W::W64),
                                vec![sym_v, mask_v],
                            );
                            let eff_addr = ctx.emit_pure(
                                CorePureOp::Bin(BinOp::Add, W::W64),
                                vec![rn_v, lo_v],
                            );
                            let src_w = match mem_w {
                                MemW::W8 => W::W8,
                                MemW::W16 => W::W16,
                                MemW::W32 => W::W32,
                                MemW::W64 | MemW::W128 => W::W64,
                            };
                            let val = if rt == Reg::Xzr {
                                ctx.emit_pure(CorePureOp::Const(src_w, 0), vec![])
                            } else {
                                read_reg(ctx, rt, src_w)
                            };
                            ctx.emit_op(
                                vec![],
                                Op::Store {
                                    w: mem_w,
                                    addr: eff_addr,
                                    val,
                                },
                            );
                        } else {
                            let mem_w = mem_width_to_memw(mw);
                            let is_reloc_lo12 = self.atom_bridge
                                && matches!(addr, AddrMode::Offset(rn, _) if rn != Reg::Sp && rn != Reg::Xzr)
                                && reloc_by_off.contains_key(off);
                            let (eff_addr, post_wb, kill_sp) = if is_reloc_lo12
                                && let AddrMode::Offset(rn, _) = addr
                                && let Some(rel) = reloc_by_off.get(off)
                            {
                                (emit_atom_bridge_lo12_ea(ctx, *off, rn, rel), None, false)
                            } else if let Some((slot, alloca_off)) = try_sp_alloca_str_post(
                                &frame_plan,
                                *off,
                                addr,
                                mem_w.bytes() as i64,
                            ) {
                                let ea = ctx.emit_pure(
                                    CorePureOp::AllocaAddr {
                                        slot,
                                        off: alloca_off,
                                    },
                                    vec![],
                                );
                                (ea, None, true)
                            } else {
                                let (ea, wb) = compute_addr_in_frame(
                                    ctx,
                                    &frame_plan,
                                    *off,
                                    addr,
                                    mem_w.bytes() as i64,
                                );
                                (ea, wb, false)
                            };
                            let src_w = match mem_w {
                                MemW::W8 => W::W8,
                                MemW::W16 => W::W16,
                                MemW::W32 => W::W32,
                                MemW::W64 | MemW::W128 => W::W64,
                            };
                            let val = if rt == Reg::Xzr && is_reloc_lo12 {
                                ctx.emit_pure(CorePureOp::Const(src_w, 0), vec![])
                            } else if rt == Reg::Xzr && src_w != W::W64 {
                                let z64 = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                                ctx.emit_pure(
                                    CorePureOp::Trunc {
                                        src: W::W64,
                                        dst: src_w,
                                    },
                                    vec![z64],
                                )
                            } else {
                                read_reg(ctx, rt, src_w)
                            };
                            ctx.emit_op(
                                vec![],
                                Op::Store {
                                    w: mem_w,
                                    addr: eff_addr,
                                    val,
                                },
                            );
                            apply_post_wb(ctx, post_wb);
                            if kill_sp {
                                ctx.kill_loc(Arm64Loc::Sp);
                            }
                        }
                    }
                    Instr::Ldp {
                        w,
                        signed,
                        rt1,
                        rt2,
                        addr,
                    } => {
                        if let Some(&(l1, l2, is_post)) = frame_plan.epilogue_ldp_offs.get(off) {
                            ctx.kill_loc(l1);
                            ctx.kill_loc(l2);
                            if is_post {
                                ctx.kill_loc(Arm64Loc::Sp);
                            }
                        } else if let Some(&info) = frame_plan.mixed_ldp_offs.get(off)
                            && let Some((slot, alloca_off)) =
                                resolve_mixed_local_alloca(&frame_plan, info.local_ea_off)
                        {
                            let ea = ctx.emit_pure(
                                CorePureOp::AllocaAddr {
                                    slot,
                                    off: alloca_off,
                                },
                                vec![],
                            );
                            let v = ctx.emit_op(
                                vec![MemW::W64.val_ty()],
                                Op::Load {
                                    w: MemW::W64,
                                    addr: ea,
                                },
                            )[0];
                            ctx.kill_loc(info.saved_loc);
                            if info.is_post {
                                ctx.kill_loc(Arm64Loc::Sp);
                            }
                            write_reg(ctx, info.local_reg, W::W64, v);
                        } else if w == RegWidth::W64 && signed {
                            // `LDPSW Xt1, Xt2, addr`: decoded as `.ldp .W64 true`; lowers to one
                            // 64-bit load plus low/high 32-bit `sext` unpack (`checkLdp32Insn`).
                            let (eff_addr, post_wb) =
                                compute_addr_in_frame(ctx, &frame_plan, *off, addr, 8);
                            let packed = ctx.emit_op(
                                vec![MemW::W64.val_ty()],
                                Op::Load {
                                    w: MemW::W64,
                                    addr: eff_addr,
                                },
                            )[0];
                            let lo32 = ctx.emit_pure(
                                CorePureOp::Trunc {
                                    src: W::W64,
                                    dst: W::W32,
                                },
                                vec![packed],
                            );
                            let lo64 = ctx.emit_pure(
                                CorePureOp::Sext {
                                    src: W::W32,
                                    dst: W::W64,
                                },
                                vec![lo32],
                            );
                            let c32 = ctx.emit_pure(CorePureOp::Const(W::W64, 32), vec![]);
                            let hi_shifted = ctx.emit_pure(
                                CorePureOp::Bin(BinOp::LShr, W::W64),
                                vec![packed, c32],
                            );
                            let hi32 = ctx.emit_pure(
                                CorePureOp::Trunc {
                                    src: W::W64,
                                    dst: W::W32,
                                },
                                vec![hi_shifted],
                            );
                            let hi64 = ctx.emit_pure(
                                CorePureOp::Sext {
                                    src: W::W32,
                                    dst: W::W64,
                                },
                                vec![hi32],
                            );
                            write_reg(ctx, rt1, W::W64, lo64);
                            write_reg(ctx, rt2, W::W64, hi64);
                            apply_post_wb(ctx, post_wb);
                        } else {
                            let (mem_w, stride, dst_w) = match w {
                                RegWidth::W32 => {
                                    (MemW::W32, 4u64, if signed { W::W64 } else { W::W32 })
                                }
                                RegWidth::W64 => (MemW::W64, 8u64, W::W64),
                            };
                            let (eff_addr, post_wb) = compute_addr_in_frame(
                                ctx,
                                &frame_plan,
                                *off,
                                addr,
                                (stride * 2) as i64,
                            );
                            let r1 = ctx.emit_op(
                                vec![mem_w.val_ty()],
                                Op::Load {
                                    w: mem_w,
                                    addr: eff_addr,
                                },
                            )[0];
                            let off_v = ctx.emit_pure(CorePureOp::Const(W::W64, stride), vec![]);
                            let addr2 = ctx.emit_pure(
                                CorePureOp::Bin(BinOp::Add, W::W64),
                                vec![eff_addr, off_v],
                            );
                            let r2 = ctx.emit_op(
                                vec![mem_w.val_ty()],
                                Op::Load {
                                    w: mem_w,
                                    addr: addr2,
                                },
                            )[0];
                            let v1 = widen_loaded(ctx, mem_w, dst_w, signed, r1);
                            let v2 = widen_loaded(ctx, mem_w, dst_w, signed, r2);
                            write_reg(ctx, rt1, dst_w, v1);
                            write_reg(ctx, rt2, dst_w, v2);
                            apply_post_wb(ctx, post_wb);
                        }
                    }
                    Instr::Stp { w, rt1, rt2, addr } => {
                        if let Some(&is_pre) = frame_plan.prologue_stp_offs.get(off) {
                            if is_pre {
                                ctx.kill_loc(Arm64Loc::Sp);
                            }
                        } else if let Some(&info) = frame_plan.mixed_stp_offs.get(off)
                            && let Some((slot, alloca_off)) =
                                resolve_mixed_local_alloca(&frame_plan, info.local_ea_off)
                        {
                            let ea = ctx.emit_pure(
                                CorePureOp::AllocaAddr {
                                    slot,
                                    off: alloca_off,
                                },
                                vec![],
                            );
                            let val = read_reg(ctx, info.local_reg, W::W64);
                            ctx.emit_op(
                                vec![],
                                Op::Store {
                                    w: MemW::W64,
                                    addr: ea,
                                    val,
                                },
                            );
                            if info.is_pre {
                                ctx.kill_loc(Arm64Loc::Sp);
                            }
                        } else {
                            let (mem_w, stride, src_w) = match w {
                                RegWidth::W32 => (MemW::W32, 4u64, W::W32),
                                RegWidth::W64 => (MemW::W64, 8u64, W::W64),
                            };
                            let (eff_addr, post_wb) = compute_addr_in_frame(
                                ctx,
                                &frame_plan,
                                *off,
                                addr,
                                (stride * 2) as i64,
                            );
                            let v1 = read_reg(ctx, rt1, src_w);
                            let v2 = read_reg(ctx, rt2, src_w);
                            ctx.emit_op(
                                vec![],
                                Op::Store {
                                    w: mem_w,
                                    addr: eff_addr,
                                    val: v1,
                                },
                            );
                            let off_v = ctx.emit_pure(CorePureOp::Const(W::W64, stride), vec![]);
                            let addr2 = ctx.emit_pure(
                                CorePureOp::Bin(BinOp::Add, W::W64),
                                vec![eff_addr, off_v],
                            );
                            ctx.emit_op(
                                vec![],
                                Op::Store {
                                    w: mem_w,
                                    addr: addr2,
                                    val: v2,
                                },
                            );
                            apply_post_wb(ctx, post_wb);
                        }
                    }
                    Instr::LdarStlr {
                        sz,
                        is_load,
                        rn,
                        rt,
                    } => {
                        let addr = read_reg(ctx, rn, W::W64);
                        emit_sp_align_assert(ctx, rn, addr);
                        emit_nat_align_assert(ctx, addr, sz);
                        let mw = mem_width_to_memw(sz);
                        if is_load {
                            let v = ctx.emit_op(
                                vec![mw.val_ty()],
                                Op::LoadAtm {
                                    w: mw,
                                    order: MemOrder::Acquire,
                                    addr,
                                },
                            )[0];
                            let ldxr_rw = if sz == MemWidth::X64 {
                                RegWidth::W64
                            } else {
                                RegWidth::W32
                            };
                            let val64 = widen_loaded_to_u64(ctx, ldxr_rw, sz, false, v);
                            write_reg(ctx, rt, W::W64, val64);
                        } else {
                            let src_w = memw_to_w(mw);
                            let val = read_reg_str_trunc(ctx, rt, src_w);
                            ctx.emit_op(
                                vec![],
                                Op::StoreAtm {
                                    w: mw,
                                    order: MemOrder::Release,
                                    addr,
                                    val,
                                },
                            );
                        }
                    }
                    Instr::Ldxr { sz, acq, rn, rt } => {
                        let addr = read_reg(ctx, rn, W::W64);
                        emit_sp_align_assert(ctx, rn, addr);
                        emit_nat_align_assert(ctx, addr, sz);
                        let mw = mem_width_to_memw(sz);
                        let order = if acq {
                            MemOrder::Acquire
                        } else {
                            MemOrder::Relaxed
                        };
                        let v = ctx.emit_op(
                            vec![mw.val_ty()],
                            Op::LoadExcl {
                                w: mw,
                                order,
                                addr,
                            },
                        )[0];
                        let ldxr_rw = if sz == MemWidth::X64 {
                            RegWidth::W64
                        } else {
                            RegWidth::W32
                        };
                        let val64 = widen_loaded_to_u64(ctx, ldxr_rw, sz, false, v);
                        write_reg(ctx, rt, W::W64, val64);
                    }
                    Instr::Stxr {
                        sz,
                        rel,
                        rs,
                        rn,
                        rt,
                    } => {
                        let addr = read_reg(ctx, rn, W::W64);
                        emit_sp_align_assert(ctx, rn, addr);
                        emit_nat_align_assert(ctx, addr, sz);
                        let mw = mem_width_to_memw(sz);
                        let val = read_reg_str_trunc(ctx, rt, memw_to_w(mw));
                        let order = if rel {
                            MemOrder::Release
                        } else {
                            MemOrder::Relaxed
                        };
                        let committed = ctx.emit_op(
                            vec![Ty::Bool],
                            Op::StoreExcl {
                                w: mw,
                                order,
                                addr,
                                val,
                            },
                        )[0];
                        let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                        let one = ctx.emit_pure(CorePureOp::Const(W::W64, 1), vec![]);
                        let status = ctx.emit_pure(
                            CorePureOp::Select(Ty::Int(W::W64)),
                            vec![committed, zero, one],
                        );
                        write_reg(ctx, rs, W::W64, status);
                    }
                    Instr::AtomicRmw {
                        op,
                        sz,
                        acq,
                        rel,
                        rs,
                        rn,
                        rt,
                    } => {
                        let addr = read_reg(ctx, rn, W::W64);
                        emit_sp_align_assert(ctx, rn, addr);
                        emit_nat_align_assert(ctx, addr, sz);
                        let mw = mem_width_to_memw(sz);
                        let val = read_reg_str_trunc(ctx, rs, memw_to_w(mw));
                        let order = match (acq, rel) {
                            (true, true) => MemOrder::AcqRel,
                            (true, false) => MemOrder::Acquire,
                            (false, true) => MemOrder::Release,
                            (false, false) => MemOrder::Relaxed,
                        };
                        let val = if matches!(op, AtomicOp::CLR) {
                            ctx.emit_pure(CorePureOp::Un(UnOp::Not, memw_to_w(mw)), vec![val])
                        } else {
                            val
                        };
                        let rmw = match op {
                            AtomicOp::ADD => RmwOp::Add,
                            AtomicOp::CLR => RmwOp::And,
                            AtomicOp::EOR => RmwOp::Xor,
                            AtomicOp::SET => RmwOp::Or,
                            AtomicOp::SMAX => RmwOp::SMax,
                            AtomicOp::SMIN => RmwOp::SMin,
                            AtomicOp::UMAX => RmwOp::UMax,
                            AtomicOp::UMIN => RmwOp::UMin,
                            AtomicOp::SWP => RmwOp::Xchg,
                        };
                        let old = ctx.emit_op(
                            vec![mw.val_ty()],
                            Op::RmwAtm {
                                op: rmw,
                                w: mw,
                                order,
                                addr,
                                val,
                            },
                        )[0];
                        let ldxr_rw = if sz == MemWidth::X64 {
                            RegWidth::W64
                        } else {
                            RegWidth::W32
                        };
                        let val64 = widen_loaded_to_u64(ctx, ldxr_rw, sz, false, old);
                        write_reg(ctx, rt, W::W64, val64);
                    }
                    Instr::Cas {
                        sz,
                        acq,
                        rel,
                        rs,
                        rn,
                        rt,
                    } => {
                        let addr = read_reg(ctx, rn, W::W64);
                        emit_sp_align_assert(ctx, rn, addr);
                        emit_nat_align_assert(ctx, addr, sz);
                        let mw = mem_width_to_memw(sz);
                        let sw = memw_to_w(mw);
                        let expected = read_reg_str_trunc(ctx, rs, sw);
                        let desired = read_reg_str_trunc(ctx, rt, sw);
                        let order = match (acq, rel) {
                            (true, true) => MemOrder::AcqRel,
                            (true, false) => MemOrder::Acquire,
                            (false, true) => MemOrder::Release,
                            (false, false) => MemOrder::Relaxed,
                        };
                        let fail_order = if acq {
                            MemOrder::Acquire
                        } else {
                            MemOrder::Relaxed
                        };
                        let old = ctx.emit_op(
                            vec![mw.val_ty()],
                            Op::CasAtm {
                                w: mw,
                                order,
                                fail_order,
                                addr,
                                expected,
                                desired,
                            },
                        )[0];
                        let ldxr_rw = if sz == MemWidth::X64 {
                            RegWidth::W64
                        } else {
                            RegWidth::W32
                        };
                        let val64 = widen_loaded_to_u64(ctx, ldxr_rw, sz, false, old);
                        write_reg(ctx, rs, W::W64, val64);
                    }
                    Instr::Bl(disp) => {
                        let is_self_call =
                            is_unrelocated_self_bl(*off, disp, reloc_by_off, analysis.entry_off);
                        if is_self_call {
                            let sym = ctx.intern_sym(format!("{}__self_call", cfg.name), true);
                            let cc_id = 0;
                            let args: Vec<VarId> = entry_cc
                                .arg_locs
                                .iter()
                                .map(|&l| ctx.read_loc(l))
                                .collect();
                            let ret_tys: Vec<Ty> =
                                entry_cc.ret_locs.iter().map(|l| l.ty()).collect();
                            let rets = ctx.emit_op(
                                ret_tys,
                                Op::Call {
                                    sym,
                                    cc: cc_id,
                                    args,
                                },
                            );
                            if self.atom_bridge {
                                ctx.record_self_callee_site(sym, cfg.name.clone(), *off, cc_id);
                                kill_non_atom_call_surviving_for(ctx, self.abi_flavor);
                            } else {
                                kill_caller_saved_not_preserved(ctx, entry_cc);
                            }
                            for (&rloc, rv) in entry_cc.ret_locs.iter().zip(rets.into_iter()) {
                                ctx.write_loc(rloc, rv);
                            }
                        } else {
                            let (sym_name, is_local, addend) = reloc_by_off
                                .get(off)
                                .map(|r| (r.sym_name.clone(), r.is_local_atom, r.addend))
                                .unwrap_or_else(|| (format!("sub_0x{:x}", off), true, 0));
                            let inferred =
                                resolve_bl_call_conv_for(&sym_name, cc_registry, self.abi_flavor);
                            let sym_key = if self.atom_bridge && addend != 0 {
                                format!("{sym_name}__add_{addend}")
                            } else {
                                sym_name.clone()
                            };
                            let sym = ctx.intern_sym(sym_key, is_local);
                            let cc_spec = inferred
                                .cc
                                .to_spec(0, |l| l.lean_name(), |l| l.ty());
                            let cc_id = ctx.intern_call_conv(cc_spec);
                            let args: Vec<VarId> = inferred
                                .cc
                                .arg_locs
                                .iter()
                                .map(|&l| ctx.read_loc(l))
                                .collect();
                            let pre_d_regs: Vec<(usize, VarId)> = if self.atom_bridge
                                && self.abi_flavor != AbiFlavor::GoInternal
                                && reloc_by_off.contains_key(off)
                            {
                                (8usize..=15)
                                    .filter_map(|k| {
                                        ctx.lookup_loc(Arm64Loc::V(k as u8)).map(|v| (k, v))
                                    })
                                    .collect()
                            } else {
                                Vec::new()
                            };
                            let ret_tys: Vec<Ty> =
                                inferred.cc.ret_locs.iter().map(|l| l.ty()).collect();
                            let rets = ctx.emit_op(
                                ret_tys,
                                Op::Call {
                                    sym,
                                    cc: cc_id,
                                    args,
                                },
                            );
                            if reloc_by_off.contains_key(off) {
                                let preserve_d_regs: Vec<usize> =
                                    pre_d_regs.iter().map(|&(k, _)| k).collect();
                                ctx.record_callee_site_with_preserve_d_regs(
                                    sym,
                                    sym_name,
                                    *off,
                                    addend,
                                    cc_id,
                                    false,
                                    preserve_d_regs,
                                );
                            }
                            if self.atom_bridge {
                                kill_non_atom_call_surviving_for(ctx, self.abi_flavor);
                            } else {
                                kill_caller_saved_not_preserved(ctx, &inferred.cc);
                            }
                            for (&rloc, rv) in inferred.cc.ret_locs.iter().zip(rets.into_iter()) {
                                ctx.write_loc(rloc, rv);
                            }
                            if !pre_d_regs.is_empty() {
                                ctx.register_raw_op(RawOpSpec {
                                    id: RAW_ID_PRESERVE_LOW64,
                                    name: "arm64.preserve_low64".to_string(),
                                    effect: vdec_core::ir::RawEffect::PureUndef,
                                    timing: RawTiming::DitSafe,
                                    arg_tys: vec![Ty::V128],
                                    ret_tys: vec![Ty::V128],
                                });
                                for &(k, src_var) in &pre_d_regs {
                                    let preserved = ctx.emit_op(
                                        vec![Ty::V128],
                                        Op::IsaRaw {
                                            id: RAW_ID_PRESERVE_LOW64,
                                            args: vec![src_var],
                                        },
                                    )[0];
                                    ctx.write_loc(Arm64Loc::V(k as u8), preserved);
                                }
                            }
                            if inferred.is_noreturn {
                                return Ok(Term::Unreachable);
                            }
                        }
                    }
                    Instr::Blr(rn) => {
                        let target = read_reg(ctx, rn, W::W64);
                        let cc = self.resolve_blr_call_conv(*off);
                        let cc_spec = cc.to_spec(0, |l| l.lean_name(), |l| l.ty());
                        let cc_id = ctx.intern_call_conv(cc_spec);
                        let args: Vec<VarId> =
                            cc.arg_locs.iter().map(|&l| ctx.read_loc(l)).collect();
                        let ret_tys: Vec<Ty> = cc.ret_locs.iter().map(|l| l.ty()).collect();
                        let rets = ctx.emit_op(
                            ret_tys,
                            Op::CallInd {
                                target,
                                cc: cc_id,
                                args,
                            },
                        );
                        ctx.record_ind_call_site(*off, cc_id, false);
                        if self.atom_bridge {
                            kill_non_atom_call_surviving_for(ctx, self.abi_flavor);
                        } else {
                            kill_caller_saved_not_preserved(ctx, &cc);
                        }
                        for (&rloc, rv) in cc.ret_locs.iter().zip(rets.into_iter()) {
                            ctx.write_loc(rloc, rv);
                        }
                    }
                    Instr::Ret(_) => {
                        let vals: Vec<VarId> = entry_cc
                            .ret_locs
                            .iter()
                            .map(|&l| ctx.read_loc(l))
                            .collect();
                        return Ok(Term::Ret { vals });
                    }
                    Instr::B(imm) => {
                        if let Some(rel) = reloc_by_off.get(off) {
                            let callee_cc = resolve_tail_call_conv_for(
                                &rel.sym_name,
                                entry_cc,
                                cc_registry,
                                self.abi_flavor,
                            );
                            let entry_is_zero = cfg
                                .blocks
                                .iter()
                                .find(|b| b.id == cfg.entry)
                                .is_some_and(|b| b.start_off == 0);
                            let has_local_alloca = frame_plan
                                .frame_chunks
                                .iter()
                                .any(|c| matches!(c, FrameChunkSpec::LocalAlloca { size, .. } if *size > 0));
                            let base_sym_key = if self.atom_bridge && rel.addend != 0 {
                                format!("{}__add_{}", rel.sym_name, rel.addend)
                            } else {
                                rel.sym_name.clone()
                            };
                            let sym_key = if self.atom_bridge
                                && self.tail_alloc_callees
                                && entry_is_zero
                                && has_local_alloca
                            {
                                format!("{base_sym_key}__tail_alloc")
                            } else {
                                base_sym_key
                            };
                            let sym = ctx.intern_sym(sym_key, rel.is_local_atom);
                            let cc_id = if callee_cc.name == entry_cc.name {
                                0
                            } else {
                                let cc_spec = callee_cc.to_spec(0, |l| l.lean_name(), |l| l.ty());
                                ctx.intern_call_conv(cc_spec)
                            };
                            let args: Vec<VarId> = callee_cc
                                .arg_locs
                                .iter()
                                .map(|&l| ctx.read_loc(l))
                                .collect();
                            ctx.record_callee_site(
                                sym,
                                rel.sym_name.clone(),
                                *off,
                                rel.addend,
                                cc_id,
                                true,
                            );
                            return Ok(Term::TailCall {
                                sym,
                                cc: cc_id,
                                args,
                            });
                        }
                        let target_off = (*off as i64).wrapping_add(imm as i64) as u64;
                        let target = *off_to_blk.get(&target_off).ok_or_else(|| {
                            anyhow::anyhow!("missing target block at 0x{:x}", target_off)
                        })?;
                        let args = ctx.edge_args(target);
                        return Ok(Term::Br { target, args });
                    }
                    Instr::Br(rn) => {
                        if let Some(jt) = self.jump_tables.get(off) {
                            let idx = ctx.read_loc(jt.idx_loc);
                            if self.atom_bridge {
                                let self_sym = ctx.intern_sym(SELF_ATOM_SYM_KEY.to_string(), true);
                                ctx.record_self_data_ref_site(
                                    self_sym,
                                    SELF_ATOM_SYM_KEY.to_string(),
                                    *off,
                                );
                                let tgt_v = read_reg(ctx, rn, W::W64);
                                let (is_stride, shift) =
                                    emit_atom_bridge_switch_ops(ctx, self_sym, tgt_v, idx, &jt.arms);
                                ctx.record_jump_table_site(
                                    *off,
                                    self_sym,
                                    shift,
                                    jt.idx_loc.lean_name(),
                                    jt.arms.clone(),
                                    is_stride,
                                );
                            }
                            let mut arms = Vec::with_capacity(jt.arms.len());
                            for &tgt_off in &jt.arms {
                                let tgt_blk = *off_to_blk.get(&tgt_off).ok_or_else(|| {
                                    anyhow::anyhow!(
                                        "missing switch arm target block at 0x{:x}",
                                        tgt_off
                                    )
                                })?;
                                let args = ctx.edge_args(tgt_blk);
                                arms.push((tgt_blk, args));
                            }
                            return Ok(Term::Switch { idx, arms });
                        }
                        let target = read_reg(ctx, rn, W::W64);
                        let callee_cc = self.resolve_tail_br_call_conv(*off, entry_cc);
                        let cc_id = if callee_cc.arg_locs == entry_cc.arg_locs
                            && callee_cc.ret_locs == entry_cc.ret_locs
                            && callee_cc.preserved_locs == entry_cc.preserved_locs
                            && callee_cc.sret_loc == entry_cc.sret_loc
                        {
                            0
                        } else {
                            let cc_spec = callee_cc.to_spec(0, |l| l.lean_name(), |l| l.ty());
                            ctx.intern_call_conv(cc_spec)
                        };
                        let args: Vec<VarId> = callee_cc
                            .arg_locs
                            .iter()
                            .map(|&l| ctx.read_loc(l))
                            .collect();
                        ctx.record_ind_call_site(*off, cc_id, true);
                        return Ok(Term::TailCallInd {
                            target,
                            cc: cc_id,
                            args,
                        });
                    }
                    Instr::BCond(cond, imm) => {
                        let c = eval_cond(ctx, cond, self.atom_bridge);
                        let t_off = (*off as i64).wrapping_add(imm as i64) as u64;
                        let f_off = *off + 4;
                        let then_blk = *off_to_blk.get(&t_off).ok_or_else(|| {
                            anyhow::anyhow!("missing b.cond target at 0x{:x}", t_off)
                        })?;
                        let else_blk = *off_to_blk.get(&f_off).ok_or_else(|| {
                            anyhow::anyhow!("missing b.cond fallthrough at 0x{:x}", f_off)
                        })?;
                        let then_args = ctx.edge_args(then_blk);
                        let else_args = ctx.edge_args(else_blk);
                        return Ok(Term::CondBr {
                            cond: c,
                            then_blk,
                            then_args,
                            else_blk,
                            else_args,
                        });
                    }
                    Instr::Cbz { w, is_nz, rt, imm } => {
                        let c = if rt == Reg::Xzr {
                            ctx.emit_pure(CorePureOp::ConstBool(!is_nz), vec![])
                        } else {
                            let iw = reg_width_to_w(w);
                            let val = read_reg(ctx, rt, iw);
                            let zero = ctx.emit_pure(CorePureOp::Const(iw, 0), vec![]);
                            let pred = if is_nz { CmpPred::Ne } else { CmpPred::Eq };
                            ctx.emit_pure(CorePureOp::Cmp(pred, iw), vec![val, zero])
                        };
                        let t_off = (*off as i64).wrapping_add(imm as i64) as u64;
                        let f_off = *off + 4;
                        let then_blk = *off_to_blk.get(&t_off).ok_or_else(|| {
                            anyhow::anyhow!("missing cbz target at 0x{:x}", t_off)
                        })?;
                        let else_blk = *off_to_blk.get(&f_off).ok_or_else(|| {
                            anyhow::anyhow!("missing cbz fallthrough at 0x{:x}", f_off)
                        })?;
                        let then_args = ctx.edge_args(then_blk);
                        let else_args = ctx.edge_args(else_blk);
                        return Ok(Term::CondBr {
                            cond: c,
                            then_blk,
                            then_args,
                            else_blk,
                            else_args,
                        });
                    }
                    Instr::Tbz {
                        w: _,
                        is_nz,
                        rt,
                        bit,
                        imm,
                    } => {
                        // Align with `Arm64RulesCtrl.arm64TbzOps`: always test bit `bit` on the
                        // full 64-bit register value (or `constBool (!is_nz)` for `xzr`).
                        let c = if rt == Reg::Xzr {
                            ctx.emit_pure(CorePureOp::ConstBool(!is_nz), vec![])
                        } else {
                            let val = read_reg(ctx, rt, W::W64);
                            let mask =
                                ctx.emit_pure(CorePureOp::Const(W::W64, 1u64 << bit), vec![]);
                            let masked = ctx
                                .emit_pure(CorePureOp::Bin(BinOp::And, W::W64), vec![val, mask]);
                            let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
                            let pred = if is_nz { CmpPred::Ne } else { CmpPred::Eq };
                            ctx.emit_pure(CorePureOp::Cmp(pred, W::W64), vec![masked, zero])
                        };
                        let t_off = (*off as i64).wrapping_add(imm as i64) as u64;
                        let f_off = *off + 4;
                        let then_blk = *off_to_blk.get(&t_off).ok_or_else(|| {
                            anyhow::anyhow!("missing tbz target at 0x{:x}", t_off)
                        })?;
                        let else_blk = *off_to_blk.get(&f_off).ok_or_else(|| {
                            anyhow::anyhow!("missing tbz fallthrough at 0x{:x}", f_off)
                        })?;
                        let then_args = ctx.edge_args(then_blk);
                        let else_args = ctx.edge_args(else_blk);
                        return Ok(Term::CondBr {
                            cond: c,
                            then_blk,
                            then_args,
                            else_blk,
                            else_args,
                        });
                    }
                    other => {
                        bail!("Arm64Frontend V4 lowering unsupported leaf instruction: {:?}", other);
                    }
                    }
                }
            }
        }

        // Fallthrough to next block if block did not end in an explicit terminator.
        if let Some(&next_blk) = blk.succs.first() {
            let args = ctx.edge_args(next_blk);
            Ok(Term::Br {
                target: next_blk,
                args,
            })
        } else {
            Ok(Term::Unreachable)
        }
    }

    fn compute_allocas(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<AllocaSlot> {
        let analysis = self.prepare_cfg_analysis(cfg, entry_cc);
        self.compute_allocas_with_analysis(cfg, entry_cc, &analysis)
    }

    fn compute_allocas_with_analysis(
        &self,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
        analysis: &Self::CfgAnalysis,
    ) -> Vec<AllocaSlot> {
        let plan = &analysis.frame_plan;
        plan.alloca_regions
            .iter()
            .map(|r| AllocaSlot {
                id: r.slot,
                size: r.size,
                align: r.align,
                name: Some(format!("stack_{}", r.slot)),
            })
            .collect()
    }

    fn compute_block_frame_hints(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<BlockCert1Hint> {
        let analysis = self.prepare_cfg_analysis(cfg, entry_cc);
        self.compute_block_frame_hints_with_analysis(cfg, entry_cc, &analysis)
    }

    fn compute_block_frame_hints_with_analysis(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        analysis: &Self::CfgAnalysis,
    ) -> Vec<BlockCert1Hint> {
        let plan = &analysis.frame_plan;
        let spills: Vec<SpillSlotDesc> = plan
            .alloca_regions
            .iter()
            .filter(|r| r.size > 0)
            .map(|r| SpillSlotDesc {
                slot: r.slot,
                offset_from_entry_sp: r.offset_from_entry_sp,
                size: r.size,
            })
            .collect();
        cfg.blocks
            .iter()
            .enumerate()
            .map(|(i, blk)| {
                let dead = blk.is_cold && blk.insns.is_empty();
                let st = plan.block_entry_states.get(i).and_then(|s| s.as_ref());
                match st {
                    Some(fs) => {
                        let saved_spills = entry_cc
                            .preserved_locs
                            .iter()
                            .filter(|&&l| l != Arm64Loc::Sp)
                            .filter_map(|&l| fs.saved_spills.get(&l).map(|&off| (l.lean_name(), off)))
                            .collect();
                        let d64_spills = entry_cc
                            .preserved_locs
                            .iter()
                            .filter_map(|&l| fs.d64_spills.get(&l).map(|&off| (l.lean_name(), off)))
                            .collect();
                        let occupied: BTreeSet<i64> = fs
                            .saved_spills
                            .values()
                            .copied()
                            .chain(fs.d64_spills.values().copied())
                            .chain(fs.ret_spilled.into_iter())
                            .collect();
                        let free_slots: Vec<i64> = plan
                            .init_free_slots
                            .iter()
                            .copied()
                            .filter(|off| !occupied.contains(off))
                            .collect();
                        BlockCert1Hint {
                            entry_locs: Vec::new(),
                            sp_offset: fs.sp_offset,
                            saved_spills,
                            ret_spilled: fs.ret_spilled,
                            spills: spills.clone(),
                            free_slots,
                            undef_locs: Vec::new(),
                            d64_spills,
                            dead,
                        }
                    }
                    None => BlockCert1Hint {
                        dead,
                        ..BlockCert1Hint::default()
                    },
                }
            })
            .collect()
    }

    fn compute_frame_layout(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
    ) -> (u64, Vec<FrameChunkSpec>) {
        let analysis = self.prepare_cfg_analysis(cfg, entry_cc);
        self.compute_frame_layout_with_analysis(cfg, entry_cc, &analysis)
    }

    fn compute_frame_layout_with_analysis(
        &self,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
        analysis: &Self::CfgAnalysis,
    ) -> (u64, Vec<FrameChunkSpec>) {
        let plan = &analysis.frame_plan;
        (plan.frame_size, plan.frame_chunks.clone())
    }

    fn is_go_fp_red_zone_with_analysis(&self, analysis: &Self::CfgAnalysis) -> bool {
        analysis.frame_plan.go_fp_red_zone
    }

    fn uses_sp_above_entry_with_analysis(&self, analysis: &Self::CfgAnalysis) -> bool {
        analysis.frame_plan.uses_sp_above_entry
    }

    fn is_semantic_cert1_checkable(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        l1_fn: &V4Fn,
        leak_model: LeakModel,
    ) -> bool {
        let analysis = self.prepare_cfg_analysis(cfg, entry_cc);
        self.is_semantic_cert1_checkable_with_analysis(cfg, entry_cc, l1_fn, leak_model, &analysis)
    }

    fn is_semantic_cert1_checkable_with_analysis(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        l1_fn: &V4Fn,
        leak_model: LeakModel,
        analysis: &Self::CfgAnalysis,
    ) -> bool {
        let owned_non_ab_plan;
        let plan = if self.atom_bridge {
            owned_non_ab_plan = analyze_arm64_frame_states(cfg, entry_cc);
            &owned_non_ab_plan
        } else {
            &analysis.frame_plan
        };
        if !plan.all_uniform
            || !plan.prologue_stp_offs.is_empty()
            || !plan.epilogue_ldp_offs.is_empty()
            || !plan.prologue_str_offs.is_empty()
            || !plan.epilogue_ldr_offs.is_empty()
            || !plan.mixed_stp_offs.is_empty()
            || !plan.mixed_ldp_offs.is_empty()
        {
            return false;
        }
        for (bi, blk) in l1_fn.blocks.iter().enumerate() {
            for stmt in &blk.stmts {
                match &stmt.op {
                    Op::Undef(_)
                    | Op::Call { .. }
                    | Op::CallInd { .. }
                    | Op::LoadAtm { .. }
                    | Op::StoreAtm { .. }
                    | Op::LoadExcl { .. }
                    | Op::StoreExcl { .. }
                    | Op::RmwAtm { .. }
                    | Op::CasAtm { .. }
                    | Op::Syscall { .. } => return false,
                    Op::Pure {
                        op: CorePureOp::AllocaAddr { .. },
                        ..
                    } => return false,
                    _ => {}
                }
            }
            if matches!(
                blk.term,
                Term::Switch { .. } | Term::TailCall { .. } | Term::TailCallInd { .. }
            ) {
                return false;
            }
            if matches!(blk.term, Term::Ret { .. }) {
                let Some(ex) = plan.block_exit_states.get(bi).and_then(|s| s.as_ref()) else {
                    return false;
                };
                if ex.sp_offset != 0 || ex.ret_spilled.is_some() || !ex.saved_spills.is_empty() {
                    return false;
                }
            }
        }
        let empty_cc_reg = CallConvRegistry::new();
        for blk in &cfg.blocks {
            for insn in &blk.insns {
                if let Arm64V4Insn::Leaf { off, .. } = insn
                    && analysis.reloc_by_off.contains_key(off)
                {
                    return false;
                }
                if !is_arm64_cert1_block_insn(insn, leak_model) {
                    return false;
                }
                let eff =
                    self.insn_effect_in_cfg_with_analysis(insn, cfg, entry_cc, &empty_cc_reg, analysis);
                for wloc in eff.writes {
                    if wloc == Arm64Loc::Sp {
                        let allowed_sp_write = match insn {
                            Arm64V4Insn::Leaf { off, instr, .. } => {
                                plan.sp_adjust_offs.contains(off)
                                    || matches!(
                                        *instr,
                                        Instr::Ldr {
                                            addr: AddrMode::PreIndex(Reg::Sp, _)
                                                | AddrMode::PostIndex(Reg::Sp, _),
                                            ..
                                        } | Instr::Str {
                                            addr: AddrMode::PreIndex(Reg::Sp, _)
                                                | AddrMode::PostIndex(Reg::Sp, _),
                                            ..
                                        }
                                    )
                            }
                            _ => false,
                        };
                        if !allowed_sp_write {
                            return false;
                        }
                        continue;
                    }
                    if wloc == Arm64Loc::X(30) || entry_cc.preserved_locs.contains(&wloc) {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn supports_block_entry_undef_locs(&self) -> bool {
        self.atom_bridge
    }

    fn block_unseedable_undef_locs(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<Option<BTreeSet<Self::Loc>>> {
        if !self.atom_bridge {
            return vec![None; cfg.blocks.len()];
        }
        let analysis = self.prepare_cfg_analysis(cfg, entry_cc);
        self.block_unseedable_undef_locs_with_analysis(cfg, entry_cc, &analysis)
    }

    fn block_unseedable_undef_locs_with_analysis(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        analysis: &Self::CfgAnalysis,
    ) -> Vec<Option<BTreeSet<Self::Loc>>> {
        if !self.atom_bridge {
            return vec![None; cfg.blocks.len()];
        }
        let plan = &analysis.frame_plan;
        cfg.blocks
            .iter()
            .enumerate()
            .map(|(blk_idx, blk)| {
                if blk.is_cold && blk.insns.is_empty() {
                    return None;
                }
                let fs = plan.block_entry_states.get(blk_idx)?.as_ref()?;
                let mut forbidden = BTreeSet::new();
                forbidden.insert(Arm64Loc::Sp);
                for &loc in &entry_cc.preserved_locs {
                    if is_saved_in_reg(entry_cc, fs, loc) {
                        forbidden.insert(loc);
                    }
                }
                if fs.ret_spilled.is_none() {
                    forbidden.insert(Arm64Loc::X(30));
                }
                Some(forbidden)
            })
            .collect()
    }

    fn insn_start_off(&self, insn: &Self::Insn) -> Option<u64> {
        Some(insn.offset())
    }

    fn is_post_kill_split_insn(&self, insn: &Self::Insn) -> bool {
        matches!(
            insn,
            Arm64V4Insn::Leaf {
                instr: Instr::Bl(_) | Instr::Blr(_),
                ..
            }
        )
    }

    fn handles_inline_undef_read(&self, insn: &Self::Insn, loc: Self::Loc) -> bool {
        matches!(
            insn,
            Arm64V4Insn::Leaf {
                instr: Instr::MoveWide {
                    op: MoveWideOp::MOVK,
                    rd,
                    ..
                },
                ..
            } if Arm64Loc::from_reg(*rd) == Some(loc)
        )
    }

    fn can_split_block_at(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        blk_idx: usize,
        split_idx: usize,
    ) -> bool {
        let Some(blk) = cfg.blocks.get(blk_idx) else {
            return false;
        };
        if split_idx == 0 || split_idx >= blk.insns.len() {
            return false;
        }
        // Never split inside a fused 5-instruction stack-probe loop.
        if matches!(
            blk.insns.get(split_idx),
            Some(Arm64V4Insn::StackProbeLoopTail { .. })
        ) {
            return false;
        }
        // Never split inside a Go Medium/Large fused prologue or epilogue sequence.
        if self.abi_flavor == AbiFlavor::GoInternal
            && is_go_fused_frame_continuation(blk.insns.get(split_idx))
        {
            return false;
        }
        // Never split inside a 6-instruction jump-table dispatch sequence.
        if let Some(Arm64V4Insn::Leaf {
            off,
            instr: Instr::Br(_),
            ..
        }) = blk.insns.last()
            && self.jump_tables.contains_key(off)
            && split_idx + 6 > blk.insns.len()
        {
            return false;
        }
        let tail_off = blk.insns[split_idx].offset();
        // Never split right before a relocated low-12 / GOT-load continuation instruction.
        if let Some(rel) = cfg.relocs.iter().find(|r| r.offset == tail_off)
            && matches!(
                rel.kind,
                RelocKind::PageLoAdd | RelocKind::PageLoMem | RelocKind::GotLoLoad
            )
        {
            return false;
        }
        // Also avoid splitting right after a page-hi/GOT-page ADRP when the next instruction
        // shares a Generic relocation pairing.
        if let Arm64V4Insn::Leaf {
            off: prev_off,
            instr: Instr::Adr { is_page: true, .. },
            ..
        } = blk.insns[split_idx - 1]
            && cfg.relocs.iter().any(|r| r.offset == prev_off)
            && cfg.relocs.iter().any(|r| r.offset == tail_off)
        {
            return false;
        }
        true
    }
}

fn reg_width_to_w(rw: RegWidth) -> W {
    match rw {
        RegWidth::W32 => W::W32,
        RegWidth::W64 => W::W64,
    }
}

fn mem_width_to_memw(mw: MemWidth) -> MemW {
    match mw {
        MemWidth::B8 => MemW::W8,
        MemWidth::H16 => MemW::W16,
        MemWidth::W32 => MemW::W32,
        MemWidth::X64 => MemW::W64,
    }
}

fn memw_to_w(mw: MemW) -> W {
    match mw {
        MemW::W8 => W::W8,
        MemW::W16 => W::W16,
        MemW::W32 => W::W32,
        MemW::W64 | MemW::W128 => W::W64,
    }
}

fn got_pair_sym_key(sym_name: &str, addend: i64, is_local_atom: bool) -> String {
    let prefix = if is_local_atom {
        "__got_atom__"
    } else {
        "__got__"
    };
    if addend == 0 {
        format!("{prefix}{sym_name}")
    } else {
        format!("{prefix}{sym_name}__add_{addend}")
    }
}

fn emit_atom_bridge_lo12_ea(
    ctx: &mut LowerCtx<Arm64Loc>,
    off: u64,
    rn: Reg,
    rel: &RelocInfo,
) -> VarId {
    let base = read_reg(ctx, rn, W::W64);
    let is_got = rel.kind == RelocKind::GotLoLoad;
    let sym = if is_got {
        ctx.intern_sym(
            got_pair_sym_key(&rel.sym_name, rel.addend, rel.is_local_atom),
            rel.is_local_atom,
        )
    } else {
        ctx.intern_sym(rel.sym_name.clone(), rel.is_local_atom)
    };
    if is_got {
        ctx.record_got_pair_site(sym, rel.sym_name.clone(), off, rel.addend, rel.addend);
    } else {
        ctx.record_data_ref_site(sym, rel.sym_name.clone(), off, rel.addend, rel.addend);
    }
    let addr = ctx.emit_pure(
        CorePureOp::SymAddr {
            sym,
            addend: rel.addend,
        },
        vec![],
    );
    let mask = ctx.emit_pure(CorePureOp::Const(W::W64, 0xfffu64), vec![]);
    let lo12 = ctx.emit_pure(CorePureOp::Bin(BinOp::And, W::W64), vec![addr, mask]);
    ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![base, lo12])
}

fn read_reg(ctx: &mut LowerCtx<Arm64Loc>, reg: Reg, w: W) -> VarId {
    let Some(loc) = Arm64Loc::from_reg(reg) else {
        return ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
    };
    let v64 = ctx.read_loc(loc);
    if w == W::W64 {
        v64
    } else {
        ctx.emit_pure(CorePureOp::Trunc { src: W::W64, dst: w }, vec![v64])
    }
}

/// Read a store operand matching `Arm64RulesMem.lookupRegOps` + `strTruncInfo`:
/// for `XZR` at sub-64-bit width, emit `const w64 0` followed by `trunc w64 -> w`.
fn read_reg_str_trunc(ctx: &mut LowerCtx<Arm64Loc>, reg: Reg, src_w: W) -> VarId {
    if reg == Reg::Xzr && src_w != W::W64 {
        let z64 = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
        ctx.emit_pure(
            CorePureOp::Trunc {
                src: W::W64,
                dst: src_w,
            },
            vec![z64],
        )
    } else {
        read_reg(ctx, reg, src_w)
    }
}

/// Emit `(addr & mask) == 0` followed by `Op::Assert`, matching `spAlignAssertOps` / `natAlignAssertOps`.
fn emit_align_assert(ctx: &mut LowerCtx<Arm64Loc>, addr: VarId, mask: u64) {
    let m = ctx.emit_pure(CorePureOp::Const(W::W64, mask), vec![]);
    let masked = ctx.emit_pure(CorePureOp::Bin(BinOp::And, W::W64), vec![addr, m]);
    let zero = ctx.emit_pure(CorePureOp::Const(W::W64, 0), vec![]);
    let is_zero = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![masked, zero]);
    ctx.emit_assert(is_zero);
}

/// Emit 16-byte SP alignment assertion when `rn == Reg::Sp`, matching `Arm64RulesMem.baseSpOps`.
fn emit_sp_align_assert(ctx: &mut LowerCtx<Arm64Loc>, rn: Reg, addr: VarId) {
    if rn == Reg::Sp {
        emit_align_assert(ctx, addr, 15);
    }
}

/// Emit natural-alignment assertion for `sz`, matching `Arm64RulesMem.natAlignAssertOps`.
fn emit_nat_align_assert(ctx: &mut LowerCtx<Arm64Loc>, addr: VarId, sz: MemWidth) {
    let mask = match sz {
        MemWidth::B8 => return,
        MemWidth::H16 => 1,
        MemWidth::W32 => 3,
        MemWidth::X64 => 7,
    };
    emit_align_assert(ctx, addr, mask);
}

fn write_reg(ctx: &mut LowerCtx<Arm64Loc>, reg: Reg, w: W, val: VarId) {
    let Some(loc) = Arm64Loc::from_reg(reg) else {
        return;
    };
    let v64 = if w == W::W64 {
        val
    } else {
        // AArch64 32-bit GPR writes zero-extend to 64 bits.
        ctx.emit_pure(
            CorePureOp::Zext {
                src: w,
                dst: W::W64,
            },
            vec![val],
        )
    };
    ctx.write_loc(loc, v64);
}

fn widen_loaded_to_u64(
    ctx: &mut LowerCtx<Arm64Loc>,
    rw: RegWidth,
    mw: MemWidth,
    signed: bool,
    raw: VarId,
) -> VarId {
    match mw {
        MemWidth::X64 => match rw {
            RegWidth::W64 => raw,
            RegWidth::W32 => {
                let lo = ctx.emit_pure(
                    CorePureOp::Trunc {
                        src: W::W64,
                        dst: W::W32,
                    },
                    vec![raw],
                );
                ctx.emit_pure(
                    CorePureOp::Zext {
                        src: W::W32,
                        dst: W::W64,
                    },
                    vec![lo],
                )
            }
        },
        MemWidth::W32 => {
            if signed && rw == RegWidth::W64 {
                ctx.emit_pure(
                    CorePureOp::Sext {
                        src: W::W32,
                        dst: W::W64,
                    },
                    vec![raw],
                )
            } else {
                ctx.emit_pure(
                    CorePureOp::Zext {
                        src: W::W32,
                        dst: W::W64,
                    },
                    vec![raw],
                )
            }
        }
        MemWidth::H16 => {
            if signed {
                match rw {
                    RegWidth::W64 => ctx.emit_pure(
                        CorePureOp::Sext {
                            src: W::W16,
                            dst: W::W64,
                        },
                        vec![raw],
                    ),
                    RegWidth::W32 => {
                        let s32 = ctx.emit_pure(
                            CorePureOp::Sext {
                                src: W::W16,
                                dst: W::W32,
                            },
                            vec![raw],
                        );
                        ctx.emit_pure(
                            CorePureOp::Zext {
                                src: W::W32,
                                dst: W::W64,
                            },
                            vec![s32],
                        )
                    }
                }
            } else {
                ctx.emit_pure(
                    CorePureOp::Zext {
                        src: W::W16,
                        dst: W::W64,
                    },
                    vec![raw],
                )
            }
        }
        MemWidth::B8 => {
            if signed {
                match rw {
                    RegWidth::W64 => ctx.emit_pure(
                        CorePureOp::Sext {
                            src: W::W8,
                            dst: W::W64,
                        },
                        vec![raw],
                    ),
                    RegWidth::W32 => {
                        let s32 = ctx.emit_pure(
                            CorePureOp::Sext {
                                src: W::W8,
                                dst: W::W32,
                            },
                            vec![raw],
                        );
                        ctx.emit_pure(
                            CorePureOp::Zext {
                                src: W::W32,
                                dst: W::W64,
                            },
                            vec![s32],
                        )
                    }
                }
            } else {
                ctx.emit_pure(
                    CorePureOp::Zext {
                        src: W::W8,
                        dst: W::W64,
                    },
                    vec![raw],
                )
            }
        }
    }
}

fn widen_loaded(
    ctx: &mut LowerCtx<Arm64Loc>,
    mw: MemW,
    dst_w: W,
    signed: bool,
    raw: VarId,
) -> VarId {
    let src_w = memw_to_w(mw);
    if src_w == dst_w {
        raw
    } else if signed {
        ctx.emit_pure(
            CorePureOp::Sext {
                src: src_w,
                dst: dst_w,
            },
            vec![raw],
        )
    } else {
        ctx.emit_pure(
            CorePureOp::Zext {
                src: src_w,
                dst: dst_w,
            },
            vec![raw],
        )
    }
}

fn apply_shift(ctx: &mut LowerCtx<Arm64Loc>, w: W, val: VarId, sh: ShiftType, amt: u8) -> VarId {
    if amt == 0 {
        return val;
    }
    let sh_v = ctx.emit_pure(CorePureOp::Const(w, amt as u64), vec![]);
    let bop = match sh {
        ShiftType::LSL => BinOp::Shl,
        ShiftType::LSR => BinOp::LShr,
        ShiftType::ASR => BinOp::AShr,
        ShiftType::ROR => BinOp::RotR,
    };
    ctx.emit_pure(CorePureOp::Bin(bop, w), vec![val, sh_v])
}

fn emit_nz_flags(ctx: &mut LowerCtx<Arm64Loc>, w: W, res: VarId) {
    let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
    let n = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![res, zero]);
    let z = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![res, zero]);
    ctx.write_loc(Arm64Loc::FlagN, n);
    ctx.write_loc(Arm64Loc::FlagZ, z);
}

fn emit_add_sub(
    ctx: &mut LowerCtx<Arm64Loc>,
    w: W,
    op: AddSubOp,
    rd: Reg,
    lhs: VarId,
    rhs: VarId,
) {
    let is_sub = matches!(op, AddSubOp::SUB | AddSubOp::SUBS);
    let sets_flags = matches!(op, AddSubOp::ADDS | AddSubOp::SUBS);
    let bop = if is_sub { BinOp::Sub } else { BinOp::Add };
    let res = ctx.emit_pure(CorePureOp::Bin(bop, w), vec![lhs, rhs]);
    write_reg(ctx, rd, w, res);
    if sets_flags {
        emit_nz_flags(ctx, w, res);
        let (c_flag, v_flag) = if is_sub {
            // ARM64 SUBS sets C = (lhs >=u rhs), V = subSignedOverflow(lhs, rhs).
            let c = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Uge, w), vec![lhs, rhs]);
            let v = ctx.emit_pure(CorePureOp::Ovf(OvfPred::SubSigned, w), vec![lhs, rhs]);
            (c, v)
        } else {
            let c = ctx.emit_pure(CorePureOp::Ovf(OvfPred::AddUnsigned, w), vec![lhs, rhs]);
            let v = ctx.emit_pure(CorePureOp::Ovf(OvfPred::AddSigned, w), vec![lhs, rhs]);
            (c, v)
        };
        ctx.write_loc(Arm64Loc::FlagC, c_flag);
        ctx.write_loc(Arm64Loc::FlagV, v_flag);
    }
}

fn emit_logical(
    ctx: &mut LowerCtx<Arm64Loc>,
    w: W,
    op: LogicalOp,
    rd: Reg,
    lhs: VarId,
    rhs: VarId,
) {
    let rhs_eff = match op {
        LogicalOp::BIC | LogicalOp::ORN | LogicalOp::EON | LogicalOp::BICS => {
            ctx.emit_pure(CorePureOp::Un(UnOp::Not, w), vec![rhs])
        }
        _ => rhs,
    };
    let bop = match op {
        LogicalOp::AND | LogicalOp::BIC | LogicalOp::ANDS | LogicalOp::BICS => BinOp::And,
        LogicalOp::ORR | LogicalOp::ORN => BinOp::Or,
        LogicalOp::EOR | LogicalOp::EON => BinOp::Xor,
    };
    let res = ctx.emit_pure(CorePureOp::Bin(bop, w), vec![lhs, rhs_eff]);
    write_reg(ctx, rd, w, res);
    if matches!(op, LogicalOp::ANDS | LogicalOp::BICS) {
        emit_nz_flags(ctx, w, res);
        let f = ctx.emit_pure(CorePureOp::ConstBool(false), vec![]);
        ctx.write_loc(Arm64Loc::FlagC, f);
        ctx.write_loc(Arm64Loc::FlagV, f);
    }
}

fn cond_read_flags(cond: CondCode) -> Vec<Arm64Loc> {
    match cond {
        CondCode::EQ | CondCode::NE => vec![Arm64Loc::FlagZ],
        CondCode::CS | CondCode::CC => vec![Arm64Loc::FlagC],
        CondCode::MI | CondCode::PL => vec![Arm64Loc::FlagN],
        CondCode::VS | CondCode::VC => vec![Arm64Loc::FlagV],
        CondCode::HI | CondCode::LS => vec![Arm64Loc::FlagC, Arm64Loc::FlagZ],
        CondCode::GE | CondCode::LT => vec![Arm64Loc::FlagN, Arm64Loc::FlagV],
        CondCode::GT | CondCode::LE => vec![Arm64Loc::FlagZ, Arm64Loc::FlagN, Arm64Loc::FlagV],
        CondCode::AL | CondCode::NV => vec![],
    }
}

fn eval_cond(ctx: &mut LowerCtx<Arm64Loc>, cond: CondCode, atom_bridge: bool) -> VarId {
    match cond {
        CondCode::EQ => ctx.read_loc(Arm64Loc::FlagZ),
        CondCode::NE => {
            let z = ctx.read_loc(Arm64Loc::FlagZ);
            ctx.emit_pure(CorePureOp::BoolNot, vec![z])
        }
        CondCode::CS => ctx.read_loc(Arm64Loc::FlagC),
        CondCode::CC => {
            let c = ctx.read_loc(Arm64Loc::FlagC);
            ctx.emit_pure(CorePureOp::BoolNot, vec![c])
        }
        CondCode::MI => ctx.read_loc(Arm64Loc::FlagN),
        CondCode::PL => {
            let n = ctx.read_loc(Arm64Loc::FlagN);
            ctx.emit_pure(CorePureOp::BoolNot, vec![n])
        }
        CondCode::VS => ctx.read_loc(Arm64Loc::FlagV),
        CondCode::VC => {
            let v = ctx.read_loc(Arm64Loc::FlagV);
            ctx.emit_pure(CorePureOp::BoolNot, vec![v])
        }
        CondCode::HI => {
            let c = ctx.read_loc(Arm64Loc::FlagC);
            let z = ctx.read_loc(Arm64Loc::FlagZ);
            let nz = ctx.emit_pure(CorePureOp::BoolNot, vec![z]);
            ctx.emit_pure(CorePureOp::BoolAnd, vec![c, nz])
        }
        CondCode::LS => {
            let c = ctx.read_loc(Arm64Loc::FlagC);
            if atom_bridge {
                let z = ctx.read_loc(Arm64Loc::FlagZ);
                let nz = ctx.emit_pure(CorePureOp::BoolNot, vec![z]);
                let hi = ctx.emit_pure(CorePureOp::BoolAnd, vec![c, nz]);
                ctx.emit_pure(CorePureOp::BoolNot, vec![hi])
            } else {
                let nc = ctx.emit_pure(CorePureOp::BoolNot, vec![c]);
                let z = ctx.read_loc(Arm64Loc::FlagZ);
                ctx.emit_pure(CorePureOp::BoolOr, vec![nc, z])
            }
        }
        CondCode::GE => {
            let n = ctx.read_loc(Arm64Loc::FlagN);
            let v = ctx.read_loc(Arm64Loc::FlagV);
            let diff = ctx.emit_pure(CorePureOp::BoolXor, vec![n, v]);
            ctx.emit_pure(CorePureOp::BoolNot, vec![diff])
        }
        CondCode::LT => {
            let n = ctx.read_loc(Arm64Loc::FlagN);
            let v = ctx.read_loc(Arm64Loc::FlagV);
            ctx.emit_pure(CorePureOp::BoolXor, vec![n, v])
        }
        CondCode::GT => {
            let z = ctx.read_loc(Arm64Loc::FlagZ);
            let nz = ctx.emit_pure(CorePureOp::BoolNot, vec![z]);
            let n = ctx.read_loc(Arm64Loc::FlagN);
            let v = ctx.read_loc(Arm64Loc::FlagV);
            let diff = ctx.emit_pure(CorePureOp::BoolXor, vec![n, v]);
            let ge = ctx.emit_pure(CorePureOp::BoolNot, vec![diff]);
            ctx.emit_pure(CorePureOp::BoolAnd, vec![nz, ge])
        }
        CondCode::LE => {
            let z = ctx.read_loc(Arm64Loc::FlagZ);
            if atom_bridge {
                let nz = ctx.emit_pure(CorePureOp::BoolNot, vec![z]);
                let n = ctx.read_loc(Arm64Loc::FlagN);
                let v = ctx.read_loc(Arm64Loc::FlagV);
                let diff = ctx.emit_pure(CorePureOp::BoolXor, vec![n, v]);
                let ge = ctx.emit_pure(CorePureOp::BoolNot, vec![diff]);
                let gt = ctx.emit_pure(CorePureOp::BoolAnd, vec![nz, ge]);
                ctx.emit_pure(CorePureOp::BoolNot, vec![gt])
            } else {
                let n = ctx.read_loc(Arm64Loc::FlagN);
                let v = ctx.read_loc(Arm64Loc::FlagV);
                let lt = ctx.emit_pure(CorePureOp::BoolXor, vec![n, v]);
                ctx.emit_pure(CorePureOp::BoolOr, vec![z, lt])
            }
        }
        CondCode::AL | CondCode::NV => ctx.emit_pure(CorePureOp::ConstBool(true), vec![]),
    }
}

fn addr_mode_effects(
    addr: AddrMode,
    reads: &mut Vec<Arm64Loc>,
    writes: &mut Vec<Arm64Loc>,
    micro_ops: &mut usize,
) {
    match addr {
        AddrMode::Offset(rn, _) | AddrMode::UnscaledOffset(rn, _) => {
            if let Some(l) = Arm64Loc::from_reg(rn) {
                reads.push(l);
            }
        }
        AddrMode::PreIndex(rn, _) | AddrMode::PostIndex(rn, _) => {
            if let Some(l) = Arm64Loc::from_reg(rn) {
                reads.push(l);
                writes.push(l);
            }
            *micro_ops += 1;
        }
        AddrMode::RegOffset(rn, rm, _, _) => {
            if let Some(l) = Arm64Loc::from_reg(rn) {
                reads.push(l);
            }
            if let Some(l) = Arm64Loc::from_reg(rm) {
                reads.push(l);
            }
        }
    }
}

fn compute_addr_in_frame(
    ctx: &mut LowerCtx<Arm64Loc>,
    frame_plan: &Arm64FramePlan,
    off: u64,
    addr: AddrMode,
    access_bytes: i64,
) -> (VarId, Option<(Reg, VarId)>) {
    if let Some((slot, alloca_off)) = try_sp_alloca_mem(frame_plan, off, addr, access_bytes) {
        let ea = ctx.emit_pure(
            CorePureOp::AllocaAddr {
                slot,
                off: alloca_off,
            },
            vec![],
        );
        (ea, None)
    } else {
        compute_addr(ctx, addr)
    }
}

#[allow(clippy::too_many_arguments)]
fn is_loc_read_after(
    remaining: &[Arm64V4Insn],
    blk: &MachBlock<Arm64V4Insn>,
    frontend: &Arm64Frontend,
    cfg: &MachCfg<Arm64V4Insn, Arm64Loc>,
    entry_cc: &CallConv<Arm64Loc>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    analysis: &Arm64CfgAnalysis,
    ctx: &LowerCtx<Arm64Loc>,
    loc: Arm64Loc,
) -> bool {
    for insn in remaining {
        let eff = frontend.insn_effect_in_cfg_with_analysis(
            insn,
            cfg,
            entry_cc,
            cc_registry,
            analysis,
        );
        if eff.reads.contains(&loc) {
            return true;
        }
        if eff.writes.contains(&loc) || eff.kills.contains(&loc) {
            return false;
        }
    }
    if blk.succs.iter().any(|&s| ctx.block_params_contains(s, loc)) {
        return true;
    }
    frontend.exit_live_out(blk, cfg, entry_cc).contains(&loc)
}

fn compute_addr(
    ctx: &mut LowerCtx<Arm64Loc>,
    addr: AddrMode,
) -> (VarId, Option<(Reg, VarId)>) {
    match addr {
        AddrMode::Offset(rn, off) | AddrMode::UnscaledOffset(rn, off) => {
            let base = read_reg(ctx, rn, W::W64);
            if off == 0 {
                (base, None)
            } else {
                let c = ctx.emit_pure(CorePureOp::Const(W::W64, off), vec![]);
                let a = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![base, c]);
                (a, None)
            }
        }
        AddrMode::PreIndex(rn, off) => {
            let base = read_reg(ctx, rn, W::W64);
            let c = ctx.emit_pure(CorePureOp::Const(W::W64, off), vec![]);
            let updated = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![base, c]);
            write_reg(ctx, rn, W::W64, updated);
            (updated, None)
        }
        AddrMode::PostIndex(rn, off) => {
            let base = read_reg(ctx, rn, W::W64);
            let c = ctx.emit_pure(CorePureOp::Const(W::W64, off), vec![]);
            let updated = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![base, c]);
            (base, Some((rn, updated)))
        }
        AddrMode::RegOffset(rn, rm, ext, shift) => {
            let base = read_reg(ctx, rn, W::W64);
            let idx_raw = extend_reg(ctx, rm, ext, W::W64);
            let idx = if shift == 0 {
                idx_raw
            } else {
                let sh = ctx.emit_pure(CorePureOp::Const(W::W64, shift as u64), vec![]);
                ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, W::W64), vec![idx_raw, sh])
            };
            let a = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![base, idx]);
            (a, None)
        }
    }
}

fn extend_reg(ctx: &mut LowerCtx<Arm64Loc>, reg: Reg, ext: ExtendType, dst_w: W) -> VarId {
    let (src_w, signed) = match ext {
        ExtendType::UXTB => (W::W8, false),
        ExtendType::UXTH => (W::W16, false),
        ExtendType::UXTW => (W::W32, false),
        ExtendType::UXTX => (dst_w, false),
        ExtendType::SXTB => (W::W8, true),
        ExtendType::SXTH => (W::W16, true),
        ExtendType::SXTW => (W::W32, true),
        ExtendType::SXTX => (dst_w, true),
    };
    let raw = read_reg(ctx, reg, src_w);
    if src_w == dst_w {
        raw
    } else if signed {
        ctx.emit_pure(
            CorePureOp::Sext {
                src: src_w,
                dst: dst_w,
            },
            vec![raw],
        )
    } else {
        ctx.emit_pure(
            CorePureOp::Zext {
                src: src_w,
                dst: dst_w,
            },
            vec![raw],
        )
    }
}

fn apply_post_wb(ctx: &mut LowerCtx<Arm64Loc>, post_wb: Option<(Reg, VarId)>) {
    if let Some((rn, updated)) = post_wb {
        write_reg(ctx, rn, W::W64, updated);
    }
}

fn arm64_atom_call_surviving_loc_for(flavor: AbiFlavor, loc: Arm64Loc) -> bool {
    match flavor {
        AbiFlavor::Sysv => matches!(loc, Arm64Loc::Sp | Arm64Loc::X(19..=29)),
        AbiFlavor::FixedX18 => matches!(loc, Arm64Loc::Sp | Arm64Loc::X(18..=29)),
        AbiFlavor::GoInternal => matches!(loc, Arm64Loc::Sp | Arm64Loc::X(28) | Arm64Loc::X(29)),
    }
}

fn kill_non_atom_call_surviving_for(ctx: &mut LowerCtx<Arm64Loc>, flavor: AbiFlavor) {
    for loc in Arm64Loc::all_tracked() {
        if !arm64_atom_call_surviving_loc_for(flavor, loc) {
            ctx.kill_loc(loc);
        }
    }
}

fn kill_caller_saved_not_preserved(ctx: &mut LowerCtx<Arm64Loc>, cc: &CallConv<Arm64Loc>) {
    for loc in Arm64Loc::all_tracked() {
        if !cc.preserved_locs.contains(&loc) {
            ctx.kill_loc(loc);
        }
    }
}

fn resolve_bl_call_conv_for(
    sym_name: &str,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    flavor: AbiFlavor,
) -> InferredCallConv<Arm64Loc> {
    cc_registry.resolve(sym_name, |builtin| {
        let (a, r, nr) = builtin.unwrap_or((2, 1, false));
        let cc = if flavor == AbiFlavor::GoInternal {
            go_internal_call_conv(format!("go_internal_{a}_{r}"), a, r, 0, 0, false, false, false)
        } else {
            aapcs64_call_conv(format!("aapcs64_{a}_{r}"), a, r, 0, 0, false)
        };
        InferredCallConv {
            cc,
            source: if builtin.is_some() {
                CallConvSource::BuiltinLibc
            } else {
                CallConvSource::DefaultAbi
            },
            is_noreturn: nr,
        }
    })
}

fn resolve_tail_call_conv_for(
    sym_name: &str,
    entry_cc: &CallConv<Arm64Loc>,
    cc_registry: &CallConvRegistry<Arm64Loc>,
    flavor: AbiFlavor,
) -> CallConv<Arm64Loc> {
    if let Some(inferred) = cc_registry.get(sym_name) {
        return inferred.cc.clone();
    }
    if let Some((a, r, _)) = vdec_core::call_conv::lookup_builtin_libc_arity(sym_name) {
        if flavor == AbiFlavor::GoInternal {
            return go_internal_call_conv(
                format!("go_internal_{a}_{r}"),
                a,
                r,
                0,
                0,
                false,
                false,
                false,
            );
        }
        return aapcs64_call_conv(format!("aapcs64_{a}_{r}"), a, r, 0, 0, false);
    }
    entry_cc.clone()
}

fn emit_cond_compare(
    ctx: &mut LowerCtx<Arm64Loc>,
    w: W,
    is_sub: bool,
    c: VarId,
    lhs: VarId,
    rhs: VarId,
    nzcv: u8,
) {
    let bop = if is_sub { BinOp::Sub } else { BinOp::Add };
    let res = ctx.emit_pure(CorePureOp::Bin(bop, w), vec![lhs, rhs]);
    let zero = ctx.emit_pure(CorePureOp::Const(w, 0), vec![]);
    let n_op = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Slt, w), vec![res, zero]);
    let z_op = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, w), vec![res, zero]);
    let (c_op, v_op) = if is_sub {
        let cf = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Uge, w), vec![lhs, rhs]);
        let vf = ctx.emit_pure(CorePureOp::Ovf(OvfPred::SubSigned, w), vec![lhs, rhs]);
        (cf, vf)
    } else {
        let cf = ctx.emit_pure(CorePureOp::Ovf(OvfPred::AddUnsigned, w), vec![lhs, rhs]);
        let vf = ctx.emit_pure(CorePureOp::Ovf(OvfPred::AddSigned, w), vec![lhs, rhs]);
        (cf, vf)
    };
    let n_imm = ctx.emit_pure(CorePureOp::ConstBool((nzcv & 8) != 0), vec![]);
    let z_imm = ctx.emit_pure(CorePureOp::ConstBool((nzcv & 4) != 0), vec![]);
    let c_imm = ctx.emit_pure(CorePureOp::ConstBool((nzcv & 2) != 0), vec![]);
    let v_imm = ctx.emit_pure(CorePureOp::ConstBool((nzcv & 1) != 0), vec![]);
    let n = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![c, n_op, n_imm]);
    let z = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![c, z_op, z_imm]);
    let cf = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![c, c_op, c_imm]);
    let vf = ctx.emit_pure(CorePureOp::Select(Ty::Bool), vec![c, v_op, v_imm]);
    ctx.write_loc(Arm64Loc::FlagN, n);
    ctx.write_loc(Arm64Loc::FlagZ, z);
    ctx.write_loc(Arm64Loc::FlagC, cf);
    ctx.write_loc(Arm64Loc::FlagV, vf);
}

/// Decode pure constant AdvSIMD modified-immediate encodings (`MOVI`, `MVNI`, `FMOV imm`)
/// from `Instr::SimdImmShift { immh: 0, .. }` into their exact 128-bit `V` register constant.
fn decode_simd_mod_imm_const(q: bool, op: bool, immb: u8, opcode: u8, rn: u8) -> Option<u128> {
    if (opcode & 1) != 0 {
        return None;
    }
    let cmode = (opcode >> 1) & 0xf;
    let imm8: u8 = ((immb & 0x7) << 5) | (rn & 0x1f);
    let rep64 = |lo: u64| -> u128 {
        if q {
            (lo as u128) | ((lo as u128) << 64)
        } else {
            lo as u128
        }
    };
    let rep32 = |v: u32| -> u128 { rep64((v as u64) | ((v as u64) << 32)) };
    let rep16 = |v: u16| -> u128 { rep32((v as u32) | ((v as u32) << 16)) };
    let rep8 = |v: u8| -> u128 { rep16((v as u16) | ((v as u16) << 8)) };

    match (op, cmode) {
        (false, 0 | 2 | 4 | 6) => Some(rep32((imm8 as u32) << ((cmode >> 1) * 8))),
        (false, 8 | 10) => Some(rep16((imm8 as u16) << (((cmode - 8) >> 1) * 8))),
        (false, 12) => Some(rep32(((imm8 as u32) << 8) | 0xff)),
        (false, 13) => Some(rep32(((imm8 as u32) << 16) | 0xffff)),
        (false, 14) => Some(rep8(imm8)),
        (true, 14) => {
            let mut lo = 0u64;
            for i in 0..8 {
                if ((imm8 >> i) & 1) != 0 {
                    lo |= 0xffu64 << (i * 8);
                }
            }
            Some(rep64(lo))
        }
        (true, 0 | 2 | 4 | 6) => Some(rep32(!((imm8 as u32) << ((cmode >> 1) * 8)))),
        (true, 8 | 10) => Some(rep16(!((imm8 as u16) << (((cmode - 8) >> 1) * 8)))),
        (true, 12) => Some(rep32(!(((imm8 as u32) << 8) | 0xff))),
        (true, 13) => Some(rep32(!(((imm8 as u32) << 16) | 0xffff))),
        (false, 15) => {
            let a = ((imm8 >> 7) & 1) as u32;
            let b = ((imm8 >> 6) & 1) as u32;
            let not_b = 1 - b;
            let cdefgh = (imm8 & 0x3f) as u32;
            let exp = (not_b << 7) | (if b != 0 { 0x7c } else { 0 }) | ((cdefgh >> 4) & 3);
            let frac = (cdefgh & 0xf) << 19;
            Some(rep32((a << 31) | (exp << 23) | frac))
        }
        (true, 15) if q => {
            let a = ((imm8 >> 7) & 1) as u64;
            let b = ((imm8 >> 6) & 1) as u64;
            let not_b = 1 - b;
            let cdefgh = (imm8 & 0x3f) as u64;
            let exp = (not_b << 10) | (if b != 0 { 0x3fc } else { 0 }) | ((cdefgh >> 4) & 3);
            let frac = (cdefgh & 0xf) << 48;
            Some(rep64((a << 63) | (exp << 52) | frac))
        }
        _ => None,
    }
}

/// Decode `INS Vd.<Ts>[dst], Vn.<Ts>[0]` (`q=1, op=1`) into `(lo_bit, width_bits)` for `InsertLane128`.
fn decode_simd_ins_elem_zero(imm5: u8, imm4: u8) -> Option<(u32, u32)> {
    let tz = imm5.trailing_zeros();
    if tz > 3 {
        return None;
    }
    let src_idx = imm4 >> tz;
    if src_idx != 0 {
        return None;
    }
    let width = 8u32 << tz;
    let dst_idx = (imm5 >> (tz + 1)) as u32;
    let lo = dst_idx * width;
    if lo + width <= 128 {
        Some((lo, width))
    } else {
        None
    }
}

fn emit_dynamic_raw_island(
    ctx: &mut LowerCtx<Arm64Loc>,
    spec: RawOpSpec,
    reads: &[Arm64Loc],
    writes: &[Arm64Loc],
) {
    let id = spec.id;
    let ret_tys = spec.ret_tys.clone();
    ctx.register_raw_op(spec);
    let args: Vec<VarId> = reads.iter().map(|&l| ctx.read_loc(l)).collect();
    let res = ctx.emit_op(ret_tys, Op::IsaRaw { id, args });
    for (&loc, v) in writes.iter().zip(res.into_iter()) {
        ctx.write_loc(loc, v);
    }
}

fn simd_scalar_memw_w(sz: SimdMemSize) -> Option<(MemW, W)> {
    match sz {
        SimdMemSize::B8 => Some((MemW::W8, W::W8)),
        SimdMemSize::H16 => Some((MemW::W16, W::W16)),
        SimdMemSize::S32 => Some((MemW::W32, W::W32)),
        SimdMemSize::D64 => Some((MemW::W64, W::W64)),
        SimdMemSize::Q128 => None,
    }
}

fn simd_mem_size_bytes(sz: SimdMemSize) -> u64 {
    match sz {
        SimdMemSize::B8 => 1,
        SimdMemSize::H16 => 2,
        SimdMemSize::S32 => 4,
        SimdMemSize::D64 => 8,
        SimdMemSize::Q128 => 16,
    }
}

fn emit_simd_load_val(ctx: &mut LowerCtx<Arm64Loc>, sz: SimdMemSize, addr: VarId) -> VarId {
    match simd_scalar_memw_w(sz) {
        None => ctx.emit_op(vec![Ty::V128], Op::Load { w: MemW::W128, addr })[0],
        Some((mw, w)) => {
            let raw = ctx.emit_op(vec![mw.val_ty()], Op::Load { w: mw, addr })[0];
            let spec = v128_from_scalar_spec(w);
            let id = spec.id;
            ctx.register_raw_op(spec);
            ctx.emit_op(vec![Ty::V128], Op::IsaRaw { id, args: vec![raw] })[0]
        }
    }
}

fn emit_simd_store_val(ctx: &mut LowerCtx<Arm64Loc>, sz: SimdMemSize, addr: VarId, v: VarId) {
    match simd_scalar_memw_w(sz) {
        None => {
            ctx.emit_op(vec![], Op::Store { w: MemW::W128, addr, val: v });
        }
        Some((mw, w)) => {
            let spec = v128_to_scalar_spec(w);
            let id = spec.id;
            ctx.register_raw_op(spec);
            let scalar = ctx.emit_op(vec![Ty::Int(w)], Op::IsaRaw { id, args: vec![v] })[0];
            ctx.emit_op(vec![], Op::Store { w: mw, addr, val: scalar });
        }
    }
}

/// Decode AdvSIMD `LD1`/`ST1` single-structure lane parameters matching `Arm64.validSimdLdSt1Single`,
/// `simdLdSt1SingleWidth`, and `simdLdSt1SingleLaneIdx`.
pub fn decode_simd_ldst1_single(
    q: bool,
    opcode: u8,
    s_bit: bool,
    size: u8,
) -> Option<(MemW, W, u8, u64)> {
    let q_u8 = q as u8;
    let s_u8 = s_bit as u8;
    if opcode == 0 {
        let idx = (q_u8 << 3) | (s_u8 << 2) | (size & 3);
        Some((MemW::W8, W::W8, idx, 1))
    } else if opcode == 2 && (size & 1) == 0 {
        let idx = (q_u8 << 2) | (s_u8 << 1) | ((size >> 1) & 1);
        Some((MemW::W16, W::W16, idx, 2))
    } else if opcode == 4 && size == 0 {
        let idx = (q_u8 << 1) | s_u8;
        Some((MemW::W32, W::W32, idx, 4))
    } else if opcode == 4 && size == 1 && !s_bit {
        Some((MemW::W64, W::W64, q_u8, 8))
    } else {
        None
    }
}

fn emit_simd_struct_addr(ctx: &mut LowerCtx<Arm64Loc>, ea_var: VarId, byte_off: u64) -> VarId {
    if byte_off == 0 {
        ea_var
    } else {
        let off_v = ctx.emit_pure(CorePureOp::Const(W::W64, byte_off), vec![]);
        ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![ea_var, off_v])
    }
}

fn emit_simd_post_idx(
    ctx: &mut LowerCtx<Arm64Loc>,
    rn_idx: u8,
    ea_var: VarId,
    rm: u8,
    total_bytes: u64,
) {
    let inc = if rm == 31 {
        ctx.emit_pure(CorePureOp::Const(W::W64, total_bytes), vec![])
    } else {
        ctx.read_loc(Arm64Loc::X(rm))
    };
    let next_ea = ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![ea_var, inc]);
    ctx.write_loc(Arm64Loc::X(rn_idx), next_ea);
}

/// Concrete block-entry frame state mirroring `ProofLib.Arm64.V4.Arm64BlockHints`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct Arm64FrameState {
    sp_offset: i64,
    saved_spills: BTreeMap<Arm64Loc, i64>,
    d64_spills: BTreeMap<Arm64Loc, i64>,
    ret_spilled: Option<i64>,
}

/// Non-saved local stack-frame alloca region derived by partitioning `[min_sp_offset, 0)`
/// around 8-byte callee-saved / return-address spill slots.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Arm64AllocaRegion {
    slot: AllocaId,
    offset_from_entry_sp: i64,
    size: u64,
    align: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MixedStpInfo {
    local_reg: Reg,
    local_ea_off: i64,
    is_pre: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MixedLdpInfo {
    saved_loc: Arm64Loc,
    local_reg: Reg,
    local_ea_off: i64,
    is_post: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GoFusedFrameOp {
    MediumPrologue { insn_len: usize },
    LargePrologue { insn_len: usize },
    LargeEpilogue { insn_len: usize },
}

impl GoFusedFrameOp {
    fn insn_len(self) -> usize {
        match self {
            GoFusedFrameOp::MediumPrologue { insn_len }
            | GoFusedFrameOp::LargePrologue { insn_len }
            | GoFusedFrameOp::LargeEpilogue { insn_len } => insn_len,
        }
    }

    fn kill_locs(self) -> &'static [Arm64Loc] {
        match self {
            GoFusedFrameOp::MediumPrologue { .. } => &[Arm64Loc::X(20), Arm64Loc::Sp],
            GoFusedFrameOp::LargePrologue { .. } => {
                &[Arm64Loc::X(27), Arm64Loc::X(20), Arm64Loc::Sp]
            }
            GoFusedFrameOp::LargeEpilogue { .. } => &[Arm64Loc::X(27), Arm64Loc::Sp],
        }
    }
}

/// Whole-CFG frame-state plan aligning `SUB`/`ADD SP`, callee-save `STP`/`LDP` & `STR`/`LDR`,
/// and SP-relative `allocaAddr` lowering with `Arm64RulesMem` / `Arm64RulesMemExt`.
#[derive(Debug, Clone, Default)]
struct Arm64FramePlan {
    atom_bridge: bool,
    abi_flavor: AbiFlavor,
    go_fp_red_zone: bool,
    uses_sp_above_entry: bool,
    block_entry_states: Vec<Option<Arm64FrameState>>,
    block_exit_states: Vec<Option<Arm64FrameState>>,
    all_uniform: bool,
    sp_adjust_offs: BTreeSet<u64>,
    go_fp_setup_offs: BTreeSet<u64>,
    go_fused_frame_offs: BTreeMap<u64, GoFusedFrameOp>,
    go_fused_skip_offs: BTreeSet<u64>,
    prologue_stp_offs: BTreeMap<u64, bool>,
    epilogue_ldp_offs: BTreeMap<u64, (Arm64Loc, Arm64Loc, bool)>,
    prologue_str_offs: BTreeMap<u64, bool>,
    epilogue_ldr_offs: BTreeMap<u64, (Arm64Loc, bool)>,
    prologue_d64_stp_offs: BTreeMap<u64, bool>,
    epilogue_d64_ldp_offs: BTreeMap<u64, (Arm64Loc, Arm64Loc, bool)>,
    prologue_d64_str_offs: BTreeMap<u64, bool>,
    epilogue_d64_ldr_offs: BTreeMap<u64, (Arm64Loc, bool)>,
    mixed_stp_offs: BTreeMap<u64, MixedStpInfo>,
    mixed_ldp_offs: BTreeMap<u64, MixedLdpInfo>,
    sp_at_insn: BTreeMap<u64, i64>,
    min_sp_offset: i64,
    frame_size: u64,
    frame_chunks: Vec<FrameChunkSpec>,
    init_free_slots: Vec<i64>,
    alloca_regions: Vec<Arm64AllocaRegion>,
    local_base_off: Option<i64>,
}

fn mem_access_bytes(instr: &Instr) -> Option<i64> {
    match *instr {
        Instr::Ldr { mw, .. } | Instr::Str { mw, .. } => Some(mem_width_to_memw(mw).bytes() as i64),
        Instr::Ldp { w, signed, .. } => Some(if w == RegWidth::W32 || signed { 8 } else { 16 }),
        Instr::Stp { w, .. } => Some(match w {
            RegWidth::W32 => 8,
            RegWidth::W64 => 16,
        }),
        Instr::LdrSimd { sz, .. } | Instr::StrSimd { sz, .. } => {
            Some(simd_mem_size_bytes(sz) as i64)
        }
        Instr::LdpSimd { sz, .. } | Instr::StpSimd { sz, .. } => {
            Some((simd_mem_size_bytes(sz) * 2) as i64)
        }
        _ => None,
    }
}

/// Materialize current `sp` (`sp_offset - local_base_off`) as `allocaAddr 0` in `atom_bridge`
/// mode so instructions reading `sp` (such as Go stack-split guards `CMP sp, x16` and
/// `SUBS x17, sp, #imm`) lower without requiring `Arm64Loc::Sp` as an SSA block parameter.
fn try_sp_alloca_base(plan: &Arm64FramePlan, off: u64) -> Option<(AllocaId, i64)> {
    if !plan.atom_bridge || !plan.all_uniform {
        return None;
    }
    let cur_sp_off = *plan.sp_at_insn.get(&off)?;
    let local_base_off = plan.local_base_off?;
    Some((0, cur_sp_off.checked_sub(local_base_off)?))
}

/// Resolve an SP-relative address materialization (`ADD`/`SUB Xd, SP, #imm`, `rd != SP`)
/// to `(slot, offset)` within the callee frame `[min_sp_offset, 0)` (or any signed offset
/// relative to `local_base_off` in `atom_bridge` mode, matching `checkSpAllocaAddrInsn`):
/// - Prefers the owning local region `[base, base + size)` (`size > 0`),
/// - Next accepts an exact region upper endpoint (including 0-byte anchors),
/// - Falls back to `slot 0` relative to `local_base_off` for intra-frame pointer setup
///   (e.g., `mov x29, sp` pointing at the saved frame record), matching `checkSpAllocaAddrInsn`.
/// Rejects out-of-frame / caller-stack addresses (`ea_off < min_sp_offset || ea_off >= 0`)
/// outside `atom_bridge` mode.
fn try_sp_alloca_addr(
    plan: &Arm64FramePlan,
    off: u64,
    signed_imm: i64,
) -> Option<(AllocaId, i64)> {
    if !plan.all_uniform {
        return None;
    }
    let cur_sp_off = *plan.sp_at_insn.get(&off)?;
    let ea_off = cur_sp_off.checked_add(signed_imm)?;
    if plan.atom_bridge {
        let allow_oob = ea_off >= 0 || plan.abi_flavor == AbiFlavor::GoInternal;
        if !allow_oob && ea_off < plan.min_sp_offset {
            return None;
        }
        let local_base_off = plan.local_base_off?;
        let alloca_off = ea_off.checked_sub(local_base_off)?;
        return Some((0, alloca_off));
    }
    if ea_off < plan.min_sp_offset || ea_off >= 0 {
        return None;
    }
    for r in &plan.alloca_regions {
        let r_end = r.offset_from_entry_sp.checked_add(r.size as i64)?;
        if r.size > 0 && r.offset_from_entry_sp <= ea_off && ea_off < r_end {
            return Some((r.slot, ea_off - r.offset_from_entry_sp));
        }
    }
    for r in &plan.alloca_regions {
        let r_end = r.offset_from_entry_sp.checked_add(r.size as i64)?;
        if ea_off == r_end {
            return Some((r.slot, ea_off - r.offset_from_entry_sp));
        }
    }
    let local_base_off = plan.local_base_off?;
    let alloca_off = ea_off.checked_sub(local_base_off)?;
    Some((0, alloca_off))
}

/// True when `BL disp` at `off` is an unrelocated self-recursive call targeting atom offset 0
/// (matching `ProofLib.Arm64.V4.checkArm64AtomSelfCall`).
fn is_unrelocated_self_bl(
    off: u64,
    disp: u64,
    reloc_by_off: &BTreeMap<u64, RelocInfo>,
    entry_off: u64,
) -> bool {
    !reloc_by_off.contains_key(&off) && entry_off == 0 && off.wrapping_add(disp) == 0
}

/// Match the 16-bit table load in a fused 6-instruction relative jump-table sequence
/// (`LDRH Wt`, `LDRSH Xt`, or `LDRSH Wt` with `UXTW #1` / `UXTX #1` / `LSL #1`).
fn match_jt_load16(instr: Instr) -> Option<(RegWidth, bool, Reg, Reg, Reg, ExtendType)> {
    match instr {
        Instr::Ldr {
            rw: rw @ RegWidth::W32,
            mw: MemWidth::H16,
            signed: false,
            rt,
            addr: AddrMode::RegOffset(base, idx, ext, 1),
        } => Some((rw, false, rt, base, idx, ext)),
        Instr::Ldr {
            rw: rw @ (RegWidth::W64 | RegWidth::W32),
            mw: MemWidth::H16,
            signed: true,
            rt,
            addr: AddrMode::RegOffset(base, idx, ext, 1),
        } => Some((rw, true, rt, base, idx, ext)),
        _ => None,
    }
}

/// Match the offset-addition instruction in a fused 6-instruction relative jump-table sequence
/// and return `(x_tgt, rn_add, rm_add, entry_signed, shift_amt)`.
fn match_jt_add(
    ldr_w: RegWidth,
    ldr_signed: bool,
    instr: Instr,
) -> Option<(Reg, Reg, Reg, bool, u8)> {
    match (ldr_w, ldr_signed, instr) {
        (
            RegWidth::W32,
            false,
            Instr::AddSubExt {
                w: RegWidth::W64,
                op: AddSubOp::ADD,
                set_flags: false,
                rd,
                rn,
                rm,
                ext: ExtendType::SXTH,
                shift,
            },
        ) => Some((rd, rn, rm, true, shift)),
        (
            RegWidth::W32,
            false,
            Instr::AddSubShift {
                w: RegWidth::W64,
                op: AddSubOp::ADD,
                rd,
                rn,
                rm,
                sh: ShiftType::LSL,
                amt,
            },
        ) => Some((rd, rn, rm, false, amt)),
        (
            RegWidth::W32,
            false,
            Instr::AddSubExt {
                w: RegWidth::W64,
                op: AddSubOp::ADD,
                set_flags: false,
                rd,
                rn,
                rm,
                ext: ExtendType::UXTH | ExtendType::UXTW | ExtendType::UXTX,
                shift,
            },
        ) => Some((rd, rn, rm, false, shift)),
        (
            RegWidth::W64,
            true,
            Instr::AddSubShift {
                w: RegWidth::W64,
                op: AddSubOp::ADD,
                rd,
                rn,
                rm,
                sh: ShiftType::LSL,
                amt,
            },
        ) => Some((rd, rn, rm, true, amt)),
        (
            RegWidth::W64,
            true,
            Instr::AddSubExt {
                w: RegWidth::W64,
                op: AddSubOp::ADD,
                set_flags: false,
                rd,
                rn,
                rm,
                ext: ExtendType::SXTH | ExtendType::SXTW | ExtendType::SXTX,
                shift,
            },
        ) => Some((rd, rn, rm, true, shift)),
        (
            RegWidth::W32,
            true,
            Instr::AddSubExt {
                w: RegWidth::W64,
                op: AddSubOp::ADD,
                set_flags: false,
                rd,
                rn,
                rm,
                ext: ExtendType::SXTH | ExtendType::SXTW,
                shift,
            },
        ) => Some((rd, rn, rm, true, shift)),
        _ => None,
    }
}

/// Detect a fused 6-instruction relative jump-table sequence at the tail of `blk` matching
/// `ProofLib.Arm64.V4.checkArm64AtomJumpTable` (`hints.jumpTablesExt`):
/// `ADRP + ADD + {LDRH/LDRSH, ADR} + ADD(SXTH/SXTW/SXTX/UXTH/UXTW/UXTX/LSL #shift) + BR`.
fn detect_fused_jump_table_ext(
    blk: &MachBlock<Arm64V4Insn>,
    exit_state: Option<&Arm64FrameState>,
    entry_cc: &CallConv<Arm64Loc>,
    reloc_by_off: &BTreeMap<u64, RelocInfo>,
    jt: &Arm64SwitchTable,
) -> Option<FusedJumpTableExt> {
    let entries = jt.ext_entries.as_ref()?;
    if entries.len() != jt.arms.len() || entries.len() >= (1usize << 30) {
        return None;
    }
    let exit_st = exit_state?;
    let n = blk.insns.len();
    if n < 6 {
        return None;
    }
    let tail = &blk.insns[n - 6..];
    let (
        Arm64V4Insn::Leaf {
            off: o0,
            instr: Instr::Adr { is_page: true, rd: x_tbl, .. },
            ..
        },
        Arm64V4Insn::Leaf {
            off: o1,
            instr:
                Instr::AddSubImm {
                    w: RegWidth::W64,
                    op: AddSubOp::ADD,
                    rd: rd1,
                    rn: rn1,
                    shift12: false,
                    ..
                },
            ..
        },
        Arm64V4Insn::Leaf { off: o2, instr: i2, .. },
        Arm64V4Insn::Leaf { off: o3, instr: i3, .. },
        Arm64V4Insn::Leaf { off: o4, instr: i4, .. },
        Arm64V4Insn::Leaf {
            off: o5,
            instr: Instr::Br(br_rn),
            ..
        },
    ) = (&tail[0], &tail[1], &tail[2], &tail[3], &tail[4], &tail[5])
    else {
        return None;
    };
    if *o0 % 4 != 0
        || *o1 != *o0 + 4
        || *o2 != *o0 + 8
        || *o3 != *o0 + 12
        || *o4 != *o0 + 16
        || *o5 != *o0 + 20
    {
        return None;
    }
    let r0 = reloc_by_off.get(o0)?;
    let r1 = reloc_by_off.get(o1)?;
    if r0.kind != RelocKind::PageHi
        || r1.kind != RelocKind::PageLoAdd
        || r0.sym_name != r1.sym_name
        || r0.addend != r1.addend
        || r0.is_local_atom != r1.is_local_atom
    {
        return None;
    }
    if reloc_by_off.contains_key(o2)
        || reloc_by_off.contains_key(o3)
        || reloc_by_off.contains_key(o4)
        || reloc_by_off.contains_key(o5)
    {
        return None;
    }
    let (adr_first, ldr_w, ldr_signed, rt_off, base_tbl, idx_reg, ext_idx, x_anchor, anchor_off) =
        if let (
            Some((lw, ls, rt, base, idx, ext)),
            Instr::Adr { is_page: false, rd: x_anc, imm: adr_imm },
        ) = (match_jt_load16(*i2), *i3)
        {
            (
                false,
                lw,
                ls,
                rt,
                base,
                idx,
                ext,
                x_anc,
                (*o3 as i64).wrapping_add(adr_imm) as u64,
            )
        } else if let (
            Instr::Adr { is_page: false, rd: x_anc, imm: adr_imm },
            Some((lw, ls, rt, base, idx, ext)),
        ) = (*i2, match_jt_load16(*i3))
        {
            (
                true,
                lw,
                ls,
                rt,
                base,
                idx,
                ext,
                x_anc,
                (*o2 as i64).wrapping_add(adr_imm) as u64,
            )
        } else {
            return None;
        };
    let (x_tgt, rn_add, rm_add, entry_signed, shift_amt) = match_jt_add(ldr_w, ldr_signed, *i4)?;
    let alias_ok = if adr_first {
        x_anchor != *x_tbl && x_anchor != idx_reg && rt_off != x_anchor
    } else {
        x_anchor != rt_off
    };
    if *rd1 != *x_tbl
        || *rn1 != *x_tbl
        || !matches!(ext_idx, ExtendType::UXTW | ExtendType::UXTX)
        || base_tbl != *x_tbl
        || idx_reg == *x_tbl
        || !alias_ok
        || rn_add != x_anchor
        || rm_add != rt_off
        || *br_rn != x_tgt
        || shift_amt >= 64
    {
        return None;
    }
    let gpr_loc = |r: Reg| -> Option<Arm64Loc> {
        match r {
            Reg::Gpr(k) if k <= 30 => Some(Arm64Loc::X(k)),
            _ => None,
        }
    };
    let tbl_loc = gpr_loc(*x_tbl)?;
    let idx_loc = gpr_loc(idx_reg)?;
    let off_loc = gpr_loc(rt_off)?;
    let anchor_loc = gpr_loc(x_anchor)?;
    let tgt_loc = gpr_loc(x_tgt)?;
    let clobber_locs = [tbl_loc, off_loc, anchor_loc, tgt_loc];
    for loc in clobber_locs {
        if loc == Arm64Loc::X(30) && exit_st.ret_spilled.is_none() {
            return None;
        }
        if entry_cc.preserved_locs.contains(&loc) && !exit_st.saved_spills.contains_key(&loc) {
            return None;
        }
    }
    for (&entry, &arm_off) in entries.iter().zip(jt.arms.iter()) {
        let disp = if entry_signed {
            ((entry as i16) as i64 as u64).wrapping_shl(shift_amt as u32)
        } else {
            (entry as u64).wrapping_shl(shift_amt as u32)
        };
        if anchor_off.wrapping_add(disp) != arm_off {
            return None;
        }
    }
    Some(FusedJumpTableExt {
        adrp_off: *o0,
        idx_loc,
        clobber_locs,
        reloc_sym_name: r1.sym_name.clone(),
        reloc_addend: r1.addend,
        reloc_is_local_atom: r1.is_local_atom,
        entries: entries.clone(),
        arms: jt.arms.clone(),
    })
}

/// Emit `checkArm64AtomSwitch` assertion ops (`.stride` when uniform power-of-2 stride, else
/// `.table` select chain) right before `Term::Switch`. Returns `(is_stride, shift)`.
fn emit_atom_bridge_switch_ops(
    ctx: &mut LowerCtx<Arm64Loc>,
    self_sym: vdec_core::ir::SymId,
    tgt_v: VarId,
    idx_v: VarId,
    arms: &[u64],
) -> (bool, usize) {
    if arms.is_empty() {
        return (true, 0);
    }
    let stride_shift = if arms.len() == 1 {
        Some(0usize)
    } else {
        let step = arms[1].wrapping_sub(arms[0]);
        if step.is_power_of_two() {
            let sh = step.trailing_zeros() as usize;
            if sh < 64
                && arms
                    .iter()
                    .enumerate()
                    .all(|(i, &a)| a == arms[0].wrapping_add((i as u64).wrapping_shl(sh as u32)))
            {
                Some(sh)
            } else {
                None
            }
        } else {
            None
        }
    };
    if let Some(shift) = stride_shift {
        let base_v = ctx.emit_pure(
            CorePureOp::SymAddr {
                sym: self_sym,
                addend: arms[0] as i64,
            },
            vec![],
        );
        let exp_v = if shift == 0 {
            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![base_v, idx_v])
        } else {
            let sh_v = ctx.emit_pure(CorePureOp::Const(W::W64, shift as u64), vec![]);
            let off_v = ctx.emit_pure(CorePureOp::Bin(BinOp::Shl, W::W64), vec![idx_v, sh_v]);
            ctx.emit_pure(CorePureOp::Bin(BinOp::Add, W::W64), vec![base_v, off_v])
        };
        let eq_v = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![tgt_v, exp_v]);
        ctx.emit_op(vec![], Op::Assert { cond: eq_v });
        return (true, shift);
    }
    let mut acc = ctx.emit_pure(
        CorePureOp::SymAddr {
            sym: self_sym,
            addend: arms[0] as i64,
        },
        vec![],
    );
    for (i, &arm_off) in arms.iter().enumerate().skip(1) {
        let ci = ctx.emit_pure(CorePureOp::Const(W::W64, i as u64), vec![]);
        let cond = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![idx_v, ci]);
        let ai = ctx.emit_pure(
            CorePureOp::SymAddr {
                sym: self_sym,
                addend: arm_off as i64,
            },
            vec![],
        );
        acc = ctx.emit_pure(CorePureOp::Select(Ty::Int(W::W64)), vec![cond, ai, acc]);
    }
    let eq_v = ctx.emit_pure(CorePureOp::Cmp(CmpPred::Eq, W::W64), vec![tgt_v, acc]);
    ctx.emit_op(vec![], Op::Assert { cond: eq_v });
    (false, 0)
}

/// Resolve an SP-relative post-indexed store `STR rt, [sp], #imm` (such as inline stack probes
/// `str xzr, [sp], #-imm` for frames > 4096B) whose pre-update access `[sp, sp + access_bytes)`
/// lies strictly inside a single non-empty local `Arm64AllocaRegion`.
fn try_sp_alloca_str_post(
    plan: &Arm64FramePlan,
    off: u64,
    addr: AddrMode,
    access_bytes: i64,
) -> Option<(AllocaId, i64)> {
    if !plan.all_uniform || access_bytes <= 0 {
        return None;
    }
    let AddrMode::PostIndex(Reg::Sp, _) = addr else {
        return None;
    };
    let cur_sp_off = *plan.sp_at_insn.get(&off)?;
    if cur_sp_off.rem_euclid(16) != 0 {
        return None;
    }
    let ea_off = cur_sp_off;
    let ea_end = ea_off.checked_add(access_bytes)?;
    for r in &plan.alloca_regions {
        if r.size == 0 {
            continue;
        }
        let r_end = r.offset_from_entry_sp.checked_add(r.size as i64)?;
        if r.offset_from_entry_sp <= ea_off && ea_end <= r_end {
            if plan.atom_bridge {
                let local_base_off = plan.local_base_off?;
                return Some((0, ea_off.checked_sub(local_base_off)?));
            }
            return Some((r.slot, ea_off - r.offset_from_entry_sp));
        }
    }
    None
}

/// Resolve an SP-relative memory access `[sp, #imm]` of width `access_bytes` strictly inside
/// a single non-empty local `Arm64AllocaRegion` (`[ea_off, ea_off + access_bytes) ⊆ [base, base + size)`).
/// Rejects caller-stack arguments (`ea_off >= 0`), saved-register overlaps, and straddling accesses.
fn try_sp_alloca_mem(
    plan: &Arm64FramePlan,
    off: u64,
    addr: AddrMode,
    access_bytes: i64,
) -> Option<(AllocaId, i64)> {
    if !plan.all_uniform || access_bytes <= 0 {
        return None;
    }
    let imm = match addr {
        AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm) => imm as i64,
        _ => return None,
    };
    let cur_sp_off = *plan.sp_at_insn.get(&off)?;
    if cur_sp_off.rem_euclid(16) != 0 {
        return None;
    }
    let ea_off = cur_sp_off.checked_add(imm)?;
    let ea_end = ea_off.checked_add(access_bytes)?;
    for r in &plan.alloca_regions {
        if r.size == 0 {
            continue;
        }
        let r_end = r.offset_from_entry_sp.checked_add(r.size as i64)?;
        if r.offset_from_entry_sp <= ea_off && ea_end <= r_end {
            if plan.atom_bridge {
                let local_base_off = plan.local_base_off?;
                return Some((0, ea_off.checked_sub(local_base_off)?));
            }
            return Some((r.slot, ea_off - r.offset_from_entry_sp));
        }
    }
    if plan.atom_bridge && ea_off >= 0 {
        let local_base_off = plan.local_base_off?;
        return Some((0, ea_off.checked_sub(local_base_off)?));
    }
    None
}

fn try_step_prologue_str(
    cc: &CallConv<Arm64Loc>,
    fs: &Arm64FrameState,
    rt: Reg,
    addr: AddrMode,
) -> Option<(bool, Arm64FrameState)> {
    let (ea_off, new_sp_off, is_pre) = match addr {
        AddrMode::PreIndex(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            (off, off, true)
        }
        AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            (off, fs.sp_offset, false)
        }
        _ => return None,
    };
    let loc = Arm64Loc::from_reg(rt)?;
    if loc == Arm64Loc::Sp {
        return None;
    }
    let mut next = fs.clone();
    if loc == Arm64Loc::X(30) && next.ret_spilled.is_none() {
        next.ret_spilled = Some(ea_off);
    } else if is_saved_in_reg(cc, &next, loc) {
        next.saved_spills.insert(loc, ea_off);
    } else {
        return None;
    }
    next.sp_offset = new_sp_off;
    Some((is_pre, next))
}

fn try_step_epilogue_ldr(
    cc: &CallConv<Arm64Loc>,
    fs: &Arm64FrameState,
    rt: Reg,
    addr: AddrMode,
) -> Option<(Arm64Loc, bool, Arm64FrameState)> {
    let (ea_off, new_sp_off, is_post) = match addr {
        AddrMode::PostIndex(Reg::Sp, imm) => {
            let new_off = fs.sp_offset.checked_add(imm as i64)?;
            (fs.sp_offset, new_off, true)
        }
        AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            (off, fs.sp_offset, false)
        }
        _ => return None,
    };
    let loc = Arm64Loc::from_reg(rt)?;
    if loc == Arm64Loc::Sp || is_saved_in_reg(cc, fs, loc) {
        return None;
    }
    if fs.ret_spilled.is_none() && loc == Arm64Loc::X(30) {
        return None;
    }
    let mut next = fs.clone();
    if loc == Arm64Loc::X(30) && next.ret_spilled == Some(ea_off) {
        next.ret_spilled = None;
    } else if next.saved_spills.get(&loc).copied() == Some(ea_off) {
        next.saved_spills.remove(&loc);
    } else {
        return None;
    }
    next.sp_offset = new_sp_off;
    Some((loc, is_post, next))
}

fn is_arm64_d8_to_15(vt: u8) -> bool {
    (8..=15).contains(&vt)
}

fn is_saved_in_reg(cc: &CallConv<Arm64Loc>, fs: &Arm64FrameState, loc: Arm64Loc) -> bool {
    loc != Arm64Loc::Sp
        && cc.preserved_locs.contains(&loc)
        && !fs.saved_spills.contains_key(&loc)
        && !fs.d64_spills.contains_key(&loc)
}

fn try_step_prologue_d64_str(
    cc: &CallConv<Arm64Loc>,
    fs: &Arm64FrameState,
    vt: u8,
    addr: AddrMode,
) -> Option<(bool, Arm64FrameState)> {
    if !is_arm64_d8_to_15(vt) || fs.sp_offset.rem_euclid(16) != 0 {
        return None;
    }
    let (ea_off, new_sp_off, is_pre) = match addr {
        AddrMode::PreIndex(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            if off >= fs.sp_offset {
                return None;
            }
            (off, off, true)
        }
        AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            (off, fs.sp_offset, false)
        }
        _ => return None,
    };
    if ea_off.checked_add(8)? > 0 || is_saved_slot_occupied(fs, ea_off) {
        return None;
    }
    let loc = Arm64Loc::V(vt);
    if !is_saved_in_reg(cc, fs, loc) {
        return None;
    }
    let mut next = fs.clone();
    next.d64_spills.insert(loc, ea_off);
    next.sp_offset = new_sp_off;
    Some((is_pre, next))
}

fn try_step_prologue_d64_stp(
    cc: &CallConv<Arm64Loc>,
    fs: &Arm64FrameState,
    vt1: u8,
    vt2: u8,
    addr: AddrMode,
) -> Option<(bool, Arm64FrameState)> {
    if vt1 == vt2
        || !is_arm64_d8_to_15(vt1)
        || !is_arm64_d8_to_15(vt2)
        || fs.sp_offset.rem_euclid(16) != 0
    {
        return None;
    }
    let (ea_off, new_sp_off, is_pre) = match addr {
        AddrMode::PreIndex(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            if off >= fs.sp_offset {
                return None;
            }
            (off, off, true)
        }
        AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            (off, fs.sp_offset, false)
        }
        _ => return None,
    };
    let ea_off2 = ea_off.checked_add(8)?;
    if ea_off2.checked_add(8)? > 0
        || is_saved_slot_occupied(fs, ea_off)
        || is_saved_slot_occupied(fs, ea_off2)
    {
        return None;
    }
    let l1 = Arm64Loc::V(vt1);
    let l2 = Arm64Loc::V(vt2);
    if !is_saved_in_reg(cc, fs, l1) || !is_saved_in_reg(cc, fs, l2) {
        return None;
    }
    let mut next = fs.clone();
    next.d64_spills.insert(l1, ea_off);
    next.d64_spills.insert(l2, ea_off2);
    next.sp_offset = new_sp_off;
    Some((is_pre, next))
}

fn try_step_epilogue_d64_ldr(
    fs: &Arm64FrameState,
    vt: u8,
    addr: AddrMode,
) -> Option<(Arm64Loc, bool, Arm64FrameState)> {
    if !is_arm64_d8_to_15(vt) || fs.sp_offset.rem_euclid(16) != 0 {
        return None;
    }
    let (ea_off, new_sp_off, is_post) = match addr {
        AddrMode::PostIndex(Reg::Sp, imm) => {
            let new_off = fs.sp_offset.checked_add(imm as i64)?;
            (fs.sp_offset, new_off, true)
        }
        AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            (off, fs.sp_offset, false)
        }
        _ => return None,
    };
    let loc = Arm64Loc::V(vt);
    if fs.d64_spills.get(&loc).copied() != Some(ea_off) {
        return None;
    }
    let mut next = fs.clone();
    next.d64_spills.remove(&loc);
    next.sp_offset = new_sp_off;
    Some((loc, is_post, next))
}

fn try_step_epilogue_d64_ldp(
    fs: &Arm64FrameState,
    vt1: u8,
    vt2: u8,
    addr: AddrMode,
) -> Option<(Arm64Loc, Arm64Loc, bool, Arm64FrameState)> {
    if vt1 == vt2
        || !is_arm64_d8_to_15(vt1)
        || !is_arm64_d8_to_15(vt2)
        || fs.sp_offset.rem_euclid(16) != 0
    {
        return None;
    }
    let (ea_off, new_sp_off, is_post) = match addr {
        AddrMode::PostIndex(Reg::Sp, imm) => {
            let new_off = fs.sp_offset.checked_add(imm as i64)?;
            (fs.sp_offset, new_off, true)
        }
        AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            (off, fs.sp_offset, false)
        }
        _ => return None,
    };
    let ea_off2 = ea_off.checked_add(8)?;
    let l1 = Arm64Loc::V(vt1);
    let l2 = Arm64Loc::V(vt2);
    if fs.d64_spills.get(&l1).copied() != Some(ea_off)
        || fs.d64_spills.get(&l2).copied() != Some(ea_off2)
    {
        return None;
    }
    let mut next = fs.clone();
    next.d64_spills.remove(&l1);
    next.d64_spills.remove(&l2);
    next.sp_offset = new_sp_off;
    Some((l1, l2, is_post, next))
}

fn try_step_prologue_stp(
    cc: &CallConv<Arm64Loc>,
    fs: &Arm64FrameState,
    rt1: Reg,
    rt2: Reg,
    addr: AddrMode,
) -> Option<(bool, Arm64FrameState)> {
    if rt1 == rt2 {
        return None;
    }
    let (ea_off, new_sp_off, is_pre) = match addr {
        AddrMode::PreIndex(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            (off, off, true)
        }
        AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            (off, fs.sp_offset, false)
        }
        _ => return None,
    };
    let mut next = fs.clone();
    for (reg, slot_off) in [(rt1, ea_off), (rt2, ea_off.checked_add(8)?)] {
        let loc = Arm64Loc::from_reg(reg)?;
        if loc == Arm64Loc::Sp {
            return None;
        }
        if loc == Arm64Loc::X(30) && next.ret_spilled.is_none() {
            next.ret_spilled = Some(slot_off);
        } else if is_saved_in_reg(cc, &next, loc) {
            next.saved_spills.insert(loc, slot_off);
        } else {
            return None;
        }
    }
    next.sp_offset = new_sp_off;
    Some((is_pre, next))
}

fn try_step_epilogue_ldp(
    cc: &CallConv<Arm64Loc>,
    fs: &Arm64FrameState,
    rt1: Reg,
    rt2: Reg,
    addr: AddrMode,
) -> Option<(Arm64Loc, Arm64Loc, bool, Arm64FrameState)> {
    if rt1 == rt2 {
        return None;
    }
    let (ea_off, new_sp_off, is_post) = match addr {
        AddrMode::PostIndex(Reg::Sp, imm) => {
            let new_off = fs.sp_offset.checked_add(imm as i64)?;
            (fs.sp_offset, new_off, true)
        }
        AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            (off, fs.sp_offset, false)
        }
        _ => return None,
    };
    let l1 = Arm64Loc::from_reg(rt1)?;
    let l2 = Arm64Loc::from_reg(rt2)?;
    if l1 == Arm64Loc::Sp || l2 == Arm64Loc::Sp {
        return None;
    }
    if is_saved_in_reg(cc, fs, l1) || is_saved_in_reg(cc, fs, l2) {
        return None;
    }
    if fs.ret_spilled.is_none() && (l1 == Arm64Loc::X(30) || l2 == Arm64Loc::X(30)) {
        return None;
    }
    let mut next = fs.clone();
    for (loc, slot_off) in [(l1, ea_off), (l2, ea_off.checked_add(8)?)] {
        if loc == Arm64Loc::X(30) && next.ret_spilled == Some(slot_off) {
            next.ret_spilled = None;
        } else if next.saved_spills.get(&loc).copied() == Some(slot_off) {
            next.saved_spills.remove(&loc);
        } else {
            return None;
        }
    }
    next.sp_offset = new_sp_off;
    Some((l1, l2, is_post, next))
}

fn resolve_mixed_local_alloca(plan: &Arm64FramePlan, local_ea_off: i64) -> Option<(AllocaId, i64)> {
    if !plan.all_uniform {
        return None;
    }
    let ea_end = local_ea_off.checked_add(8)?;
    for r in &plan.alloca_regions {
        if r.size == 0 {
            continue;
        }
        let r_end = r.offset_from_entry_sp.checked_add(r.size as i64)?;
        if r.offset_from_entry_sp <= local_ea_off && ea_end <= r_end {
            if plan.atom_bridge {
                let local_base_off = plan.local_base_off?;
                return Some((0, local_ea_off.checked_sub(local_base_off)?));
            }
            return Some((r.slot, local_ea_off - r.offset_from_entry_sp));
        }
    }
    None
}

fn is_saved_slot_occupied(fs: &Arm64FrameState, slot_off: i64) -> bool {
    fs.ret_spilled == Some(slot_off)
        || fs.saved_spills.values().any(|&o| o == slot_off)
        || fs.d64_spills.values().any(|&o| o == slot_off)
}

fn try_step_mixed_stp(
    cc: &CallConv<Arm64Loc>,
    fs: &Arm64FrameState,
    rt1: Reg,
    rt2: Reg,
    addr: AddrMode,
) -> Option<(MixedStpInfo, Arm64FrameState)> {
    if rt1 == rt2 || fs.sp_offset.rem_euclid(16) != 0 {
        return None;
    }
    let (ea_off, new_sp_off, is_pre) = match addr {
        AddrMode::PreIndex(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            (off, off, true)
        }
        AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            (off, fs.sp_offset, false)
        }
        _ => return None,
    };
    let ea_off2 = ea_off.checked_add(8)?;
    // Both halves must lie strictly inside the callee frame (`< 0`).
    if ea_off2.checked_add(8)? > 0 {
        return None;
    }
    let try_half = |rt_saved: Reg,
                    rt_local: Reg,
                    saved_off: i64,
                    local_off: i64|
     -> Option<(MixedStpInfo, Arm64FrameState)> {
        if rt_local == Reg::Sp || is_saved_slot_occupied(fs, saved_off) {
            return None;
        }
        let loc_saved = Arm64Loc::from_reg(rt_saved)?;
        if loc_saved == Arm64Loc::Sp {
            return None;
        }
        let mut next = fs.clone();
        if loc_saved == Arm64Loc::X(30) && next.ret_spilled.is_none() {
            next.ret_spilled = Some(saved_off);
        } else if is_saved_in_reg(cc, &next, loc_saved) {
            next.saved_spills.insert(loc_saved, saved_off);
        } else {
            return None;
        }
        next.sp_offset = new_sp_off;
        Some((
            MixedStpInfo {
                local_reg: rt_local,
                local_ea_off: local_off,
                is_pre,
            },
            next,
        ))
    };
    try_half(rt1, rt2, ea_off, ea_off2).or_else(|| try_half(rt2, rt1, ea_off2, ea_off))
}

fn try_step_mixed_ldp(
    cc: &CallConv<Arm64Loc>,
    fs: &Arm64FrameState,
    rt1: Reg,
    rt2: Reg,
    addr: AddrMode,
) -> Option<(MixedLdpInfo, Arm64FrameState)> {
    if rt1 == rt2 || fs.sp_offset.rem_euclid(16) != 0 {
        return None;
    }
    let (ea_off, new_sp_off, is_post) = match addr {
        AddrMode::PostIndex(Reg::Sp, imm) => {
            let new_off = fs.sp_offset.checked_add(imm as i64)?;
            (fs.sp_offset, new_off, true)
        }
        AddrMode::Offset(Reg::Sp, imm) | AddrMode::UnscaledOffset(Reg::Sp, imm) => {
            let off = fs.sp_offset.checked_add(imm as i64)?;
            (off, fs.sp_offset, false)
        }
        _ => return None,
    };
    let ea_off2 = ea_off.checked_add(8)?;
    if ea_off2.checked_add(8)? > 0 {
        return None;
    }
    let try_half = |rt_saved: Reg,
                    rt_local: Reg,
                    saved_off: i64,
                    local_off: i64|
     -> Option<(MixedLdpInfo, Arm64FrameState)> {
        if rt_local == Reg::Sp {
            return None;
        }
        let loc_saved = Arm64Loc::from_reg(rt_saved)?;
        if loc_saved == Arm64Loc::Sp || is_saved_in_reg(cc, fs, loc_saved) {
            return None;
        }
        if fs.ret_spilled.is_none() && loc_saved == Arm64Loc::X(30) {
            return None;
        }
        if let Some(loc_local) = Arm64Loc::from_reg(rt_local) {
            if loc_local == Arm64Loc::Sp || is_saved_in_reg(cc, fs, loc_local) {
                return None;
            }
            if fs.ret_spilled.is_none() && loc_local == Arm64Loc::X(30) {
                return None;
            }
        }
        let mut next = fs.clone();
        if loc_saved == Arm64Loc::X(30) && next.ret_spilled == Some(saved_off) {
            next.ret_spilled = None;
        } else if next.saved_spills.get(&loc_saved).copied() == Some(saved_off) {
            next.saved_spills.remove(&loc_saved);
        } else {
            return None;
        }
        next.sp_offset = new_sp_off;
        Some((
            MixedLdpInfo {
                saved_loc: loc_saved,
                local_reg: rt_local,
                local_ea_off: local_off,
                is_post,
            },
            next,
        ))
    };
    try_half(rt1, rt2, ea_off, ea_off2).or_else(|| try_half(rt2, rt1, ea_off2, ea_off))
}

fn is_go_cold_callee(sym_name: &str, go_wb_cold: bool) -> bool {
    if sym_name.contains("runtime.morestack")
        || sym_name.contains("runtime.panic")
        || sym_name.contains("runtime.goPanic")
    {
        return true;
    }
    if go_wb_cold && sym_name.contains("runtime.gcWriteBarrier") {
        return true;
    }
    false
}

/// Automatically detect Go cold basic blocks (`runtime.morestack*`, `runtime.panic*` /
/// `runtime.goPanic*`, and optionally `runtime.gcWriteBarrier*`) BEFORE CFG/dominator/liveness,
/// so their backward retry branches (`B 0x0`) never create spurious back-edges into entry.
fn find_go_cold_block_offsets(
    bytes: &[u8],
    entry_off: u64,
    reloc_by_off: &BTreeMap<u64, &RelocInfo>,
    jump_tables: &BTreeMap<u64, Arm64SwitchTable>,
    existing_dead: &BTreeSet<u64>,
    go_wb_cold: bool,
) -> BTreeSet<u64> {
    let total_len = bytes.len() as u64;
    let has_any_cold_reloc = reloc_by_off
        .values()
        .any(|r| is_go_cold_callee(&r.sym_name, go_wb_cold));
    if !has_any_cold_reloc {
        return BTreeSet::new();
    }

    let decode_at = |off: u64| -> Option<Arm64V4Insn> {
        let i = off as usize;
        if i + 4 > bytes.len() || !off.is_multiple_of(4) {
            return None;
        }
        let word = u32::from_le_bytes([bytes[i], bytes[i + 1], bytes[i + 2], bytes[i + 3]]);
        decode_v4_word(word, off).ok()
    };

    let mut decoded_map: BTreeMap<u64, Arm64V4Insn> = BTreeMap::new();
    let mut leaders: BTreeSet<u64> = BTreeSet::new();
    leaders.insert(entry_off);
    let mut visited: BTreeSet<u64> = BTreeSet::new();
    let mut work: VecDeque<u64> = VecDeque::from([entry_off]);

    while let Some(off) = work.pop_front() {
        if existing_dead.contains(&off) {
            leaders.insert(off);
            continue;
        }
        if !visited.insert(off) {
            continue;
        }
        let Some(insn) = decode_at(off) else {
            continue;
        };
        let next_off = off + 4;
        match &insn {
            Arm64V4Insn::Trap { .. } => {}
            Arm64V4Insn::Leaf { instr, .. } => match *instr {
                Instr::B(imm) => {
                    if !reloc_by_off.contains_key(&off) {
                        let target = (off as i64).wrapping_add(imm as i64) as u64;
                        if target < total_len {
                            leaders.insert(target);
                            work.push_back(target);
                        }
                    }
                }
                Instr::BCond(_, imm) | Instr::Cbz { imm, .. } | Instr::Tbz { imm, .. } => {
                    let target = (off as i64).wrapping_add(imm as i64) as u64;
                    if target < total_len {
                        leaders.insert(target);
                        work.push_back(target);
                    }
                    if next_off < total_len {
                        leaders.insert(next_off);
                        work.push_back(next_off);
                    }
                }
                Instr::Ret(_) => {}
                Instr::Br(_) => {
                    if let Some(jt) = jump_tables.get(&off) {
                        for &tgt in &jt.arms {
                            if tgt < total_len {
                                leaders.insert(tgt);
                                work.push_back(tgt);
                            }
                        }
                    }
                }
                _ => {
                    if next_off < total_len {
                        work.push_back(next_off);
                    }
                }
            },
            _ => {
                if next_off < total_len {
                    work.push_back(next_off);
                }
            }
        }
        decoded_map.insert(off, insn);
    }

    let leader_vec: Vec<u64> = leaders.into_iter().collect();
    let mut dead: BTreeSet<u64> = existing_dead.clone();
    let mut blk_succs: BTreeMap<u64, (Vec<u64>, bool)> = BTreeMap::new();

    for (bi, &start_off) in leader_vec.iter().enumerate() {
        if dead.contains(&start_off) {
            continue;
        }
        let end_off = leader_vec.get(bi + 1).copied().unwrap_or(total_len);
        let mut cur = start_off;
        let mut has_cold_call = false;
        let mut last_insn: Option<&Arm64V4Insn> = None;
        while cur < end_off {
            let Some(insn) = decoded_map.get(&cur) else {
                break;
            };
            if matches!(
                insn,
                Arm64V4Insn::Leaf {
                    instr: Instr::Bl(_),
                    ..
                }
            ) && reloc_by_off
                .get(&cur)
                .is_some_and(|r| is_go_cold_callee(&r.sym_name, go_wb_cold))
            {
                has_cold_call = true;
            }
            last_insn = Some(insn);
            if insn.is_terminator() {
                break;
            }
            cur += 4;
        }
        if has_cold_call && start_off != entry_off {
            dead.insert(start_off);
            continue;
        }
        let mut succs = Vec::new();
        let mut is_exit = false;
        if let Some(last) = last_insn {
            let off = last.offset();
            let fallthrough = off + 4;
            match last {
                Arm64V4Insn::Trap { .. } => {}
                Arm64V4Insn::Leaf { instr, .. } => match *instr {
                    Instr::Ret(_) => is_exit = true,
                    Instr::Br(_) => {
                        if let Some(jt) = jump_tables.get(&off) {
                            for &tgt in &jt.arms {
                                if tgt < total_len && !succs.contains(&tgt) {
                                    succs.push(tgt);
                                }
                            }
                        } else {
                            is_exit = true;
                        }
                    }
                    Instr::B(imm) => {
                        if reloc_by_off.contains_key(&off) {
                            is_exit = true;
                        } else {
                            let target = (off as i64).wrapping_add(imm as i64) as u64;
                            if target < total_len {
                                succs.push(target);
                            } else {
                                is_exit = true;
                            }
                        }
                    }
                    Instr::BCond(_, imm) | Instr::Cbz { imm, .. } | Instr::Tbz { imm, .. } => {
                        let target = (off as i64).wrapping_add(imm as i64) as u64;
                        if target < total_len {
                            succs.push(target);
                        }
                        if fallthrough < total_len && !succs.contains(&fallthrough) {
                            succs.push(fallthrough);
                        }
                    }
                    _ => {
                        if fallthrough < total_len {
                            succs.push(fallthrough);
                        }
                    }
                },
                _ => {
                    if fallthrough < total_len {
                        succs.push(fallthrough);
                    }
                }
            }
        }
        blk_succs.insert(start_off, (succs, is_exit));
    }

    // Propagate deadness backward across cold setup stubs whose ONLY successor(s) are dead
    // (never marking `entry_off` or normal exit blocks dead).
    loop {
        let mut changed = false;
        for (&start_off, (succs, is_exit)) in &blk_succs {
            if start_off == entry_off || *is_exit || dead.contains(&start_off) {
                continue;
            }
            if !succs.is_empty() && succs.iter().all(|s| dead.contains(s)) {
                dead.insert(start_off);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    dead.difference(existing_dead).copied().collect()
}

fn is_go_fused_frame_continuation(insn: Option<&Arm64V4Insn>) -> bool {
    let Some(Arm64V4Insn::Leaf { instr, .. }) = insn else {
        return false;
    };
    match *instr {
        Instr::Stp {
            w: RegWidth::W64,
            rt1: Reg::Gpr(29),
            rt2: Reg::Gpr(30),
            addr: AddrMode::Offset(Reg::Gpr(20), off),
        } => (off as i64) == -8,
        Instr::AddSubImm {
            w: RegWidth::W64,
            op: AddSubOp::ADD,
            rd: Reg::Sp,
            rn: Reg::Gpr(20),
            imm12: 0,
            shift12: false,
        } => true,
        Instr::AddSubExt {
            w: RegWidth::W64,
            op: AddSubOp::SUB,
            set_flags: false,
            rd: Reg::Gpr(20),
            rn: Reg::Sp,
            rm: Reg::Gpr(27),
            ext: ExtendType::UXTX,
            shift: 0,
        } => true,
        Instr::AddSubExt {
            w: RegWidth::W64,
            op: AddSubOp::ADD,
            set_flags: false,
            rd: Reg::Sp,
            rn: Reg::Sp,
            rm: Reg::Gpr(27),
            ext: ExtendType::UXTX,
            shift: 0,
        } => true,
        Instr::MoveWide {
            w: RegWidth::W64,
            op: MoveWideOp::MOVK,
            rd: Reg::Gpr(27),
            ..
        } => true,
        _ => false,
    }
}

fn match_mov_const_x27(insns: &[Arm64V4Insn]) -> Option<(i64, usize)> {
    let Arm64V4Insn::Leaf {
        instr:
            Instr::MoveWide {
                w: RegWidth::W64,
                op: MoveWideOp::MOVZ,
                rd: Reg::Gpr(27),
                imm16,
                hw,
            },
        ..
    } = insns.first()?
    else {
        return None;
    };
    let mut val: u64 = (*imm16 as u64) << (*hw as u32);
    let mut used = 1usize;
    while let Some(Arm64V4Insn::Leaf {
        instr:
            Instr::MoveWide {
                w: RegWidth::W64,
                op: MoveWideOp::MOVK,
                rd: Reg::Gpr(27),
                imm16: k_imm,
                hw: k_hw,
            },
        ..
    }) = insns.get(used)
    {
        let sh = *k_hw as u32;
        val = (val & !(0xffffu64 << sh)) | ((*k_imm as u64) << sh);
        used += 1;
    }
    let bytes = i64::try_from(val).ok()?;
    if bytes > 0 && bytes % 16 == 0 {
        Some((bytes, used))
    } else {
        None
    }
}

fn try_match_go_fused_frame_op(
    entry_cc: &CallConv<Arm64Loc>,
    fs: &Arm64FrameState,
    insns: &[Arm64V4Insn],
) -> Option<(GoFusedFrameOp, Arm64FrameState)> {
    // 1. Medium Go prologue:
    //    `SUB x20, sp, #N; STP x29, x30, [x20, #-8]; MOV sp, x20`
    if fs.sp_offset == 0
        && fs.ret_spilled.is_none()
        && is_saved_in_reg(entry_cc, fs, Arm64Loc::X(29))
        && insns.len() >= 3
        && let (
            Arm64V4Insn::Leaf {
                instr:
                    Instr::AddSubImm {
                        w: RegWidth::W64,
                        op: AddSubOp::SUB,
                        rd: Reg::Gpr(20),
                        rn: Reg::Sp,
                        imm12,
                        shift12,
                    },
                ..
            },
            Arm64V4Insn::Leaf {
                instr:
                    Instr::Stp {
                        w: RegWidth::W64,
                        rt1: Reg::Gpr(29),
                        rt2: Reg::Gpr(30),
                        addr: AddrMode::Offset(Reg::Gpr(20), stp_off),
                    },
                ..
            },
            Arm64V4Insn::Leaf {
                instr:
                    Instr::AddSubImm {
                        w: RegWidth::W64,
                        op: AddSubOp::ADD,
                        rd: Reg::Sp,
                        rn: Reg::Gpr(20),
                        imm12: 0,
                        shift12: false,
                    },
                ..
            },
        ) = (&insns[0], &insns[1], &insns[2])
    {
        let n = (*imm12 as i64) << if *shift12 { 12 } else { 0 };
        if n > 0 && n % 16 == 0 && (*stp_off as i64) == -8 {
            let mut next = fs.clone();
            next.sp_offset = -n;
            next.ret_spilled = Some(-n);
            next.saved_spills.insert(Arm64Loc::X(29), -n - 8);
            return Some((GoFusedFrameOp::MediumPrologue { insn_len: 3 }, next));
        }
    }

    // 2. Large Go prologue:
    //    `MOVZ x27, #N [+ MOVK...]; SUB x20, sp, x27; STP x29, x30, [x20, #-8]; MOV sp, x20`
    if fs.sp_offset == 0
        && fs.ret_spilled.is_none()
        && is_saved_in_reg(entry_cc, fs, Arm64Loc::X(29))
        && let Some((n, mov_len)) = match_mov_const_x27(insns)
        && insns.len() >= mov_len + 3
        && let (
            Arm64V4Insn::Leaf {
                instr:
                    Instr::AddSubExt {
                        w: RegWidth::W64,
                        op: AddSubOp::SUB,
                        set_flags: false,
                        rd: Reg::Gpr(20),
                        rn: Reg::Sp,
                        rm: Reg::Gpr(27),
                        ext: ExtendType::UXTX,
                        shift: 0,
                    },
                ..
            },
            Arm64V4Insn::Leaf {
                instr:
                    Instr::Stp {
                        w: RegWidth::W64,
                        rt1: Reg::Gpr(29),
                        rt2: Reg::Gpr(30),
                        addr: AddrMode::Offset(Reg::Gpr(20), stp_off),
                    },
                ..
            },
            Arm64V4Insn::Leaf {
                instr:
                    Instr::AddSubImm {
                        w: RegWidth::W64,
                        op: AddSubOp::ADD,
                        rd: Reg::Sp,
                        rn: Reg::Gpr(20),
                        imm12: 0,
                        shift12: false,
                    },
                ..
            },
        ) = (&insns[mov_len], &insns[mov_len + 1], &insns[mov_len + 2])
        && (*stp_off as i64) == -8
    {
        let mut next = fs.clone();
        next.sp_offset = -n;
        next.ret_spilled = Some(-n);
        next.saved_spills.insert(Arm64Loc::X(29), -n - 8);
        return Some((
            GoFusedFrameOp::LargePrologue {
                insn_len: mov_len + 3,
            },
            next,
        ));
    }

    // 3. Large Go epilogue:
    //    `MOVZ x27, #N [+ MOVK...]; ADD sp, sp, x27`
    if fs.sp_offset < 0
        && let Some((n, mov_len)) = match_mov_const_x27(insns)
        && fs.sp_offset.checked_add(n) == Some(0)
        && insns.len() >= mov_len + 1
        && let Arm64V4Insn::Leaf {
            instr:
                Instr::AddSubExt {
                    w: RegWidth::W64,
                    op: AddSubOp::ADD,
                    set_flags: false,
                    rd: Reg::Sp,
                    rn: Reg::Sp,
                    rm: Reg::Gpr(27),
                    ext: ExtendType::UXTX,
                    shift: 0,
                },
            ..
        } = &insns[mov_len]
    {
        let mut next = fs.clone();
        next.sp_offset = 0;
        return Some((
            GoFusedFrameOp::LargeEpilogue {
                insn_len: mov_len + 1,
            },
            next,
        ));
    }

    None
}

fn step_arm64_frame_state_slice(
    entry_cc: &CallConv<Arm64Loc>,
    cur: &mut Arm64FrameState,
    insns: &[Arm64V4Insn],
    atom_bridge: bool,
    abi_flavor: AbiFlavor,
) {
    let mut i = 0usize;
    while i < insns.len() {
        if abi_flavor == AbiFlavor::GoInternal
            && let Some((fused, next)) = try_match_go_fused_frame_op(entry_cc, cur, &insns[i..])
        {
            *cur = next;
            i += fused.insn_len();
            continue;
        }
        step_arm64_frame_state(entry_cc, cur, &insns[i], atom_bridge);
        i += 1;
    }
}

fn step_arm64_frame_state(
    entry_cc: &CallConv<Arm64Loc>,
    cur: &mut Arm64FrameState,
    insn: &Arm64V4Insn,
    atom_bridge: bool,
) {
    if let Arm64V4Insn::StackProbeLoop {
        lim_reg,
        total_pages,
        ..
    } = *insn
    {
        if cur.sp_offset.rem_euclid(16) == 0
            && !is_saved_in_reg(entry_cc, cur, Arm64Loc::X(lim_reg))
            && (cur.ret_spilled.is_some() || lim_reg != 30)
        {
            cur.sp_offset = cur.sp_offset.wrapping_sub((total_pages as i64) * 4096);
        }
        return;
    }
    let Arm64V4Insn::Leaf { instr, .. } = insn else {
        return;
    };
    match *instr {
        Instr::AddSubImm {
            w: RegWidth::W64,
            op: AddSubOp::SUB | AddSubOp::ADD,
            rd: Reg::Sp,
            rn: Reg::Sp,
            imm12,
            shift12,
        } => {
            let imm = (imm12 as i64) << if shift12 { 12 } else { 0 };
            cur.sp_offset = if matches!(instr, Instr::AddSubImm { op: AddSubOp::SUB, .. }) {
                cur.sp_offset.wrapping_sub(imm)
            } else {
                cur.sp_offset.wrapping_add(imm)
            };
        }
        Instr::Stp {
            w: RegWidth::W64,
            rt1,
            rt2,
            addr,
        } => {
            if let Some((_, next)) = try_step_prologue_stp(entry_cc, cur, rt1, rt2, addr) {
                *cur = next;
            } else if let Some((_, next)) = try_step_mixed_stp(entry_cc, cur, rt1, rt2, addr) {
                *cur = next;
            }
        }
        Instr::Ldp {
            w: RegWidth::W64,
            signed: false,
            rt1,
            rt2,
            addr,
        } => {
            if let Some((_, _, _, next)) = try_step_epilogue_ldp(entry_cc, cur, rt1, rt2, addr) {
                *cur = next;
            } else if let Some((_, next)) = try_step_mixed_ldp(entry_cc, cur, rt1, rt2, addr) {
                *cur = next;
            }
        }
        Instr::Str { mw, rt, addr } => {
            if mw == MemWidth::X64
                && let Some((_, next)) = try_step_prologue_str(entry_cc, cur, rt, addr)
            {
                *cur = next;
            } else if let AddrMode::PostIndex(Reg::Sp, imm) = addr
                && cur.sp_offset < 0
                && cur.sp_offset.rem_euclid(16) == 0
            {
                cur.sp_offset = cur.sp_offset.wrapping_add(imm as i64);
            }
        }
        Instr::Ldr {
            rw: RegWidth::W64,
            mw: MemWidth::X64,
            signed: false,
            rt,
            addr,
        } => {
            if let Some((_, _, next)) = try_step_epilogue_ldr(entry_cc, cur, rt, addr) {
                *cur = next;
            }
        }
        Instr::StpSimd {
            sz: SimdMemSize::D64,
            vt1,
            vt2,
            addr,
        } if atom_bridge => {
            if let Some((_, next)) = try_step_prologue_d64_stp(entry_cc, cur, vt1, vt2, addr) {
                *cur = next;
            }
        }
        Instr::LdpSimd {
            sz: SimdMemSize::D64,
            vt1,
            vt2,
            addr,
        } if atom_bridge => {
            if let Some((_, _, _, next)) = try_step_epilogue_d64_ldp(cur, vt1, vt2, addr) {
                *cur = next;
            }
        }
        Instr::StrSimd {
            sz: SimdMemSize::D64,
            vt,
            addr,
        } if atom_bridge => {
            if let Some((_, next)) = try_step_prologue_d64_str(entry_cc, cur, vt, addr) {
                *cur = next;
            }
        }
        Instr::LdrSimd {
            sz: SimdMemSize::D64,
            vt,
            addr,
        } if atom_bridge => {
            if let Some((_, _, next)) = try_step_epilogue_d64_ldr(cur, vt, addr) {
                *cur = next;
            }
        }
        _ => {}
    }
}

fn analyze_arm64_frame_states(
    cfg: &MachCfg<Arm64V4Insn, Arm64Loc>,
    entry_cc: &CallConv<Arm64Loc>,
) -> Arm64FramePlan {
    analyze_arm64_frame_states_with_mode(cfg, entry_cc, false, AbiFlavor::Sysv)
}

fn analyze_arm64_frame_states_with_mode(
    cfg: &MachCfg<Arm64V4Insn, Arm64Loc>,
    entry_cc: &CallConv<Arm64Loc>,
    atom_bridge: bool,
    abi_flavor: AbiFlavor,
) -> Arm64FramePlan {
    let n = cfg.blocks.len();
    let id_to_idx: BTreeMap<BlockId, usize> = cfg
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let mut entry_states: Vec<Option<Arm64FrameState>> = vec![None; n];
    let mut conflicted = vec![false; n];
    let mut queue = VecDeque::new();
    let mut poison_queue = VecDeque::new();
    if let Some(&entry_idx) = id_to_idx.get(&cfg.entry) {
        entry_states[entry_idx] = Some(Arm64FrameState::default());
        queue.push_back(entry_idx);
    }

    while let Some(bi) = queue.pop_front() {
        if conflicted[bi] {
            continue;
        }
        let Some(mut cur) = entry_states[bi].clone() else {
            continue;
        };
        step_arm64_frame_state_slice(entry_cc, &mut cur, &cfg.blocks[bi].insns, atom_bridge, abi_flavor);
        for succ_id in &cfg.blocks[bi].succs {
            if let Some(&si) = id_to_idx.get(succ_id) {
                if conflicted[si] {
                    continue;
                }
                match &entry_states[si] {
                    None => {
                        entry_states[si] = Some(cur.clone());
                        queue.push_back(si);
                    }
                    Some(existing) if existing == &cur => {}
                    Some(_) => {
                        conflicted[si] = true;
                        entry_states[si] = None;
                        poison_queue.push_back(si);
                    }
                }
            }
        }
    }

    // Propagate frame-state conflicts transitively to all reachable descendants.
    while let Some(pi) = poison_queue.pop_front() {
        for succ_id in &cfg.blocks[pi].succs {
            if let Some(&di) = id_to_idx.get(succ_id)
                && !conflicted[di]
            {
                conflicted[di] = true;
                entry_states[di] = None;
                poison_queue.push_back(di);
            }
        }
    }

    let mut plan = Arm64FramePlan {
        atom_bridge,
        abi_flavor,
        block_entry_states: entry_states.clone(),
        block_exit_states: vec![None; n],
        all_uniform: !conflicted.iter().any(|&c| c) && entry_states.iter().all(|s| s.is_some()),
        ..Arm64FramePlan::default()
    };

    let mut all_saved_slot_offs: BTreeSet<i64> = BTreeSet::new();
    let mut sp_rel_addr_eas: Vec<i64> = Vec::new();
    let mut sp_rel_mem_intervals: Vec<(i64, i64)> = Vec::new();
    let mut sp_base_materialized = false;
    let record_saved = |fs: &Arm64FrameState, slots: &mut BTreeSet<i64>| {
        for &off in fs.saved_spills.values() {
            slots.insert(off);
        }
        for &off in fs.d64_spills.values() {
            slots.insert(off);
        }
        if let Some(off) = fs.ret_spilled {
            slots.insert(off);
        }
    };

    for (bi, blk) in cfg.blocks.iter().enumerate() {
        let Some(mut cur) = entry_states[bi].clone() else {
            continue;
        };
        plan.min_sp_offset = plan.min_sp_offset.min(cur.sp_offset);
        record_saved(&cur, &mut all_saved_slot_offs);
        let mut ii = 0usize;
        while ii < blk.insns.len() {
            if abi_flavor == AbiFlavor::GoInternal
                && let Some((fused, next)) =
                    try_match_go_fused_frame_op(entry_cc, &cur, &blk.insns[ii..])
            {
                let start_off = blk.insns[ii].offset();
                plan.sp_at_insn.insert(start_off, cur.sp_offset);
                plan.go_fused_frame_offs.insert(start_off, fused);
                for k in 1..fused.insn_len() {
                    plan.go_fused_skip_offs.insert(blk.insns[ii + k].offset());
                }
                cur = next;
                plan.min_sp_offset = plan.min_sp_offset.min(cur.sp_offset);
                record_saved(&cur, &mut all_saved_slot_offs);
                ii += fused.insn_len();
                continue;
            }
            let insn = &blk.insns[ii];
            ii += 1;
            if let Arm64V4Insn::StackProbeLoop {
                off,
                lim_reg,
                total_pages,
                step_pages,
                ..
            } = *insn
            {
                if cur.sp_offset.rem_euclid(16) == 0
                    && !is_saved_in_reg(entry_cc, &cur, Arm64Loc::X(lim_reg))
                    && (cur.ret_spilled.is_some() || lim_reg != 30)
                {
                    plan.sp_at_insn.insert(off, cur.sp_offset);
                    let step_bytes = (step_pages as i64) * 4096;
                    let iters = (total_pages / step_pages) as i64;
                    for i in 1..=iters {
                        let probe_off = cur.sp_offset - i * step_bytes;
                        sp_rel_mem_intervals.push((probe_off, probe_off + 8));
                    }
                    cur.sp_offset = cur.sp_offset.wrapping_sub((total_pages as i64) * 4096);
                    plan.min_sp_offset = plan.min_sp_offset.min(cur.sp_offset);
                }
                continue;
            }
            if let Arm64V4Insn::Leaf { off, instr, .. } = insn {
                plan.sp_at_insn.insert(*off, cur.sp_offset);
                let mut handled_frame_op = false;
                match *instr {
                    Instr::AddSubImm {
                        w: RegWidth::W64,
                        op: AddSubOp::SUB,
                        rd: Reg::Gpr(29),
                        rn: Reg::Sp,
                        imm12: 8,
                        shift12: false,
                    } if abi_flavor == AbiFlavor::GoInternal
                        && cur.sp_offset < 0
                        && cur.saved_spills.get(&Arm64Loc::X(29)).copied()
                            == Some(cur.sp_offset.wrapping_sub(8)) =>
                    {
                        plan.go_fp_setup_offs.insert(*off);
                        handled_frame_op = true;
                    }
                    Instr::AddSubImm {
                        w: RegWidth::W64,
                        op: AddSubOp::SUB | AddSubOp::ADD,
                        rd: Reg::Sp,
                        rn: Reg::Sp,
                        imm12,
                        shift12,
                    } => {
                        let imm = (imm12 as i64) << if shift12 { 12 } else { 0 };
                        cur.sp_offset =
                            if matches!(instr, Instr::AddSubImm { op: AddSubOp::SUB, .. }) {
                                cur.sp_offset.wrapping_sub(imm)
                            } else {
                                cur.sp_offset.wrapping_add(imm)
                            };
                        plan.sp_adjust_offs.insert(*off);
                        handled_frame_op = true;
                    }
                    Instr::Stp {
                        w: RegWidth::W64,
                        rt1,
                        rt2,
                        addr,
                    } => {
                        if let Some((is_pre, next)) =
                            try_step_prologue_stp(entry_cc, &cur, rt1, rt2, addr)
                        {
                            cur = next;
                            plan.prologue_stp_offs.insert(*off, is_pre);
                            handled_frame_op = true;
                        } else if let Some((info, next)) =
                            try_step_mixed_stp(entry_cc, &cur, rt1, rt2, addr)
                        {
                            cur = next;
                            if let Some(ea_end) = info.local_ea_off.checked_add(8) {
                                sp_rel_mem_intervals.push((info.local_ea_off, ea_end));
                            }
                            plan.mixed_stp_offs.insert(*off, info);
                            handled_frame_op = true;
                        }
                    }
                    Instr::Ldp {
                        w: RegWidth::W64,
                        signed: false,
                        rt1,
                        rt2,
                        addr,
                    } => {
                        if let Some((l1, l2, is_post, next)) =
                            try_step_epilogue_ldp(entry_cc, &cur, rt1, rt2, addr)
                        {
                            cur = next;
                            plan.epilogue_ldp_offs.insert(*off, (l1, l2, is_post));
                            handled_frame_op = true;
                        } else if let Some((info, next)) =
                            try_step_mixed_ldp(entry_cc, &cur, rt1, rt2, addr)
                        {
                            cur = next;
                            if let Some(ea_end) = info.local_ea_off.checked_add(8) {
                                sp_rel_mem_intervals.push((info.local_ea_off, ea_end));
                            }
                            plan.mixed_ldp_offs.insert(*off, info);
                            handled_frame_op = true;
                        }
                    }
                    Instr::Str { mw, rt, addr } => {
                        if mw == MemWidth::X64
                            && let Some((is_pre, next)) =
                                try_step_prologue_str(entry_cc, &cur, rt, addr)
                        {
                            cur = next;
                            plan.prologue_str_offs.insert(*off, is_pre);
                            handled_frame_op = true;
                        } else if let AddrMode::PostIndex(Reg::Sp, imm) = addr
                            && cur.sp_offset < 0
                            && cur.sp_offset.rem_euclid(16) == 0
                        {
                            if let Some(bytes) = mem_access_bytes(instr)
                                && let Some(ea_end) = cur.sp_offset.checked_add(bytes)
                                && ea_end <= 0
                            {
                                sp_rel_mem_intervals.push((cur.sp_offset, ea_end));
                            }
                            cur.sp_offset = cur.sp_offset.wrapping_add(imm as i64);
                            handled_frame_op = true;
                        }
                    }
                    Instr::Ldr {
                        rw: RegWidth::W64,
                        mw: MemWidth::X64,
                        signed: false,
                        rt,
                        addr,
                    } => {
                        if let Some((loc, is_post, next)) =
                            try_step_epilogue_ldr(entry_cc, &cur, rt, addr)
                        {
                            cur = next;
                            plan.epilogue_ldr_offs.insert(*off, (loc, is_post));
                            handled_frame_op = true;
                        }
                    }
                    Instr::StpSimd {
                        sz: SimdMemSize::D64,
                        vt1,
                        vt2,
                        addr,
                    } if atom_bridge => {
                        if let Some((is_pre, next)) =
                            try_step_prologue_d64_stp(entry_cc, &cur, vt1, vt2, addr)
                        {
                            cur = next;
                            plan.prologue_d64_stp_offs.insert(*off, is_pre);
                            handled_frame_op = true;
                        }
                    }
                    Instr::LdpSimd {
                        sz: SimdMemSize::D64,
                        vt1,
                        vt2,
                        addr,
                    } if atom_bridge => {
                        if let Some((l1, l2, is_post, next)) =
                            try_step_epilogue_d64_ldp(&cur, vt1, vt2, addr)
                        {
                            cur = next;
                            plan.epilogue_d64_ldp_offs.insert(*off, (l1, l2, is_post));
                            handled_frame_op = true;
                        }
                    }
                    Instr::StrSimd {
                        sz: SimdMemSize::D64,
                        vt,
                        addr,
                    } if atom_bridge => {
                        if let Some((is_pre, next)) =
                            try_step_prologue_d64_str(entry_cc, &cur, vt, addr)
                        {
                            cur = next;
                            plan.prologue_d64_str_offs.insert(*off, is_pre);
                            handled_frame_op = true;
                        }
                    }
                    Instr::LdrSimd {
                        sz: SimdMemSize::D64,
                        vt,
                        addr,
                    } if atom_bridge => {
                        if let Some((loc, is_post, next)) =
                            try_step_epilogue_d64_ldr(&cur, vt, addr)
                        {
                            cur = next;
                            plan.epilogue_d64_ldr_offs.insert(*off, (loc, is_post));
                            handled_frame_op = true;
                        }
                    }
                    _ => {}
                }
                if !handled_frame_op {
                    match *instr {
                        Instr::AddSubImm {
                            w: RegWidth::W64,
                            op: op @ (AddSubOp::ADD | AddSubOp::SUB),
                            rd,
                            rn: Reg::Sp,
                            imm12,
                            shift12,
                        } if rd != Reg::Sp => {
                            let imm = (imm12 as i64) << if shift12 { 12 } else { 0 };
                            let signed_imm =
                                if matches!(op, AddSubOp::SUB) { -imm } else { imm };
                            if let Some(ea_off) = cur.sp_offset.checked_add(signed_imm) {
                                sp_rel_addr_eas.push(ea_off);
                            }
                        }
                        Instr::AddSubImm {
                            w: RegWidth::W64,
                            op: AddSubOp::ADDS | AddSubOp::SUBS,
                            rd,
                            rn: Reg::Sp,
                            ..
                        } if atom_bridge && rd != Reg::Sp => {
                            sp_base_materialized = true;
                        }
                        Instr::AddSubExt {
                            w: RegWidth::W64,
                            rd,
                            rn: Reg::Sp,
                            ..
                        } if atom_bridge && rd != Reg::Sp => {
                            sp_base_materialized = true;
                        }
                        Instr::Ldr { addr, .. }
                        | Instr::Str { addr, .. }
                        | Instr::Ldp { addr, .. }
                        | Instr::Stp { addr, .. }
                        | Instr::LdrSimd { addr, .. }
                        | Instr::StrSimd { addr, .. }
                        | Instr::LdpSimd { addr, .. }
                        | Instr::StpSimd { addr, .. } => {
                            if let (
                                AddrMode::Offset(Reg::Sp, imm)
                                | AddrMode::UnscaledOffset(Reg::Sp, imm),
                                Some(bytes),
                            ) = (addr, mem_access_bytes(instr))
                                && let Some(ea_off) = cur.sp_offset.checked_add(imm as i64)
                                && let Some(ea_end) = ea_off.checked_add(bytes)
                            {
                                sp_rel_mem_intervals.push((ea_off, ea_end));
                            }
                        }
                        _ => {}
                    }
                }
                plan.min_sp_offset = plan.min_sp_offset.min(cur.sp_offset);
                record_saved(&cur, &mut all_saved_slot_offs);
            }
        }
        plan.block_exit_states[bi] = Some(cur);
    }

    // Track constant frame-pointer (`x29`) offsets from `entry_sp` across the CFG so
    // `x29`-relative local accesses (e.g., `add x29, sp, #0x10; stur w1, [x29, #-4]`,
    // `sub x1, x29, #4`, `str x1, [x29, #0x18]`) mark their owning frame gaps as live
    // `LocalAlloca` chunks instead of `.pad`.
    let mut fp_rel_addr_eas: Vec<i64> = Vec::new();
    let mut fp_rel_mem_intervals: Vec<(i64, i64)> = Vec::new();
    if plan.all_uniform && plan.min_sp_offset < 0 {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum FpOff {
            Unreached,
            Known(i64),
            Unknown,
        }
        let join_fp = |a: FpOff, b: FpOff| -> FpOff {
            match (a, b) {
                (FpOff::Unreached, x) | (x, FpOff::Unreached) => x,
                (FpOff::Known(x), FpOff::Known(y)) if x == y => FpOff::Known(x),
                _ => FpOff::Unknown,
            }
        };
        let effect_fe = Arm64Frontend::new();
        let step_fp = |fp: FpOff, insn: &Arm64V4Insn| -> FpOff {
            if let Arm64V4Insn::Leaf { off, instr, .. } = insn {
                if let Instr::AddSubImm {
                    w: RegWidth::W64,
                    op: op @ (AddSubOp::ADD | AddSubOp::SUB),
                    rd: Reg::Gpr(29),
                    rn,
                    imm12,
                    shift12,
                } = *instr
                {
                    let imm = (imm12 as i64) << if shift12 { 12 } else { 0 };
                    let signed_imm = if matches!(op, AddSubOp::SUB) { -imm } else { imm };
                    return match rn {
                        Reg::Sp => plan
                            .sp_at_insn
                            .get(off)
                            .and_then(|sp_off| sp_off.checked_add(signed_imm))
                            .map(FpOff::Known)
                            .unwrap_or(FpOff::Unknown),
                        Reg::Gpr(29) => match fp {
                            FpOff::Known(cur_fp) => cur_fp
                                .checked_add(signed_imm)
                                .map(FpOff::Known)
                                .unwrap_or(FpOff::Unknown),
                            _ => FpOff::Unknown,
                        },
                        _ => FpOff::Unknown,
                    };
                }
            }
            let eff = effect_fe.insn_effect(insn);
            if eff.writes.contains(&Arm64Loc::X(29)) || eff.kills.contains(&Arm64Loc::X(29)) {
                FpOff::Unknown
            } else {
                fp
            }
        };

        let mut fp_entry = vec![FpOff::Unreached; n];
        let mut fp_queue = VecDeque::new();
        if let Some(&entry_idx) = id_to_idx.get(&cfg.entry) {
            fp_entry[entry_idx] = FpOff::Unknown;
            fp_queue.push_back(entry_idx);
        }
        while let Some(bi) = fp_queue.pop_front() {
            let mut fp = fp_entry[bi];
            for insn in &cfg.blocks[bi].insns {
                fp = step_fp(fp, insn);
            }
            for succ_id in &cfg.blocks[bi].succs {
                if let Some(&si) = id_to_idx.get(succ_id) {
                    let joined = join_fp(fp_entry[si], fp);
                    if joined != fp_entry[si] {
                        fp_entry[si] = joined;
                        fp_queue.push_back(si);
                    }
                }
            }
        }

        for (bi, blk) in cfg.blocks.iter().enumerate() {
            let mut fp = fp_entry[bi];
            for insn in &blk.insns {
                if let (FpOff::Known(fp_off), Arm64V4Insn::Leaf { off, instr, .. }) = (fp, insn) {
                    let is_frame_op = plan.sp_adjust_offs.contains(off)
                        || plan.prologue_stp_offs.contains_key(off)
                        || plan.epilogue_ldp_offs.contains_key(off)
                        || plan.prologue_str_offs.contains_key(off)
                        || plan.epilogue_ldr_offs.contains_key(off)
                        || plan.prologue_d64_stp_offs.contains_key(off)
                        || plan.epilogue_d64_ldp_offs.contains_key(off)
                        || plan.prologue_d64_str_offs.contains_key(off)
                        || plan.epilogue_d64_ldr_offs.contains_key(off)
                        || plan.mixed_stp_offs.contains_key(off)
                        || plan.mixed_ldp_offs.contains_key(off);
                    if !is_frame_op {
                        match *instr {
                            Instr::AddSubImm {
                                w: RegWidth::W64,
                                op: op @ (AddSubOp::ADD | AddSubOp::SUB),
                                rd,
                                rn: Reg::Gpr(29),
                                imm12,
                                shift12,
                            } if rd != Reg::Gpr(29) => {
                                let imm = (imm12 as i64) << if shift12 { 12 } else { 0 };
                                let signed_imm =
                                    if matches!(op, AddSubOp::SUB) { -imm } else { imm };
                                if let Some(ea_off) = fp_off.checked_add(signed_imm) {
                                    fp_rel_addr_eas.push(ea_off);
                                }
                            }
                            Instr::Ldr { addr, .. }
                            | Instr::Str { addr, .. }
                            | Instr::Ldp { addr, .. }
                            | Instr::Stp { addr, .. }
                            | Instr::LdrSimd { addr, .. }
                            | Instr::StrSimd { addr, .. }
                            | Instr::LdpSimd { addr, .. }
                            | Instr::StpSimd { addr, .. } => {
                                let ea_off_opt = match addr {
                                    AddrMode::Offset(Reg::Gpr(29), imm)
                                    | AddrMode::UnscaledOffset(Reg::Gpr(29), imm)
                                    | AddrMode::PreIndex(Reg::Gpr(29), imm) => {
                                        fp_off.checked_add(imm as i64)
                                    }
                                    AddrMode::PostIndex(Reg::Gpr(29), _) => Some(fp_off),
                                    _ => None,
                                };
                                if let (Some(ea_off), Some(bytes)) =
                                    (ea_off_opt, mem_access_bytes(instr))
                                    && let Some(ea_end) = ea_off.checked_add(bytes)
                                {
                                    fp_rel_mem_intervals.push((ea_off, ea_end));
                                }
                            }
                            _ => {}
                        }
                    }
                }
                fp = step_fp(fp, insn);
            }
        }
    }

    if plan.all_uniform && atom_bridge {
        plan.uses_sp_above_entry = sp_rel_mem_intervals
            .iter()
            .any(|&(ea, ea_end)| ea >= 0 || ea_end > 0)
            || sp_rel_addr_eas.iter().any(|&ea| ea >= 0);
    }

    if plan.all_uniform && plan.min_sp_offset < 0 {
        let go_fp_red_zone = abi_flavor == AbiFlavor::GoInternal
            && all_saved_slot_offs.contains(&plan.min_sp_offset.wrapping_sub(8));
        plan.go_fp_red_zone = go_fp_red_zone;
        let (lo_bound, hi_bound) = if go_fp_red_zone {
            (plan.min_sp_offset - 8, -8)
        } else {
            (plan.min_sp_offset, 0)
        };
        plan.frame_size = (-plan.min_sp_offset) as u64;
        let saved_slots: Vec<i64> = all_saved_slot_offs
            .iter()
            .copied()
            .filter(|&s| s >= lo_bound && s.saturating_add(8) <= hi_bound)
            .collect();
        plan.init_free_slots = saved_slots.clone();

        let gap_is_used = |g_lo: i64, g_hi: i64| -> bool {
            sp_rel_mem_intervals
                .iter()
                .chain(fp_rel_mem_intervals.iter())
                .any(|&(ea, ea_end)| ea < g_hi && g_lo < ea_end)
                || sp_rel_addr_eas
                    .iter()
                    .chain(fp_rel_addr_eas.iter())
                    .any(|&ea| g_lo <= ea && ea < g_hi)
        };
        let align_for = |off: i64| -> u64 {
            if off.rem_euclid(16) == 0 {
                16
            } else if off.rem_euclid(8) == 0 {
                8
            } else {
                1
            }
        };

        let mut cursor = lo_bound;
        let emit_gap = |plan: &mut Arm64FramePlan, g_lo: i64, g_hi: i64| {
            let size = (g_hi - g_lo) as u64;
            if atom_bridge && !gap_is_used(g_lo, g_hi) {
                plan.frame_chunks.push(FrameChunkSpec::Pad(size));
            } else {
                let slot = plan.alloca_regions.len() as AllocaId;
                plan.alloca_regions.push(Arm64AllocaRegion {
                    slot,
                    offset_from_entry_sp: g_lo,
                    size,
                    align: align_for(g_lo),
                });
                plan.frame_chunks
                    .push(FrameChunkSpec::LocalAlloca { slot, size });
            }
        };

        for s in saved_slots {
            if s > cursor {
                emit_gap(&mut plan, cursor, s);
            }
            if s >= cursor {
                plan.frame_chunks.push(FrameChunkSpec::Saved);
                cursor = s + 8;
            }
        }
        if cursor < hi_bound {
            emit_gap(&mut plan, cursor, hi_bound);
        }

        let has_sp_relative_use = sp_base_materialized
            || plan.uses_sp_above_entry
            || sp_rel_addr_eas
                .iter()
                .any(|&ea| lo_bound <= ea && ea < hi_bound);
        if plan.alloca_regions.is_empty() && has_sp_relative_use {
            plan.alloca_regions.push(Arm64AllocaRegion {
                slot: 0,
                offset_from_entry_sp: lo_bound,
                size: 0,
                align: 16,
            });
            plan.frame_chunks
                .insert(0, FrameChunkSpec::LocalAlloca { slot: 0, size: 0 });
        }
        plan.local_base_off = plan
            .alloca_regions
            .first()
            .map(|r| r.offset_from_entry_sp)
            .or(if atom_bridge { Some(lo_bound) } else { None });
    } else if plan.all_uniform && atom_bridge {
        if sp_base_materialized || plan.uses_sp_above_entry {
            plan.alloca_regions.push(Arm64AllocaRegion {
                slot: 0,
                offset_from_entry_sp: 0,
                size: 0,
                align: 16,
            });
            plan.frame_chunks
                .push(FrameChunkSpec::LocalAlloca { slot: 0, size: 0 });
        }
        plan.local_base_off = Some(0);
    }

    // Retain mixed STP/LDP entries only when their local half lands cleanly in a local alloca.
    let mixed_stp_valid: BTreeMap<u64, MixedStpInfo> = plan
        .mixed_stp_offs
        .iter()
        .filter(|&(_, info)| resolve_mixed_local_alloca(&plan, info.local_ea_off).is_some())
        .map(|(&k, &v)| (k, v))
        .collect();
    plan.mixed_stp_offs = mixed_stp_valid;
    let mixed_ldp_valid: BTreeMap<u64, MixedLdpInfo> = plan
        .mixed_ldp_offs
        .iter()
        .filter(|&(_, info)| resolve_mixed_local_alloca(&plan, info.local_ea_off).is_some())
        .map(|(&k, &v)| (k, v))
        .collect();
    plan.mixed_ldp_offs = mixed_ldp_valid;

    plan
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct StackProbeLoopMatch {
    lim_reg: u8,
    total_pages: u16,
    step_pages: u16,
    str_before_cmp: bool,
}

/// Match LLVM's 5-instruction inline stack-probe loop at `off`:
/// `sub x_lim, sp, #total_pages, lsl #12; loop: sub sp, sp, #step_pages, lsl #12;`
/// `cmp sp, x_lim; str xzr, [sp]; b.ne loop` (or with `str`/`cmp` swapped).
fn match_v4_stack_probe_loop(
    bytes: &[u8],
    off: u64,
    reloc_by_off: &BTreeMap<u64, &RelocInfo>,
    dead_offsets: &BTreeSet<u64>,
) -> Option<StackProbeLoopMatch> {
    let base = off as usize;
    if !off.is_multiple_of(4) || base + 20 > bytes.len() {
        return None;
    }
    for k in 0..5u64 {
        let o = off + 4 * k;
        if reloc_by_off.contains_key(&o) || dead_offsets.contains(&o) {
            return None;
        }
    }
    let word_at = |o: usize| u32::from_le_bytes([bytes[o], bytes[o + 1], bytes[o + 2], bytes[o + 3]]);
    let i0 = decode_leaf_word(word_at(base), base).ok()?;
    let Instr::AddSubImm {
        w: RegWidth::W64,
        op: AddSubOp::SUB,
        rd: Reg::Gpr(lim_reg),
        rn: Reg::Sp,
        imm12: total_pages,
        shift12: true,
    } = i0
    else {
        return None;
    };
    if lim_reg >= 31 || total_pages == 0 {
        return None;
    }
    let i1 = decode_leaf_word(word_at(base + 4), base + 4).ok()?;
    let Instr::AddSubImm {
        w: RegWidth::W64,
        op: AddSubOp::SUB,
        rd: Reg::Sp,
        rn: Reg::Sp,
        imm12: step_pages,
        shift12: true,
    } = i1
    else {
        return None;
    };
    if step_pages == 0 || !total_pages.is_multiple_of(step_pages) {
        return None;
    }
    let iters = total_pages / step_pages;
    if iters == 0 || iters > 256 {
        return None;
    }
    let i4 = decode_leaf_word(word_at(base + 16), base + 16).ok()?;
    if !matches!(i4, Instr::BCond(CondCode::NE, imm) if imm == (-12i64) as u64) {
        return None;
    }
    let i2 = decode_leaf_word(word_at(base + 8), base + 8).ok()?;
    let i3 = decode_leaf_word(word_at(base + 12), base + 12).ok()?;
    let is_cmp = |inst: Instr| -> bool {
        matches!(
            inst,
            Instr::AddSubExt {
                w: RegWidth::W64,
                op: AddSubOp::SUBS,
                set_flags: true,
                rd: Reg::Xzr,
                rn: Reg::Sp,
                rm: Reg::Gpr(r),
                ext: ExtendType::UXTX,
                shift: 0,
            } if r == lim_reg
        )
    };
    let is_str = |inst: Instr| -> bool {
        matches!(
            inst,
            Instr::Str {
                mw: MemWidth::X64,
                rt: Reg::Xzr,
                addr: AddrMode::Offset(Reg::Sp, 0),
            }
        )
    };
    if is_cmp(i2) && is_str(i3) {
        Some(StackProbeLoopMatch {
            lim_reg,
            total_pages,
            step_pages,
            str_before_cmp: false,
        })
    } else if is_str(i2) && is_cmp(i3) {
        Some(StackProbeLoopMatch {
            lim_reg,
            total_pages,
            step_pages,
            str_before_cmp: true,
        })
    } else {
        None
    }
}

/// Find all valid 20-byte LLVM inline stack-probe loops in `bytes` that have no relocations,
/// no dead offsets, and no external branch/jump-table/entry targets landing inside `+4..+16`.
fn find_v4_stack_probe_loops(
    bytes: &[u8],
    entry_off: u64,
    reloc_by_off: &BTreeMap<u64, &RelocInfo>,
    jump_tables: &BTreeMap<u64, Arm64SwitchTable>,
    dead_offsets: &BTreeSet<u64>,
) -> BTreeMap<u64, StackProbeLoopMatch> {
    let mut cands = BTreeMap::new();
    let n = bytes.len();
    for off in (0..n).step_by(4) {
        let off_u64 = off as u64;
        if let Some(m) = match_v4_stack_probe_loop(bytes, off_u64, reloc_by_off, dead_offsets) {
            cands.insert(off_u64, m);
        }
    }
    if cands.is_empty() {
        return cands;
    }
    let mut targets: BTreeSet<u64> = BTreeSet::new();
    targets.insert(entry_off);
    for jt in jump_tables.values() {
        for &tgt in &jt.arms {
            targets.insert(tgt);
        }
    }
    for boff in (0..n).step_by(4) {
        let boff_u64 = boff as u64;
        if reloc_by_off.contains_key(&boff_u64)
            || (boff_u64 >= 16 && cands.contains_key(&(boff_u64 - 16)))
        {
            continue;
        }
        if boff + 4 > n {
            break;
        }
        let word = u32::from_le_bytes([
            bytes[boff],
            bytes[boff + 1],
            bytes[boff + 2],
            bytes[boff + 3],
        ]);
        if let Ok(instr) = decode_leaf_word(word, boff) {
            let imm_opt = match instr {
                Instr::B(imm)
                | Instr::BCond(_, imm)
                | Instr::Cbz { imm, .. }
                | Instr::Tbz { imm, .. } => Some(imm),
                _ => None,
            };
            if let Some(imm) = imm_opt {
                let tgt = (boff_u64 as i64).wrapping_add(imm as i64) as u64;
                targets.insert(tgt);
            }
        }
    }
    cands.retain(|&off, _| {
        !(1..=4u64).any(|k| targets.contains(&(off + 4 * k)))
    });
    cands
}

fn is_arm64_cert1_block_insn(insn: &Arm64V4Insn, leak_model: LeakModel) -> bool {
    match insn {
        Arm64V4Insn::Trap { .. }
        | Arm64V4Insn::MrsTpidrEl0 { .. }
        | Arm64V4Insn::DynamicRawIsland { .. } => true,
        Arm64V4Insn::FpCondSelect { .. } => leak_model == LeakModel::Erased,
        Arm64V4Insn::RawIsland { raw_id, .. } => *raw_id != 10 && *raw_id != 11,
        Arm64V4Insn::Svc { .. }
        | Arm64V4Insn::FmovReg { .. }
        | Arm64V4Insn::StackProbeLoop { .. }
        | Arm64V4Insn::StackProbeLoopTail { .. } => false,
        Arm64V4Insn::Leaf { instr, .. } => match *instr {
            Instr::Nop
            | Instr::Hint { .. }
            | Instr::Barrier { .. }
            | Instr::Adr { .. }
            | Instr::AddSubCarry { .. }
            | Instr::LogicalImm { .. }
            | Instr::LogicalShift { .. }
            | Instr::MoveWide { .. }
            | Instr::Extr { .. }
            | Instr::DataProc2 { .. }
            | Instr::DataProc3 { .. }
            | Instr::CondSelect { .. }
            | Instr::CondCompareImm { .. }
            | Instr::CondCompareReg { .. }
            | Instr::Ldr { .. }
            | Instr::Str { .. }
            | Instr::LdrSimd { .. }
            | Instr::StrSimd { .. }
            | Instr::B(_)
            | Instr::BCond(_, _)
            | Instr::Cbz { .. }
            | Instr::Tbz { .. }
            | Instr::Ret(Reg::Gpr(30)) => true,
            Instr::AddSubImm { w, op, rd, rn, .. } => {
                rd != Reg::Sp
                    || (w == RegWidth::W64
                        && matches!(op, AddSubOp::ADD | AddSubOp::SUB)
                        && rn == Reg::Sp)
            }
            Instr::AddSubShift { rd, .. } | Instr::AddSubExt { rd, .. } => rd != Reg::Sp,
            Instr::DataProc1 { op, .. } => op != DataProc1Op::CLS,
            Instr::Bitfield { .. } => true,
            Instr::FmovGprVec {
                sf,
                ftype,
                rmode,
                opcode,
                rn,
                rd,
            } => fmov_gpr_vec_spec(sf, ftype, rmode, opcode, rn, rd).is_some(),
            _ => false,
        },
    }
}
