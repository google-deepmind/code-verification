// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Target-ISA frontend traits and generic `L0 -> L1 -> L2` lifting driver.
//!
//! Designed so thin per-ISA frontends (`vdec-arm64`, future `vdec-x86`, and CISC fixture
//! tests) share 100% of CFG dominance, cutpoint selection, backward liveness, SSA block-arg
//! construction, `CallConv` registration, `L2` raising, origin-hint analysis, and Cert 1/2
//! Lean emission.
//!
//! Explicitly supports all CISC and RISC lifting shapes:
//! - Multi-effect single instructions (e.g. `add [rdi], eax` -> load + compute + store + flags;
//!   `stp`/`ldp` writeback; `aesenc xmm, [rdi]` -> load + pure `IsaRaw`).
//! - Exploded `bool` flags and flag tri-state (preserved / defined / undefined-killed).
//! - Self-looping string instructions (`rep movs/stos/cmps/scas` -> 1-block self-loop).
//! - Faulting instructions lowered via `Op::Assert` (div0, 128/64 overflow, align16 SSE).
//! - Syscall register kills and 6-arg -> 1 `w64` result lowering.

use crate::call_conv::{CallConv, CallConvRegistry, CallConvSpec, PrologueAdjust};
use crate::cfg::{CfgDomInfo, CfgGraph, CutpointPlan, CutpointPolicy, compute_cfg_dom, select_cutpoints};
use crate::ir::{
    AllocaId, AllocaSlot, BlockId, CallConvId, CorePureOp, Op, RawOpSpec, RawTiming, Stmt, SymId,
    SymSpec, Term, Ty, V4Block, V4Fn, VarId, W,
};
use crate::leak::LeakModel;
use crate::liveness::{
    BlockLivenessSummary, DenseBitSet, SsaParamOrder, compute_backward_liveness,
    compute_canonical_block_params, solve_backward_liveness_dense,
};
use crate::origins::{OriginHints, analyze_origin_hints};
use crate::passes::{L2HintPlan, RodataLookup, run_l2_raising};
use anyhow::{Result, bail};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Debug;
use std::hash::Hash;

/// Supported target architectures.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum IsaKind {
    Arm64,
    X86_64,
    FixtureCisc,
}

impl IsaKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            IsaKind::Arm64 => "arm64",
            IsaKind::X86_64 => "x86_64",
            IsaKind::FixtureCisc => "fixture_cisc",
        }
    }
}

/// Classification of an instruction relocation needed by ISA frontends.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub enum RelocKind {
    /// Unspecified relocation kind (inferred from the instruction opcode by the ISA frontend).
    #[default]
    Generic,
    /// Direct call or tail-call branch relocation (e.g. AArch64 `.call26` / `.jump26`).
    CallOrJump,
    /// PC-relative page-base relocation (e.g. AArch64 `.adrpHi21`).
    PageHi,
    /// Low-12-bit add-immediate relocation (e.g. AArch64 `.addLo12`).
    PageLoAdd,
    /// Low-12-bit memory-offset relocation (e.g. AArch64 `.ldst{8,16,32,64}Lo12`).
    PageLoMem,
    /// GOT page-base relocation (e.g. AArch64 `.adrGotPage`).
    GotPage,
    /// GOT load low-12-bit relocation (e.g. AArch64 `.ld64GotLo12Nc`).
    GotLoLoad,
    /// x86-64 `R_X86_64_PC32`: signed 32-bit PC-relative displacement (`S + A - P`).
    Pc32,
    /// x86-64 `R_X86_64_PLT32`: signed 32-bit PLT/PC-relative branch displacement (`L + A - P`).
    Plt32,
    /// x86-64 `R_X86_64_GOTPCREL`: signed 32-bit GOT-entry PC-relative displacement (`G + GOT + A - P`).
    GotPcRel,
    /// x86-64 `R_X86_64_GOTPCRELX` / `R_X86_64_REX_GOTPCRELX`: relaxable 32-bit GOT-entry PC-relative.
    GotPcRelX,
    /// x86-64 `R_X86_64_32` / `R_X86_64_32S`: 32-bit direct absolute address (`S + A`).
    Abs32,
    /// x86-64 `R_X86_64_64`: 64-bit direct absolute address (`S + A`).
    Abs64,
}

impl RelocKind {
    /// Returns `true` if this is an x86-64 PC-relative 32-bit relocation whose ELF addend is
    /// measured from `r_offset` rather than the next instruction's RIP (`next_off`).
    pub const fn is_x86_pc_rel(self) -> bool {
        matches!(
            self,
            RelocKind::Pc32 | RelocKind::Plt32 | RelocKind::GotPcRel | RelocKind::GotPcRelX
        )
    }

    /// Returns `true` if this is an x86-64 GOT PC-relative relocation (`GOTPCREL` / `GOTPCRELX`).
    pub const fn is_x86_got_pc_rel(self) -> bool {
        matches!(self, RelocKind::GotPcRel | RelocKind::GotPcRelX)
    }

    /// Compute the effective symbol addend for an x86-64 instruction spanning `[ins_off, next_off)`
    /// patched at `reloc_offset`: for PC-relative relocations (`S + A - P` with `P = reloc_offset`),
    /// the CPU evaluates `next_off + disp32 = S + A + (next_off - reloc_offset)`.
    pub const fn x86_sym_addend(self, reloc_offset: u64, next_off: u64, raw_addend: i64) -> i64 {
        if self.is_x86_pc_rel() {
            raw_addend.wrapping_add(next_off.wrapping_sub(reloc_offset) as i64)
        } else {
            raw_addend
        }
    }
}

/// Relocation attached to an instruction byte offset in an extracted atom.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RelocInfo {
    pub offset: u64,
    pub sym_name: String,
    pub addend: i64,
    pub is_local_atom: bool,
    #[serde(default)]
    pub kind: RelocKind,
}

/// Machine fault precondition emitted as `Op::Assert`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FaultKind {
    DivByZero,
    DivOverflow128By64,
    Align16,
    Align8,
}

/// Per-instruction effect summary reported by an [`IsaFrontend`] for liveness and CT analysis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InsnEffect<Loc> {
    pub reads: Vec<Loc>,
    pub writes: Vec<Loc>,
    /// Locations made undefined/clobbered (e.g. undefined flags on `imul`/`bsf`, x86 `syscall` `rcx`/`r11`).
    pub kills: Vec<Loc>,
    /// True if this instruction expands into a 1-block self-loop (e.g. x86 `rep movsq`/`stosq`/`repe cmpsb`).
    pub is_self_loop: bool,
    /// Number of micro-ops emitted when splitting multi-effect instructions (`>= 1`).
    pub split_micro_ops: usize,
    /// Fault preconditions lowered to `Op::Assert`.
    pub fault_asserts: Vec<FaultKind>,
    /// Optional CT timing classification if this instruction lowers to `Op::IsaRaw`.
    pub raw_timing: Option<RawTiming>,
}

impl<Loc> Default for InsnEffect<Loc> {
    fn default() -> Self {
        Self {
            reads: Vec::new(),
            writes: Vec::new(),
            kills: Vec::new(),
            is_self_loop: false,
            split_micro_ops: 1,
            fault_asserts: Vec::new(),
            raw_timing: None,
        }
    }
}

/// Decoded L0 machine basic block (`MachCFG` data).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachBlock<Insn> {
    pub id: BlockId,
    pub start_off: u64,
    pub insns: Vec<Insn>,
    pub succs: Vec<BlockId>,
    pub is_exit: bool,
    pub is_cold: bool,
    /// Static instruction PCs inside this block (used for `LeakModel::Traced` block skeletons).
    pub static_pcs: Vec<u64>,
}

/// Decoded L0 machine CFG (`MachCFG` plain data; total decode).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachCfg<Insn, Loc> {
    pub name: String,
    pub entry: BlockId,
    pub blocks: Vec<MachBlock<Insn>>,
    pub prologue: PrologueAdjust<Loc>,
    pub allocas: Vec<AllocaSlot>,
    pub relocs: Vec<RelocInfo>,
}

impl<Insn, Loc> MachCfg<Insn, Loc> {
    /// Project this L0 `MachCfg` onto an ISA-neutral [`CfgGraph`].
    pub fn to_cfg_graph(&self) -> CfgGraph {
        let id_to_idx: BTreeMap<BlockId, usize> = self
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id, i))
            .collect();
        let mut block_insns = Vec::with_capacity(self.blocks.len());
        let mut succs = Vec::with_capacity(self.blocks.len());
        let mut is_exit = Vec::with_capacity(self.blocks.len());
        let mut is_cold = Vec::with_capacity(self.blocks.len());

        for b in &self.blocks {
            block_insns.push(b.insns.len());
            let mapped: Vec<usize> = b
                .succs
                .iter()
                .filter_map(|sid| id_to_idx.get(sid).copied())
                .collect();
            succs.push(mapped);
            is_exit.push(b.is_exit);
            is_cold.push(b.is_cold);
        }

        CfgGraph {
            entry: id_to_idx.get(&self.entry).copied().unwrap_or(0),
            block_insns,
            succs,
            is_exit,
            is_cold,
        }
    }
}

/// Active SSA construction context passed to [`IsaFrontend::lower_block`].
///
/// Tracks the live `Loc -> VarId` map within the current block, emits demonic `Op::Undef`
/// on untracked reads, handles first-class `kill_loc`, and interns symbols and `CallConv`s.
pub struct LowerCtx<Loc: Ord + Copy> {
    next_var: VarId,
    env: BTreeMap<Loc, VarId>,
    var_tys: BTreeMap<VarId, Ty>,
    stmts: Vec<Stmt>,
    block_params_by_id: BTreeMap<BlockId, Vec<Loc>>,
    loc_tys: BTreeMap<Loc, Ty>,
    syms: Vec<SymSpec>,
    sym_idx: BTreeMap<String, SymId>,
    call_convs: Vec<CallConvSpec>,
    cc_idx: BTreeMap<String, CallConvId>,
    raw_table: Vec<RawOpSpec>,
    callee_sites: Vec<AtomCalleeSite>,
    sym_sites: Vec<AtomSymSite>,
    data_ref_sites: Vec<AtomDataRefSite>,
    got_pair_sites: Vec<AtomGotPairSite>,
    ind_call_sites: Vec<AtomIndCallSite>,
    jump_table_sites: Vec<AtomJumpTableSite>,
    jump_table_ext_sites: Vec<AtomJumpTableExtSite>,
    leak_model: LeakModel,
}

impl<Loc: Ord + Copy + Debug> LowerCtx<Loc> {
    pub fn new(
        block_params_by_id: BTreeMap<BlockId, Vec<Loc>>,
        loc_tys: BTreeMap<Loc, Ty>,
        entry_cc: CallConvSpec,
        raw_table: Vec<RawOpSpec>,
    ) -> Self {
        let mut cc_idx = BTreeMap::new();
        cc_idx.insert(entry_cc.name.clone(), entry_cc.id);
        Self {
            next_var: 0,
            env: BTreeMap::new(),
            var_tys: BTreeMap::new(),
            stmts: Vec::new(),
            block_params_by_id,
            loc_tys,
            syms: Vec::new(),
            sym_idx: BTreeMap::new(),
            call_convs: vec![entry_cc],
            cc_idx,
            raw_table,
            callee_sites: Vec::new(),
            sym_sites: Vec::new(),
            data_ref_sites: Vec::new(),
            got_pair_sites: Vec::new(),
            ind_call_sites: Vec::new(),
            jump_table_sites: Vec::new(),
            jump_table_ext_sites: Vec::new(),
            leak_model: LeakModel::Erased,
        }
    }

    /// Set the active [`LeakModel`] for this lowering pass.
    pub fn with_leak_model(mut self, leak_model: LeakModel) -> Self {
        self.leak_model = leak_model;
        self
    }

    /// Active [`LeakModel`] governing fail-closed CT lowering decisions.
    pub const fn leak_model(&self) -> LeakModel {
        self.leak_model
    }

    /// Begin lowering a block by binding its canonical SSA parameters.
    pub fn begin_block(&mut self, blk_id: BlockId) -> Vec<(VarId, Ty)> {
        self.env.clear();
        self.stmts.clear();
        let locs = self
            .block_params_by_id
            .get(&blk_id)
            .cloned()
            .unwrap_or_default();
        let mut params = Vec::with_capacity(locs.len());
        for loc in locs {
            let ty = self.ty_of(loc);
            let v = self.fresh_var(ty);
            self.env.insert(loc, v);
            params.push((v, ty));
        }
        params
    }

    pub fn ty_of(&self, loc: Loc) -> Ty {
        self.loc_tys.get(&loc).copied().unwrap_or(Ty::Int(W::W64))
    }

    pub fn fresh_var(&mut self, ty: Ty) -> VarId {
        let v = self.next_var;
        self.next_var += 1;
        self.var_tys.insert(v, ty);
        v
    }

    /// Look up a location's current SSA binding without emitting `Op::Undef`.
    pub fn lookup_loc(&self, loc: Loc) -> Option<VarId> {
        self.env.get(&loc).copied()
    }

    /// Seed block-entry demonic `Op::Undef` values for `locs`, binding each in `self.env`.
    pub fn seed_undef_locs(&mut self, locs: &[Loc]) {
        for &loc in locs {
            let ty = self.ty_of(loc);
            let v = self.emit_op(vec![ty], Op::Undef(ty))[0];
            self.env.insert(loc, v);
        }
    }

    /// Read a location's current SSA value, emitting demonic `Op::Undef` if untracked/killed.
    pub fn read_loc(&mut self, loc: Loc) -> VarId {
        if let Some(&v) = self.env.get(&loc) {
            return v;
        }
        let ty = self.ty_of(loc);
        let v = self.emit_op(vec![ty], Op::Undef(ty))[0];
        self.env.insert(loc, v);
        v
    }

    /// Update a location's SSA binding.
    pub fn write_loc(&mut self, loc: Loc, val: VarId) {
        self.env.insert(loc, val);
    }

    /// First-class location-kill move: marks `loc` undefined so any subsequent read emits `Op::Undef`.
    pub fn kill_loc(&mut self, loc: Loc) {
        self.env.remove(&loc);
    }

    /// Emit a single [`Op`] producing `ret_tys`, returning its freshly allocated destination [`VarId`]s.
    pub fn emit_op(&mut self, ret_tys: Vec<Ty>, op: Op) -> Vec<VarId> {
        let mut dsts = Vec::with_capacity(ret_tys.len());
        let mut vars = Vec::with_capacity(ret_tys.len());
        for ty in ret_tys {
            let v = self.fresh_var(ty);
            dsts.push((v, ty));
            vars.push(v);
        }
        self.stmts.push(Stmt { dsts, op });
        vars
    }

    /// Convenience helper for single-result `Op::Pure`.
    pub fn emit_pure(&mut self, op: CorePureOp, args: Vec<VarId>) -> VarId {
        let (_, ret_ty) = op.signature();
        self.emit_op(vec![ret_ty], Op::Pure { op, args })[0]
    }

    /// Convenience helper for `Op::Assert`.
    pub fn emit_assert(&mut self, cond: VarId) {
        self.emit_op(vec![], Op::Assert { cond });
    }

    /// Intern a symbol into the function's symbol table.
    pub fn intern_sym(&mut self, name: impl Into<String>, is_local_atom: bool) -> SymId {
        let name = name.into();
        if let Some(&id) = self.sym_idx.get(&name) {
            return id;
        }
        let id = self.syms.len() as SymId;
        self.syms.push(SymSpec {
            id,
            name: name.clone(),
            is_local_atom,
        });
        self.sym_idx.insert(name, id);
        id
    }

    /// Intern a [`CallConvSpec`] into the function's calling-convention table.
    pub fn intern_call_conv(&mut self, mut spec: CallConvSpec) -> CallConvId {
        if let Some(&id) = self.cc_idx.get(&spec.name) {
            return id;
        }
        let id = self.call_convs.len() as CallConvId;
        spec.id = id;
        self.cc_idx.insert(spec.name.clone(), id);
        self.call_convs.push(spec);
        id
    }

    /// Gather outgoing block-argument values for an edge to `target`.
    pub fn edge_args(&mut self, target: BlockId) -> Vec<VarId> {
        let locs = self
            .block_params_by_id
            .get(&target)
            .cloned()
            .unwrap_or_default();
        locs.into_iter().map(|loc| self.read_loc(loc)).collect()
    }

    /// Return `true` if `loc` appears in `target`'s canonical block-parameter list.
    pub fn block_params_contains(&self, target: BlockId, loc: Loc) -> bool {
        self.block_params_by_id
            .get(&target)
            .is_some_and(|locs| locs.contains(&loc))
    }

    /// Finish lowering the current block and return its [`V4Block`].
    pub fn finish_block(
        &mut self,
        id: BlockId,
        params: Vec<(VarId, Ty)>,
        term: Term,
    ) -> V4Block {
        let stmts = std::mem::take(&mut self.stmts);
        V4Block {
            id,
            params,
            stmts,
            term,
        }
    }

    pub fn raw_table(&self) -> &[RawOpSpec] {
        &self.raw_table
    }

    /// Register a dynamic `RawOpSpec` into the function's `raw_table` if no entry with the same
    /// `RawId` is already present.
    pub fn register_raw_op(&mut self, spec: RawOpSpec) {
        if !self.raw_table.iter().any(|r| r.id == spec.id) {
            self.raw_table.push(spec);
        }
    }

    /// Record a live direct call or tail-call relocation site for placement-generic AtomBridge hints.
    pub fn record_callee_site(
        &mut self,
        sym: SymId,
        sym_name: String,
        reloc_offset: u64,
        addend: i64,
        cc_id: CallConvId,
        is_tail: bool,
    ) {
        self.record_callee_site_with_preserve_d_regs(
            sym,
            sym_name,
            reloc_offset,
            addend,
            cc_id,
            is_tail,
            Vec::new(),
        );
    }

    /// Record a live direct call or tail-call relocation site along with any caller-live `d8..d15`
    /// register indices preserved across the call via trailing `Op::IsaRaw(0x118)` ops.
    #[allow(clippy::too_many_arguments)]
    pub fn record_callee_site_with_preserve_d_regs(
        &mut self,
        sym: SymId,
        sym_name: String,
        reloc_offset: u64,
        addend: i64,
        cc_id: CallConvId,
        is_tail: bool,
        preserve_d_regs: Vec<usize>,
    ) {
        self.callee_sites.push(AtomCalleeSite {
            sym,
            sym_name,
            reloc_offset,
            addend,
            cc_id,
            is_tail,
            preserve_d_regs,
            is_self_atom: false,
        });
    }

    /// Record an unrelocated self-recursive direct call (`BL` targeting atom offset 0)
    /// for placement-generic AtomBridge `callees` hints (`checkArm64AtomSelfCall`).
    pub fn record_self_callee_site(
        &mut self,
        sym: SymId,
        sym_name: String,
        offset: u64,
        cc_id: CallConvId,
    ) {
        self.callee_sites.push(AtomCalleeSite {
            sym,
            sym_name,
            reloc_offset: offset,
            addend: 0,
            cc_id,
            is_tail: false,
            preserve_d_regs: Vec::new(),
            is_self_atom: true,
        });
    }

    /// Record a relocated symbol-address (`ADRP+ADD`) site for placement-generic AtomBridge hints.
    pub fn record_sym_site(
        &mut self,
        sym: SymId,
        sym_name: String,
        reloc_offset: u64,
        addend: i64,
    ) {
        self.sym_sites.push(AtomSymSite {
            sym,
            sym_name,
            reloc_offset,
            addend,
        });
    }

    /// Record a standalone static data-address relocation site (`.adrpHi21`, `.addLo12`, or
    /// `.ldst*Lo12`) for placement-generic AtomBridge `dataRefs` hints.
    pub fn record_data_ref_site(
        &mut self,
        sym: SymId,
        sym_name: String,
        reloc_offset: u64,
        addend: i64,
        sym_addend: i64,
    ) {
        self.data_ref_sites.push(AtomDataRefSite {
            sym,
            sym_name,
            reloc_offset,
            addend,
            sym_addend,
            is_self_atom: false,
        });
    }

    /// Record a self-atom data-address entry (`.atom <self>.id 0`, `addend = 0`, `symAddend = 0`)
    /// for intra-atom `ADR` (`checkArm64AtomSelfAdr`) and switch (`checkArm64AtomSwitch`) hints.
    pub fn record_self_data_ref_site(&mut self, sym: SymId, sym_name: String, offset: u64) {
        self.data_ref_sites.push(AtomDataRefSite {
            sym,
            sym_name,
            reloc_offset: offset,
            addend: 0,
            sym_addend: 0,
            is_self_atom: true,
        });
    }

    /// Record a fused or standalone GOT slot relocation site (`.adrGotPage` / `.ld64GotLo12Nc`)
    /// for placement-generic AtomBridge `gotPairs` hints.
    pub fn record_got_pair_site(
        &mut self,
        sym: SymId,
        sym_name: String,
        reloc_offset: u64,
        addend: i64,
        sym_addend: i64,
    ) {
        self.got_pair_sites.push(AtomGotPairSite {
            sym,
            sym_name,
            reloc_offset,
            addend,
            sym_addend,
        });
    }

    /// Record an indirect call (`BLR`) or indirect tail-call (`BR`) site for placement-generic
    /// AtomBridge hints.
    pub fn record_ind_call_site(&mut self, offset: u64, cc_id: CallConvId, is_tail: bool) {
        self.ind_call_sites.push(AtomIndCallSite {
            offset,
            cc_id,
            is_tail,
        });
    }

    /// Record a non-relocated jump-table `BR` site for placement-generic AtomBridge `jumpTables`
    /// hints (`checkArm64AtomSwitch`).
    pub fn record_jump_table_site(
        &mut self,
        offset: u64,
        self_sym: SymId,
        shift: usize,
        scrut_loc: String,
        arm_offsets: Vec<u64>,
        is_stride: bool,
    ) {
        self.jump_table_sites.push(AtomJumpTableSite {
            offset,
            self_sym,
            shift,
            scrut_loc,
            arm_offsets,
            is_stride,
        });
    }

    /// Record a fused 6-instruction relative jump-table site for placement-generic AtomBridge
    /// `jumpTablesExt` hints (`checkArm64AtomJumpTable`).
    pub fn record_jump_table_ext_site(
        &mut self,
        offset: u64,
        tbl_sym: SymId,
        tbl_addend: i64,
        entries: Vec<u16>,
        arms: Vec<BlockId>,
    ) {
        self.jump_table_ext_sites.push(AtomJumpTableExtSite {
            offset,
            tbl_sym,
            tbl_addend,
            entries,
            arms,
        });
    }

    pub fn into_tables(self) -> (Vec<CallConvSpec>, Vec<SymSpec>, Vec<RawOpSpec>) {
        (self.call_convs, self.syms, self.raw_table)
    }

    #[allow(clippy::type_complexity)]
    pub fn into_tables_with_sites(
        self,
    ) -> (
        Vec<CallConvSpec>,
        Vec<SymSpec>,
        Vec<RawOpSpec>,
        Vec<AtomCalleeSite>,
        Vec<AtomSymSite>,
        Vec<AtomDataRefSite>,
        Vec<AtomGotPairSite>,
        Vec<AtomIndCallSite>,
        Vec<AtomJumpTableSite>,
        Vec<AtomJumpTableExtSite>,
    ) {
        (
            self.call_convs,
            self.syms,
            self.raw_table,
            self.callee_sites,
            self.sym_sites,
            self.data_ref_sites,
            self.got_pair_sites,
            self.ind_call_sites,
            self.jump_table_sites,
            self.jump_table_ext_sites,
        )
    }
}

/// Target-ISA frontend trait implemented by `vdec-arm64`, future `vdec-x86`, and CISC fixture tests.
pub trait IsaFrontend {
    type Loc: Ord + Copy + Hash + Debug;
    type Insn: Debug + Clone;
    /// Opaque per-CFG analysis precomputed once per CFG shape (and refreshed after any
    /// block split) and reused across per-instruction/per-block hooks.
    type CfgAnalysis;

    /// Precompute per-CFG analysis (such as frame-state plans and offset lookup tables) once
    /// per CFG shape so [`lift_mach_cfg`] avoids repeating whole-CFG passes per instruction
    /// or per block.
    fn prepare_cfg_analysis(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
    ) -> Self::CfgAnalysis;

    /// Update `analysis` after a basic block split replaces `cfg.blocks[blk_idx]` with prefix
    /// `blk_idx` and newly appended tail `new_blk_idx` (whose instructions stay at their
    /// original byte offsets). Defaults to recomputing [`Self::prepare_cfg_analysis`].
    fn on_block_split(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        _blk_idx: usize,
        _new_blk_idx: usize,
        analysis: &mut Self::CfgAnalysis,
    ) {
        *analysis = self.prepare_cfg_analysis(cfg, entry_cc);
    }

    fn isa_kind(&self) -> IsaKind;
    /// Lean module providing the ISA's `V4Arch` instance (e.g. `ProofLib.Arm64.V4`).
    fn lean_arch_module(&self) -> &'static str;
    /// Lean expression naming the `V4Arch` instance (e.g. `arm64V4Arch`).
    fn lean_arch_instance(&self) -> &'static str;
    /// Lean type name for decoded L0 instructions in `MachCFG` (e.g. `BitVec 32`).
    fn lean_insn_type(&self) -> &'static str {
        "Nat"
    }
    /// Render one decoded L0 machine instruction into a Lean term of type `lean_insn_type()`.
    fn insn_to_lean(&self, _insn: &Self::Insn) -> String {
        "0".to_string()
    }
    fn loc_ty(&self, loc: Self::Loc) -> Ty;
    fn loc_lean_name(&self, loc: Self::Loc) -> String;
    fn all_tracked_locs(&self) -> Vec<Self::Loc>;
    fn default_call_conv(&self) -> CallConv<Self::Loc>;
    fn raw_island_table(&self) -> Vec<RawOpSpec>;

    /// Total decode of raw machine bytes into L0 `MachCfg` plain data.
    fn decode_cfg(
        &self,
        fn_name: &str,
        bytes: &[u8],
        entry_off: u64,
        relocs: &[RelocInfo],
    ) -> Result<MachCfg<Self::Insn, Self::Loc>>;

    /// Context-aware variant of [`Self::decode_cfg`] with access to `cc_registry` so
    /// noreturn call overrides terminate `MachBlock`s identically to `lower_block`.
    /// Defaults to [`Self::decode_cfg`].
    fn decode_cfg_with_cc(
        &self,
        fn_name: &str,
        bytes: &[u8],
        entry_off: u64,
        relocs: &[RelocInfo],
        _cc_registry: &CallConvRegistry<Self::Loc>,
    ) -> Result<MachCfg<Self::Insn, Self::Loc>> {
        self.decode_cfg(fn_name, bytes, entry_off, relocs)
    }

    /// Report per-instruction reads, writes, kills, self-loop expansion, and fault asserts.
    fn insn_effect(&self, insn: &Self::Insn) -> InsnEffect<Self::Loc>;

    /// Context-aware per-instruction effect query with access to `cfg` relocations, `entry_cc`,
    /// and `cc_registry` for exact callee, tail-call, and switch-table liveness.
    /// Defaults to [`Self::insn_effect`].
    fn insn_effect_in_cfg(
        &self,
        insn: &Self::Insn,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
        _cc_registry: &CallConvRegistry<Self::Loc>,
    ) -> InsnEffect<Self::Loc> {
        self.insn_effect(insn)
    }

    /// Variant of [`Self::insn_effect_in_cfg`] reusing a precomputed [`Self::CfgAnalysis`].
    fn insn_effect_in_cfg_with_analysis(
        &self,
        insn: &Self::Insn,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        cc_registry: &CallConvRegistry<Self::Loc>,
        _analysis: &Self::CfgAnalysis,
    ) -> InsnEffect<Self::Loc> {
        self.insn_effect_in_cfg(insn, cfg, entry_cc, cc_registry)
    }

    /// Extra live-out locations required at an exit block. Defaults to `entry_cc.ret_locs`
    /// for non-cold exit blocks; frontends can override for tail-call exits whose argument
    /// reads are already reported by [`Self::insn_effect_in_cfg`].
    fn exit_live_out(
        &self,
        blk: &MachBlock<Self::Insn>,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<Self::Loc> {
        if blk.is_exit && !blk.is_cold {
            entry_cc.ret_locs.clone()
        } else {
            Vec::new()
        }
    }

    /// Lower one L0 machine block into V4 SSA statements + terminator.
    ///
    /// Frontends expand multi-effect instructions into multiple V4 ops, emit exploded `bool`
    /// flag updates/kills, emit `Op::Assert` for fault preconditions, and expand self-looping
    /// instructions (such as x86 `rep movsq`) into a 1-block self-loop targeting `blk.id`.
    fn lower_block(
        &self,
        blk: &MachBlock<Self::Insn>,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        cc_registry: &CallConvRegistry<Self::Loc>,
        ctx: &mut LowerCtx<Self::Loc>,
    ) -> Result<Term>;

    /// Variant of [`Self::lower_block`] reusing a precomputed [`Self::CfgAnalysis`].
    fn lower_block_with_analysis(
        &self,
        blk: &MachBlock<Self::Insn>,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        cc_registry: &CallConvRegistry<Self::Loc>,
        ctx: &mut LowerCtx<Self::Loc>,
        _analysis: &Self::CfgAnalysis,
    ) -> Result<Term> {
        self.lower_block(blk, cfg, entry_cc, cc_registry, ctx)
    }

    /// Compute local stack `AllocaSlot`s for `cfg` under `entry_cc`.
    /// Defaults to `cfg.allocas.clone()`.
    fn compute_allocas(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<AllocaSlot> {
        cfg.allocas.clone()
    }

    /// Variant of [`Self::compute_allocas`] reusing a precomputed [`Self::CfgAnalysis`].
    fn compute_allocas_with_analysis(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        _analysis: &Self::CfgAnalysis,
    ) -> Vec<AllocaSlot> {
        self.compute_allocas(cfg, entry_cc)
    }

    /// Compute per-block Cert 1 frame annotations (`sp_offset`, `saved_spills`, `ret_spilled`,
    /// `spills`, `free_slots`, `dead`), aligned with `cfg.blocks`. Defaults to uniform zero-offset, all-in-reg hints.
    fn compute_block_frame_hints(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<BlockCert1Hint> {
        vec![BlockCert1Hint::default(); cfg.blocks.len()]
    }

    /// Variant of [`Self::compute_block_frame_hints`] reusing a precomputed [`Self::CfgAnalysis`].
    fn compute_block_frame_hints_with_analysis(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        _analysis: &Self::CfgAnalysis,
    ) -> Vec<BlockCert1Hint> {
        self.compute_block_frame_hints(cfg, entry_cc)
    }

    /// Compute `(frame_size, frame_chunks)` for placement-generic AtomBridge hints.
    fn compute_frame_layout(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
    ) -> (u64, Vec<FrameChunkSpec>) {
        (cfg.prologue.total_frame_size, Vec::new())
    }

    /// Variant of [`Self::compute_frame_layout`] reusing a precomputed [`Self::CfgAnalysis`].
    fn compute_frame_layout_with_analysis(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        _analysis: &Self::CfgAnalysis,
    ) -> (u64, Vec<FrameChunkSpec>) {
        self.compute_frame_layout(cfg, entry_cc)
    }

    /// Report whether the analyzed function uses Go's `-8(sp)` red-zone frame layout
    /// (`goFpRedZone := true` in `Arm64AtomHints`).
    fn is_go_fp_red_zone_with_analysis(&self, _analysis: &Self::CfgAnalysis) -> bool {
        false
    }

    /// Report whether the analyzed function accesses SP-relative memory or addresses at or above
    /// `entry_sp` (`ea_off >= 0`), requiring `FrameChunksAbLayoutAt` (`AtSp`) bridge theorems.
    fn uses_sp_above_entry_with_analysis(&self, _analysis: &Self::CfgAnalysis) -> bool {
        false
    }

    /// Report whether all blocks of `(cfg, l1_fn)` lie within the ISA backend's decidable
    /// semantic Cert 1 block checker fragment (`arm64CheckData` / `checkArm64Block`) under
    /// `leak_model`.
    fn is_semantic_cert1_checkable(
        &self,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
        _l1_fn: &V4Fn,
        _leak_model: LeakModel,
    ) -> bool {
        false
    }

    /// Variant of [`Self::is_semantic_cert1_checkable`] reusing a precomputed [`Self::CfgAnalysis`].
    fn is_semantic_cert1_checkable_with_analysis(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        l1_fn: &V4Fn,
        leak_model: LeakModel,
        _analysis: &Self::CfgAnalysis,
    ) -> bool {
        self.is_semantic_cert1_checkable(cfg, entry_cc, l1_fn, leak_model)
    }

    /// True when the backend supports block-entry `undefLocs` annotations (e.g. AtomBridge),
    /// allowing untracked or call-clobbered live-in locations to be seeded at block entry rather
    /// than emitting trailing `Op::Undef` ops before terminators.
    fn supports_block_entry_undef_locs(&self) -> bool {
        false
    }

    /// Per-block filter for seeding `undefLocs` at block entry: returns one entry per block in
    /// `cfg.blocks`, where `None` forbids seeding any `undefLocs` on that block (e.g. dead/cold
    /// empty blocks or unreachable blocks) and `Some(forbidden)` lists the specific locations
    /// forbidden at that block's entry (e.g. currently `.inReg` in `savedMap` or live `retState`).
    /// Computed once per split round before the seeding loop.
    fn block_unseedable_undef_locs(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        _entry_cc: &CallConv<Self::Loc>,
    ) -> Vec<Option<BTreeSet<Self::Loc>>> {
        vec![None; cfg.blocks.len()]
    }

    /// Variant of [`Self::block_unseedable_undef_locs`] reusing a precomputed [`Self::CfgAnalysis`].
    fn block_unseedable_undef_locs_with_analysis(
        &self,
        cfg: &MachCfg<Self::Insn, Self::Loc>,
        entry_cc: &CallConv<Self::Loc>,
        _analysis: &Self::CfgAnalysis,
    ) -> Vec<Option<BTreeSet<Self::Loc>>> {
        self.block_unseedable_undef_locs(cfg, entry_cc)
    }

    /// Return the byte offset at which `insn` starts in the atom, if available.
    fn insn_start_off(&self, _insn: &Self::Insn) -> Option<u64> {
        None
    }

    /// True iff `insn` is a standalone call/kill boundary after which a basic block may safely be
    /// split to host block-entry `undefLocs` for locations killed by `insn`.
    fn is_post_kill_split_insn(&self, _insn: &Self::Insn) -> bool {
        false
    }

    /// True iff `insn` handles an untracked read of `loc` inline (e.g., `MOVK` via
    /// `checkArm64AtomMovkUndef`), so splitting after a preceding kill is unnecessary for `loc`.
    fn handles_inline_undef_read(&self, _insn: &Self::Insn, _loc: Self::Loc) -> bool {
        false
    }

    /// True iff `cfg.blocks[blk_idx]` may safely be split right before `insns[split_idx]`
    /// (i.e. not inside a fused multi-instruction relocation pair or jump-table sequence).
    fn can_split_block_at(
        &self,
        _cfg: &MachCfg<Self::Insn, Self::Loc>,
        _blk_idx: usize,
        _split_idx: usize,
    ) -> bool {
        false
    }
}

/// One contiguous slice of a carved stack frame, mirroring `ProofLib.Arm64.V4.FrameChunk`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FrameChunkSpec {
    Saved,
    LocalAlloca { slot: AllocaId, size: u64 },
    Pad(u64),
}

/// Live direct `.call26`, tail-call `.jump26`, or unrelocated self-recursive `BL` site recorded
/// during lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomCalleeSite {
    pub sym: SymId,
    pub sym_name: String,
    pub reloc_offset: u64,
    pub addend: i64,
    pub cc_id: CallConvId,
    pub is_tail: bool,
    pub preserve_d_regs: Vec<usize>,
    /// True when this callee targets the enclosing `CodeAtom` itself (`.atom <self>.id 0`).
    pub is_self_atom: bool,
}

/// Relocated symbol-address (`ADRP+ADD`) site recorded during lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomSymSite {
    pub sym: SymId,
    pub sym_name: String,
    pub reloc_offset: u64,
    pub addend: i64,
}

/// Standalone relocated static data-address site (`.adrpHi21`, `.addLo12`, or `.ldst*Lo12`),
/// or self-atom reference for intra-atom `ADR` / jump tables, mirroring
/// `ProofLib.Arm64.V4.Arm64DataRefDesc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomDataRefSite {
    pub sym: SymId,
    pub sym_name: String,
    pub reloc_offset: u64,
    pub addend: i64,
    pub sym_addend: i64,
    /// True when this entry binds `sym` to the enclosing `CodeAtom` (`.atom <self>.id 0`).
    pub is_self_atom: bool,
}

/// Fused or standalone GOT slot relocation site (`.adrGotPage` / `.ld64GotLo12Nc`)
/// recorded during lowering, mirroring `ProofLib.Arm64.V4.Arm64GotPairDesc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomGotPairSite {
    pub sym: SymId,
    pub sym_name: String,
    pub reloc_offset: u64,
    pub addend: i64,
    pub sym_addend: i64,
}

/// Indirect call (`BLR`, `is_tail = false`) or indirect tail-call (`BR`, `is_tail = true`)
/// site recorded during lowering, mirroring `ProofLib.Arm64.V4.Arm64IndCallDesc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomIndCallSite {
    pub offset: u64,
    pub cc_id: CallConvId,
    pub is_tail: bool,
}

/// Non-relocated jump-table `BR` site recorded during lowering, mirroring
/// `ProofLib.Arm64.V4.Arm64JumpTableHint`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomJumpTableSite {
    pub offset: u64,
    pub self_sym: SymId,
    pub shift: usize,
    pub scrut_loc: String,
    pub arm_offsets: Vec<u64>,
    pub is_stride: bool,
}

/// Fused 6-instruction relative jump-table site (`ADRP+ADD+LDRH+ADR+ADD(SXTH)+BR`)
/// recorded during lowering, mirroring `ProofLib.Arm64.V4.Arm64JumpTableDesc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomJumpTableExtSite {
    pub offset: u64,
    pub tbl_sym: SymId,
    pub tbl_addend: i64,
    pub entries: Vec<u16>,
    pub arms: Vec<BlockId>,
}

/// Symbolic descriptor tying a stack `AllocaId` to its signed offset from `entrySp`,
/// mirroring `ProofLib.V4.L1.SpillSlotDesc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpillSlotDesc {
    pub slot: AllocaId,
    pub offset_from_entry_sp: i64,
    pub size: u64,
}

/// Per-block Cert 1 location and frame-state annotations aligned with `MachCfg.blocks`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BlockCert1Hint {
    /// Ordered block-entry parameter location names (`LocMap.ofParams`).
    pub entry_locs: Vec<String>,
    /// Stack-pointer offset relative to `entrySp` at block entry.
    pub sp_offset: i64,
    /// Spilled callee-saved register `(loc_name, offset_from_entry_sp)` pairs at block entry.
    pub saved_spills: Vec<(String, i64)>,
    /// Return-address spill offset relative to `entrySp` (`None` = `.inReg`).
    pub ret_spilled: Option<i64>,
    /// Stack spill-slot / local-alloca descriptors (`blkSpills`) available in this block.
    pub spills: Vec<SpillSlotDesc>,
    /// Currently-free 8-byte callee-saved stack slots (relative to `entrySp`) at block entry.
    pub free_slots: Vec<i64>,
    /// Leading demonic untracked locations seeded via `Op.undef` at block entry (`undefLocs`).
    pub undef_locs: Vec<String>,
    /// Spilled callee-saved 64-bit FP register `(loc_name, offset_from_entry_sp)` pairs (`d64Spills`).
    pub d64_spills: Vec<(String, i64)>,
    /// True iff this block is an unreachable cold block (`insnsLen = 0`, `ops = []`, `term = .unreachable`).
    pub dead: bool,
}

/// Configuration for the ISA-neutral V4 lifting pipeline.
#[derive(Debug, Clone)]
pub struct V4LiftConfig {
    pub leak_model: LeakModel,
    pub cutpoint_policy: CutpointPolicy,
    pub ssa_order: SsaParamOrder,
    pub param_names: Vec<Option<String>>,
}

impl Default for V4LiftConfig {
    fn default() -> Self {
        Self {
            leak_model: LeakModel::Erased,
            cutpoint_policy: CutpointPolicy::LoopHeadersAndMultiPred,
            ssa_order: SsaParamOrder::BfsFirstUse,
            param_names: Vec::new(),
        }
    }
}

/// Complete output of the ISA-neutral V4 lifting pipeline (`L0 -> L1 -> L2 + Origins + Cutpoints`).
#[derive(Debug, Clone)]
pub struct V4LiftOutput<Insn, Loc> {
    pub mach_cfg: MachCfg<Insn, Loc>,
    /// Lean term renderings of each `MachBlock`'s decoded instructions (aligned with `mach_cfg.blocks`).
    pub mach_block_insns_lean: Vec<Vec<String>>,
    /// Per-block Cert 1 location and frame-state annotations aligned with `mach_cfg.blocks`.
    pub block_cert1_hints: Vec<BlockCert1Hint>,
    /// True when all blocks lie within the ISA's decidable semantic Cert 1 block checker fragment.
    pub semantic_cert1_checkable: bool,
    /// Total carved stack frame size in bytes (16-byte aligned) for placement-generic AtomBridge hints.
    pub frame_size: u64,
    /// Contiguous stack-frame partition (`FrameChunk`s summing to `frame_size`) for AtomBridge hints.
    pub frame_chunks: Vec<FrameChunkSpec>,
    /// True when the lifted function uses Go's `-8(sp)` red-zone prologue/epilogue frame layout.
    pub go_fp_red_zone: bool,
    /// True when the lifted function accesses SP-relative slots or addresses at `ea_off >= 0`.
    pub uses_sp_above_entry: bool,
    /// Live `.call26` / `.jump26` callee sites recorded during lowering.
    pub callee_sites: Vec<AtomCalleeSite>,
    /// Relocated `ADRP+ADD` symbol-address sites recorded during lowering.
    pub sym_sites: Vec<AtomSymSite>,
    /// Standalone relocated static data-address sites recorded during lowering.
    pub data_ref_sites: Vec<AtomDataRefSite>,
    /// Fused or standalone GOT slot relocation sites recorded during lowering.
    pub got_pair_sites: Vec<AtomGotPairSite>,
    /// Indirect call (`BLR`) and indirect tail-call (`BR`) sites recorded during lowering.
    pub ind_call_sites: Vec<AtomIndCallSite>,
    /// Non-relocated jump-table `BR` sites recorded during lowering (`hints.jumpTables`).
    pub jump_table_sites: Vec<AtomJumpTableSite>,
    /// Fused 6-instruction relative jump-table sites recorded during lowering (`hints.jumpTablesExt`).
    pub jump_table_ext_sites: Vec<AtomJumpTableExtSite>,
    pub cfg_graph: CfgGraph,
    pub dom_info: CfgDomInfo,
    pub cutpoints: CutpointPlan,
    pub l1_fn: V4Fn,
    pub l2_fn: V4Fn,
    pub l2_plan: L2HintPlan,
    pub origin_hints: OriginHints,
}

/// Generic ISA-neutral V4 lifting driver:
/// 1. `frontend.decode_cfg` (`L0` plain `MachCfg`)
/// 2. `compute_cfg_dom` + `select_cutpoints`
/// 3. `compute_backward_liveness` + `compute_canonical_block_params`
/// 4. Per-block `frontend.lower_block` (`L1` `V4Fn`) + `check_wf()`
/// 5. `run_l2_raising` (`L2` canonical `V4Fn` + `L2HintPlan`) + `check_wf()`
/// 6. `analyze_origin_hints` (legible `OriginMem` hints)
pub fn lift_with_frontend<F: IsaFrontend>(
    frontend: &F,
    fn_name: &str,
    bytes: &[u8],
    entry_off: u64,
    relocs: &[RelocInfo],
    entry_cc_override: Option<CallConv<F::Loc>>,
    cc_registry: &CallConvRegistry<F::Loc>,
    rodata: Option<&dyn RodataLookup>,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<F::Insn, F::Loc>> {
    let mach_cfg =
        frontend.decode_cfg_with_cc(fn_name, bytes, entry_off, relocs, cc_registry)?;
    lift_mach_cfg(
        frontend,
        mach_cfg,
        entry_cc_override,
        cc_registry,
        rodata,
        config,
    )
}

/// Lift an already-decoded [`MachCfg`] through the ISA-neutral `L1 -> L2` pipeline.
pub fn lift_mach_cfg<F: IsaFrontend>(
    frontend: &F,
    mut mach_cfg: MachCfg<F::Insn, F::Loc>,
    entry_cc_override: Option<CallConv<F::Loc>>,
    cc_registry: &CallConvRegistry<F::Loc>,
    rodata: Option<&dyn RodataLookup>,
    config: &V4LiftConfig,
) -> Result<V4LiftOutput<F::Insn, F::Loc>> {
    if mach_cfg.blocks.is_empty() {
        bail!("MachCfg `{}` has zero blocks", mach_cfg.name);
    }
    let entry_cc = entry_cc_override.unwrap_or_else(|| frontend.default_call_conv());
    let mut cfg_analysis = frontend.prepare_cfg_analysis(&mach_cfg, &entry_cc);
    if mach_cfg.allocas.is_empty() {
        mach_cfg.allocas =
            frontend.compute_allocas_with_analysis(&mach_cfg, &entry_cc, &cfg_analysis);
    }

    let (cfg_graph, dom_info, cutpoints, canonical_params, block_undef_locs) =
        compute_cfg_params_and_undef_locs(
            frontend,
            &mut mach_cfg,
            &entry_cc,
            cc_registry,
            config,
            &mut cfg_analysis,
        );

    let n = mach_cfg.blocks.len();
    let mut block_params_by_id = BTreeMap::new();
    for (i, blk) in mach_cfg.blocks.iter().enumerate() {
        block_params_by_id.insert(blk.id, canonical_params[i].clone());
    }

    let mut loc_tys = BTreeMap::new();
    for loc in frontend.all_tracked_locs() {
        loc_tys.insert(loc, frontend.loc_ty(loc));
    }
    for &loc in entry_cc
        .arg_locs
        .iter()
        .chain(entry_cc.ret_locs.iter())
        .chain(entry_cc.preserved_locs.iter())
    {
        loc_tys.entry(loc).or_insert_with(|| frontend.loc_ty(loc));
    }

    let entry_cc_spec = entry_cc.to_spec(
        0,
        |l| frontend.loc_lean_name(*l),
        |l| frontend.loc_ty(*l),
    );
    let raw_table = frontend.raw_island_table();

    let mut ctx = LowerCtx::new(block_params_by_id, loc_tys, entry_cc_spec, raw_table)
        .with_leak_model(config.leak_model);
    let mut v4_blocks = Vec::with_capacity(n);
    let mut fn_entry_params = Vec::new();

    for (bi, blk) in mach_cfg.blocks.iter().enumerate() {
        let params = ctx.begin_block(blk.id);
        if !block_undef_locs[bi].is_empty() {
            ctx.seed_undef_locs(&block_undef_locs[bi]);
        }
        if blk.id == mach_cfg.entry {
            fn_entry_params = params.clone();
        }
        let term = frontend.lower_block_with_analysis(
            blk,
            &mach_cfg,
            &entry_cc,
            cc_registry,
            &mut ctx,
            &cfg_analysis,
        )?;
        v4_blocks.push(ctx.finish_block(blk.id, params, term));
    }

    let (
        call_convs,
        sym_table,
        raw_table,
        callee_sites,
        sym_sites,
        data_ref_sites,
        got_pair_sites,
        ind_call_sites,
        jump_table_sites,
        jump_table_ext_sites,
    ) = ctx.into_tables_with_sites();
    let ret_tys: Vec<Ty> = entry_cc
        .ret_locs
        .iter()
        .map(|l| frontend.loc_ty(*l))
        .collect();

    let l1_fn = V4Fn {
        name: mach_cfg.name.clone(),
        entry: mach_cfg.entry,
        cc: 0,
        params: fn_entry_params,
        ret_tys,
        allocas: mach_cfg.allocas.clone(),
        blocks: v4_blocks,
        call_convs,
        sym_table,
        raw_table,
    };
    l1_fn.check_wf()?;

    let (l2_fn, l2_plan) = run_l2_raising(&l1_fn, config.leak_model, rodata);
    l2_fn.check_wf()?;

    let origin_hints = analyze_origin_hints(&l2_fn, &config.param_names);
    let mach_block_insns_lean: Vec<Vec<String>> = mach_cfg
        .blocks
        .iter()
        .map(|b| b.insns.iter().map(|i| frontend.insn_to_lean(i)).collect())
        .collect();
    let mut block_cert1_hints =
        frontend.compute_block_frame_hints_with_analysis(&mach_cfg, &entry_cc, &cfg_analysis);
    if block_cert1_hints.len() != mach_cfg.blocks.len() {
        block_cert1_hints.resize(mach_cfg.blocks.len(), BlockCert1Hint::default());
    }
    for (i, hint) in block_cert1_hints.iter_mut().enumerate() {
        hint.entry_locs = canonical_params[i]
            .iter()
            .map(|l| frontend.loc_lean_name(*l))
            .collect();
        hint.undef_locs = block_undef_locs[i]
            .iter()
            .map(|l| frontend.loc_lean_name(*l))
            .collect();
    }
    let semantic_cert1_checkable = frontend.is_semantic_cert1_checkable_with_analysis(
        &mach_cfg,
        &entry_cc,
        &l1_fn,
        config.leak_model,
        &cfg_analysis,
    );
    let (frame_size, frame_chunks) =
        frontend.compute_frame_layout_with_analysis(&mach_cfg, &entry_cc, &cfg_analysis);
    let go_fp_red_zone = frontend.is_go_fp_red_zone_with_analysis(&cfg_analysis);
    let uses_sp_above_entry = frontend.uses_sp_above_entry_with_analysis(&cfg_analysis);

    Ok(V4LiftOutput {
        mach_cfg,
        mach_block_insns_lean,
        block_cert1_hints,
        semantic_cert1_checkable,
        frame_size,
        frame_chunks,
        go_fp_red_zone,
        uses_sp_above_entry,
        callee_sites,
        sym_sites,
        data_ref_sites,
        got_pair_sites,
        ind_call_sites,
        jump_table_sites,
        jump_table_ext_sites,
        cfg_graph,
        dom_info,
        cutpoints,
        l1_fn,
        l2_fn,
        l2_plan,
        origin_hints,
    })
}

fn split_mach_block_at<F: IsaFrontend>(
    frontend: &F,
    mach_cfg: &mut MachCfg<F::Insn, F::Loc>,
    blk_idx: usize,
    split_idx: usize,
) -> bool {
    if !frontend.can_split_block_at(mach_cfg, blk_idx, split_idx) {
        return false;
    }
    let Some(tail_start_off) = mach_cfg
        .blocks
        .get(blk_idx)
        .and_then(|b| b.insns.get(split_idx))
        .and_then(|i| frontend.insn_start_off(i))
    else {
        return false;
    };
    let new_id = mach_cfg.blocks.len() as BlockId;
    let tail_insns = mach_cfg.blocks[blk_idx].insns.split_off(split_idx);
    let tail_static_pcs = if mach_cfg.blocks[blk_idx].static_pcs.len() > split_idx {
        mach_cfg.blocks[blk_idx].static_pcs.split_off(split_idx)
    } else {
        Vec::new()
    };
    let orig_is_exit = std::mem::replace(&mut mach_cfg.blocks[blk_idx].is_exit, false);
    let orig_is_cold = std::mem::replace(&mut mach_cfg.blocks[blk_idx].is_cold, false);
    let orig_succs = std::mem::replace(&mut mach_cfg.blocks[blk_idx].succs, vec![new_id]);
    mach_cfg.blocks.push(MachBlock {
        id: new_id,
        start_off: tail_start_off,
        insns: tail_insns,
        succs: orig_succs,
        is_exit: orig_is_exit,
        is_cold: orig_is_cold,
        static_pcs: tail_static_pcs,
    });
    true
}

#[allow(clippy::type_complexity)]
fn compute_cfg_params_and_undef_locs<F: IsaFrontend>(
    frontend: &F,
    mach_cfg: &mut MachCfg<F::Insn, F::Loc>,
    entry_cc: &CallConv<F::Loc>,
    cc_registry: &CallConvRegistry<F::Loc>,
    config: &V4LiftConfig,
    cfg_analysis: &mut F::CfgAnalysis,
) -> (
    CfgGraph,
    CfgDomInfo,
    CutpointPlan,
    Vec<Vec<F::Loc>>,
    Vec<Vec<F::Loc>>,
) {
    let max_split_rounds = mach_cfg
        .blocks
        .iter()
        .map(|b| b.insns.len())
        .sum::<usize>()
        .max(16);

    let init_n = mach_cfg.blocks.len();
    let mut blk_effs: Vec<Vec<InsnEffect<F::Loc>>> = Vec::with_capacity(init_n);
    for blk in &mach_cfg.blocks {
        let mut effs = Vec::with_capacity(blk.insns.len());
        for insn in &blk.insns {
            effs.push(frontend.insn_effect_in_cfg_with_analysis(
                insn,
                mach_cfg,
                entry_cc,
                cc_registry,
                cfg_analysis,
            ));
        }
        blk_effs.push(effs);
    }

    if !frontend.supports_block_entry_undef_locs() {
        let cfg_graph = mach_cfg.to_cfg_graph();
        let mut summaries = Vec::with_capacity(init_n);
        let mut exit_live_out = Vec::with_capacity(init_n);
        for (bi, blk) in mach_cfg.blocks.iter().enumerate() {
            let mut summary = BlockLivenessSummary::default();
            for eff in &blk_effs[bi] {
                summary.record_step(&eff.reads, &eff.writes, &eff.kills);
            }
            summaries.push(summary);
            exit_live_out.push(
                frontend
                    .exit_live_out(blk, mach_cfg, entry_cc)
                    .into_iter()
                    .collect(),
            );
        }
        let liveness =
            compute_backward_liveness(init_n, &cfg_graph.succs, &summaries, &exit_live_out);
        let canonical_params = compute_canonical_block_params(
            cfg_graph.entry,
            &cfg_graph.succs,
            &liveness,
            &entry_cc.arg_locs,
            config.ssa_order,
        );
        let dom_info = compute_cfg_dom(&cfg_graph);
        let cutpoints = select_cutpoints(&dom_info, config.cutpoint_policy.clone());
        return (
            cfg_graph,
            dom_info,
            cutpoints,
            canonical_params,
            vec![Vec::new(); init_n],
        );
    }

    // Build a dense `0..num_locs` universe in ascending `Ord` order once before any splits:
    // splitting a block moves existing instructions without introducing new locations.
    let mut universe_set: BTreeSet<F::Loc> = entry_cc
        .arg_locs
        .iter()
        .chain(entry_cc.ret_locs.iter())
        .chain(entry_cc.preserved_locs.iter())
        .copied()
        .collect();
    for effs in &blk_effs {
        for eff in effs {
            universe_set.extend(eff.reads.iter().copied());
            universe_set.extend(eff.writes.iter().copied());
            universe_set.extend(eff.kills.iter().copied());
        }
    }
    let init_exit_live_out: Vec<Vec<F::Loc>> = mach_cfg
        .blocks
        .iter()
        .map(|blk| frontend.exit_live_out(blk, mach_cfg, entry_cc))
        .collect();
    for ex in &init_exit_live_out {
        universe_set.extend(ex.iter().copied());
    }
    let locs: Vec<F::Loc> = universe_set.into_iter().collect();
    let num_locs = locs.len();
    let loc_to_idx: BTreeMap<F::Loc, usize> =
        locs.iter().enumerate().map(|(i, &l)| (l, i)).collect();

    let entry_arg_indices: Vec<usize> = entry_cc
        .arg_locs
        .iter()
        .map(|l| loc_to_idx[l])
        .collect();
    let mut entry_arg_mask = DenseBitSet::empty(num_locs);
    for &idx in &entry_arg_indices {
        entry_arg_mask.insert(idx);
    }

    let summarize_block_masks =
        |effs: &[InsnEffect<F::Loc>]| -> (DenseBitSet, DenseBitSet, DenseBitSet, DenseBitSet) {
            let mut use_mask = DenseBitSet::empty(num_locs);
            let mut def_or_kill = DenseBitSet::empty(num_locs);
            let mut def_kill = DenseBitSet::empty(num_locs);
            let mut def_gen = DenseBitSet::empty(num_locs);
            for eff in effs {
                for &r in &eff.reads {
                    let idx = loc_to_idx[&r];
                    if !def_or_kill.contains(idx) {
                        use_mask.insert(idx);
                    }
                }
                for &w in &eff.writes {
                    def_or_kill.insert(loc_to_idx[&w]);
                }
                for &k in &eff.kills {
                    let idx = loc_to_idx[&k];
                    def_or_kill.insert(idx);
                    def_gen.remove(idx);
                    def_kill.insert(idx);
                }
                for &w in &eff.writes {
                    let idx = loc_to_idx[&w];
                    def_kill.remove(idx);
                    def_gen.insert(idx);
                }
            }
            (use_mask, def_or_kill, def_kill, def_gen)
        };

    let mut base_use_masks = Vec::with_capacity(init_n);
    let mut base_def_masks = Vec::with_capacity(init_n);
    let mut blk_def_kill = Vec::with_capacity(init_n);
    let mut blk_def_gen = Vec::with_capacity(init_n);
    let mut exit_masks = Vec::with_capacity(init_n);
    for (bi, effs) in blk_effs.iter().enumerate() {
        let (u, d, k, g) = summarize_block_masks(effs);
        base_use_masks.push(u);
        base_def_masks.push(d);
        blk_def_kill.push(k);
        blk_def_gen.push(g);
        let mut e = DenseBitSet::empty(num_locs);
        for &loc in &init_exit_live_out[bi] {
            e.insert(loc_to_idx[&loc]);
        }
        exit_masks.push(e);
    }

    let apply_split_updates = |bi: usize,
                               split_idx: usize,
                               mach_cfg: &MachCfg<F::Insn, F::Loc>,
                               cfg_analysis: &mut F::CfgAnalysis,
                               blk_effs: &mut Vec<Vec<InsnEffect<F::Loc>>>,
                               base_use_masks: &mut Vec<DenseBitSet>,
                               base_def_masks: &mut Vec<DenseBitSet>,
                               blk_def_kill: &mut Vec<DenseBitSet>,
                               blk_def_gen: &mut Vec<DenseBitSet>,
                               exit_masks: &mut Vec<DenseBitSet>| {
        let new_blk_idx = mach_cfg.blocks.len() - 1;
        frontend.on_block_split(mach_cfg, entry_cc, bi, new_blk_idx, cfg_analysis);
        let tail_effs = blk_effs[bi].split_off(split_idx);
        blk_effs.push(tail_effs);
        let (u1, d1, k1, g1) = summarize_block_masks(&blk_effs[bi]);
        base_use_masks[bi] = u1;
        base_def_masks[bi] = d1;
        blk_def_kill[bi] = k1;
        blk_def_gen[bi] = g1;
        let (u2, d2, k2, g2) = summarize_block_masks(&blk_effs[new_blk_idx]);
        base_use_masks.push(u2);
        base_def_masks.push(d2);
        blk_def_kill.push(k2);
        blk_def_gen.push(g2);
        let mut e1 = DenseBitSet::empty(num_locs);
        for loc in frontend.exit_live_out(&mach_cfg.blocks[bi], mach_cfg, entry_cc) {
            if let Some(&idx) = loc_to_idx.get(&loc) {
                e1.insert(idx);
            }
        }
        exit_masks[bi] = e1;
        let mut e2 = DenseBitSet::empty(num_locs);
        for loc in frontend.exit_live_out(&mach_cfg.blocks[new_blk_idx], mach_cfg, entry_cc) {
            if let Some(&idx) = loc_to_idx.get(&loc) {
                e2.insert(idx);
            }
        }
        exit_masks.push(e2);
    };

    for round in 0..=max_split_rounds {
        let cfg_graph = mach_cfg.to_cfg_graph();
        let n = mach_cfg.blocks.len();

        let dead_blk: Vec<bool> = mach_cfg
            .blocks
            .iter()
            .map(|b| b.is_cold && b.insns.is_empty())
            .collect();
        let mut reachable = vec![false; n];
        let mut bfs_order = Vec::with_capacity(n);
        if cfg_graph.entry < n && !dead_blk[cfg_graph.entry] {
            let mut q = VecDeque::new();
            reachable[cfg_graph.entry] = true;
            q.push_back(cfg_graph.entry);
            while let Some(u) = q.pop_front() {
                bfs_order.push(u);
                for &s in &cfg_graph.succs[u] {
                    if s < n && !dead_blk[s] && !reachable[s] {
                        reachable[s] = true;
                        q.push_back(s);
                    }
                }
            }
        }
        let mut full_bfs_order = Vec::with_capacity(n);
        if cfg_graph.entry < n {
            let mut seen = vec![false; n];
            let mut q = VecDeque::new();
            seen[cfg_graph.entry] = true;
            q.push_back(cfg_graph.entry);
            while let Some(u) = q.pop_front() {
                full_bfs_order.push(u);
                for &s in &cfg_graph.succs[u] {
                    if s < n && !seen[s] {
                        seen[s] = true;
                        q.push_back(s);
                    }
                }
            }
        }
        let rev_bfs_order: Vec<usize> = full_bfs_order.iter().rev().copied().collect();

        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut all_preds: Vec<Vec<usize>> = vec![Vec::new(); n];
        for u in 0..n {
            for &s in &cfg_graph.succs[u] {
                if s < n {
                    if !all_preds[s].contains(&u) {
                        all_preds[s].push(u);
                    }
                    if reachable[u] && reachable[s] && !preds[s].contains(&u) {
                        preds[s].push(u);
                    }
                }
            }
        }

        let mut cur_live_in = solve_backward_liveness_dense(
            n,
            num_locs,
            &cfg_graph.succs,
            &all_preds,
            &rev_bfs_order,
            &base_use_masks,
            &base_def_masks,
            &exit_masks,
        );

        // First, split any reachable block right after a call/kill instruction if a killed
        // location is read later in the same block (other than via inline-undef `MOVK`) or flows
        // un-redefined into a multi-predecessor successor that expects it live-in.
        if round < max_split_rounds {
            let mut split_target: Option<(usize, usize)> = None;
            'find_kill_split: for bi in 0..n {
                if !reachable[bi] || mach_cfg.blocks[bi].insns.len() < 2 {
                    continue;
                }
                let insns = &mach_cfg.blocks[bi].insns;
                let effs = &blk_effs[bi];
                for i in 0..insns.len() - 1 {
                    if !frontend.is_post_kill_split_insn(&insns[i]) {
                        continue;
                    }
                    let mut killed_still_dead = DenseBitSet::empty(num_locs);
                    for &k in &effs[i].kills {
                        killed_still_dead.insert(loc_to_idx[&k]);
                    }
                    for &w in &effs[i].writes {
                        killed_still_dead.remove(loc_to_idx[&w]);
                    }
                    if killed_still_dead.is_empty() {
                        continue;
                    }
                    let mut needs_split = false;
                    for j in (i + 1)..insns.len() {
                        for &r in &effs[j].reads {
                            if killed_still_dead.contains(loc_to_idx[&r])
                                && !frontend.handles_inline_undef_read(&insns[j], r)
                            {
                                needs_split = true;
                                break;
                            }
                        }
                        if needs_split {
                            break;
                        }
                        for &w in &effs[j].writes {
                            killed_still_dead.remove(loc_to_idx[&w]);
                        }
                        if killed_still_dead.is_empty() {
                            break;
                        }
                    }
                    if !needs_split && !killed_still_dead.is_empty() {
                        for &s in &cfg_graph.succs[bi] {
                            if s < n
                                && reachable[s]
                                && preds[s].len() > 1
                                && killed_still_dead.intersects(&cur_live_in[s])
                            {
                                needs_split = true;
                                break;
                            }
                        }
                    }
                    if needs_split && frontend.can_split_block_at(mach_cfg, bi, i + 1) {
                        split_target = Some((bi, i + 1));
                        break 'find_kill_split;
                    }
                }
            }
            if let Some((bi, split_idx)) = split_target
                && split_mach_block_at(frontend, mach_cfg, bi, split_idx)
            {
                apply_split_updates(
                    bi,
                    split_idx,
                    mach_cfg,
                    cfg_analysis,
                    &mut blk_effs,
                    &mut base_use_masks,
                    &mut base_def_masks,
                    &mut blk_def_kill,
                    &mut blk_def_gen,
                    &mut exit_masks,
                );
                continue;
            }
        }

        // Forward may-defined analysis (least fixed point with UNION across reachable
        // predecessors): `loc ∈ may_def_in[bi]` iff at least one reachable path from entry to `bi`
        // defines `loc` (entry arg or instruction write) without subsequently killing it. Never
        // seed block-entry `undef_locs` for a location in `may_def_in[bi]`, since doing so would
        // unconditionally overwrite live values arriving on defined paths (e.g. `Option::Some` /
        // `Result::Ok` payload registers at a join block or downstream block).
        let mut may_def_in: Vec<DenseBitSet> = vec![DenseBitSet::empty(num_locs); n];
        let mut may_def_out: Vec<DenseBitSet> = vec![DenseBitSet::empty(num_locs); n];
        {
            let mut in_queue = vec![false; n];
            let mut queue = VecDeque::with_capacity(n);
            if cfg_graph.entry < n && reachable[cfg_graph.entry] {
                let mut init_out = entry_arg_mask.clone();
                init_out.difference_with(&blk_def_kill[cfg_graph.entry]);
                init_out.union_with(&blk_def_gen[cfg_graph.entry]);
                may_def_in[cfg_graph.entry] = entry_arg_mask.clone();
                may_def_out[cfg_graph.entry] = init_out;
                for &u in &bfs_order {
                    if u != cfg_graph.entry && !in_queue[u] {
                        in_queue[u] = true;
                        queue.push_back(u);
                    }
                }
            }
            while let Some(bi) = queue.pop_front() {
                in_queue[bi] = false;
                let mut new_in = DenseBitSet::empty(num_locs);
                for &p in &preds[bi] {
                    new_in.union_with(&may_def_out[p]);
                }
                let mut new_out = new_in.clone();
                new_out.difference_with(&blk_def_kill[bi]);
                new_out.union_with(&blk_def_gen[bi]);
                let out_changed = may_def_out[bi] != new_out;
                if may_def_in[bi] != new_in || out_changed {
                    may_def_in[bi] = new_in;
                    may_def_out[bi] = new_out;
                    if out_changed {
                        for &s in &cfg_graph.succs[bi] {
                            if s < n && reachable[s] && s != cfg_graph.entry && !in_queue[s] {
                                in_queue[s] = true;
                                queue.push_back(s);
                            }
                        }
                    }
                }
            }
        }

        // Fixed-point forward must-defined analysis seeding block-entry `undef_locs` on blocks
        // whose live-in locations are undefined on every reachable incoming path (not in
        // `may_def_in`), pushing `Op::Undef` onto undefined predecessor edges of partial-def joins.
        let unseedable_undef_locs =
            frontend.block_unseedable_undef_locs_with_analysis(mach_cfg, entry_cc, cfg_analysis);
        let forbidden_masks: Vec<Option<DenseBitSet>> = unseedable_undef_locs
            .iter()
            .map(|opt| {
                opt.as_ref().map(|set| {
                    let mut mask = DenseBitSet::empty(num_locs);
                    for &loc in set {
                        if let Some(&idx) = loc_to_idx.get(&loc) {
                            mask.insert(idx);
                        }
                    }
                    mask
                })
            })
            .collect();

        let mut block_undef_locs: Vec<Vec<F::Loc>> = vec![Vec::new(); n];
        let mut block_undef_masks: Vec<DenseBitSet> = vec![DenseBitSet::empty(num_locs); n];
        let mut eff_use_masks = base_use_masks.clone();
        let mut eff_def_masks = base_def_masks.clone();

        let solve_must_def_dense = |params_masks: &[DenseBitSet],
                                    undef_masks: &[DenseBitSet]|
         -> (Vec<Option<DenseBitSet>>, Vec<Option<DenseBitSet>>) {
            let mut avail_in: Vec<Option<DenseBitSet>> = vec![None; n];
            let mut def_out: Vec<Option<DenseBitSet>> = vec![None; n];
            let mut in_queue = vec![false; n];
            let mut queue = VecDeque::with_capacity(n);
            if cfg_graph.entry < n && reachable[cfg_graph.entry] {
                let mut init = entry_arg_mask.clone();
                init.union_with(&undef_masks[cfg_graph.entry]);
                init.difference_with(&blk_def_kill[cfg_graph.entry]);
                init.union_with(&blk_def_gen[cfg_graph.entry]);
                avail_in[cfg_graph.entry] = Some(entry_arg_mask.clone());
                def_out[cfg_graph.entry] = Some(init);
                for &s in &cfg_graph.succs[cfg_graph.entry] {
                    if s < n && reachable[s] && s != cfg_graph.entry && !in_queue[s] {
                        in_queue[s] = true;
                        queue.push_back(s);
                    }
                }
            }
            while let Some(bi) = queue.pop_front() {
                in_queue[bi] = false;
                let mut inter: Option<DenseBitSet> = None;
                for &p in &preds[bi] {
                    if let Some(p_out) = &def_out[p] {
                        match &mut inter {
                            None => inter = Some(p_out.clone()),
                            Some(cur) => cur.intersect_with(p_out),
                        }
                    }
                }
                let Some(new_avail) = inter else {
                    continue;
                };
                let mut new_out = params_masks[bi].clone();
                new_out.intersect_with(&new_avail);
                new_out.union_with(&undef_masks[bi]);
                new_out.difference_with(&blk_def_kill[bi]);
                new_out.union_with(&blk_def_gen[bi]);
                let out_changed = def_out[bi].as_ref() != Some(&new_out);
                if avail_in[bi].as_ref() != Some(&new_avail) || out_changed {
                    avail_in[bi] = Some(new_avail);
                    def_out[bi] = Some(new_out);
                    if out_changed {
                        for &s in &cfg_graph.succs[bi] {
                            if s < n && reachable[s] && s != cfg_graph.entry && !in_queue[s] {
                                in_queue[s] = true;
                                queue.push_back(s);
                            }
                        }
                    }
                }
            }
            (avail_in, def_out)
        };

        let compute_bfs_ranks = |live_in_masks: &[DenseBitSet]| -> Vec<usize> {
            let mut rank = vec![usize::MAX; num_locs];
            let mut next_rank = 0usize;
            for &idx in &entry_arg_indices {
                if rank[idx] == usize::MAX {
                    rank[idx] = next_rank;
                    next_rank += 1;
                }
            }
            if config.ssa_order == SsaParamOrder::BfsFirstUse {
                for &u in &full_bfs_order {
                    live_in_masks[u].for_each_one(|idx| {
                        if rank[idx] == usize::MAX {
                            rank[idx] = next_rank;
                            next_rank += 1;
                        }
                    });
                }
            }
            rank
        };

        let mut avail_in;
        let mut def_out;
        let mut params_masks = vec![DenseBitSet::empty(num_locs); n];
        loop {
            for bi in 0..n {
                if bi == cfg_graph.entry {
                    params_masks[bi] = entry_arg_mask.clone();
                } else {
                    let mut p = cur_live_in[bi].clone();
                    p.difference_with(&block_undef_masks[bi]);
                    params_masks[bi] = p;
                }
            }

            let res = solve_must_def_dense(&params_masks, &block_undef_masks);
            avail_in = res.0;
            def_out = res.1;
            let mut seeded_any = false;
            // Walk deepest-first (reverse BFS from entry) and seed one frontier block at a time
            // before recomputing liveness + must-def, avoiding redundant upstream seeding.
            for &bi in bfs_order.iter().rev() {
                let Some(forbidden) = forbidden_masks.get(bi).and_then(|o| o.as_ref()) else {
                    continue;
                };
                let mut to_seed_mask = if bi == cfg_graph.entry {
                    let mut m = cur_live_in[bi].clone();
                    m.difference_with(&entry_arg_mask);
                    m.difference_with(&block_undef_masks[bi]);
                    m
                } else {
                    let Some(avail) = avail_in[bi].as_ref() else {
                        continue;
                    };
                    let mut m = params_masks[bi].clone();
                    m.difference_with(avail);
                    // Never seed a block-entry `Op::Undef` for any location defined along at
                    // least one reachable incoming path (`may_def_in`): keep it in `entry_locs`
                    // so live values survive joins and undefined predecessors supply `Op::Undef`.
                    m.difference_with(&may_def_in[bi]);
                    if !m.is_empty() {
                        for &p in &preds[bi] {
                            if let Some(p_out) = &def_out[p] {
                                m.difference_with(p_out);
                                if m.is_empty() {
                                    break;
                                }
                            }
                        }
                    }
                    m
                };
                to_seed_mask.difference_with(forbidden);
                if !to_seed_mask.is_empty() {
                    let mut to_seed_indices = Vec::new();
                    to_seed_mask.for_each_one(|idx| to_seed_indices.push(idx));
                    if config.ssa_order == SsaParamOrder::BfsFirstUse && to_seed_indices.len() > 1 {
                        let rank = compute_bfs_ranks(&cur_live_in);
                        to_seed_indices.sort_by_key(|&idx| (rank[idx], idx));
                    }
                    for idx in to_seed_indices {
                        block_undef_locs[bi].push(locs[idx]);
                    }
                    block_undef_masks[bi].union_with(&to_seed_mask);
                    eff_use_masks[bi].difference_with(&to_seed_mask);
                    eff_def_masks[bi].union_with(&to_seed_mask);
                    cur_live_in = solve_backward_liveness_dense(
                        n,
                        num_locs,
                        &cfg_graph.succs,
                        &all_preds,
                        &rev_bfs_order,
                        &eff_use_masks,
                        &eff_def_masks,
                        &exit_masks,
                    );
                    seeded_any = true;
                    break;
                }
            }
            if !seeded_any {
                break;
            }
        }

        // Materialize canonical parameter order once after undef-seeding stabilizes.
        let final_rank = if config.ssa_order == SsaParamOrder::BfsFirstUse {
            Some(compute_bfs_ranks(&cur_live_in))
        } else {
            None
        };
        let mut canonical_params = Vec::with_capacity(n);
        for bi in 0..n {
            if bi == cfg_graph.entry {
                canonical_params.push(entry_cc.arg_locs.clone());
                continue;
            }
            let mut idxs = Vec::new();
            params_masks[bi].for_each_one(|idx| idxs.push(idx));
            if let Some(rank) = &final_rank {
                idxs.sort_by_key(|&idx| (rank[idx], idx));
            }
            canonical_params.push(idxs.into_iter().map(|idx| locs[idx]).collect());
        }

        // If any join block still has a live-in parameter undefined on a predecessor that could
        // not seed it at block entry (e.g., callee-saved register spilled mid-prologue), split
        // that predecessor right before its terminator so the single-pred tail can seed it.
        if round < max_split_rounds {
            let mut fallback_split: Option<(usize, usize)> = None;
            'find_join_split: for bi in 0..n {
                if !reachable[bi] || bi == cfg_graph.entry {
                    continue;
                }
                let Some(avail) = avail_in[bi].as_ref() else {
                    continue;
                };
                for &loc in &canonical_params[bi] {
                    let idx = loc_to_idx[&loc];
                    if avail.contains(idx) {
                        continue;
                    }
                    for &p in &preds[bi] {
                        let missing_in_p =
                            def_out[p].as_ref().is_some_and(|s| !s.contains(idx));
                        let forbidden_in_p = forbidden_masks
                            .get(p)
                            .and_then(|o| o.as_ref())
                            .is_some_and(|f| f.contains(idx));
                        let len = mach_cfg.blocks[p].insns.len();
                        let killed_by_last =
                            len > 0 && blk_effs[p][len - 1].kills.contains(&loc);
                        if missing_in_p
                            && forbidden_in_p
                            && !may_def_in[p].contains(idx)
                            && !killed_by_last
                            && len >= 2
                            && frontend.can_split_block_at(mach_cfg, p, len - 1)
                        {
                            fallback_split = Some((p, len - 1));
                            break 'find_join_split;
                        }
                    }
                }
            }
            if let Some((p, split_idx)) = fallback_split
                && split_mach_block_at(frontend, mach_cfg, p, split_idx)
            {
                apply_split_updates(
                    p,
                    split_idx,
                    mach_cfg,
                    cfg_analysis,
                    &mut blk_effs,
                    &mut base_use_masks,
                    &mut base_def_masks,
                    &mut blk_def_kill,
                    &mut blk_def_gen,
                    &mut exit_masks,
                );
                continue;
            }
        }

        let dom_info = compute_cfg_dom(&cfg_graph);
        let cutpoints = select_cutpoints(&dom_info, config.cutpoint_policy.clone());
        return (
            cfg_graph,
            dom_info,
            cutpoints,
            canonical_params,
            block_undef_locs,
        );
    }

    unreachable!("compute_cfg_params_and_undef_locs always returns by round == max_split_rounds")
}
