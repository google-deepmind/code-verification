/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink1
import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink3b

/-!
# `mallocng` `MMAP_SC` (`sc = 63`) Same-Page & `mremap` Shrinking `realloc` (`Cli.LinkExtReallocShrink3`)

Proves `step_realloc_shrink_mremap_324_at` (`0` `sorry`) for `libc_reallocAtom` `+0x324 .. +0x3e0`
on `bs.length < oldReq` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtReallocShrink3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs AbiCallOk Reaches
  StackBelow GName VaGranularity CodeAtomLoaded
  conditionHolds_HI_subPState step_atom_pure_noReloc step_atom_call26_frameX30
  vmaTokenAt vaSlotsAt vaSlotsAt_add anonRange physMem physMem_add brkOwn protNoneRange
  regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsTo_uninit_of_full
  ptsToUninit_zero ghostNatMapAuth ghostNatMapFrag
  bupd_mono sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  sepOr_sepConj_left sepOr_sepConj_right sepConj_assoc
  sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (ErrnoOwn)
open VerifiedLibraries.Mallocng (MallocngPlacement HeapStatePred ReallocFrame reallocStackFullSep
  libc_reallocAtom malloc_contextAtom malloc_lockAtom malloc_replacedAtom
  reaches_bind_regs_realloc sp_sub80_aligned16 inv_groups_wf
  mallocCtxSep metaAreaSep freeMetaNodeSep activeSlotOuterPrefixSep activeSlotSuffixSep
  groupMetaOnlySep groupHdrOnlySep slotSep
  groupTailSepAt groupSepAt
  sepList maxHeapPhysInit
  bupd_left_mr bupd_both_mr mmapPrefixAt relocatable_mmapPrefixAt
  mmapOldSuffixAt relocatable_mmapOldSuffixAt
  evalPureInstr?_ccmp_realloc ccmp_realloc_not_ls mmapSame_collapse_uninit
  realloc_packMetaFlags_and_hi52 realloc_packMetaFlags_lo16_and_fc0
  realloc_and_page_mask add_sub_cancel_left64 truncate32_and)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink1 (
  mremapShrinkVmaSpecAt mremapShrinkVmaSpecAt_frameX30 reallocShrinkRetPostAt
)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink3b (step_realloc_shrink_mremap_commit_35c_at)

private theorem pullR_loc {A B P R1 R2 : SepProp}
    (h1 : P ⊢ A ∗ R1) (h2 : R1 ⊢ B ∗ R2) : P ⊢ (A ∗ B) ∗ R2 := by
  rw [sepConj_assoc]; exact Entails.trans h1 (sepConj_mono_right A h2)

private theorem transR_loc {P Q R : SepProp} (h2 : Q ⊢ R) (h1 : P ⊢ Q) : P ⊢ R :=
  Entails.trans h1 h2

private theorem page_align_4115_loc (a b : Nat) :
    (a + 4115 + 16 * b) / 4096 * 4096 = VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes a (16 * b) := by
  unfold VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  omega

private theorem pageAlignUp_mul_4096_loc (k : Nat) : Arm64.pageAlignUp (k * 4096) = k * 4096 := by
  unfold Arm64.pageAlignUp PAGE_SIZE; omega

private theorem nat_le_sum_of_mem_loc {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp [List.sum_cons]
    · have := ih hm; simp [List.sum_cons]; omega

private theorem take_append_of_le_loc {α : Type} {xs ys : List α} {n : Nat}
    (hle : xs.length ≤ n) :
    (xs ++ ys).take n = xs ++ ys.take (n - xs.length) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp at hle
    | succ k =>
      simp only [List.cons_append, List.take_succ_cons, List.length_cons] at hle ⊢
      rw [ih (by omega), Nat.succ_sub_succ]

private theorem length_take_of_le_loc {α : Type} {xs : List α} {n : Nat}
    (hle : n ≤ xs.length) : (xs.take n).length = n := by
  rw [List.length_take]; omega

/-- Entry cut-point `+0x324 .. +0x3e0` for `MMAP_SC` shrinking `realloc` (`bs.length < oldReq`). -/
theorem step_realloc_shrink_mremap_324_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : HeapStatePred} {γ : GName} {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    {rb0 rb : MachineRegs}
    {st : VerifiedLibraries.Mallocng.Pure.MallocngState}
    {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : VerifiedLibraries.Mallocng.Pure.BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hmremap : ∀ fullBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "mremap") ctx (mremapShrinkVmaSpecAt vg fullBs))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : VerifiedLibraries.Mallocng.Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length +
      (st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hlt_shrink : bs.length < oldReq)
    (hnew_max : bs.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ)
    (hphys_avail : VerifiedLibraries.Mallocng.Pure.reallocPhysCost bs.length ≤ physAvail)
    (hslots_avail : VerifiedLibraries.Mallocng.Pure.reallocSlotsCost bs.length ≤ slotsAvail)
    (hpa_slot : physAvail ≤ vg.slotBytes)
    (hP_mremap : ∀ (newBase : BitVec 64) (newPages : Nat)
      (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length),
      (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off →
      (st.groups[gPos]'hgPos).sc = VerifiedLibraries.Mallocng.Pure.MMAP_SC →
      newPages ≤ (st.groups[gPos]'hgPos).mapPages →
      newPages * 4096 = VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes bs.length (16 * off) →
      VerifiedLibraries.Mallocng.Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat →
      newBase.toNat % 4096 = 0 →
      newBase.toNat + newPages * 4096 ≤ VerifiedLibraries.Mallocng.Pure.PURE_USER_VA_LIMIT →
      P (VerifiedLibraries.Mallocng.Pure.mremapResizeState st gPos newBase newPages allocId bs.length off)
        (physAvail + ((st.groups[gPos]'hgPos).mapPages * 4096 - newPages * 4096))
        physExtra slotsAvail slotsExtra)
    (hf : ReallocFrame rb0 rb)
    (hx0 : rb.x0 = (st.groups[gPos]'hgPos).groupAddr)
    (hx1 : rb.x1 = VerifiedLibraries.Mallocng.Pure.packMetaFlags (st.groups[gPos]'hgPos).lastIdx
      (st.groups[gPos]'hgPos).freeable (st.groups[gPos]'hgPos).sc (st.groups[gPos]'hgPos).mapPages)
    (hx2 : rb.x2 = 131051#64)
    (hx6 : rb.x6 = BitVec.ofNat 64 (st.groups[gPos]'hgPos).sc)
    (hx7 : rb.x7 = ((VerifiedLibraries.Mallocng.Pure.packMetaFlags (st.groups[gPos]'hgPos).lastIdx
      (st.groups[gPos]'hgPos).freeable (st.groups[gPos]'hgPos).sc
      (st.groups[gPos]'hgPos).mapPages).extractLsb' 0 16).zeroExtend 64)
    (hx19 : rb.x19 = ptr)
    (hx20 : rb.x20 = (st.groups[gPos]'hgPos).slotAddr idx)
    (hx21 : rb.x21 = BitVec.ofNat 64 bs.length)
    (hx22 : rb.x22 = (st.groups[gPos]'hgPos).metaAddr)
    (hx23 : rb.x23 = ptr + BitVec.ofNat 64 oldReq)
    (hx24 : rb.x24 = 0#64)
    (hcont_260 : ∀ rb' : MachineRegs,
      let sp' := rb0.sp - 0x50#64
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let offset16 := idx * (g.stride / 16) + off
      ReallocFrame rb0 rb' →
      rb'.x19 = ptr → rb'.x21 = BitVec.ofNat 64 bs.length →
      rb'.x23 = ptr + BitVec.ofNat 64 oldReq →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x260#64)
        (ctx ∗ regsOwn rb' ∗ reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info) ∗
          ghostNatMapAuth γ st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          ptsTo (ptr - 4#64) .full (VerifiedLibraries.Mallocng.Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (VerifiedLibraries.Mallocng.Pure.eraseAt g.slots.zipIdx idx) ∗
          groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (VerifiedLibraries.Mallocng.Pure.eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))
        (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail)) :
    let sp' := rb0.sp - 0x50#64; let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq); let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x324#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info) ∗
        ghostNatMapAuth γ st.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        ptsTo (ptr - 4#64) .full (VerifiedLibraries.Mallocng.Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
        groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (VerifiedLibraries.Mallocng.Pure.eraseAt g.slots.zipIdx idx) ∗
        groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (VerifiedLibraries.Mallocng.Pure.eraseAt st.groups gPos) ∗
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))
      (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g remSlack offset16
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : VerifiedLibraries.Mallocng.Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := VerifiedLibraries.Mallocng.Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hregs0 : regsOwn rb = regsOwn {
      rb with
      x0 := g.groupAddr,
      x1 := VerifiedLibraries.Mallocng.Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages,
      x2 := 131051#64, x6 := BitVec.ofNat 64 g.sc,
      x7 := ((VerifiedLibraries.Mallocng.Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16).zeroExtend 64,
      x19 := ptr, x20 := g.slotAddr idx, x21 := BitVec.ofNat 64 bs.length,
      x22 := g.metaAddr, x23 := ptr + BitVec.ofNat 64 oldReq, x24 := 0#64 } := by
    congr 1; rw [Carbon.MachineRegs.eta_eq rb, hx0, hx1, hx2, hx6, hx7, hx19, hx20, hx21, hx22, hx23, hx24]
  rw [hregs0]; sym_step
  refine step_atom_pure_noReloc (off := 0x328)
    (inst := .condCompareReg .W64 true (.gpr 21#5) (.gpr 2#5) 0#4 .HI)
    hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (evalPureInstr?_ccmp_realloc _ _ _ _ _ _) ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x328 + 4#64 = 0x32c#64 from rfl]
  dsimp only [MachineRegs.setPState]
  sym_branch hbls
  · refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
    have hf1 : ReallocFrame rb0 rb1 :=
      ReallocFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
        (by rw [hrb1]; exact hf.x27_eq) (by rw [hrb1]; exact hf.x28_eq) (by rw [hrb1])
    exact hcont_260 rb1 hf1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
  · have hva_val : VerifiedLibraries.Mallocng.Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
    have hmax_req_val : VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 63 := by decide
    have ⟨hsc63, hnew_thr⟩ :
        g.sc = VerifiedLibraries.Mallocng.Pure.MMAP_SC ∧
          VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD ≤ bs.length := by
      dsimp only [MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr] at hbls
      change ConditionHolds .LS
        (if decide (0x2f#32 < BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) = true
         then Carbon.subPState (BitVec.ofNat 64 bs.length) 131051#64 else PState.ofBits4 0#4) = false at hbls
      rw [← conditionHolds_HI_subPState] at hbls
      exact ccmp_realloc_not_ls hsf.sc_cases hnew_max (Bool.eq_false_iff.mp hbls)
    obtain ⟨hlast0, hmp_pos, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
    have hidx_eq0 : idx = 0 := by have := hsf.slots_len; dsimp only [g] at *; omega
    subst hidx_eq0
    obtain ⟨_, hbase_min, hbase_pg, _, hbase_va⟩ := hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos
    have hstr_old : g.stride = g.mapPages * 4096 - 16 := by
      unfold VerifiedLibraries.Mallocng.Pure.GroupDesc.stride
      rw [hsc63]; exact VerifiedLibraries.Mallocng.Pure.groupStride_mmap
    let oldLen := g.mapPages * 4096
    let newLen := VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes bs.length (16 * off)
    let newPages := newLen / 4096
    have hnew_pg : newPages * 4096 = newLen :=
      Nat.div_mul_cancel
        (Nat.dvd_of_mod_eq_zero (VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes_mod_page bs.length (16 * off)))
    have hnewLen_ge := VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes_ge bs.length (16 * off)
    have hnewLen_sl := VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes_slack_lt_page bs.length (16 * off)
    have hmp_lt52 : g.mapPages < 2 ^ 52 := by omega
    have hshrink_len : newLen ≤ oldLen := by
      have hfit0 := hsf.fit_stride
      rw [hstr_old] at hfit0
      dsimp only [newLen, oldLen]
      unfold VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      omega
    have hg_le_sum : oldLen ≤ (st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum := by
      have hg_phys : g.physBytes = oldLen := rfl
      rw [← hg_phys]; exact nat_le_sum_of_mem_loc (List.mem_map_of_mem hg_mem)
    have ⟨_, _, _, hnew_le_cost, _, hslots_ge2⟩ :=
      VerifiedLibraries.Mallocng.Pure.realloc_mremap_budget_bounds (mapPages := newPages)
        (Nat.le_refl bs.length) hnew_max hnew_thr hsf.off_le255
        (by rw [hnew_pg]; omega) (by rw [hnew_pg]; omega)
    have hnew_le_slot : newLen ≤ vg.slotBytes := by omega
    have hw7_fc0 : BitVec.truncate 32
        (BitVec.zeroExtend 64
          ((VerifiedLibraries.Mallocng.Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16) &&&
          17317308141504#64) = 0xfc0#32 := by
      rw [truncate32_and]
      change BitVec.truncate 32
        (BitVec.zeroExtend 64
          ((VerifiedLibraries.Mallocng.Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16)) &&&
        0xfc0#32 = 0xfc0#32
      rw [hsc63]; dsimp only [VerifiedLibraries.Mallocng.Pure.MMAP_SC]
      simpa [BitVec.truncate, BitVec.zeroExtend] using
        congrArg (BitVec.truncate 32)
          (realloc_packMetaFlags_lo16_and_fc0
            (lastIdx := g.lastIdx) (mapPages := g.mapPages) (freeable := g.freeable))
    have hsub_off : ptr - g.slotAddr 0 = BitVec.ofNat 64 (16 * off) := by
      rw [hptr, add_sub_cancel_left64]
    have hx25_eq : BitVec.ofNat 64 bs.length + 4115#64 + BitVec.ofNat 64 (16 * off) =
        BitVec.ofNat 64 (bs.length + 4115 + 16 * off) := by simp [← BitVec.ofNat_add]
    have hx26_eq : BitVec.ofNat 64 (bs.length + 4115 + 16 * off) &&& 0xfffffffffffff000#64 =
        BitVec.ofNat 64 newLen := by
      have := hsf.off_le255
      rw [realloc_and_page_mask, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : bs.length + 4115 + 16 * off < 2 ^ 64), page_align_4115_loc]
    sym_steps 2; rw [hw7_fc0]
    sym_branch _hbne_9c
    sym_steps 7
    rw [hsub_off, realloc_packMetaFlags_and_hi52 hmp_lt52, hx25_eq, hx26_eq]
    have hslot0_eq : g.slotAddr 0 = g.groupAddr + 16#64 := by
      unfold VerifiedLibraries.Mallocng.Pure.GroupDesc.slotAddr; simp
    have hoff16_eq : offset16 = off := by dsimp only [offset16]; simp
    have herase_slots :
        sepList (slotSep g) (VerifiedLibraries.Mallocng.Pure.eraseAt g.slots.zipIdx 0) = emp := by
      have hlen1 : g.slots.length = 1 := by rw [hsf.slots_len, hlast0]
      cases hs : g.slots with
      | nil => simp [hs] at hlen1
      | cons x xs =>
        cases xs with
        | nil => simp [VerifiedLibraries.Mallocng.Pure.eraseAt]
        | cons y ys => simp [hs] at hlen1
    have hendAll_eq : g.groupAddr + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g.stride) =
        g.slotEndAddr 0 := by
      unfold VerifiedLibraries.Mallocng.Pure.GroupDesc.slotEndAddr; rw [hlast0]
    have htail_eq : groupTailSepAt vg g =
        (ptsTo (g.slotEndAddr 0) .full [0#8] ∗
         ptsToUninit (g.slotEndAddr 0 + 1#64) 3 ∗
         anonRange g.groupAddr oldLen ∗
         vmaTokenAt vg g.groupAddr oldLen) := by
      unfold groupTailSepAt; simp only [hmp_pos, ↓reduceIte, hendAll_eq]
      have : oldLen - (13 + (g.lastIdx + 1) * g.stride) = 3 := by
        rw [hlast0, Nat.zero_add, Nat.one_mul, hstr_old]; omega
      rw [this]
    have hpEnd_add : (ptr + BitVec.ofNat 64 oldReq) + BitVec.ofNat 64 remSlack = g.slotEndAddr 0 := by
      have hfit0 := hsf.fit_stride
      unfold VerifiedLibraries.Mallocng.Pure.GroupDesc.slotEndAddr; rw [hptr, hslot0_eq]
      dsimp only [remSlack, g] at *
      simp only [Nat.zero_add, Nat.one_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    sym_branch hbne_3d4
    · rw [herase_slots, htail_eq]
      simp only [groupHdrOnlySep, sepExists_sepConj_left, sepExists_sepConj_right]
      apply Reaches.exists_left; intro activeByte
      apply Reaches.assert_pure (φ := activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32))
        (by sep_frame)
      intro hact_byte
      let prefLen := 16 + 16 * off + bs.length
      let sufLen := (oldReq - bs.length) + remSlack + 4
      have hlen_tot : prefLen + sufLen = oldLen := by
        have := hsf.fit_stride; dsimp only [prefLen, sufLen, remSlack]; rw [hstr_old]; omega
      have hva_u : VerifiedLibraries.Mallocng.Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
      have hold_64 : g.groupAddr.toNat + oldLen ≤ 2 ^ 64 := by
        have : USER_VA_LIMIT < 2 ^ 64 := by decide
        omega
      let bSuf := g.groupAddr + BitVec.ofNat 64 prefLen
      have hbSuf_eq : bSuf = ptr + BitVec.ofNat 64 bs.length := by
        dsimp only [bSuf, prefLen]; rw [hptr, hslot0_eq]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hsuf_assemble :
          (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
            ptsTo (g.slotEndAddr 0) .full [0#8] ∗
            ptsToUninit (g.slotEndAddr 0 + 1#64) 3) =
          mmapOldSuffixAt (oldReq - bs.length) remSlack bSuf := by
        unfold mmapOldSuffixAt
        have ha1 : bSuf + BitVec.ofNat 64 (oldReq - bs.length) = ptr + BitVec.ofNat 64 oldReq := by
          rw [hbSuf_eq, BitVec.add_assoc, ← BitVec.ofNat_add, show bs.length + (oldReq - bs.length) = oldReq by omega]
        have ha2 : bSuf + BitVec.ofNat 64 ((oldReq - bs.length) + remSlack) = g.slotEndAddr 0 := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, ha1, hpEnd_add]
        rw [← hbSuf_eq, ha1, ha2]
      have hpref_assemble :
          (ptsToU64 g.groupAddr .full g.metaAddr ∗
            ptsTo (g.groupAddr + 8#64) .full [activeByte] ∗
            ptsToUninit (g.groupAddr + 9#64) 3 ∗
            activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
            ptsTo (ptr - 4#64) .full (VerifiedLibraries.Mallocng.Pure.ibHeaderBytes 0 remSlack offset16) ∗
            ptsTo ptr .full bs) =
          mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr := by
        unfold mmapPrefixAt; rw [hslot0_eq, hoff16_eq, hptr, hslot0_eq]
      sym_steps 2
      refine reaches_bind_regs_realloc fun rb_call hrb_call => ?_
      have hf_call : ReallocFrame rb0 rb_call :=
        ReallocFrame.of_simd_eq hf (by rw [hrb_call]; exact hf.sp_eq)
          (by rw [hrb_call]; exact hf.x27_eq) (by rw [hrb_call]; exact hf.x28_eq) (by rw [hrb_call])
      have hslots2_le : 2 ≤ slotsAvail := Nat.le_trans hslots_ge2 hslots_avail
      have hva_split : vaSlotsAt vg (slotsAvail + slotsExtra) =
          (vaSlotsAt vg 2 ∗ vaSlotsAt vg ((slotsAvail - 2) + slotsExtra)) := by
        rw [← vaSlotsAt_add, show 2 + ((slotsAvail - 2) + slotsExtra) = slotsAvail + slotsExtra by omega]
      apply Reaches.mono_pre
      · exact transR_loc (sepConj_mono_left _ (Entails.of_eq hpref_assemble))
          (pullR_loc (by sep_frame; exact Entails.rfl)
            (pullR_loc (by sep_frame; exact Entails.rfl)
              (pullR_loc (by sep_frame; exact Entails.rfl)
                (pullR_loc (by sep_frame; exact Entails.rfl)
                  (pullR_loc (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl))))))
      refine (relocatable_mmapPrefixAt g.metaAddr activeByte remSlack off bs).run
        g.groupAddr (by omega) fun bsPref hbsPref hrec_pref => ?_
      apply Reaches.mono_pre
      · exact transR_loc (sepConj_mono_left _ (Entails.of_eq hsuf_assemble))
          (pullR_loc (by sep_frame; exact Entails.rfl)
            (pullR_loc (by sep_frame; exact Entails.rfl)
              (pullR_loc (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl))))
      have hbSuf_bnd : bSuf.toNat + sufLen ≤ 2 ^ 64 := by
        dsimp only [bSuf]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : prefLen < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + prefLen < 2 ^ 64)]; omega
      refine (relocatable_mmapOldSuffixAt (oldReq - bs.length) remSlack).run
        bSuf hbSuf_bnd fun bsSuf hbsSuf hrec_suf => ?_
      let fullBs := bsPref ++ bsSuf
      have hap_full : bsPref.length + bsSuf.length ≤ 2 ^ 64 := by omega
      have hfull_len : fullBs.length = oldLen := by
        dsimp only [fullBs]; rw [List.length_append, hbsPref, hbsSuf, hlen_tot]
      have hjoin_full :
          (ptsTo bSuf .full bsSuf ∗ ptsTo g.groupAddr .full bsPref) =
          ptsTo g.groupAddr .full fullBs := by
        dsimp only [fullBs, bSuf]; rw [ptsTo_append hap_full, hbsPref]
        exact Entails.antisymm (by sep_frame) (by sep_frame)
      have hsp_call : rb_call.sp.toNat % 16 = 0 := by
        rw [hf_call.sp_eq]; exact sp_sub80_aligned16 hsp0 (by omega)
      have hsp_eq_call : rb_call.sp = sp' := hf_call.sp_eq
      have hcall_tgt : pl.callTarget libc_reallocAtom.id 0x3dc (.sym "__mremap" false) =
          pl.symAddr "mremap" := by
        simp [LinkPlacement.callTarget, hpl.ven_lr_mremap, LinkPlacement.targetBase, hpl.sym_mremap_alias]
      have hok_mr : AbiCallOk onExit
          (pl.callTarget libc_reallocAtom.id 0x3dc (.sym "__mremap" false))
          ctx (mremapShrinkVmaSpecAt vg fullBs) := by
        rw [hcall_tgt]; exact hmremap fullBs
      have hx0_call : rb_call.x0 = g.groupAddr := by rw [hrb_call]
      have hx1_call : rb_call.x1.toNat = oldLen := by
        rw [hrb_call, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oldLen < 2 ^ 64)]
      have hx2_call : rb_call.x2.toNat = newLen := by
        rw [hrb_call, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64)]
      have hx3_call : rb_call.x3.truncate 32 = 1#32 := by rw [hrb_call]; rfl
      have hold_pg_eq : Arm64.pageAlignUp rb_call.x1.toNat = oldLen := by
        rw [hx1_call]; exact pageAlignUp_mul_4096_loc g.mapPages
      have hnew_pg_eq : Arm64.pageAlignUp rb_call.x2.toNat = newLen := by
        rw [hx2_call, ← hnew_pg]; exact pageAlignUp_mul_4096_loc newPages
      unfold reallocStackFullSep
      rw [hva_split, ← hsp_eq_call]
      apply Reaches.mono_pre (P' :=
        ctx ∗ regsOwn rb_call ∗ StackBelow rb_call.sp 4880 ∗
          (mremapShrinkVmaSpecAt vg fullBs).pre rb_call ∗
          (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info) ∗
            ghostNatMapAuth γ st.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            groupMetaOnlySep g ∗
            sepList (groupSepAt vg) (VerifiedLibraries.Mallocng.Pure.eraseAt st.groups gPos) ∗
            physMem (physAvail + physExtra) ∗
            vaSlotsAt vg ((slotsAvail - 2) + slotsExtra)))
      · dsimp only [mremapShrinkVmaSpecAt]
        rw [hx0_call, hold_pg_eq, hnew_pg_eq, hfull_len, Nat.sub_self, ptsToUninit_zero, hsp_eq_call]
        have hp_mr : g.groupAddr.toNat % PAGE_SIZE = 0 ∧ 0 < rb_call.x1.toNat ∧ 0 < rb_call.x2.toNat ∧
            newLen ≤ oldLen ∧ newLen ≤ vg.slotBytes ∧ g.groupAddr.toNat + oldLen ≤ USER_VA_LIMIT ∧
            oldLen ≤ oldLen ∧ rb_call.x3.truncate 32 = 1#32 :=
          ⟨hbase_pg, by rw [hx1_call]; omega, by rw [hx2_call]; omega,
           hshrink_len, hnew_le_slot, hbase_va, Nat.le_refl _, hx3_call⟩
        rw [← hjoin_full]; sep_frame
      refine step_atom_call26_frameX30 (mremapShrinkVmaSpecAt_frameX30 vg fullBs) hcode
        (r := ⟨0x3dc, .call26, .sym "__mremap" false, 0⟩)
        (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (by decide)
        hsp_call (by dsimp [mremapShrinkVmaSpecAt]; decide) hok_mr fun rb_mr hcs_mr => ?_
      rw [BitVec.add_assoc, show BitVec.ofNat 64 0x3dc + 4#64 = 0x3e0#64 from rfl]
      have hf_mr : ReallocFrame rb0 rb_mr := ReallocFrame.of_call hf_call hcs_mr
      sym_step
      refine reaches_bind_regs_realloc fun rb_35c hrb_35c => ?_
      have hf_35c : ReallocFrame rb0 rb_35c :=
        ReallocFrame.of_simd_eq hf_mr (by rw [hrb_35c]; exact hf_mr.sp_eq)
          (by rw [hrb_35c]; exact hf_mr.x27_eq) (by rw [hrb_35c]; exact hf_mr.x28_eq) (by rw [hrb_35c])
      dsimp only [mremapShrinkVmaSpecAt]
      rw [hold_pg_eq, hnew_pg_eq, hfull_len, hsp_eq_call]
      simp only [sepOr_sepConj_left, sepOr_sepConj_right]
      refine Reaches.or_left ?_ ?_
      · apply Reaches.assert_pure
          (φ := rb_mr.x0 ≠ -1#64 ∧ MMAP_MIN_ADDR ≤ rb_mr.x0.toNat ∧
            rb_mr.x0.toNat % PAGE_SIZE = 0 ∧ rb_mr.x0.toNat + newLen ≤ USER_VA_LIMIT)
          (by sep_frame)
        rintro ⟨hne_neg1, hnb_min, hnb_pg, hnb_va⟩
        let newBase := rb_mr.x0
        let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
        have hnb_64 : newBase.toNat + newLen ≤ 2 ^ 64 := by
          dsimp only [newBase]
          have hva_lt : USER_VA_LIMIT < 2 ^ 64 := by decide
          exact Nat.le_trans hnb_va (Nat.le_of_lt hva_lt)
        have hpref_le_new : prefLen ≤ newLen := by dsimp only [prefLen]; omega
        have hnb_pref_bnd : newBase.toNat + prefLen ≤ 2 ^ 64 := by omega
        have hnewPtr_bs : newBase + BitVec.ofNat 64 prefLen = newPtr + BitVec.ofNat 64 bs.length := by
          dsimp only [newPtr, prefLen]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
        have htake_len : (fullBs.take newLen).length = newLen :=
          length_take_of_le_loc (by rw [hfull_len]; exact hshrink_len)
        have hsuf_take_len : (bsSuf.take (newLen - prefLen)).length = newLen - prefLen :=
          length_take_of_le_loc (by rw [hbsSuf]; omega)
        have hsplit_nb : ptsTo newBase .full (fullBs.take newLen) =
            (ptsTo newBase .full bsPref ∗
              ptsTo (newPtr + BitVec.ofNat 64 bs.length) .full (bsSuf.take (newLen - prefLen))) := by
          dsimp only [fullBs]
          rw [take_append_of_le_loc (by rw [hbsPref]; exact hpref_le_new),
            ptsTo_append (by rw [hbsPref, hsuf_take_len]; omega), hbsPref, hnewPtr_bs]
        have hdemote_suf :
            ptsTo (newPtr + BitVec.ofNat 64 bs.length) .full (bsSuf.take (newLen - prefLen)) ⊢
            |==> ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newLen - prefLen) := by
          simpa only [hsuf_take_len] using
            ptsTo_uninit_of_full (newPtr + BitVec.ofNat 64 bs.length) (bsSuf.take (newLen - prefLen))
        let dRefund := oldLen - newLen
        have hphys_join : (physMem dRefund ∗ physMem (physAvail + physExtra)) =
            physMem ((physAvail + dRefund) + physExtra) := by
          rw [← physMem_add, show dRefund + (physAvail + physExtra) = (physAvail + dRefund) + physExtra by omega]
        have hcap_mr : 4096 * st.metaAreas.length +
            ((st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum + newPages * 4096 -
              g.mapPages * 4096) + (physAvail + dRefund) + physExtra ≤ maxHeapPhysInit vg := by
          dsimp only [dRefund, oldLen] at hg_le_sum hshrink_len ⊢; rw [hnew_pg]; omega
        refine Reaches.bupd_left ?_
          (step_realloc_shrink_mremap_commit_35c_at (vg := vg) (P := P) (ptr := ptr) (newBase := newBase)
            (newPages := newPages) (physRem := physAvail + dRefund) (slotsRem := slotsAvail)
            (slotsExtra := slotsExtra) (retiredIds := retiredIds) (info := info)
            hcode hsp0 hsp_bound hinv hgPos hidx hsl hsc63 hact_byte hnew_pg
            hnb_min hnb_pg (by dsimp only [newBase]; rw [hnew_pg]; exact hnb_va) hne_neg1 hcap_mr
            (by
              have hP_mr := hP_mremap newBase newPages hidx hsl hsc63
                (by dsimp only [g, oldLen] at hshrink_len ⊢; omega) hnew_pg
                hnb_min hnb_pg (by dsimp only [newBase]; rw [hnew_pg]; exact hnb_va)
              simpa only [g, dRefund, oldLen, hnew_pg] using hP_mr)
            (by omega) (Nat.sub_le _ _) hf_35c
            (by rw [hrb_35c])
            (by rw [hrb_35c, hcs_mr.x20_eq, hrb_call])
            (by rw [hrb_35c, hcs_mr.x21_eq, hrb_call])
            (by rw [hrb_35c, hcs_mr.x22_eq, hrb_call])
            (by rw [hrb_35c, hcs_mr.x24_eq, hrb_call])
            (by rw [hrb_35c, hcs_mr.x25_eq, hrb_call])
            (by rw [hrb_35c, hcs_mr.x26_eq, hrb_call, hnew_pg]))
        have hboth := bupd_both_mr (hrec_pref newBase hnb_pref_bnd) hdemote_suf
        rw [htake_len, Nat.sub_self, ptsToUninit_zero]
        dsimp only [newBase, newPtr, prefLen, sp', g, remSlack, dRefund] at hsplit_nb hboth hphys_join ⊢
        rw [hsplit_nb, hnew_pg, hva_split, ← hphys_join]
        unfold reallocStackFullSep
        exact transR_loc
          (Entails.trans (bupd_left_mr hboth) (bupd_mono (by sep_frame; exact Entails.rfl)))
          (pullR_loc (by sep_frame; exact Entails.rfl) (by sep_frame))
      · apply Reaches.assert_pure (φ := rb_mr.x0 = -1#64) (by sep_frame)
        intro hx0_neg1
        have hsplit_old : ptsTo g.groupAddr .full fullBs =
            (ptsTo g.groupAddr .full bsPref ∗ ptsTo bSuf .full bsSuf) := by
          dsimp only [fullBs, bSuf]; rw [ptsTo_append hap_full, hbsPref]
        have hrestore :
            (ptsTo g.groupAddr .full bsPref ∗ ptsTo bSuf .full bsSuf) ⊢
            |==> (ptsTo (ptr - 4#64) .full (VerifiedLibraries.Mallocng.Pure.ibHeaderBytes 0 remSlack offset16) ∗
                  activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
                  ptsTo ptr .full bs ∗
                  ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
                  activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
                  groupHdrOnlySep g ∗
                  ptsTo (g.slotEndAddr 0) .full [0#8] ∗
                  ptsToUninit (g.slotEndAddr 0 + 1#64) 3) := by
          refine Entails.trans (bupd_both_mr (hrec_pref g.groupAddr (by omega)) (hrec_suf bSuf hbSuf_bnd))
            (bupd_mono ?_)
          rw [← hpref_assemble, ← hsuf_assemble]
          unfold groupHdrOnlySep
          have hhdr_in : ptsTo (g.groupAddr + 8#64) .full [activeByte] ⊢
              ∃ₛ ab : BitVec 8, ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
                ptsTo (g.groupAddr + 8#64) .full [ab] :=
            Entails.trans (pure_sepConj_intro_left hact_byte Entails.rfl)
              (sepExists_intro (fun ab => ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
                ptsTo (g.groupAddr + 8#64) .full [ab]) activeByte)
          exact transR_loc (Entails.trans (sepConj_mono_left _ hhdr_in) (by sep_frame; exact Entails.rfl))
            (by sep_frame)
        refine Reaches.bupd_left
          (Q := ctx ∗ regsOwn rb_35c ∗ reallocStackFullSep rb0 sp' ∗
            ptsTo ptr .full bs ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info) ∗
            ghostNatMapAuth γ st.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            ptsTo (ptr - 4#64) .full (VerifiedLibraries.Mallocng.Pure.ibHeaderBytes 0 remSlack offset16) ∗
            activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
            activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr 0) remSlack ∗
            groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
            sepList (slotSep g) (VerifiedLibraries.Mallocng.Pure.eraseAt g.slots.zipIdx 0) ∗
            groupTailSepAt vg g ∗
            sepList (groupSepAt vg) (VerifiedLibraries.Mallocng.Pure.eraseAt st.groups gPos) ∗
            physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ?_ ?_
        · rw [hx0_call, Nat.sub_self, ptsToUninit_zero, hsplit_old, herase_slots, htail_eq, hva_split]
          unfold reallocStackFullSep
          exact transR_loc
            (Entails.trans (bupd_left_mr hrestore) (bupd_mono (by sep_frame; exact Entails.rfl)))
            (pullR_loc (by sep_frame; exact Entails.rfl) (by sep_frame))
        · have hregs_f : regsOwn rb_35c = regsOwn { rb_35c with x0 := -1#64 } := by
            congr 1; rw [Carbon.MachineRegs.eta_eq rb_35c, hrb_35c, hx0_neg1]
          rw [hregs_f]; sym_step; sym_branch _hcmn_eq
          refine reaches_bind_regs_realloc fun rb_fb hrb_fb => ?_
          have hf_fb : ReallocFrame rb0 rb_fb :=
            ReallocFrame.of_simd_eq hf_35c (by rw [hrb_fb]; exact hf_35c.sp_eq)
              (by rw [hrb_fb]; exact hf_35c.x27_eq) (by rw [hrb_fb]; exact hf_35c.x28_eq) (by rw [hrb_fb])
          exact hcont_260 rb_fb hf_fb
            (by rw [hrb_fb, hrb_35c, hcs_mr.x19_eq, hrb_call])
            (by rw [hrb_fb, hrb_35c, hcs_mr.x21_eq, hrb_call])
            (by rw [hrb_fb, hrb_35c, hcs_mr.x23_eq, hrb_call])
    · have hold_eq_new : oldLen = newLen := by
        have hb : BitVec.ofNat 64 oldLen = BitVec.ofNat 64 newLen := by simpa using hbne_3d4
        have := congrArg BitVec.toNat hb
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : oldLen < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64)] at this
        exact this
      rw [herase_slots, htail_eq]
      simp only [groupHdrOnlySep, sepExists_sepConj_left, sepExists_sepConj_right]
      apply Reaches.exists_left; intro activeByte
      apply Reaches.assert_pure (φ := activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32))
        (by sep_frame)
      intro hact_byte
      refine reaches_bind_regs_realloc fun rb_same hrb_same => ?_
      have hf_same : ReallocFrame rb0 rb_same :=
        ReallocFrame.of_simd_eq hf (by rw [hrb_same]; exact hf.sp_eq)
          (by rw [hrb_same]; exact hf.x27_eq) (by rw [hrb_same]; exact hf.x28_eq) (by rw [hrb_same])
      have hg_ne_neg1 : g.groupAddr ≠ -1#64 := by
        intro hz; rw [hz] at hbase_va
        have : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
        omega
      have hcollapse_same :=
        mmapSame_collapse_uninit (remSlack := remSlack) (off := off) (oldLen := oldLen)
          (Nat.le_of_lt hlt_shrink)
          (by have := hsf.fit_stride; dsimp only [remSlack]; rw [hstr_old] at *; omega)
          (by have := hsf.fit_stride; dsimp only [remSlack]; rw [hstr_old] at *; omega)
          (by have := hsf.fit_stride; dsimp only [remSlack, oldLen]; rw [hstr_old] at *; omega) hpEnd_add
      have hcap_same : 4096 * st.metaAreas.length +
          ((st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
            g.mapPages * 4096 - g.mapPages * 4096) + physAvail + physExtra ≤ maxHeapPhysInit vg := by
        rw [Nat.add_sub_cancel]; exact hcap
      refine Reaches.bupd_left ?_
        (step_realloc_shrink_mremap_commit_35c_at (vg := vg) (P := P) (ptr := ptr) (newBase := g.groupAddr)
          (newPages := g.mapPages) (physRem := physAvail) (slotsRem := slotsAvail)
          (slotsExtra := slotsExtra) (retiredIds := retiredIds) (info := info)
          hcode hsp0 hsp_bound hinv hgPos hidx hsl hsc63 hact_byte
          (by dsimp only [oldLen] at hold_eq_new; exact hold_eq_new)
          hbase_min hbase_pg hbase_va hg_ne_neg1 hcap_same
          (by
            have hP_same := hP_mremap g.groupAddr g.mapPages hidx hsl hsc63 (Nat.le_refl _)
              (by dsimp only [oldLen] at hold_eq_new; exact hold_eq_new)
              hbase_min hbase_pg hbase_va
            simpa only [g, Nat.sub_self, Nat.add_zero] using hP_same)
          (Nat.sub_le _ _) (Nat.sub_le _ _) hf_same
          (by rw [hrb_same]) (by rw [hrb_same]) (by rw [hrb_same])
          (by rw [hrb_same]) (by rw [hrb_same]) (by rw [hrb_same])
          (by rw [hrb_same, ← hold_eq_new]))
      have hpref_same :
          (ptsToU64 g.groupAddr .full g.metaAddr ∗
            ptsTo (g.groupAddr + 8#64) .full [activeByte] ∗
            ptsToUninit (g.groupAddr + 9#64) 3 ∗
            activeSlotOuterPrefixSep (g.slotAddr 0) off ∗
            ptsTo (ptr - 4#64) .full (VerifiedLibraries.Mallocng.Pure.ibHeaderBytes 0 remSlack offset16) ∗
            ptsTo ptr .full bs) =
          mmapPrefixAt g.metaAddr activeByte remSlack off bs g.groupAddr := by
        unfold mmapPrefixAt; rw [hslot0_eq, hoff16_eq, hptr, hslot0_eq]
      have hptr_exp : ptr = st.groups[gPos].groupAddr + 16#64 + BitVec.ofNat 64 (16 * off) := by
        dsimp only [g] at hptr hslot0_eq; rw [hptr, hslot0_eq]
      dsimp only [oldLen, sp', g, remSlack] at hcollapse_same hpref_same ⊢
      have hcollapse_same' := Entails.trans hcollapse_same
        (bupd_mono (Entails.of_eq (by rw [hptr_exp])))
      unfold reallocStackFullSep
      exact transR_loc
        (Entails.trans (bupd_left_mr hcollapse_same')
          (bupd_mono (by rw [← hpref_same]; sep_frame; exact Entails.rfl)))
        (pullR_loc (by sep_frame; exact Entails.rfl) (by sep_frame))

end LibsignalBinary.Proofs.Cli.LinkExtReallocShrink3

