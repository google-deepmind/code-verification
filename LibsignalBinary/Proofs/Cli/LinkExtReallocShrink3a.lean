/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink1

/-!
# `mallocng` `MMAP_SC` (`sc = 63`) Slack & Join Helpers (`Cli.LinkExtReallocShrink3a`)

Proves `step_realloc_mremap_slack_398_loc` and `step_realloc_shrink_mremap_join_3b8_at` (`0` `sorry`)
for `libc_reallocAtom` `+0x398 .. +0x3d0 -> +0x294` on `bs.length < oldReq` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtReallocShrink3a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs Reaches
  GName VaGranularity CodeAtomLoaded
  regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_append
  ptsToUninit_add ptsToUninit_zero ghostNatMapAuth ghostNatMapFrag
  sepExists_intro sepConj_mono sepConj_mono_left sepConj_mono_right pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (HeapStatePred MallocngHeapPAt
  MallocngBlock ReallocFrame reallocStackFullSep
  libc_reallocAtom malloc_contextAtom
  reaches_bind_regs_realloc sp_sub80_aligned16 inv_groups_wf
  mallocCtxSep activeSlotOuterPrefixSep activeSlotSuffixSep
  activeSlotPrefixSep_expose_ibHdr groupMetaOnlySep groupHdrOnlySep slotSep
  groupTailSepAt groupSepAt groupSepAt_eq_parts mallocCtxSep_set_group
  sepList sepList_cons sepList_nil sepList_set maxHeapPhysInit maxHeapPhysInit_le_gib64
  neg32_sxtw_mremap ibHeaderBytes0_split ibHdrByte0_and1f_w32 ubfiz32_mremap_le4
  mremapJoinG12At mremapJoinH10At mremapCommitRestAt
  sub5_add1_eq_sub4 sub_add1_add_sub6_eq_sub5)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink1 (
  reallocShrinkRetPostAt step_realloc_shrink_epilogue_294_at
)

theorem step_realloc_mremap_slack_398_loc {onExit : ProcessOutcome → Prop}
    {ctx R398 : SepProp} {Post : BitVec 64 → SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb1 : MachineRegs}
    {newPtr pEndNew newEndAll : BitVec 64} {newRemSlack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hf1 : ReallocFrame rb0 rb1)
    (hx20 : rb1.x20 = newPtr) (hx21 : rb1.x21 = BitVec.ofNat 64 newRemSlack)
    (hx26 : rb1.x26 = newEndAll)
    (hnr_pos : 1 ≤ newRemSlack) (hnr_lt : newRemSlack < 4096)
    (hpEndNew_sub : newEndAll - BitVec.ofNat 64 newRemSlack = pEndNew)
    (_hpEndNew_bnd1 : pEndNew.toNat + 1 ≤ 2 ^ 64)
    (_hse_ge5 : 5 ≤ newEndAll.toNat)
    (_hse_al4 : (newEndAll - 4#64).toNat % 4 = 0)
    (_hse_bnd4 : (newEndAll - 4#64).toNat + 4 ≤ 2 ^ 64)
    (_hse_bnd5 : (newEndAll - 5#64).toNat + 1 ≤ 2 ^ 64)
    (hjoin_3b8 : ∀ rb2 : MachineRegs,
      ReallocFrame rb0 rb2 → rb2.x20 = newPtr →
      BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) =
        VerifiedLibraries.Mallocng.Pure.ibHdrByte 0 newRemSlack →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3b8#64)
        (ctx ∗ regsOwn rb2 ∗ activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗ R398) Post) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x398#64)
      (ctx ∗ regsOwn rb1 ∗ ptsToUninit pEndNew newRemSlack ∗ R398) Post := by
  have htr_nr : BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack) = BitVec.ofNat 32 newRemSlack := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have haddr_strb : newEndAll +
      BitVec.signExtend 64 (BitVec.truncate 32 0#64 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) = pEndNew := by
    change newEndAll + ((0#32 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)).signExtend 64) = pEndNew
    rw [htr_nr, neg32_sxtw_mremap hnr_pos hnr_lt, hpEndNew_sub]
  have htoInt_nr : (BitVec.ofNat 32 newRemSlack).toInt = ((newRemSlack : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32)]
    omega
  have hu_split : ptsToUninit pEndNew newRemSlack =
      (ptsToUninit pEndNew 1 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) := by
    conv => lhs; rw [show newRemSlack = 1 + (newRemSlack - 1) by omega]
    rw [ptsToUninit_add (by omega)]
  have hregs1 : regsOwn rb1 = regsOwn {
      rb1 with x20 := newPtr, x21 := BitVec.ofNat 64 newRemSlack, x26 := newEndAll } := by
    congr 1; rw [Carbon.MachineRegs.eta_eq rb1, hx20, hx21, hx26]
  rw [hregs1, hu_split]; sym_steps 3; rw [← haddr_strb]; sym_step; rw [haddr_strb]
  sym_branch hble4
  · have hnr4 : newRemSlack ≤ 4 := by
      have hsle : (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)).sle 4#32 = true := hble4
      rw [htr_nr, BitVec.sle_eq_decide, decide_eq_true_iff, htoInt_nr] at hsle
      change (((newRemSlack : Nat) : Int) ≤ 4) at hsle; omega
    refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
    have hf2 : ReallocFrame rb0 rb2 :=
      ReallocFrame.of_simd_eq hf1 (by rw [hrb2]; exact hf1.sp_eq)
        (by rw [hrb2]; exact hf1.x27_eq) (by rw [hrb2]; exact hf1.x28_eq) (by rw [hrb2])
    have hsuf_eq : (ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) =
        activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
      unfold activeSlotSuffixSep; simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), hnr4]
    have hw24 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) =
        VerifiedLibraries.Mallocng.Pure.ibHdrByte 0 newRemSlack := by
      rw [hrb2, htr_nr]
      simpa [BitVec.truncate, BitVec.zeroExtend] using ubfiz32_mremap_le4 hnr_pos hnr4
    refine Reaches.mono_pre ?_ (hjoin_3b8 rb2 hf2 (by rw [hrb2]) hw24)
    rw [← hsuf_eq]; sep_frame
  · have hnr5_ge : 5 ≤ newRemSlack := by
      have hnsle : (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)).sle 4#32 = false := hble4
      rw [htr_nr, BitVec.sle_eq_decide, decide_eq_false_iff_not, htoInt_nr] at hnsle
      change ¬(((newRemSlack : Nat) : Int) ≤ 4) at hnsle; omega
    have hsplit5_join : ∀ v : BitVec 32,
        (ptsTo (newEndAll - 5#64) .full [0#8] ∗ ptsTo (newEndAll - 4#64) .full (leBytes32 v)) =
        ptsTo (newEndAll - 5#64) .full ([0#8] ++ leBytes32 v) := by
      intro v
      have hsub4 : newEndAll - 4#64 = (newEndAll - 5#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length := by
        dsimp only [List.length]; exact (sub5_add1_eq_sub4 newEndAll).symm
      rw [hsub4]; exact (ptsTo_append (by simp)).symm
    have hw24_ge5 : BitVec.truncate 8 (BitVec.zeroExtend 64 (0xa0#32 + 0#32)) =
        VerifiedLibraries.Mallocng.Pure.ibHdrByte 0 newRemSlack := by
      unfold VerifiedLibraries.Mallocng.Pure.ibHdrByte VerifiedLibraries.Mallocng.Pure.ibHdrTag5
      simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega]
    by_cases hnr_eq5 : newRemSlack = 5
    · have hp5 : pEndNew = newEndAll - 5#64 := by rw [← hpEndNew_sub, hnr_eq5]
      have hu4 : ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) = ptsToUninit (newEndAll - 4#64) 4 := by
        rw [hp5, sub5_add1_eq_sub4 newEndAll, hnr_eq5]
      rw [hu4, hp5]; sym_steps 3
      refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
      have hf2 : ReallocFrame rb0 rb2 :=
        ReallocFrame.of_simd_eq hf1 (by rw [hrb2]; exact hf1.sp_eq)
          (by rw [hrb2]; exact hf1.x27_eq) (by rw [hrb2]; exact hf1.x28_eq) (by rw [hrb2])
      have hsuf_eq : ptsTo (newEndAll - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 5)) =
          activeSlotSuffixSep pEndNew newEndAll 5 := by unfold activeSlotSuffixSep; simp
      refine Reaches.mono_pre ?_ (hjoin_3b8 rb2 hf2 (by rw [hrb2]) (by rw [hrb2]; exact hw24_ge5))
      rw [htr_nr, hnr_eq5, ← hsuf_eq, ← hsplit5_join]; sep_frame
    · have hu6 : ptsToUninit (pEndNew + 1#64) (newRemSlack - 1) =
          (ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
           ptsToUninit (newEndAll - 5#64) 1 ∗ ptsToUninit (newEndAll - 4#64) 4) := by
        conv => lhs; rw [show newRemSlack - 1 = (newRemSlack - 6) + (1 + 4) by omega]
        rw [ptsToUninit_add (by omega), ptsToUninit_add (by decide)]
        have ha_s5 : (pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6) = newEndAll - 5#64 := by
          rw [← hpEndNew_sub]; exact sub_add1_add_sub6_eq_sub5 (by omega)
        change (ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
          (ptsToUninit ((pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6)) 1 ∗
           ptsToUninit (((pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6)) + 1#64) 4)) = _
        rw [ha_s5, sub5_add1_eq_sub4 newEndAll]
      rw [hu6]; sym_steps 3
      refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
      have hf2 : ReallocFrame rb0 rb2 :=
        ReallocFrame.of_simd_eq hf1 (by rw [hrb2]; exact hf1.sp_eq)
          (by rw [hrb2]; exact hf1.x27_eq) (by rw [hrb2]; exact hf1.x28_eq) (by rw [hrb2])
      have hsuf_eq :
          (ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
            ptsTo (newEndAll - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 newRemSlack))) =
          activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
        unfold activeSlotSuffixSep
        simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega, beq_false_of_ne hnr_eq5]
      refine Reaches.mono_pre ?_ (hjoin_3b8 rb2 hf2 (by rw [hrb2]) (by rw [hrb2]; exact hw24_ge5))
      rw [htr_nr, ← hsuf_eq, ← hsplit5_join]; sep_frame

/-- Shared join `+0x3b8 .. +0x3d0 -> +0x294` for `MMAP_SC` shrinking `realloc` (`newReq = bs.length`). -/
theorem step_realloc_shrink_mremap_join_3b8_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {rb0 rb2 : MachineRegs}
    {st : VerifiedLibraries.Mallocng.Pure.MallocngState}
    {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos allocId oldReq off newPages : Nat}
    {ptr newBase : BitVec 64} {activeByte : BitVec 8} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : VerifiedLibraries.Mallocng.Pure.MallocngStateInv st) (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = VerifiedLibraries.Mallocng.Pure.MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes bs.length (16 * off))
    (haddr_min : VerifiedLibraries.Mallocng.Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat)
    (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ VerifiedLibraries.Mallocng.Pure.PURE_USER_VA_LIMIT)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ maxHeapPhysInit vg)
    (hP' : P (VerifiedLibraries.Mallocng.Pure.mremapResizeState st gPos newBase newPages allocId bs.length off)
      physRem physExtra slotsRem slotsExtra)
    (hb_phys : physAvail - VerifiedLibraries.Mallocng.Pure.reallocPhysCost bs.length ≤ physRem)
    (hb_slots : slotsAvail - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost bs.length ≤ slotsRem)
    (hf2 : ReallocFrame rb0 rb2)
    (hx20_2 : rb2.x20 = newBase + 16#64 + BitVec.ofNat 64 (16 * off))
    (hw24 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) =
      VerifiedLibraries.Mallocng.Pure.ibHdrByte 0 (((newPages * 4096 - 20) - 16 * off) - bs.length)) :
    let g := st.groups[gPos]'hgPos; let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096; let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
    let newEndAll := newBase + BitVec.ofNat 64 (newLen - 4)
    let pEndNew := newPtr + BitVec.ofNat 64 bs.length
    let newRemSlack := ((newLen - 20) - 16 * off) - bs.length
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn rb2 ∗ ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU64 (g.metaAddr + 32#64) .full
          (VerifiedLibraries.Mallocng.Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
        ptsToU8 (newPtr - 3#64) .full (VerifiedLibraries.Mallocng.Pure.ibHdrByte 0 remSlack) ∗
        ptsToU8 newEndAll .full 0#8 ∗
        activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
        mremapCommitRestAt vg γ pl rb0 st gPos allocId bs.length off newPages newBase activeByte bs
          retiredIds physRem physExtra slotsRem slotsExtra hgPos)
      (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro g remSlack newLen newPtr newEndAll pEndNew newRemSlack
  let sp' := rb0.sp - 0x50#64
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  obtain ⟨hlast0, _, _⟩ := (inv_groups_wf hinv g hg_mem).2.2.2.2.2.2.2.2.2.1 hsc63
  have hva_lim : VerifiedLibraries.Mallocng.Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hva_val : VerifiedLibraries.Mallocng.Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hnewLen_ge := hnew_pg ▸ VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes_ge bs.length (16 * off)
  have hnp_pos : 0 < newPages := by omega
  have hcap0 : 4096 * st.metaAreas.length +
      ((st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        g.mapPages * 4096) ≤ VerifiedLibraries.Mallocng.Pure.MAX_HEAP_PHYS_INIT := by
    have := maxHeapPhysInit_le_gib64 vg; dsimp only [g]; omega
  have ⟨hinv', _, hma_len', hphys_sum'⟩ :=
    VerifiedLibraries.Mallocng.Pure.mremapResize_inv hinv hgPos hidx0 hsl hsc63 hnew_pg
      haddr_min haddr_pg haddr_va hcap0
  let g' := VerifiedLibraries.Mallocng.Pure.mremapResizeGroup g newBase newPages allocId bs.length off
  let st' := VerifiedLibraries.Mallocng.Pure.mremapResizeState st gPos newBase newPages allocId bs.length off
  let newInfo : VerifiedLibraries.Mallocng.Pure.BlockInfo := {
    ptr := g'.slotAddr 0 + BitVec.ofNat 64 (16 * off), reqSize := bs.length,
    groupId := g.groupId, slotIdx := 0, offUnits := off,
    sc := VerifiedLibraries.Mallocng.Pure.MMAP_SC, mapPages := newPages }
  have hnewPtr_eq : g'.slotAddr 0 + BitVec.ofNat 64 (16 * off) = newPtr := by
    unfold VerifiedLibraries.Mallocng.Pure.GroupDesc.slotAddr
    dsimp only [g', VerifiedLibraries.Mallocng.Pure.mremapResizeGroup, newPtr]; simp
  have hstr_new : g'.stride = newLen - 16 := by
    unfold VerifiedLibraries.Mallocng.Pure.GroupDesc.stride
    dsimp only [g', VerifiedLibraries.Mallocng.Pure.mremapResizeGroup, newLen]
    rw [hsc63]; exact VerifiedLibraries.Mallocng.Pure.groupStride_mmap
  have hnr_eq : newRemSlack = (g'.stride - 4) - (16 * off + bs.length) := by omega
  have hslotEnd_eq : g'.slotEndAddr 0 = newEndAll := by
    unfold VerifiedLibraries.Mallocng.Pure.GroupDesc.slotEndAddr
    rw [hstr_new]; dsimp only [g', VerifiedLibraries.Mallocng.Pure.mremapResizeGroup, newEndAll]
    congr 2; omega
  have hnewPtr_tn : newPtr.toNat = newBase.toNat + 16 + 16 * off := by
    dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + (16 + 16 * off) < 2 ^ 64)]; omega
  have hp3_bnd : (newPtr - 3#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ newPtr.toNat; omega)), BitVec.toNat_ofNat]; omega
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
  have hsp_lt : sp'.toNat + 80 ≤ 2 ^ 64 := by
    have := rb0.sp.isLt
    have hsp'_eq : sp'.toNat = rb0.sp.toNat - 80 := by
      dsimp only [sp']
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega)), BitVec.toNat_ofNat]
    omega
  unfold mremapCommitRestAt; dsimp only
  rw [show rb0.sp - 0x50#64 = sp' from rfl, Nat.sub_self, ptsToUninit_zero]
  unfold reallocStackFullSep
  have hregs2 : regsOwn rb2 = regsOwn { rb2 with sp := sp', x20 := newPtr } := by
    congr 1; rw [Carbon.MachineRegs.eta_eq rb2, hf2.sp_eq, hx20_2]
  rw [hregs2]; sym_steps 7; rw [ibHdrByte0_and1f_w32 remSlack, hw24]
  refine reaches_bind_regs_realloc fun rb3 hrb3 => ?_
  have hf3 : ReallocFrame rb0 rb3 :=
    ReallocFrame.of_simd_eq hf2 (by rw [hrb3]) (by rw [hrb3]; exact hf2.x27_eq)
      (by rw [hrb3]; exact hf2.x28_eq) (by rw [hrb3])
  have hnewPtr_nz : newPtr ≠ 0#64 := by
    intro hz; rw [hz] at hnewPtr_tn
    simp [VerifiedLibraries.Mallocng.Pure.PURE_MMAP_MIN_ADDR] at hnewPtr_tn haddr_min; omega
  have hnewPtr_al : newPtr.toNat % 16 = 0 := by omega
  have hnewPtr_64 : newPtr.toNat + bs.length ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by decide
    omega
  refine Reaches.mono_pre ?_
    (step_realloc_shrink_epilogue_294_at (newPtr := newPtr) (paOut := physRem) (saOut := slotsRem)
      hcode hsp0 hsp_bound hf3 (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
      hnewPtr_nz hnewPtr_64 hb_phys hb_slots)
  have hg'_sep :
      (ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
        ptsToU64 (g.metaAddr + 32#64) .full
          (VerifiedLibraries.Mallocng.Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
        ptsToU8 (newPtr - 3#64) .full (VerifiedLibraries.Mallocng.Pure.ibHdrByte 0 newRemSlack) ∗
        ptsToU8 newEndAll .full 0#8 ∗
        activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗
        mremapJoinG12At vg g newBase newPtr newEndAll activeByte off newLen) ⊢ groupSepAt vg g' := by
    unfold mremapJoinG12At
    have hib := ibHeaderBytes0_split newPtr newRemSlack off
    have hexp := activeSlotPrefixSep_expose_ibHdr (g'.slotAddr 0) 0 newRemSlack 0 off
    dsimp only at hexp; rw [hnewPtr_eq, Nat.zero_add] at hexp
    have hpEnd_g' : g'.slotAddr 0 + BitVec.ofNat 64 (16 * off + bs.length) = pEndNew := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hnewPtr_eq]
    have hsl' : slotSep g' (.userAlloc allocId bs.length off, 0) =
        (ptsToU8 (newPtr - 4#64) .full 0#8 ∗
         ptsToU8 (newPtr - 3#64) .full (VerifiedLibraries.Mallocng.Pure.ibHdrByte 0 newRemSlack) ∗
         ptsTo (newPtr - 2#64) .full (leBytes16 (BitVec.ofNat 16 off)) ∗
         activeSlotOuterPrefixSep (newBase + 16#64) off ∗ activeSlotSuffixSep pEndNew newEndAll newRemSlack) := by
      unfold slotSep; dsimp only; rw [Nat.zero_mul, hpEnd_g', hslotEnd_eq, ← hnr_eq, hexp, hib]
      have hslot0 : g'.slotAddr 0 = newBase + 16#64 := by
        unfold VerifiedLibraries.Mallocng.Pure.GroupDesc.slotAddr
        dsimp only [g', VerifiedLibraries.Mallocng.Pure.mremapResizeGroup]; simp
      rw [hslot0]; exact Entails.antisymm (by sep_frame) (by sep_frame)
    have hend_eq : newBase + BitVec.ofNat 64 (12 + (g.lastIdx + 1) * g'.stride) = newEndAll := by
      rw [hlast0, Nat.zero_add, Nat.one_mul, hstr_new]; dsimp only [newEndAll]
      rw [show 12 + (newLen - 16) = newLen - 4 by omega]
    have htail_len : newPages * 4096 - (13 + (g.lastIdx + 1) * g'.stride) = 3 := by
      rw [hlast0, Nat.zero_add, Nat.one_mul, hstr_new]; omega
    have hhdr_g' : (ptsToU64 newBase .full g.metaAddr ∗ ptsTo (newBase + 8#64) .full [activeByte] ∗
        ptsToUninit (newBase + 9#64) 3) ⊢ groupHdrOnlySep g' := by
      unfold groupHdrOnlySep; dsimp only [g', VerifiedLibraries.Mallocng.Pure.mremapResizeGroup]
      exact sepConj_mono_right (ptsToU64 newBase .full g.metaAddr)
        (sepConj_mono_left (ptsToUninit (newBase + 9#64) 3)
          (Entails.trans (pure_sepConj_intro_left hact_byte Entails.rfl)
            (sepExists_intro (fun ab => ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
              ptsTo (newBase + 8#64) .full [ab]) activeByte)))
    rw [groupSepAt_eq_parts (vg := vg) g']; unfold groupMetaOnlySep groupTailSepAt
    have hg'_slots : g'.slots = [.userAlloc allocId bs.length off] := rfl
    have hg'_mp : g'.mapPages = newPages := rfl
    have hg'_last : g'.lastIdx = g.lastIdx := rfl
    have hg'_addr : g'.groupAddr = newBase := rfl
    rw [hg'_slots, List.zipIdx_cons, List.zipIdx_nil, sepList_cons, sepList_nil, hsl', hg'_mp, hg'_last, hg'_addr]
    simp only [hnp_pos, ↓reduceIte, hend_eq, htail_len]
    dsimp only [g', VerifiedLibraries.Mallocng.Pure.mremapResizeGroup, ptsToU8, newLen]
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hhdr_g')))))) (by sep_frame)
  have hst'_eq : st' = { st with groups := st.groups.set gPos g' } := by
    simp [st', VerifiedLibraries.Mallocng.Pure.mremapResizeState, hgPos, g, g']
  have hgroups_eq : (groupSepAt vg g' ∗ sepList (groupSepAt vg)
        (VerifiedLibraries.Mallocng.Pure.eraseAt st.groups gPos)) =
      sepList (groupSepAt vg) st'.groups := by
    rw [hst'_eq]; dsimp only; rw [← sepList_set (groupSepAt vg) st.groups gPos hgPos g']; rfl
  have hctx_eq : mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' := by
    rw [hst'_eq]; exact (mallocCtxSep_set_group _ st gPos hgPos g' rfl rfl).symm
  have hblk_intro :
      ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo newInfo) ⊢
        MallocngBlock γ newPtr bs.length := by
    unfold MallocngBlock
    refine Entails.trans ?_ (sepExists_intro _ allocId)
    refine Entails.trans ?_ (sepExists_intro _ newInfo)
    have hp : newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        newInfo.ptr = newPtr ∧ newInfo.reqSize = bs.length :=
      ⟨hnewPtr_nz, hnewPtr_al, hnewPtr_64, hnewPtr_eq, rfl⟩
    sep_frame
  have hheap_intro : (groupSepAt vg g' ∗ (ghostNatMapAuth γ st'.allocTable ∗
        mremapJoinH10At vg γ pl st gPos retiredIds physRem physExtra slotsRem slotsExtra)) ⊢
      MallocngHeapPAt vg P γ pl physRem slotsRem := by
    unfold mremapJoinH10At
    rw [hctx_eq]
    unfold MallocngHeapPAt
    refine Entails.trans ?_ (sepExists_intro _ st')
    refine Entails.trans ?_ (sepExists_intro _ physExtra)
    refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
    refine Entails.trans ?_ (sepExists_intro _ retiredIds)
    have hcap' : 4096 * st'.metaAreas.length +
        (st'.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
        physRem + physExtra ≤ maxHeapPhysInit vg := by
      dsimp only [st', g] at hma_len' hphys_sum' ⊢; rw [hma_len']; omega
    refine pure_sepConj_intro_left ⟨hinv', hcap', hP'⟩ ?_
    rw [← hgroups_eq, hst'_eq]; dsimp only; sep_frame
  refine Entails.trans ?_ (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb3)
    (sepConj_mono_right (reallocStackFullSep rb0 (rb0.sp - 80#64)) (sepConj_mono_right (ptsTo newPtr .full bs)
      (sepConj_mono hblk_intro (Entails.trans (sepConj_mono hg'_sep Entails.rfl) hheap_intro))))))
  unfold reallocStackFullSep; dsimp only [sp']; sep_frame

end LibsignalBinary.Proofs.Cli.LinkExtReallocShrink3a

