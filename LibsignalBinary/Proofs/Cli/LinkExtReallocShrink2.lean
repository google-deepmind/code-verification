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
# `mallocng` Slotted In-Place Shrinking `realloc` (`+0x2cc .. +0x320`) (`Cli.LinkExtReallocShrink2`)

Proves `step_realloc_shrink_inplace_2cc_at` (`0` `sorry`) for slotted (`g.sc < 48`) in-place
IB-slack updates on `bs.length < oldReq` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtReallocShrink2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs Reaches
  StackBelow GName VaGranularity CodeAtomLoaded
  vaSlotsAt physMem brkOwn protNoneRange
  regsOwn ptsTo ptsToU8 ptsToU32 ptsToUninit ptsTo_append
  ptsToUninit_add ghostNatMapAuth ghostNatMapFrag ghostNatMap_update
  bupd_mono bupd_frame_r bupd_sepConj
  sepExists_intro sepConj_mono sepConj_mono_left pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (ErrnoOwn)
open VerifiedLibraries.Mallocng (HeapStatePred MallocngHeapPAt MallocngBlock ReallocFrame reallocStackFullSep
  libc_reallocAtom malloc_contextAtom malloc_lockAtom malloc_replacedAtom
  reaches_bind_regs_realloc sp_sub80_aligned16 inv_groups_wf
  mallocCtxSep metaAreaSep freeMetaNodeSep activeSlotOuterPrefixSep activeSlotSuffixSep
  activeSlotSuffixSep_to_uninit activeSlotPrefixSep_expose_ibHdr
  groupMetaOnlySep groupHdrOnlySep slotSep groupTailSepAt groupSepAt
  groupSepAt_replace_slot mallocCtxSep_set_group sepList sepList_set maxHeapPhysInit
  ibHeaderBytes_split_b3 ibHdrByte_zero_tr8 ibHdrByte_and1f_w32 ibHdrByte_le4_tr8
  ibHdrByte_ge5_tr8 neg32_sxtw_add sub5_add1_eq_sub4 sub_add1_add_sub6_eq_sub5)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink1 (
  reallocShrinkRetPostAt step_realloc_shrink_epilogue_294_at
)

/-- Slotted (`g.sc < 48`) in-place shrink (`+0x2cc .. +0x320 -> +0x294`, `newReq = bs.length < oldReq`). -/
theorem step_realloc_shrink_inplace_2cc_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : HeapStatePred} {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : VerifiedLibraries.Mallocng.Pure.MallocngState}
    {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat} {gPos idx allocId oldReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : VerifiedLibraries.Mallocng.Pure.BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : VerifiedLibraries.Mallocng.Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length +
      (st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP' : P (VerifiedLibraries.Mallocng.Pure.inPlaceResizeState st gPos idx allocId bs.length off)
      physAvail physExtra slotsAvail slotsExtra)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hlt_shrink : bs.length < oldReq)
    (_hfit_max : bs.length ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_thr : bs.length ≤ 131051)
    (hf : ReallocFrame rb0 rb)
    (hx3 : rb.x3 = BitVec.ofNat 64 (((st.groups[gPos]'hgPos).stride - 4) - 16 * off))
    (hx4 : rb.x4 = BitVec.ofNat 64 idx)
    (hx5 : rb.x5 = (st.groups[gPos]'hgPos).slotEndAddr idx)
    (hx19 : rb.x19 = ptr) (hx21 : rb.x21 = BitVec.ofNat 64 bs.length) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2cc#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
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
  let newReq := bs.length
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : VerifiedLibraries.Mallocng.Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := VerifiedLibraries.Mallocng.Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hstr_lt : g.stride < 2 ^ 31 := hinv.stride_lt_2pow31 g hg_mem hsc48
  let maxReq := (g.stride - 4) - 16 * off
  let newRemSlack := maxReq - newReq
  have hfit_old := hsf.fit_stride
  have hnewRem_eq : newRemSlack = (g.stride - 4) - (16 * off + newReq) := by
    dsimp only [newRemSlack, maxReq]; omega
  have hmax_lt : maxReq < 2 ^ 31 := by dsimp only [maxReq]; omega
  have hnewRem_lt : newRemSlack < 2 ^ 31 := by dsimp only [newRemSlack]; omega
  let slotEnd := g.slotEndAddr idx
  let pEndOld := ptr + BitVec.ofNat 64 oldReq
  let pEndNew := ptr + BitVec.ofNat 64 newReq
  have hva_lim_eq : VerifiedLibraries.Mallocng.Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hva_end : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride + 1 ≤ USER_VA_LIMIT := by
    rw [← hva_lim_eq]; exact hsf.va_end_le
  have hg_nz : g.groupAddr ≠ 0#64 := hgw.2.2.2.1
  have hg_mod4 : g.groupAddr.toNat % 4 = 0 := by have := hgw.2.2.2.2.1; omega
  have hg_ge16 : 16 ≤ g.groupAddr.toNat := by
    have := hgw.2.2.2.2.1
    have : g.groupAddr.toNat ≠ 0 := fun h => hg_nz (BitVec.eq_of_toNat_eq h); omega
  have hcnt_pos : idx + 1 ≤ g.lastIdx + 1 := by
    have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ hcnt_pos
  have hsucc_mul : (idx + 1) * g.stride = idx * g.stride + g.stride := by
    rw [Nat.add_mul, Nat.one_mul]
  have hva_lim : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hslotEnd_g : slotEnd = g.groupAddr + BitVec.ofNat 64 (12 + (idx + 1) * g.stride) := rfl
  have hslotEnd_tn : slotEnd.toNat = g.groupAddr.toNat + 12 + (idx + 1) * g.stride := by
    rw [hslotEnd_g, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (12 + (idx + 1) * g.stride) < 2 ^ 64)]; omega
  have hptr_g : ptr = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + 16 * off) := by
    change ptr = st.groups[gPos].groupAddr + BitVec.ofNat 64 (16 + idx * st.groups[gPos].stride + 16 * off)
    rw [hptr]; dsimp only [VerifiedLibraries.Mallocng.Pure.GroupDesc.slotAddr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hptr_tn : ptr.toNat = g.groupAddr.toNat + 16 + idx * g.stride + 16 * off := by
    rw [hptr_g, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) < 2 ^ 64)]; omega
  have hpEndOld_add : pEndOld + BitVec.ofNat 64 remSlack = slotEnd := by
    dsimp only [pEndOld]
    rw [hptr_g, hslotEnd_g, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; dsimp only [remSlack]; omega
  have hpEndNew_eq_sub : slotEnd - BitVec.ofNat 64 newRemSlack = pEndNew := by
    have hadd : pEndNew + BitVec.ofNat 64 newRemSlack = slotEnd := by
      dsimp only [pEndNew]
      rw [hptr_g, hslotEnd_g, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    rw [← hadd, BitVec.add_sub_cancel]
  have hrem_collapse := activeSlotSuffixSep_to_uninit pEndOld slotEnd (by dsimp only [remSlack]; omega) hpEndOld_add
  have huninit_merge :
      (ptsToUninit pEndNew (oldReq - newReq) ∗ ptsToUninit pEndOld remSlack) =
      ptsToUninit pEndNew newRemSlack := by
    have ha1 : pEndNew + BitVec.ofNat 64 (oldReq - newReq) = pEndOld := by
      dsimp only [pEndNew, pEndOld]; rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show newReq + (oldReq - newReq) = oldReq by omega]
    rw [← ha1, ← ptsToUninit_add (by dsimp only [remSlack]; omega),
      show (oldReq - newReq) + remSlack = newRemSlack by dsimp only [remSlack, newRemSlack, maxReq]; omega]
  let st' := VerifiedLibraries.Mallocng.Pure.inPlaceResizeState st gPos idx allocId newReq off
  let newInfo : VerifiedLibraries.Mallocng.Pure.BlockInfo := {
    ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off), reqSize := newReq,
    groupId := g.groupId, slotIdx := idx, offUnits := off, sc := g.sc, mapPages := g.mapPages }
  have ⟨hinv', htbl', hma_len', hphys_sum'⟩ :=
    VerifiedLibraries.Mallocng.Pure.inPlaceResize_inv (newReq := newReq) hinv hgPos hidx hsl hsc48
      (by change newReq < 131052; omega) (by dsimp only [g] at *; omega)
  have hghost_upd :
      (ghostNatMapAuth γ st.allocTable ∗
        ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info)) ⊢
      |==> (ghostNatMapAuth γ st'.allocTable ∗
        ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo newInfo)) := by
    rw [htbl']; exact ghostNatMap_update (γ := γ) _ _
  let InvTail : SepProp :=
    reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    ptsToU8 (ptr - 4#64) .full 0#8 ∗
    ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
    activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
    groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
    sepList (slotSep g) (VerifiedLibraries.Mallocng.Pure.eraseAt g.slots.zipIdx idx) ∗
    groupTailSepAt vg g ∗
    sepList (groupSepAt vg) (VerifiedLibraries.Mallocng.Pure.eraseAt st.groups gPos) ∗
    physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)
  let RestInv : SepProp :=
    ghostNatMapAuth γ st'.allocTable ∗
    ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo newInfo) ∗ InvTail
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb ∗ ptsToU8 (ptr - 3#64) .full (VerifiedLibraries.Mallocng.Pure.ibHdrByte idx remSlack) ∗
      ptsToUninit pEndNew newRemSlack ∗ RestInv) ?_ ?_
  · rw [ibHeaderBytes_split_b3]
    have hboth := Entails.trans (sepConj_mono hghost_upd hrem_collapse) (bupd_sepConj _ _)
    let FrameBupd : SepProp :=
      ctx ∗ regsOwn rb ∗ ptsToU8 (ptr - 3#64) .full (VerifiedLibraries.Mallocng.Pure.ibHdrByte idx remSlack) ∗
      ptsToUninit pEndNew (oldReq - newReq) ∗ InvTail
    refine Entails.trans (show _ ⊢
      (((ghostNatMapAuth γ st.allocTable ∗
          ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info)) ∗
        activeSlotSuffixSep pEndOld slotEnd remSlack) ∗ FrameBupd) by
      dsimp only [FrameBupd, InvTail, pEndNew, newReq]; sep_frame) ?_
    refine Entails.trans (Entails.trans (sepConj_mono_left FrameBupd hboth) (bupd_frame_r _ FrameBupd)) (bupd_mono ?_)
    dsimp only [FrameBupd, RestInv]
    refine Entails.trans (show _ ⊢
      (ptsToUninit pEndNew (oldReq - newReq) ∗ ptsToUninit pEndOld remSlack) ∗
      (ctx ∗ regsOwn rb ∗ ptsToU8 (ptr - 3#64) .full (VerifiedLibraries.Mallocng.Pure.ibHdrByte idx remSlack) ∗
        ghostNatMapAuth γ st'.allocTable ∗
        ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo newInfo) ∗ InvTail) by
      sep_frame) ?_
    rw [huninit_merge]; sep_frame
  · have hp3_bnd : (ptr - 3#64).toNat + 1 ≤ 2 ^ 64 := by
      have := Nat.succ_mul idx g.stride
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]; omega
    have hptr_64 : ptr.toNat + newReq ≤ 2 ^ 64 := by
      have := Nat.succ_mul idx g.stride; omega
    have hjoin_2fc : ∀ rb2 : MachineRegs,
        ReallocFrame rb0 rb2 →
        BitVec.truncate 8 rb2.x4 = VerifiedLibraries.Mallocng.Pure.ibHdrByte idx newRemSlack →
        rb2.x19 = ptr →
        Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2fc#64)
          (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (VerifiedLibraries.Mallocng.Pure.ibHdrByte idx remSlack) ∗
            activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗ RestInv)
          (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
      intro rb2 hf2 hw4 hx19_2
      have _hsp'_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
      have _hsp_lt : sp'.toNat + 80 ≤ 2 ^ 64 := by
        have := rb0.sp.isLt
        have hsp'_eq : sp'.toNat = rb0.sp.toNat - 80 := by
          dsimp only [sp']; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega)), BitVec.toNat_ofNat]
        omega
      dsimp only [RestInv, InvTail]; unfold reallocStackFullSep
      have hregs2 : regsOwn rb2 = regsOwn { rb2 with sp := sp', x19 := ptr } := by
        congr 1; rw [Carbon.MachineRegs.eta_eq rb2, hf2.sp_eq, hx19_2]
      rw [hregs2]; sym_steps 5; rw [hw4]
      refine reaches_bind_regs_realloc fun rb3 hrb3 => ?_
      have hf3 : ReallocFrame rb0 rb3 :=
        ReallocFrame.of_simd_eq hf2 (by rw [hrb3]) (by rw [hrb3]; exact hf2.x27_eq)
          (by rw [hrb3]; exact hf2.x28_eq) (by rw [hrb3])
      let g' : VerifiedLibraries.Mallocng.Pure.GroupDesc :=
        { g with slots := g.slots.set idx (.userAlloc allocId newReq off) }
      have hst'_eq : st' = { st with groups := st.groups.set gPos g' } := by
        simp [st', VerifiedLibraries.Mallocng.Pure.inPlaceResizeState, hgPos, g, g']
      have hpEnd_eq : g.slotAddr idx + BitVec.ofNat 64 (16 * off + newReq) = pEndNew := by
        dsimp only [pEndNew, g] at hptr ⊢; rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hslot'_eq :
          (ptsToU8 (ptr - 4#64) .full 0#8 ∗
            ptsToU8 (ptr - 3#64) .full (VerifiedLibraries.Mallocng.Pure.ibHdrByte idx newRemSlack) ∗
            ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
            activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
            activeSlotSuffixSep pEndNew slotEnd newRemSlack) =
          slotSep g (.userAlloc allocId newReq off, idx) := by
        have hib := ibHeaderBytes_split_b3 ptr idx newRemSlack offset16
        have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx newRemSlack (idx * (g.stride / 16)) off
        dsimp only at hexp; rw [← (show ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) from hptr)] at hexp
        unfold slotSep; dsimp only [offset16, slotEnd] at hib ⊢
        rw [hpEnd_eq, ← hnewRem_eq, hexp, hib]; sep_perm
      have hgroups_eq :
          (slotSep g (.userAlloc allocId newReq off, idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
            sepList (slotSep g) (VerifiedLibraries.Mallocng.Pure.eraseAt g.slots.zipIdx idx) ∗
            groupTailSepAt vg g ∗
            sepList (groupSepAt vg) (VerifiedLibraries.Mallocng.Pure.eraseAt st.groups gPos)) =
          sepList (groupSepAt vg) st'.groups := by
        rw [hst'_eq]; dsimp only
        have hrep := groupSepAt_replace_slot (vg := vg) g idx hidx (.userAlloc allocId newReq off)
        change _ = sepList (groupSepAt vg) (st.groups.set gPos g')
        rw [← sepList_set (groupSepAt vg) st.groups gPos hgPos g']
        unfold VerifiedLibraries.Mallocng.Pure.eraseAt at hrep ⊢; rw [← hrep]; sep_perm
      have hctx_eq : mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' := by
        rw [hst'_eq]; exact (mallocCtxSep_set_group _ st gPos hgPos g' rfl rfl).symm
      refine Reaches.mono_pre ?_
        (step_realloc_shrink_epilogue_294_at (paOut := physAvail) (saOut := slotsAvail)
          hcode hsp0 hsp_bound hf3 (by rw [hrb3])
          (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
          hptr_nz hptr_64 (Nat.sub_le _ _) (Nat.sub_le _ _))
      have hblk_intro :
          ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo newInfo) ⊢
            MallocngBlock γ ptr newReq := by
        unfold MallocngBlock
        refine Entails.trans ?_ (sepExists_intro _ allocId)
        refine Entails.trans ?_ (sepExists_intro _ newInfo)
        exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_64, hptr.symm, rfl⟩ Entails.rfl
      have hheap_intro :
          (ghostNatMapAuth γ st'.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            sepList (groupSepAt vg) st'.groups ∗
            physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
          MallocngHeapPAt vg P γ pl physAvail slotsAvail := by
        unfold MallocngHeapPAt
        refine Entails.trans ?_ (sepExists_intro _ st')
        refine Entails.trans ?_ (sepExists_intro _ physExtra)
        refine Entails.trans ?_ (sepExists_intro _ slotsExtra)
        refine Entails.trans ?_ (sepExists_intro _ retiredIds)
        have hcap' : 4096 * st'.metaAreas.length +
            (st'.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum +
            physAvail + physExtra ≤ maxHeapPhysInit vg := by
          rw [hma_len', hphys_sum']; exact hcap
        refine pure_sepConj_intro_left ⟨hinv', hcap', hP'⟩ ?_
        rw [hst'_eq]; dsimp only; exact Entails.rfl
      unfold reallocStackFullSep; rw [hctx_eq]
      let EpilRest : SepProp :=
        ctx ∗ regsOwn rb3 ∗
          (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            StackBelow sp' 4880) ∗ ptsTo ptr .full bs
      refine Entails.trans (by dsimp only [ptsToU8, EpilRest]; sep_perm : _ ⊢
        ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo newInfo) ∗
        ((ptsToU8 (ptr - 4#64) .full 0#8 ∗
          ptsToU8 (ptr - 3#64) .full (VerifiedLibraries.Mallocng.Pure.ibHdrByte idx newRemSlack) ∗
          ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep pEndNew slotEnd newRemSlack) ∗
         groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
         sepList (slotSep g) (VerifiedLibraries.Mallocng.Pure.eraseAt g.slots.zipIdx idx) ∗
         groupTailSepAt vg g ∗
         sepList (groupSepAt vg) (VerifiedLibraries.Mallocng.Pure.eraseAt st.groups gPos)) ∗
        (EpilRest ∗
          ghostNatMapAuth γ st'.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))) ?_
      rw [hslot'_eq, hgroups_eq]
      refine Entails.trans (sepConj_mono_left _ hblk_intro) ?_
      refine Entails.trans (by sep_frame : _ ⊢
        (ghostNatMapAuth γ st'.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          sepList (groupSepAt vg) st'.groups ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ∗
        (MallocngBlock γ ptr newReq ∗ EpilRest)) ?_
      refine Entails.trans (sepConj_mono_left _ hheap_intro) ?_
      dsimp only [EpilRest, sp', newReq]; sep_frame
    have hdiff_32 : BitVec.truncate 32 (BitVec.ofNat 64 maxReq) -
        BitVec.truncate 32 (BitVec.ofNat 64 newReq) = BitVec.ofNat 32 newRemSlack := by
      have heq_mr : maxReq = newReq + newRemSlack := by omega
      have ht1 : BitVec.truncate 32 (BitVec.ofNat 64 (newReq + newRemSlack)) =
          BitVec.ofNat 32 (newReq + newRemSlack) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have ht2 : BitVec.truncate 32 (BitVec.ofNat 64 newReq) = BitVec.ofNat 32 newReq := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [heq_mr, ht1, ht2, BitVec.ofNat_add]; bv_omega
    have hsub_w21 : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 maxReq) - BitVec.truncate 32 (BitVec.ofNat 64 newReq)) =
        BitVec.ofNat 64 newRemSlack := by
      apply BitVec.eq_of_toNat_eq
      rw [hdiff_32, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hregs0 : regsOwn rb = regsOwn {
        rb with
        x3 := BitVec.ofNat 64 maxReq, x4 := BitVec.ofNat 64 idx,
        x5 := slotEnd, x19 := ptr, x21 := BitVec.ofNat 64 newReq } := by
      congr 1; rw [Carbon.MachineRegs.eta_eq rb, hx3, hx4, hx5, hx19, hx21]
    rw [hregs0]; sym_step; rw [hsub_w21]
    sym_branch hbeq0
    · have hnr0 : newRemSlack = 0 := by
        have hb : BitVec.truncate 32 (BitVec.ofNat 64 maxReq) = BitVec.truncate 32 (BitVec.ofNat 64 newReq) :=
          beq_iff_eq.mp (by simpa using hbeq0)
        have h0 : BitVec.ofNat 32 newRemSlack = 0#32 := by rw [← hdiff_32, hb, BitVec.sub_self]
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32)] at this
        exact this
      refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
      have hf2 : ReallocFrame rb0 rb2 :=
        ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
          (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
      have hsuf0 : ptsToUninit pEndNew newRemSlack = activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
        rw [hnr0]; unfold activeSlotSuffixSep; simp
      rw [hsuf0]
      exact hjoin_2fc rb2 hf2 (by rw [hrb2, hnr0]; exact ibHdrByte_zero_tr8 hidx_lt32) (by rw [hrb2])
    · have hnr_pos : 1 ≤ newRemSlack :=
        Classical.byContradiction fun h0 => by
          have heq : maxReq = newReq := by omega
          have htrue : (BitVec.truncate 32 (BitVec.ofNat 64 maxReq) ==
              BitVec.truncate 32 (BitVec.ofNat 64 newReq)) = true := by simp [heq]
          rw [htrue] at hbeq0; exact Bool.noConfusion hbeq0
      have htr_nr : BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack) = BitVec.ofNat 32 newRemSlack := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have htoInt_nr : (BitVec.ofNat 32 newRemSlack).toInt = ((newRemSlack : Nat) : Int) := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32)]
        omega
      have haddr_strb : slotEnd +
          BitVec.signExtend 64 (BitVec.truncate 32 0#64 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) = pEndNew := by
        change slotEnd + ((0#32 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)).signExtend 64) = pEndNew
        rw [htr_nr, neg32_sxtw_add hnr_pos hnewRem_lt, hpEndNew_eq_sub]
      have _hpEndNew_bnd1 : pEndNew.toNat + 1 ≤ 2 ^ 64 := by
        have : pEndNew.toNat = ptr.toNat + newReq := by
          dsimp only [pEndNew]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : ptr.toNat + newReq < 2 ^ 64)]
        omega
      by_cases hnr4 : newRemSlack ≤ 4
      · have hu_split : ptsToUninit pEndNew newRemSlack =
            (ptsToUninit pEndNew 1 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) := by
          conv => lhs; rw [show newRemSlack = 1 + (newRemSlack - 1) by omega]
          rw [ptsToUninit_add (by omega)]
        rw [hu_split]; sym_steps 2; rw [← haddr_strb]; sym_step; rw [haddr_strb]
        sym_branch hble4
        · sym_steps 5
          refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
          have hf2 : ReallocFrame rb0 rb2 :=
            ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
              (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
          have hsuf_eq : (ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) =
              activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
            unfold activeSlotSuffixSep; simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), hnr4]
          have hw4_eq : BitVec.truncate 8 rb2.x4 = VerifiedLibraries.Mallocng.Pure.ibHdrByte idx newRemSlack := by
            rw [hrb2]; dsimp only; rw [ibHdrByte_and1f_w32 hidx_lt32]
            exact ibHdrByte_le4_tr8 hidx_lt32 hnr_pos hnr4
          refine Reaches.mono_pre ?_ (hjoin_2fc rb2 hf2 hw4_eq (by rw [hrb2]))
          dsimp only [ptsToU8]; rw [← hsuf_eq]; sep_frame
        · exfalso
          have hstrue : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) (BitVec.truncate 32 4#64) = true := by
            change BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) 4#32 = true
            rw [htr_nr, BitVec.sle_eq_decide, decide_eq_true_iff, htoInt_nr]
            change (((newRemSlack : Nat) : Int) ≤ 4); omega
          rw [hstrue] at hble4; exact Bool.noConfusion hble4
      · have hnr5_ge : 5 ≤ newRemSlack := by omega
        have hmul_mod4 : ((idx + 1) * g.stride) % 4 = 0 := by
          rw [Nat.mul_mod, show g.stride % 4 = 0 by have := hsf.stride_mod16; omega, Nat.mul_zero]
        have _hse_al4 : (slotEnd - 4#64).toNat % 4 = 0 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ slotEnd.toNat; omega)),
            show (4#64 : BitVec 64).toNat = 4 from rfl, hslotEnd_tn]
          omega
        have _hse_bnd4 : (slotEnd - 4#64).toNat + 4 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ slotEnd.toNat; omega)), BitVec.toNat_ofNat]; omega
        have _hse_bnd5 : (slotEnd - 5#64).toNat + 1 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 5 ≤ slotEnd.toNat; omega)), BitVec.toNat_ofNat]; omega
        have hnot_sle4 : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) (BitVec.truncate 32 4#64) = false := by
          change BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) 4#32 = false
          rw [htr_nr, BitVec.sle_eq_decide, decide_eq_false_iff_not, htoInt_nr]
          change ¬(((newRemSlack : Nat) : Int) ≤ 4); omega
        have hsplit5_join : ∀ v : BitVec 32,
            (ptsTo (slotEnd - 5#64) .full [0#8] ∗ ptsTo (slotEnd - 4#64) .full (leBytes32 v)) =
            ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 v) := by
          intro v
          have hsub4 : slotEnd - 4#64 = (slotEnd - 5#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length := by
            dsimp only [List.length]; exact (sub5_add1_eq_sub4 slotEnd).symm
          rw [hsub4]; exact (ptsTo_append (by simp)).symm
        by_cases hnr_eq5 : newRemSlack = 5
        · have hp5 : pEndNew = slotEnd - 5#64 := by rw [← hpEndNew_eq_sub, hnr_eq5]
          have haddr5 : slotEnd +
              BitVec.signExtend 64 (BitVec.truncate 32 0#64 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) =
              slotEnd - 5#64 := haddr_strb.trans hp5
          have hu5 : ptsToUninit pEndNew newRemSlack =
              (ptsToUninit (slotEnd - 5#64) 1 ∗ ptsToUninit (slotEnd - 4#64) 4) := by
            rw [hp5, hnr_eq5, show (5 : Nat) = 1 + 4 from rfl, ptsToUninit_add (by decide), sub5_add1_eq_sub4 slotEnd]
          rw [hu5]; sym_steps 2; rw [← haddr5]; sym_step; rw [haddr5]
          sym_branch hble4
          sym_steps 6
          refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
          have hf2 : ReallocFrame rb0 rb2 :=
            ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
              (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
          have hsuf_eq : ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 5)) =
              activeSlotSuffixSep pEndNew slotEnd 5 := by unfold activeSlotSuffixSep; simp
          have hw4_eq : BitVec.truncate 8 rb2.x4 = VerifiedLibraries.Mallocng.Pure.ibHdrByte idx newRemSlack := by
            rw [hrb2]; dsimp only; rw [ibHdrByte_and1f_w32 hidx_lt32]
            exact ibHdrByte_ge5_tr8 hidx_lt32 hnr5_ge
          refine Reaches.mono_pre ?_ (hjoin_2fc rb2 hf2 hw4_eq (by rw [hrb2]))
          dsimp only [ptsToU8]; rw [htr_nr, hnr_eq5, ← hsuf_eq, ← hsplit5_join]; sep_frame
        · have hu6 : ptsToUninit pEndNew newRemSlack =
              (ptsToUninit pEndNew 1 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
               ptsToUninit (slotEnd - 5#64) 1 ∗ ptsToUninit (slotEnd - 4#64) 4) := by
            conv => lhs; rw [show newRemSlack = 1 + ((newRemSlack - 6) + (1 + 4)) by omega]
            rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by decide)]
            have ha_s5 : (pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6) = slotEnd - 5#64 := by
              rw [← hpEndNew_eq_sub]; exact sub_add1_add_sub6_eq_sub5 (by omega)
            change (ptsToUninit pEndNew 1 ∗
              (ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
                (ptsToUninit ((pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6)) 1 ∗
                 ptsToUninit (((pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6)) + 1#64) 4))) = _
            rw [ha_s5, sub5_add1_eq_sub4 slotEnd]
          rw [hu6]; sym_steps 2; rw [← haddr_strb]; sym_step; rw [haddr_strb]
          sym_branch hble4
          sym_steps 6
          refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
          have hf2 : ReallocFrame rb0 rb2 :=
            ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
              (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
          have hsuf_eq :
              (ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
                ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 newRemSlack))) =
              activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
            unfold activeSlotSuffixSep
            simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega,
              beq_false_of_ne hnr_eq5]
          have hw4_eq : BitVec.truncate 8 rb2.x4 = VerifiedLibraries.Mallocng.Pure.ibHdrByte idx newRemSlack := by
            rw [hrb2]; dsimp only; rw [ibHdrByte_and1f_w32 hidx_lt32]
            exact ibHdrByte_ge5_tr8 hidx_lt32 hnr5_ge
          refine Reaches.mono_pre ?_ (hjoin_2fc rb2 hf2 hw4_eq (by rw [hrb2]))
          dsimp only [ptsToU8]; rw [htr_nr, ← hsuf_eq, ← hsplit5_join]; sep_frame

end LibsignalBinary.Proofs.Cli.LinkExtReallocShrink2
