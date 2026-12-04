/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink1
import LibsignalBinary.Proofs.Cli.LinkExtReallocShrink3a

/-!
# `mallocng` `MMAP_SC` (`sc = 63`) Shrinking Commit Block (`Cli.LinkExtReallocShrink3b`)

Proves `step_realloc_shrink_mremap_commit_35c_at` (`0` `sorry`) for `libc_reallocAtom`
`+0x35c .. +0x3d0 -> +0x294` on `bs.length < oldReq` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtReallocShrink3b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs Reaches
  GName VaGranularity CodeAtomLoaded
  vmaTokenAt vaSlotsAt anonRange physMem brkOwn protNoneRange
  regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add ghostNatMapAuth ghostNatMapFrag ghostNatMap_update
  bupd_mono)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (ErrnoOwn)
open VerifiedLibraries.Mallocng (HeapStatePred ReallocFrame reallocStackFullSep
  libc_reallocAtom malloc_contextAtom malloc_lockAtom malloc_replacedAtom
  reaches_bind_regs_realloc inv_groups_wf inv_metaAreas_wf
  mallocCtxSep metaAreaSep freeMetaNodeSep activeSlotSuffixSep
  groupMetaOnlySep groupSepAt
  sepList maxHeapPhysInit maxHeapPhysInit_le_gib64
  bupd_left_mr mmapPrefixAt bfi_packMetaFlags_pages
  ibHeaderBytes0_split mremapJoinG12At mremapJoinH10At mremapCommitRestAt)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink1 (reallocShrinkRetPostAt)
open LibsignalBinary.Proofs.Cli.LinkExtReallocShrink3a (
  step_realloc_mremap_slack_398_loc step_realloc_shrink_mremap_join_3b8_at
)

theorem step_realloc_shrink_mremap_commit_35c_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : HeapStatePred} {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : VerifiedLibraries.Mallocng.Pure.MallocngState}
    {physRem slotsRem physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos allocId oldReq off newPages : Nat}
    {ptr newBase : BitVec 64} {activeByte : BitVec 8}
    {bs : List (BitVec 8)} {info : VerifiedLibraries.Mallocng.Pure.BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : VerifiedLibraries.Mallocng.Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off)
    (hsc63 : (st.groups[gPos]'hgPos).sc = VerifiedLibraries.Mallocng.Pure.MMAP_SC)
    (hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32))
    (hnew_pg : newPages * 4096 = VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes bs.length (16 * off))
    (haddr_min : VerifiedLibraries.Mallocng.Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat)
    (haddr_pg : newBase.toNat % 4096 = 0)
    (haddr_va : newBase.toNat + newPages * 4096 ≤ VerifiedLibraries.Mallocng.Pure.PURE_USER_VA_LIMIT)
    (haddr_ne_neg1 : newBase ≠ -1#64)
    (hcap_new : 4096 * st.metaAreas.length +
      ((st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        (st.groups[gPos]'hgPos).mapPages * 4096) + physRem + physExtra ≤ maxHeapPhysInit vg)
    (hP' : P (VerifiedLibraries.Mallocng.Pure.mremapResizeState st gPos newBase newPages allocId bs.length off)
      physRem physExtra slotsRem slotsExtra)
    (hb_phys : physAvail - VerifiedLibraries.Mallocng.Pure.reallocPhysCost bs.length ≤ physRem)
    (hb_slots : slotsAvail - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost bs.length ≤ slotsRem)
    (hf : ReallocFrame rb0 rb)
    (hx0 : rb.x0 = newBase)
    (hx20 : rb.x20 = BitVec.ofNat 64 (16 * off))
    (hx21 : rb.x21 = BitVec.ofNat 64 bs.length)
    (hx22 : rb.x22 = (st.groups[gPos]'hgPos).metaAddr)
    (hx24 : rb.x24 = 0#64)
    (hx25 : rb.x25 = BitVec.ofNat 64 (bs.length + 4115 + 16 * off))
    (hx26 : rb.x26 = BitVec.ofNat 64 (newPages * 4096)) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let newLen := newPages * 4096
    let newPtr := newBase + 16#64 + BitVec.ofNat 64 (16 * off)
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x35c#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
        mmapPrefixAt g.metaAddr activeByte remSlack off bs newBase ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newLen - (16 + 16 * off + bs.length)) ∗
        anonRange newBase newLen ∗
        vmaTokenAt vg newBase newLen ∗
        groupMetaOnlySep g ∗
        sepList (groupSepAt vg) (VerifiedLibraries.Mallocng.Pure.eraseAt st.groups gPos) ∗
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
        physMem (physRem + physExtra) ∗ vaSlotsAt vg (slotsRem + slotsExtra))
      (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g remSlack newLen newPtr
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : VerifiedLibraries.Mallocng.Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := VerifiedLibraries.Mallocng.Pure.reallocSlotFacts_of_userAlloc hgw hidx0 hsl
  obtain ⟨hlast0, hmp_old_pos, _⟩ := hgw.2.2.2.2.2.2.2.2.2.1 hsc63
  have hva_lim : VerifiedLibraries.Mallocng.Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hva_val : VerifiedLibraries.Mallocng.Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hnewLen_ge := VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes_ge bs.length (16 * off)
  have hnewLen_sl := VerifiedLibraries.Mallocng.Pure.mmapAllocPageBytes_slack_lt_page bs.length (16 * off)
  rw [← hnew_pg] at hnewLen_ge hnewLen_sl
  have hnp_pos : 0 < newPages := by omega
  have hnp_lt52 : newPages < 2 ^ 52 := by omega
  have hcap0 : 4096 * st.metaAreas.length +
      ((st.groups.map VerifiedLibraries.Mallocng.Pure.GroupDesc.physBytes).sum + newPages * 4096 -
        g.mapPages * 4096) ≤ VerifiedLibraries.Mallocng.Pure.MAX_HEAP_PHYS_INIT := by
    have := maxHeapPhysInit_le_gib64 vg; dsimp only [g]; omega
  have ⟨hinv', htbl', hma_len', hphys_sum'⟩ :=
    VerifiedLibraries.Mallocng.Pure.mremapResize_inv hinv hgPos hidx0 hsl hsc63 hnew_pg
      haddr_min haddr_pg haddr_va hcap0
  let g' := VerifiedLibraries.Mallocng.Pure.mremapResizeGroup g newBase newPages allocId bs.length off
  let st' := VerifiedLibraries.Mallocng.Pure.mremapResizeState st gPos newBase newPages allocId bs.length off
  let newInfo : VerifiedLibraries.Mallocng.Pure.BlockInfo := {
    ptr := g'.slotAddr 0 + BitVec.ofNat 64 (16 * off), reqSize := bs.length,
    groupId := g.groupId, slotIdx := 0, offUnits := off,
    sc := VerifiedLibraries.Mallocng.Pure.MMAP_SC, mapPages := newPages }
  have hstr_new : g'.stride = newLen - 16 := by
    unfold VerifiedLibraries.Mallocng.Pure.GroupDesc.stride
    dsimp only [g', VerifiedLibraries.Mallocng.Pure.mremapResizeGroup, newLen]
    rw [hsc63]; exact VerifiedLibraries.Mallocng.Pure.groupStride_mmap
  let newMaxReq := (newLen - 20) - 16 * off
  let newRemSlack := newMaxReq - bs.length
  have hnr_lt : newRemSlack < 4096 := by omega
  let newEndAll := newBase + BitVec.ofNat 64 (newLen - 4)
  let pEndNew := newPtr + BitVec.ofNat 64 bs.length
  have hpEndNew_add : pEndNew + BitVec.ofNat 64 newRemSlack = newEndAll := by
    dsimp only [pEndNew, newPtr, newEndAll]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hpEndNew_sub : newEndAll - BitVec.ofNat 64 newRemSlack = pEndNew := by
    rw [← hpEndNew_add, BitVec.add_sub_cancel]
  have huninit_split :
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newLen - (16 + 16 * off + bs.length)) =
      (ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (bs.length - bs.length) ∗
       ptsToUninit pEndNew newRemSlack ∗
       ptsToUninit newEndAll 1 ∗
       ptsToUninit (newEndAll + 1#64) 3) := by
    have hlen_sum : newLen - (16 + 16 * off + bs.length) =
        (bs.length - bs.length) + (newRemSlack + (1 + 3)) := by omega
    have ha1 : (newPtr + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 (bs.length - bs.length) = pEndNew := by
      dsimp only [pEndNew]; rw [Nat.sub_self]; exact BitVec.add_zero _
    conv => lhs; rw [hlen_sum]
    rw [ptsToUninit_add (by omega), ha1, ptsToUninit_add (by omega), hpEndNew_add, ptsToUninit_add (by decide)]
  have hghost_upd :
      (ghostNatMapAuth γ st.allocTable ∗
        ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info)) ⊢
      |==> (ghostNatMapAuth γ st'.allocTable ∗
        ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo newInfo)) := by
    rw [htbl']
    exact ghostNatMap_update (γ := γ) (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info)
      (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo newInfo)
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  obtain ⟨_, hb_al, _, hb_va, _⟩ := (inv_metaAreas_wf hinv) ma hma_mem
  have hnslots : VerifiedLibraries.Mallocng.Pure.META_AREA_NSLOTS = 101 := rfl
  have hk_le : k < 101 := by omega
  have hmeta_tn : g.metaAddr.toNat = ma.base.toNat + 24 + 40 * k := by
    rw [hmeta_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (24 + 40 * k) < 2 ^ 64)]; omega
  have hmeta16_al8 : (g.metaAddr + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 16 < 2 ^ 64)]; omega
  have hmeta16_bnd : (g.metaAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 16 < 2 ^ 64)]; omega
  have hmeta32_al8 : (g.metaAddr + 32#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 32 < 2 ^ 64)]; omega
  have hmeta32_bnd : (g.metaAddr + 32#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 32 < 2 ^ 64)]; omega
  have hnewPtr_tn : newPtr.toNat = newBase.toNat + 16 + 16 * off := by
    dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + (16 + 16 * off) < 2 ^ 64)]; omega
  have hnewEnd_tn : newEndAll.toNat = newBase.toNat + newLen - 4 := by
    dsimp only [newEndAll]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : newLen - 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newBase.toNat + (newLen - 4) < 2 ^ 64)]; omega
  have hnewEnd_bnd1 : newEndAll.toNat + 1 ≤ 2 ^ 64 := by omega
  let RestCommit : SepProp :=
    mremapCommitRestAt vg γ pl rb0 st gPos allocId bs.length off newPages newBase activeByte bs
      retiredIds physRem physExtra slotsRem slotsExtra hgPos
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU64 (g.metaAddr + 32#64) .full
        (VerifiedLibraries.Mallocng.Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      ptsToU8 (newPtr - 3#64) .full (VerifiedLibraries.Mallocng.Pure.ibHdrByte 0 remSlack) ∗
      ptsToUninit newEndAll 1 ∗ ptsToUninit pEndNew newRemSlack ∗ RestCommit) ?_ ?_
  · unfold mmapPrefixAt groupMetaOnlySep
    rw [show (newBase + 16#64 + BitVec.ofNat 64 (16 * off)) = newPtr from rfl,
      ibHeaderBytes0_split newPtr remSlack off, huninit_split]
    dsimp only [RestCommit]; unfold mremapCommitRestAt mremapJoinG12At mremapJoinH10At; dsimp only
    let R0 : SepProp :=
      ctx ∗ regsOwn rb ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU64 (g.metaAddr + 32#64) .full
        (VerifiedLibraries.Mallocng.Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      ptsToU8 (newPtr - 3#64) .full (VerifiedLibraries.Mallocng.Pure.ibHdrByte 0 remSlack) ∗
      ptsToUninit newEndAll 1 ∗ ptsToUninit pEndNew newRemSlack ∗
      reallocStackFullSep rb0 sp' ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (bs.length - bs.length) ∗
      mremapJoinG12At vg g newBase newPtr newEndAll activeByte off newLen ∗
      mremapJoinH10At vg γ pl st gPos retiredIds physRem physExtra slotsRem slotsExtra
    refine Entails.trans (show _ ⊢
      (ghostNatMapAuth γ st.allocTable ∗
        ghostNatMapFrag γ allocId .full (VerifiedLibraries.Mallocng.Pure.encodeBlockInfo info)) ∗ R0 by
      dsimp only [R0, sp', newLen, newPtr, newEndAll]; unfold mremapJoinG12At mremapJoinH10At; sep_frame) ?_
    refine Entails.trans (bupd_left_mr hghost_upd) (bupd_mono ?_)
    dsimp only [R0, sp', g, g', st', newInfo, newLen, newPtr, newEndAll]
    unfold mremapJoinG12At mremapJoinH10At; sep_frame
  · have hjoin_3b8 : ∀ rb2 : MachineRegs,
        ReallocFrame rb0 rb2 → rb2.x20 = newPtr →
        BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb2.x24 + 0#32)) =
          VerifiedLibraries.Mallocng.Pure.ibHdrByte 0 newRemSlack →
        Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x3b8#64)
          (ctx ∗ regsOwn rb2 ∗
            ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
            ptsToU64 (g.metaAddr + 32#64) .full
              (VerifiedLibraries.Mallocng.Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
            ptsToU8 (newPtr - 3#64) .full (VerifiedLibraries.Mallocng.Pure.ibHdrByte 0 remSlack) ∗
            ptsToU8 newEndAll .full 0#8 ∗
            activeSlotSuffixSep pEndNew newEndAll newRemSlack ∗ RestCommit)
          (reallocShrinkRetPostAt vg P γ pl rb0 ptr bs oldReq physAvail slotsAvail) :=
      fun rb2 hf2 hx20_2 hw24 =>
        step_realloc_shrink_mremap_join_3b8_at hcode hsp0 hsp_bound hinv hgPos hidx0 hsl hsc63 hact_byte
          hnew_pg haddr_min haddr_pg haddr_va hcap_new hP' hb_phys hb_slots hf2 hx20_2 hw24
    have hregs0 : regsOwn rb = regsOwn {
        rb with
        x0 := newBase, x20 := BitVec.ofNat 64 (16 * off),
        x21 := BitVec.ofNat 64 bs.length, x22 := g.metaAddr, x24 := 0#64,
        x25 := BitVec.ofNat 64 (bs.length + 4115 + 16 * off), x26 := BitVec.ofNat 64 newLen } := by
      congr 1; rw [Carbon.MachineRegs.eta_eq rb, hx0, hx20, hx21, hx22, hx24, hx25, hx26]
    rw [hregs0]; sym_step
    sym_branch hcmn1
    · exfalso; apply haddr_ne_neg1
      have : newBase + 1#64 = 0#64 := by simpa using hcmn1
      bv_omega
    · have h32_sub : ∀ a b : BitVec 32, (a + b) - a = b := by bv_omega
      have hlsr25 : BitVec.ofNat 64 (bs.length + 4115 + 16 * off) >>> 12 = BitVec.ofNat 64 newPages := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : bs.length + 4115 + 16 * off < 2 ^ 64), Nat.shiftRight_eq_div_pow]
        have hdiv : (bs.length + 4115 + 16 * off) / 4096 = newPages := by
          have : newPages * 4096 = ((bs.length + 16 * off + 20 + 4095) / 4096) * 4096 := hnew_pg
          omega
        rw [hdiv, Nat.mod_eq_of_lt (by omega : newPages < 2 ^ 64)]
      have hsub26 : BitVec.ofNat 64 newLen - 0x14#64 = BitVec.ofNat 64 (newLen - 20) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64)]; omega)),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have hsub_max : BitVec.ofNat 64 (newLen - 20) - BitVec.ofNat 64 (16 * off) = BitVec.ofNat 64 newMaxReq := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : newLen - 20 < 2 ^ 64)]; omega)),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        dsimp only [newMaxReq]; omega
      have hend_addr : newBase + BitVec.ofNat 64 (16 + (newLen - 20)) = newEndAll := by
        dsimp only [newEndAll]; congr 2; omega
      have hend_bnd1' : (newBase + BitVec.ofNat 64 (16 + (newLen - 20))).toNat + 1 ≤ 2 ^ 64 := by
        rw [hend_addr]; exact hnewEnd_bnd1
      have hdiff_32 : BitVec.truncate 32 (BitVec.ofNat 64 newMaxReq) -
          BitVec.truncate 32 (BitVec.ofNat 64 bs.length) = BitVec.ofNat 32 newRemSlack := by
        have : newMaxReq = bs.length + newRemSlack := by omega
        have ht1 : BitVec.truncate 32 (BitVec.ofNat 64 (bs.length + newRemSlack)) =
            BitVec.ofNat 32 (bs.length + newRemSlack) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have ht2 : BitVec.truncate 32 (BitVec.ofNat 64 bs.length) = BitVec.ofNat 32 bs.length := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        rw [this, ht1, ht2, BitVec.ofNat_add]; exact h32_sub _ _
      have hsub_w21 : BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.ofNat 64 newMaxReq) - BitVec.truncate 32 (BitVec.ofNat 64 bs.length)) =
          BitVec.ofNat 64 newRemSlack := by
        apply BitVec.eq_of_toNat_eq
        rw [hdiff_32, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have hubfm25 :
          (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true
           then (BitVec.ofNat 64 (bs.length + 4115 + 16 * off)) >>> 12
           else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true
           then (BitVec.ofNat 64 (bs.length + 4115 + 16 * off)).sshiftRight 12
           else (BitVec.ofNat 64 (bs.length + 4115 + 16 * off)) >>> 12 &&&
             BitVec.ofNat 64 (Nat.shiftLeft 1 52 - 1)) = BitVec.ofNat 64 newPages := hlsr25
      have hbfi2 :
          (if (BitfieldOp.BFM == BitfieldOp.UBFM && decide True) = true then
             BitVec.ofNat 64 newPages <<< 12
           else
             VerifiedLibraries.Mallocng.Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages &&&
               ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 52 - 1) <<< 12) |||
               (BitVec.ofNat 64 newPages &&& BitVec.ofNat 64 (Nat.shiftLeft 1 52 - 1)) <<< 12) =
          VerifiedLibraries.Mallocng.Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages := by
        have hop : (BitfieldOp.BFM == BitfieldOp.UBFM && decide True) = false := by decide
        have hsh52 : Nat.shiftLeft 1 52 - 1 = 2 ^ 52 - 1 := by
          change (1 <<< 52) - 1 = 2 ^ 52 - 1; rw [Nat.shiftLeft_eq, Nat.one_mul]
        rw [hop]; simp only [Bool.false_eq_true, ↓reduceIte, hsh52]
        have hm1 : ~~~(BitVec.ofNat 64 (2 ^ 52 - 1) <<< 12) = ~~~0xfffffffffffff000#64 := by
          have hrhs : (~~~0xfffffffffffff000#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 12 - 1) := rfl
          rw [hrhs]; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
            Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
          by_cases hi12 : i < 12
          · simp [hi12]
          · simp [hi12, show i - 12 < 64 by omega, show i - 12 < 52 by omega]
        have hm2 : (BitVec.ofNat 64 newPages &&& BitVec.ofNat 64 (2 ^ 52 - 1)) =
            ((BitVec.ofNat 64 newPages).extractLsb' 0 52).zeroExtend 64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.zeroExtend,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.zero_add,
            Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
          by_cases hi52 : i < 52 <;> simp [hi52]
        rw [hm1, hm2]; exact bfi_packMetaFlags_pages hnp_lt52
      have hx20_add : newBase + BitVec.ofNat 64 (16 + 16 * off) = newPtr := by
        dsimp only [newPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      sym_steps 8; rw [hsub26, hubfm25, hsub_max, hbfi2, ← hend_addr]
      sym_steps 4; rw [hend_addr, hsub_w21, hx20_add]
      sym_branch hbeq0
      · have hnr0 : newRemSlack = 0 := by
          have heq32 : BitVec.truncate 32 (BitVec.ofNat 64 newMaxReq) =
              BitVec.truncate 32 (BitVec.ofNat 64 bs.length) := by simpa using hbeq0
          have hb : BitVec.ofNat 32 newRemSlack = 0#32 := by rw [← hdiff_32, heq32, BitVec.sub_self]
          have := congrArg BitVec.toNat hb
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32)] at this; exact this
        refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
        have hf2 : ReallocFrame rb0 rb2 :=
          ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
            (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
        have hsuf0 : ptsToUninit pEndNew newRemSlack = activeSlotSuffixSep pEndNew newEndAll newRemSlack := by
          rw [hnr0]; unfold activeSlotSuffixSep; simp
        rw [hsuf0]
        refine Reaches.mono_pre (by dsimp only [ptsToU8]; sep_frame) (hjoin_3b8 rb2 hf2 (by rw [hrb2]) ?_)
        rw [hrb2, hnr0]
        unfold VerifiedLibraries.Mallocng.Pure.ibHdrByte VerifiedLibraries.Mallocng.Pure.ibHdrTag5; simp
      · have hnr_pos : 1 ≤ newRemSlack :=
          Classical.byContradiction fun h0 => by
            have heq : newMaxReq = bs.length := by omega
            have htrue : (BitVec.truncate 32 (BitVec.ofNat 64 newMaxReq) ==
                BitVec.truncate 32 (BitVec.ofNat 64 bs.length)) = true := by simp [heq]
            rw [htrue] at hbeq0; exact Bool.noConfusion hbeq0
        have hpEndNew_bnd1 : pEndNew.toNat + 1 ≤ 2 ^ 64 := by
          have : pEndNew.toNat = newPtr.toNat + bs.length := by
            dsimp only [pEndNew]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : newPtr.toNat + bs.length < 2 ^ 64)]
          omega
        have hse_al4 : (newEndAll - 4#64).toNat % 4 = 0 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ newEndAll.toNat; omega)),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hnewEnd_tn]; omega
        have hse_bnd4 : (newEndAll - 4#64).toNat + 4 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ newEndAll.toNat; omega)), BitVec.toNat_ofNat]
          omega
        have hse_bnd5 : (newEndAll - 5#64).toNat + 1 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 5 ≤ newEndAll.toNat; omega)), BitVec.toNat_ofNat]
          omega
        refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
        have hf1 : ReallocFrame rb0 rb1 :=
          ReallocFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
            (by rw [hrb1]; exact hf.x27_eq) (by rw [hrb1]; exact hf.x28_eq) (by rw [hrb1])
        let R398 : SepProp :=
          ptsToU64 (g.metaAddr + 16#64) .full newBase ∗
          ptsToU64 (g.metaAddr + 32#64) .full
            (VerifiedLibraries.Mallocng.Pure.packMetaFlags g.lastIdx g.freeable g.sc newPages) ∗
          ptsToU8 (newPtr - 3#64) .full (VerifiedLibraries.Mallocng.Pure.ibHdrByte 0 remSlack) ∗
          ptsToU8 newEndAll .full 0#8 ∗ RestCommit
        refine Reaches.mono_pre (by dsimp only [R398, ptsToU8]; sep_frame)
          (step_realloc_mremap_slack_398_loc (R398 := R398) hcode hf1
            (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
            hnr_pos hnr_lt hpEndNew_sub hpEndNew_bnd1 (by omega) hse_al4 hse_bnd4 hse_bnd5
            fun rb2 hf2 hx20_2 hw24 =>
              Reaches.mono_pre (by dsimp only [R398]; sep_frame) (hjoin_3b8 rb2 hf2 hx20_2 hw24))

end LibsignalBinary.Proofs.Cli.LinkExtReallocShrink3b

