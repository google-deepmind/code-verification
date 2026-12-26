/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4b1 -- proof-setup: allow-public-import

/-!
# Paired Slotted Conservation, `DeserPoolHeap`, & Slot Uniqueness (`Protocol.PoolAlloc4c1`)

Part of [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4c1

open AtomSep (Dfrac GName SepProp Entails ptsTo ptsTo_disjoint_full false_elim
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_comm sepConj_mono sepConj_mono_right sepConj_elim_left sepConj_elim_right)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (Gib2IfacePred MallocngHeapPAt MallocngHeapCorePAt
  MallocngHeapPAt_imp SlottedOpenIdStepAt FreeBlockOpenPost
  mallocngStateInv_group_props inv_groupId_nodup sepList groupSepAt slotSep
  groupSepAt_eq_parts groupSepAt_extract_slot activeSlotPrefixSep_expose_ibHdr)
open VerifiedLibraries.Mallocng.Pure (SlotStatus GroupDesc MallocngState MallocngStateInv
  MMAP_THRESHOLD MMAP_SC freePhysRefund allocSlotMaxDepth_le_6
  heapPhysUsed mappedGroupCount heapSlotsUsed mmap63PhysUsed
  ctz32Pure popLowestBit32 commitUserAllocState ibHeaderBytes)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (freeMetaSupply zeroMaskNoFree_of_inv
  map_set_eq_of_eq set_filter_sum_eq set_filter_len_eq map_sum_set_eq
  filter_len_set_free_to_user mem_eq_of_gid freeBlockOpenPost_group_match
  gib2IfacePred_free mallocngHeapP_rebudget)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a (isOldGrp isNewGrp isUserSlot isNestedSlot
  groupUserSlots oldSlottedPhys oldMappedSlottedCnt
  newNestedCountAt newRootPhysAt newRootMappedAt newClassUserAt
  newTotalSlottedUser NewSlottedGroupWf OldParentClosed DeserClassCapsOk
  maxNewSlottedPhys maxNewSlottedRoots maxNewSlottedGroups)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4b1 (totalMetaSlots mmap63GroupsLen
  AllNewSlottedWf oldSlottedGroupsLen totalMetaWithInFlight nestedSlotBound_of_inv
  allocSlotStepTrace_deser_step oldParentClosed_of_commit_trace
  DeserPoolPred deserPoolPred_shiftMono deserPoolPred_mono deserPoolPred_pe_se_floor
  deserPoolPred_init deserPoolPred_free_step nodup_filter_sum_le nodup_filter_len_le)

/-! ## 1. Paired Slotted `malloc + free` Zero-Loss Conservation -/

theorem deserPoolPred_paired_slotted_free {gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat}
    {st0 st1 st2 : MallocngState} {pa pe sa se req allocId1 physRem1 slotsRem1
      gPos2 idx2 allocId2 off2 unmapPages : Nat}
    (_hlt : req < MMAP_THRESHOLD)
    (hinv0 : MallocngStateInv st0)
    (hP : DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt st0 pa pe sa se)
    (hstep1 : SlottedOpenIdStepAt .gib2 false req (pa + pe) (sa + se) st0 st1 allocId1 physRem1 slotsRem1)
    (hgPos2 : gPos2 < st1.groups.length) (hidx2 : idx2 < (st1.groups[gPos2]'hgPos2).slots.length)
    (hsl2 : (st1.groups[gPos2]'hgPos2).slots[idx2]'hidx2 = .userAlloc allocId2 req off2)
    (hpost2 : FreeBlockOpenPost st1 gPos2 idx2 allocId2 req off2 st2 unmapPages)
    (hsame : ∀ (gPos1 : Nat) (hgPos1 : gPos1 < st1.groups.length)
        (idx1 : Nat) (hidx1 : idx1 < (st1.groups[gPos1]'hgPos1).slots.length) (off1 : Nat),
        (st1.groups[gPos1]'hgPos1).slots[idx1]'hidx1 = .userAlloc allocId1 req off1 →
        gPos2 = gPos1 ∧ idx2 = idx1) :
    DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt
      st2 0 (physRem1 + unmapPages * 4096) 0 (slotsRem1 + (if 0 < unmapPages then 2 else 0)) := by
  obtain ⟨hgib0, hgid0, hsc_ok0, hopc0, hwf0, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
    usedSlack, cumW, cumCnt, hg0_tm, hma_lo, hma_hi, htm0, hog0, hop0, hom0, hm63p0, hm63c0,
    hextra0, hw_sum0, hcnt_sum0, hcaps0, hp0, hs0⟩ := hP
  obtain ⟨hinv1, _, _, _, _, _, sc, gPos1, st', hgPos1, off1, haid_eq, hsc48, _, hpostOk,
    hextra, _, _, hst1⟩ := hstep1
  have hgid_le := hextra.2.2.2.2.1; have hgrel := hextra.2.2.2.2.2.1
  obtain ⟨hphys_std, hslots_std, _, hphys_tr, _, htr⟩ := hextra.2.2.2.2.2.2
  obtain ⟨_, hidx1, hdr3, hsl_free, _, _⟩ := hpostOk.slot_free_props hsc48
  let idx1 := ctz32Pure (st'.groups[gPos1]'hgPos1).availMask
  let g_s := st'.groups[gPos1]'hgPos1
  let g'_s : GroupDesc := { g_s with
    availMask := popLowestBit32 g_s.availMask
    slots := g_s.slots.set idx1 (.userAlloc st'.nextAllocId req off1) }
  have hnd' : (st'.groups.map GroupDesc.groupId).Nodup := by
    have hnd1 := inv_groupId_nodup hinv1; rw [hst1] at hnd1; dsimp only [commitUserAllocState] at hnd1
    rwa [map_set_eq_of_eq st'.groups hgPos1 g'_s GroupDesc.groupId rfl] at hnd1
  have hnew_gid : ∀ g1 ∈ st'.groups,
      (∀ g0 ∈ st0.groups, g1.groupId ≠ g0.groupId ∨ g1.mapPages ≠ g0.mapPages) → gid0 ≤ g1.groupId :=
    fun g1 hg1 hnot => by
      rcases hgrel.1 g1 hg1 with ⟨g0, hg0, e1, _, _, e4, _⟩ | ⟨hge, _⟩
      · rcases hnot g0 hg0 with h1' | h4' <;> [exact absurd e1 h1'; exact absurd e4 h4']
      · omega
  obtain ⟨_, hwf', _, hcaps', _, hop', hom', hog', hm63l', hm63p', hma'_lo, hma'_hi, htm', hnest_keep⟩ :=
    allocSlotStepTrace_deser_step gid0 uCap wCap ma0 tm0 g0Sl0 m63Cnt0 maxExtra cumW cumCnt
      (inFlight := 0) hsc48 htr (by have := allocSlotMaxDepth_le_6 sc; omega) hg0_tm
      (by omega) (by omega) (by omega) (by omega) hsc_ok0 (zeroMaskNoFree_of_inv hinv0)
      hwf0 (nestedSlotBound_of_inv hinv0 hopc0 hwf0) hcaps0 hog0
      ⟨hma_lo, hma_hi, by unfold totalMetaWithInFlight; unfold totalMetaSlots at htm0; omega⟩ hnd' hnew_gid
  have hopc1 := oldParentClosed_of_commit_trace hgPos1 hidx1 hsl_free hinv0 hinv1 hgid0 hopc0
    (fun g1 hg1 => (hgrel.1 g1 hg1).imp (fun ⟨g0, hg0, e1, _, _, e4, _⟩ => ⟨g0, hg0, e1, e4⟩) And.left)
    hnest_keep hst1
  have hgPos1' : gPos1 < st1.groups.length := by rw [hst1]; dsimp only [commitUserAllocState]; rw [List.length_set]; exact hgPos1
  have hidx1' : idx1 < (st1.groups[gPos1]'hgPos1').slots.length := by
    simp only [hst1, commitUserAllocState, List.getElem_set_self, List.length_set]; exact hidx1
  have hsl1' : (st1.groups[gPos1]'hgPos1').slots[idx1]'hidx1' = .userAlloc allocId1 req off1 := by
    dsimp only [idx1]; simp only [hst1, commitUserAllocState, haid_eq, List.getElem_set_self]
  obtain ⟨hg_eq, hi_eq⟩ := hsame gPos1 hgPos1' idx1 hidx1' off1 hsl1'
  subst gPos2 idx2
  obtain ⟨hcons_hp, _, hcons_hs, _, _, hcons_m63p, hcons_m63l, _, _, _, _⟩ :=
    hpost2.openPoolConservation hinv1 hidx2 hsl2
  have hmatch12 := freeBlockOpenPost_group_match hgPos2 hidx2 hinv1 hpost2
  have hg'_gu : groupUserSlots g'_s = groupUserSlots g_s + 1 :=
    (filter_len_set_free_to_user hidx1 hsl_free (v := .userAlloc st'.nextAllocId req off1) rfl rfl).1
  have hst1_grps : st1.groups = st'.groups.set gPos1 g'_s := by rw [hst1]; rfl
  have hmatch2 : ∀ g2 ∈ st2.groups, ∃ gs0 ∈ st'.groups,
      g2.groupId = gs0.groupId ∧ g2.sc = gs0.sc ∧ g2.mapPages = gs0.mapPages ∧
      groupUserSlots g2 ≤ groupUserSlots gs0 ∧
      (isNewGrp gid0 g2 = true → g2.sc < 48 → NewSlottedGroupWf g2) := by
    intro g2 hg2
    obtain ⟨g1, hg1, hid, hsc, hmp, _, hlen12, hu12, _, _, _, hu_dec, hnest12⟩ := hmatch12 g2 hg2
    obtain ⟨j, hj1, rfl⟩ := List.getElem_of_mem hg1
    have hj' : j < st'.groups.length := by rw [hst1_grps, List.length_set] at hj1; exact hj1
    have hgs0_props : ∃ gs0 ∈ st'.groups,
        (st1.groups[j]'hj1).groupId = gs0.groupId ∧ (st1.groups[j]'hj1).sc = gs0.sc ∧
        (st1.groups[j]'hj1).mapPages = gs0.mapPages ∧ (st1.groups[j]'hj1).slots.length = gs0.slots.length ∧
        groupUserSlots g2 ≤ groupUserSlots gs0 ∧
        (∀ k (hk : k < (st1.groups[j]'hj1).slots.length) cgid preq off0,
          (st1.groups[j]'hj1).slots[k]'hk = .nestedGroup cgid preq off0 →
          ∃ hk0 : k < gs0.slots.length, gs0.slots[k]'hk0 = .nestedGroup cgid preq off0) := by
      by_cases hjp : j = gPos1
      · subst hjp
        have hg1_eq : st1.groups[j]'hj1 = g'_s := by simp only [hst1_grps, List.getElem_set_self]
        have hu_le : groupUserSlots g2 ≤ groupUserSlots g_s := by
          have hd := hu_dec (hid.trans (by simp [hg1_eq, g'_s])) hsl2
          rw [hg1_eq, hg'_gu] at hd; omega
        refine ⟨g_s, List.getElem_mem hgPos1, by simp [hg1_eq, g'_s], by simp [hg1_eq, g'_s],
          by simp [hg1_eq, g'_s], by simp [hg1_eq, g'_s], hu_le, fun k hk cgid preq off0 hne => ?_⟩
        have hne' : g'_s.slots[k]'(hg1_eq ▸ hk) = .nestedGroup cgid preq off0 := by simpa [hg1_eq] using hne
        dsimp only [g'_s] at hne'
        have hkne : k ≠ idx1 := fun h => by subst h; simp at hne'
        have hk0 : k < g_s.slots.length := by rw [hg1_eq] at hk; simpa [g'_s] using hk
        exact ⟨hk0, by simpa [List.getElem_set_ne (Ne.symm hkne)] using hne'⟩
      · have hg1_eq : st1.groups[j]'hj1 = st'.groups[j]'hj' := by
          simp only [hst1_grps, List.getElem_set_ne (Ne.symm hjp)]
        exact ⟨st'.groups[j]'hj', List.getElem_mem hj', by rw [hg1_eq], by rw [hg1_eq], by rw [hg1_eq],
          by rw [hg1_eq], hg1_eq ▸ hu12, fun k hk cgid preq off0 hne => ⟨hg1_eq ▸ hk, by simpa [hg1_eq] using hne⟩⟩
    obtain ⟨gs0, hgs0, e1, e2, e3, e4, hu_le, hnest_pull⟩ := hgs0_props
    refine ⟨gs0, hgs0, hid.trans e1, hsc.trans e2, hmp.trans e3, hu_le, fun hnw hlt => ?_⟩
    have hw := hwf' gs0 hgs0 (by unfold isNewGrp at hnw ⊢; rwa [← hid.trans e1]) ((hsc.trans e2) ▸ hlt)
    refine ⟨(hlen12.trans e4) ▸ hw.1, fun h0 => by rw [hsc.trans e2, hlen12.trans e4]; exact hw.2.1 ((hmp.trans e3) ▸ h0),
      fun hp => by unfold GroupDesc.physBytes; rw [hmp.trans e3, hsc.trans e2, hlen12.trans e4]; exact hw.2.2.1 ((hmp.trans e3) ▸ hp),
      fun sl hsl_in hn => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsl_in
    cases h_eq : g2.slots[k]'hk with
    | free _ => simp [h_eq, isNestedSlot] at hn
    | userAlloc _ _ _ => simp [h_eq, isNestedSlot] at hn
    | nestedGroup cgid' preq' off' =>
      obtain ⟨preq0, off0, h1_sl⟩ := hnest12 k hk cgid' preq' off' h_eq
      obtain ⟨hk0, h0_sl⟩ := hnest_pull k (hlen12 ▸ hk) cgid' preq0 off0 h1_sl
      rw [hsc.trans e2]; exact hw.2.2.2 _ (h0_sl ▸ List.getElem_mem hk0) rfl
  have hnd_st2 := inv_groupId_nodup hpost2.inv
  have hsc_ok2 : ∀ x ∈ st2.groups, x.sc < 48 ∨ x.sc = MMAP_SC := fun x hx =>
    ((mallocngStateInv_group_props hpost2.inv).1 x hx).2.2.2.2.2.2.2.2.1
  have hopc2 : OldParentClosed gid0 st2 := fun x hx hlt pid pidx hps => by
    obtain ⟨g1, hg1, hid, _, _, hps1, _⟩ := hmatch12 x hx
    exact hopc1 g1 hg1 (hid ▸ hlt) pid pidx (hps1.symm.trans hps)
  have hwf2 : AllNewSlottedWf gid0 st2 := fun x hx hnx hltx => (hmatch2 x hx).choose_spec.2.2.2.2.2 hnx hltx
  have hlen_le : ∀ p : GroupDesc → Bool,
      (∀ x y : GroupDesc, x.groupId = y.groupId → x.sc = y.sc → x.mapPages = y.mapPages → p x = p y) →
      (st2.groups.filter p).length ≤ (st'.groups.filter p).length := fun p hp =>
    nodup_filter_len_le p st2.groups st'.groups hnd_st2 hnd' fun x hx => by
      obtain ⟨y, hy, e1, e2, e3, _⟩ := hmatch2 x hx; exact ⟨y, hy, e1, fun hpx => (hp x y e1 e2 e3) ▸ hpx⟩
  have husr_le : ∀ p : GroupDesc → Bool,
      (∀ x y : GroupDesc, x.groupId = y.groupId → x.sc = y.sc → x.mapPages = y.mapPages → p x = p y) →
      ((st2.groups.filter p).map groupUserSlots).sum ≤ ((st'.groups.filter p).map groupUserSlots).sum := fun p hp =>
    nodup_filter_sum_le p groupUserSlots st2.groups st'.groups hnd_st2 hnd' fun x hx => by
      obtain ⟨y, hy, e1, e2, e3, hu, _⟩ := hmatch2 x hx; exact ⟨y, hy, e1, fun hpx => ⟨(hp x y e1 e2 e3) ▸ hpx, hu⟩⟩
  have hpb_le : ∀ p : GroupDesc → Bool,
      (∀ x y : GroupDesc, x.groupId = y.groupId → x.sc = y.sc → x.mapPages = y.mapPages → p x = p y) →
      ((st2.groups.filter p).map GroupDesc.physBytes).sum ≤ ((st'.groups.filter p).map GroupDesc.physBytes).sum := fun p hp =>
    nodup_filter_sum_le p GroupDesc.physBytes st2.groups st'.groups hnd_st2 hnd' fun x hx => by
      obtain ⟨y, hy, e1, e2, e3, _⟩ := hmatch2 x hx
      exact ⟨y, hy, e1, fun hpx => ⟨(hp x y e1 e2 e3) ▸ hpx, by unfold GroupDesc.physBytes; rw [e3]⟩⟩
  have hog2 : oldSlottedGroupsLen gid0 st2 ≤ oldSlottedGroupsLen gid0 st' := hlen_le _ fun _ _ e1 e2 _ => by unfold isOldGrp; rw [e1, e2]
  have hop2 : oldSlottedPhys gid0 st2 ≤ oldSlottedPhys gid0 st' := hpb_le _ fun _ _ e1 e2 _ => by unfold isOldGrp; rw [e1, e2]
  have hom2 : oldMappedSlottedCnt gid0 st2 ≤ oldMappedSlottedCnt gid0 st' := hlen_le _ fun _ _ e1 e2 e3 => by unfold isOldGrp; rw [e1, e2, e3]
  have hcaps2 : DeserClassCapsOk gid0 uCap cumW cumCnt st2 := by
    obtain ⟨l1, l2, u1, u2, n1, n2, r1, r2⟩ := hcaps'
    have hcu2 : ∀ c, newClassUserAt gid0 c st2 ≤ newClassUserAt gid0 c st' := fun c => husr_le _ fun _ _ e1 e2 _ => by unfold isNewGrp; rw [e1, e2]
    have hnc2 : ∀ c, newNestedCountAt gid0 c st2 ≤ newNestedCountAt gid0 c st' := fun c => hlen_le _ fun _ _ e1 e2 e3 => by unfold isNewGrp; rw [e1, e2, e3]
    have hrp2 : ∀ c, newRootPhysAt gid0 c st2 ≤ newRootPhysAt gid0 c st' := fun c => hpb_le _ fun _ _ e1 e2 e3 => by unfold isNewGrp; rw [e1, e2, e3]
    have hrm2 : ∀ c, newRootMappedAt gid0 c st2 ≤ newRootMappedAt gid0 c st' := fun c => hlen_le _ fun _ _ e1 e2 e3 => by unfold isNewGrp; rw [e1, e2, e3]
    exact ⟨l1, l2, Nat.le_trans (husr_le _ fun _ _ e1 e2 _ => by unfold isNewGrp; rw [e1, e2]) u1,
      fun c hc => ⟨Nat.le_trans (hcu2 c) (u2 c hc).1, Nat.le_trans (Nat.mul_le_mul_right _ (hcu2 c)) (u2 c hc).2⟩,
      fun c hc => Nat.le_trans (hnc2 c) (n1 c hc),
      fun c hlo hhi => Nat.eq_zero_of_le_zero ((n2 c hlo hhi) ▸ hnc2 c),
      fun c hc hf => ⟨Nat.le_trans (hrp2 c) (r1 c hc hf).1, Nat.le_trans (hrm2 c) (r1 c hc hf).2⟩,
      fun c hc ht => ⟨Nat.le_trans (hrp2 c) (r2 c hc ht).1, Nat.le_trans (hrm2 c) (r2 c hc ht).2⟩⟩
  have hhp1 : heapPhysUsed st1 = heapPhysUsed st' := by
    have hms := map_sum_set_eq st'.groups hgPos1 g'_s GroupDesc.physBytes
    have hpb_eq : g'_s.physBytes = (st'.groups[gPos1]'hgPos1).physBytes := rfl
    rw [hpb_eq] at hms
    unfold heapPhysUsed; rw [hst1_grps, show st1.metaAreas = st'.metaAreas by rw [hst1]; rfl]; omega
  have hhs1 : heapSlotsUsed st1 = heapSlotsUsed st' := by
    unfold heapSlotsUsed mappedGroupCount; rw [hst1]; dsimp only [commitUserAllocState]; rw [set_filter_len_eq st'.groups hgPos1 g'_s _ rfl]
  have hm63p1 : mmap63PhysUsed st1 = mmap63PhysUsed st' := by
    unfold mmap63PhysUsed; rw [hst1]; exact set_filter_sum_eq st'.groups hgPos1 g'_s _ _ rfl rfl
  have hm63l1 : mmap63GroupsLen st1 = mmap63GroupsLen st' := by
    unfold mmap63GroupsLen; rw [hst1]; exact set_filter_len_eq st'.groups hgPos1 g'_s _ rfl
  obtain ⟨hma2_eq, hngid2_eq⟩ := hpost2.meta_next
  have hma1_eq : st1.metaAreas.length = st'.metaAreas.length := by rw [hst1]; rfl
  have hngid1_eq : st1.nextGroupId = st'.nextGroupId := by rw [hst1]; rfl
  have htm2 : totalMetaSlots st2 = tm0 + 101 * (st2.metaAreas.length - ma0) := by
    have hmb := hpost2.meta_budget_eq; unfold totalMetaWithInFlight at htm'
    have hts1 : st1.groups.length + st1.freeMetaRing.length + st1.availMetaCount = st'.groups.length + freeMetaSupply st' := by
      unfold freeMetaSupply; rw [hst1]; dsimp only [commitUserAllocState]; rw [List.length_set]; omega
    unfold totalMetaSlots freeMetaSupply; rw [hma2_eq, hma1_eq]; omega
  have hgib1 : Gib2IfacePred st1 0 physRem1 0 slotsRem1 := by
    unfold Gib2IfacePred at hgib0 ⊢; unfold heapPhysUsed at hphys_tr hhp1; omega
  have hgib2 : Gib2IfacePred st2 0 (physRem1 + unmapPages * 4096) 0 (slotsRem1 + (if 0 < unmapPages then 2 else 0)) := by
    have hgib2_raw := gib2IfacePred_free hgib1 hpost2; have := hpost2.mmap_and_refund.2
    unfold Gib2IfacePred at hgib2_raw ⊢; omega
  change mmap63GroupsLen st2 ≤ mmap63GroupsLen st1 at hcons_m63l
  exact ⟨hgib2, by omega, hsc_ok2, hopc2, hwf2, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
    usedSlack, cumW, cumCnt, hg0_tm, by omega, by omega, htm2, by omega, by omega, by omega,
    by omega, by omega, hextra0, hw_sum0, hcnt_sum0, hcaps2, by omega, by omega⟩

theorem deserPoolPred_free_same {gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat}
    {st st2 : MallocngState} {pa pe sa se gPos idx allocId req off unmapPages : Nat}
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hinv : MallocngStateInv st)
    (hP : DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt st pa pe sa se)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hpost : FreeBlockOpenPost st gPos idx allocId req off st2 unmapPages) :
    DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt
      st2 (pa + freePhysRefund req) (pe + (unmapPages * 4096 - freePhysRefund req))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  have hf := deserPoolPred_free_step hgPos hidx hinv hP hsl hpost
  dsimp only at hf
  obtain ⟨hgib, hgid, hsc, hopc, hwf, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
    usedSlack, cumW, cumCnt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hc, hp, hs⟩ := hf
  have hd1 : (if MMAP_THRESHOLD ≤ req then min liveMmapPhys (freePhysRefund req) else 0) ≤ liveMmapPhys := by
    split <;> [exact Nat.min_le_left _ _; exact Nat.zero_le _]
  have hd2 : (if MMAP_THRESHOLD ≤ req then min liveMmapCnt 1 else 0) ≤ liveMmapCnt := by
    split <;> [exact Nat.min_le_left _ _; exact Nat.zero_le _]
  exact ⟨hgib, hgid, hsc, hopc, hwf, ma0, tm0, g0Sl0, oldPhys0, oldMap0, m63Phys0, m63Cnt0,
    usedSlack, cumW, cumCnt, h1, h2, h3, h4, h5, h6, h7, by omega, by omega, by omega,
    h11, h12, hc, by omega, by omega⟩

/-! ## 2. Spatial `DeserPoolHeap` Entry/Exit & `.gib2` Slot Uniqueness -/

@[expose] def DeserPoolHeap (γ : GName) (pl : LinkPlacement)
    (gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat) :
    Nat → Nat → SepProp :=
  MallocngHeapPAt .gib2 (DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt) γ pl

@[expose] def DeserPoolHeapCore (γ : GName) (pl : LinkPlacement)
    (gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt : Nat) :
    Nat → Nat → SepProp :=
  MallocngHeapCorePAt .gib2 (DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt) γ pl

theorem enter_deserPoolHeap (γ : GName) (pl : LinkPlacement)
    {physAvail slotsAvail uCap wCap maxExtra paFloor saFloor remSlack remMmapPhys remMmapCnt : Nat}
    (hextra : maxNewSlottedGroups uCap + remMmapCnt + 6 ≤ maxExtra)
    (hp : paFloor + (4096 * (1 + maxExtra / 101) + maxNewSlottedPhys uCap wCap + remMmapPhys + remSlack) ≤ physAvail)
    (hs : saFloor + (2 * (1 + maxExtra / 101) + 2 * maxNewSlottedRoots uCap + 2 * remMmapCnt) ≤ slotsAvail) :
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail ⊢
      ∃ₛ gid0 : Nat, DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
        wCap uCap remSlack 0 remMmapPhys 0 remMmapCnt 0 0 := by
  unfold DeserPoolHeap MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds => pure_sepConj_elim_left fun ⟨hinv, hcap, hgib⟩ => ?_
  have hP := deserPoolPred_init uCap wCap maxExtra paFloor saFloor remSlack remMmapPhys remMmapCnt
    (pa := 0) (pe := physAvail + pe) (sa := 0) (se := slotsAvail + se) hinv
    (by unfold Gib2IfacePred at hgib ⊢; omega) hextra (by omega) (by omega)
  refine Entails.trans ?_ (sepExists_intro _ st.nextGroupId)
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ (physAvail + pe))
  refine Entails.trans ?_ (sepExists_intro _ (slotsAvail + se))
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  refine pure_sepConj_intro_left ⟨hinv, by omega, hP⟩ ?_
  rw [Nat.zero_add, Nat.zero_add]; exact Entails.rfl

theorem deserPoolHeap_mono (γ : GName) (pl : LinkPlacement)
    {gid0 uCap wCap maxExtra paFloor1 paFloor2 saFloor1 saFloor2 remW1 remW2 remCnt1 remCnt2 remSlack1 remSlack2
      liveMmapPhys remMmapPhys1 remMmapPhys2 liveMmapCnt remMmapCnt1 remMmapCnt2 pa sa : Nat}
    (hpfl : paFloor2 ≤ paFloor1) (hsfl : saFloor2 ≤ saFloor1) (hw : remW2 ≤ remW1) (hcnt : remCnt2 ≤ remCnt1)
    (hsl : remSlack2 ≤ remSlack1) (hmp : remMmapPhys2 ≤ remMmapPhys1) (hmc : remMmapCnt2 ≤ remMmapCnt1) :
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor1 saFloor1
      remW1 remCnt1 remSlack1 liveMmapPhys remMmapPhys1 liveMmapCnt remMmapCnt1 pa sa ⊢
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor2 saFloor2
      remW2 remCnt2 remSlack2 liveMmapPhys remMmapPhys2 liveMmapCnt remMmapCnt2 pa sa :=
  MallocngHeapPAt_imp fun _ _ _ _ hP => deserPoolPred_mono hpfl hsfl hw hcnt hsl hmp hmc hP

theorem exit_deserPoolHeap (γ : GName) (pl : LinkPlacement)
    (gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt pa sa : Nat) :
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMmapPhys remMmapPhys liveMmapCnt remMmapCnt pa sa ⊢
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl (paFloor + remMmapPhys + remSlack) (saFloor + 2 * remMmapCnt) := by
  refine mallocngHeapP_rebudget fun _ pe1 se1 _ hpred => ?_
  obtain ⟨hpe, hse⟩ := deserPoolPred_pe_se_floor hpred
  have hgib := hpred.1
  exact ⟨(pa + pe1) - (paFloor + remMmapPhys + remSlack), (sa + se1) - (saFloor + 2 * remMmapCnt),
    by omega, by omega, by unfold Gib2IfacePred at hgib ⊢; omega⟩

private theorem sepList_getElem_entails {α : Type} (f : α → SepProp) :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length), sepList f xs ⊢ f (xs[i]'hi)
  | [], _, hi => nomatch hi
  | x :: _, 0, _ => sepConj_elim_left (f x) _
  | x :: tl, k + 1, hi => Entails.trans (sepConj_elim_right (f x) _) (sepList_getElem_entails f tl k (Nat.lt_of_succ_lt_succ hi))

private theorem sepList_two_disjoint {α : Type} (f : α → SepProp) :
    ∀ (xs : List α) (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≠ j → sepList f xs ⊢ f (xs[i]'hi) ∗ f (xs[j]'hj)
  | [], _, _, hi, _, _ => nomatch hi
  | _ :: _, 0, 0, _, _, hne => absurd rfl hne
  | x :: xs, 0, j + 1, _, hj, _ => sepConj_mono_right (f x) (sepList_getElem_entails f xs j (Nat.lt_of_succ_lt_succ hj))
  | x :: xs, i + 1, 0, hi, _, _ =>
    Entails.trans (Entails.of_eq (sepConj_comm (f x) _)) (sepConj_mono (sepList_getElem_entails f xs i (Nat.lt_of_succ_lt_succ hi)) Entails.rfl)
  | _ :: xs, i + 1, j + 1, hi, hj, hne =>
    Entails.trans (sepConj_elim_right _ _) (sepList_two_disjoint f xs i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (fun h => hne (congrArg Nat.succ h)))

private theorem slotSep_userAlloc_ibHdr (g : GroupDesc) (idx allocId req off : Nat) (ptr : BitVec 64)
    (hptr : ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off)) :
    ∃ bs : List (BitVec 8), 0 < bs.length ∧ (slotSep g (.userAlloc allocId req off, idx) ⊢ ptsTo (ptr - 4#64) .full bs) := by
  refine ⟨ibHeaderBytes idx ((g.stride - 4) - (16 * off + req)) (idx * (g.stride / 16) + off), by simp [ibHeaderBytes], ?_⟩
  unfold slotSep; dsimp only; rw [activeSlotPrefixSep_expose_ibHdr, ← hptr]
  exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)

theorem userAlloc_slot_unique_of_groupsSep {st : MallocngState} {ptr : BitVec 64}
    {gPos₁ idx₁ allocId₁ req₁ off₁ gPos₂ idx₂ allocId₂ req₂ off₂ : Nat}
    (hg₁ : gPos₁ < st.groups.length) (hi₁ : idx₁ < (st.groups[gPos₁]'hg₁).slots.length)
    (hsl₁ : (st.groups[gPos₁]'hg₁).slots[idx₁]'hi₁ = .userAlloc allocId₁ req₁ off₁)
    (hp₁ : ptr = (st.groups[gPos₁]'hg₁).slotAddr idx₁ + BitVec.ofNat 64 (16 * off₁))
    (hg₂ : gPos₂ < st.groups.length) (hi₂ : idx₂ < (st.groups[gPos₂]'hg₂).slots.length)
    (hsl₂ : (st.groups[gPos₂]'hg₂).slots[idx₂]'hi₂ = .userAlloc allocId₂ req₂ off₂)
    (hp₂ : ptr = (st.groups[gPos₂]'hg₂).slotAddr idx₂ + BitVec.ofNat 64 (16 * off₂)) :
    sepList (groupSepAt .gib2) st.groups ⊢ ⌜gPos₂ = gPos₁ ∧ idx₂ = idx₁⌝ ∗ sepList (groupSepAt .gib2) st.groups := by
  by_cases hsame : gPos₂ = gPos₁ ∧ idx₂ = idx₁
  · exact pure_sepConj_intro_left hsame Entails.rfl
  · refine Entails.trans ?_ (false_elim _)
    obtain ⟨bs₁, hlen₁, hpt₁⟩ := slotSep_userAlloc_ibHdr _ idx₁ allocId₁ req₁ off₁ ptr hp₁
    obtain ⟨bs₂, hlen₂, hpt₂⟩ := slotSep_userAlloc_ibHdr _ idx₂ allocId₂ req₂ off₂ ptr hp₂
    by_cases hg_eq : gPos₂ = gPos₁
    · subst hg_eq; have hne_i : idx₁ ≠ idx₂ := fun h => hsame ⟨rfl, h.symm⟩
      have hgs : sepList (groupSepAt .gib2) st.groups ⊢ sepList (slotSep (st.groups[gPos₂]'hg₂)) (st.groups[gPos₂]'hg₂).slots.zipIdx := by
        refine Entails.trans (sepList_getElem_entails (groupSepAt .gib2) st.groups gPos₂ hg₂) ?_
        rw [groupSepAt_eq_parts]
        exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
      have hz₁ : idx₁ < (st.groups[gPos₂]'hg₂).slots.zipIdx.length := by simp [hi₁]
      have hz₂ : idx₂ < (st.groups[gPos₂]'hg₂).slots.zipIdx.length := by simp [hi₂]
      refine Entails.trans hgs (Entails.trans (sepList_two_disjoint (slotSep (st.groups[gPos₂]'hg₂)) _ idx₁ idx₂ hz₁ hz₂ hne_i) ?_)
      rw [(by simp [hsl₁] : (st.groups[gPos₂]'hg₂).slots.zipIdx[idx₁]'hz₁ = (.userAlloc allocId₁ req₁ off₁, idx₁)),
          (by simp [hsl₂] : (st.groups[gPos₂]'hg₂).slots.zipIdx[idx₂]'hz₂ = (.userAlloc allocId₂ req₂ off₂, idx₂))]
      exact Entails.trans (sepConj_mono hpt₁ hpt₂) (ptsTo_disjoint_full hlen₁ hlen₂)
    · have hg₁_pt : groupSepAt .gib2 (st.groups[gPos₁]'hg₁) ⊢ ptsTo (ptr - 4#64) .full bs₁ := by
        rw [groupSepAt_extract_slot _ idx₁ hi₁, hsl₁]; exact Entails.trans (sepConj_elim_left _ _) hpt₁
      have hg₂_pt : groupSepAt .gib2 (st.groups[gPos₂]'hg₂) ⊢ ptsTo (ptr - 4#64) .full bs₂ := by
        rw [groupSepAt_extract_slot _ idx₂ hi₂, hsl₂]; exact Entails.trans (sepConj_elim_left _ _) hpt₂
      exact Entails.trans (sepList_two_disjoint (groupSepAt .gib2) st.groups gPos₁ gPos₂ hg₁ hg₂ (Ne.symm hg_eq))
        (Entails.trans (sepConj_mono hg₁_pt hg₂_pt) (ptsTo_disjoint_full hlen₁ hlen₂))

end LibsignalBinary.Proofs.Protocol.PoolAlloc4c1
