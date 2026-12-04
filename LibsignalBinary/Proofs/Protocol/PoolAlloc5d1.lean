/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a

/-!
# Pure `DeserPoolPred` `AllocSlotStepTrace` Induction (`Protocol.PoolAlloc5d1`)

Part of [LibsignalBinary](../../../README.md).

Proves `allocSlotStepTrace_deser_step` (`0-sorry` induction over `AllocSlotStepTrace sc req st0 st1`
for all `sc < 48`) preserving `NewGroupWf`, `NewSlotNewChild`, `SlotTagWf`, `DeserCapsOk` at
unchanged class caps, `meta` supply balance, and exact slab byte/slot conservation.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5d1

export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (filter_set_false_eq filter_set_false_to_true)

open VerifiedLibraries.Mallocng.Pure (MallocngState GroupDesc SlotStatus
  MMAP_SC sizeClassStride sizeToClass MetaSupplyStep AllocSlotStepTrace
  smallCntTabBytes exactSmallCntIdx exactSmallCntIdx_lt_3 exactAllocSlotCnt
  mappedGroupCount allocSlotMaxDepth allocSlotMaxDepth_rec allocSlotMaxDepth_le_6)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (zeroMaskNoFree_of_groupsSlotRel
  set_filter_len_eq set_filter_sum_eq map_sum_set_eq)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (freeMetaSupply groupFreeSlots)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a (ZeroMaskNoFree medIterCnt
  exactAllocSlotCnt_eq_medIterCnt)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a (isMedSc isNewRootAt newRootPhysAt
  map_set_eq_of_eq)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (isUserSlot isNestedSlot
  groupUserSlots groupNestedSlots slot_len_partition tagParentSc childTag childTag_lt_7
  tagParentSc_childTag minCntTo sumBelow_congr isNewLeafAt isNewNested15At isNewNested19
  newRootCountAt newRootUserAt newLeafUserAt newLeafCountAt newNested15UserAt
  newNested15CountAt newNested19User newNested19Count newOtherPhysSum newOtherCountSum
  newMedPhysSum newMedCountSum mmap63NewCount NewGroupWf SlotTagWf
  maxLeafCount maxN15At maxN19 maxNewGroups DeserCapsOk)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b1 (SlotChildSound InitMap0HasParent
  NewSlotNewChild nested15_slots_le nested19_slots_le newGroups_le_maxNewGroups)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b2 (small_nested_props_fin med_nested_props_fin
  replicate_free_user_nested_zero groupsSlotRel_deser_pres trace_new_map0_sc_ge)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b3 (groupFreeSlots_zero_of_classFreeSlots_zero
  filter_singleton no_nested_zero len_mul_le_sum div_of_mul_le deser_rootMmap_step)

private theorem map_add_sum (gs : List GroupDesc) (f g : GroupDesc → Nat) :
    (gs.map (fun x => f x + g x)).sum = (gs.map f).sum + (gs.map g).sum := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem metaSupplyStep_balance {gid0 ma0 m0 k : Nat}
    {tagOf : Nat → Nat} {ru : Nat → Nat} {cuL : Nat → Nat → Nat} {cu15 : Nat → Nat} {cu19 m63Paid : Nat}
    {st0 st2 : MallocngState}
    (hk6 : k ≤ 6) (hlen_eq : st2.groups.length = st0.groups.length)
    (hmeta : MetaSupplyStep st0 st2)
    (hma0 : ma0 ≤ st0.metaAreas.length)
    (hm0 : (st0.groups.filter (fun g => decide (g.groupId < gid0))).length ≤ m0)
    (hmb0 : st0.groups.length + k + freeMetaSupply st0 = m0 + 101 * (st0.metaAreas.length - ma0))
    (hwf0 : NewGroupWf gid0 st0) (htwf0 : SlotTagWf gid0 tagOf st0)
    (hcaps0 : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st0)
    (hmc0 : 101 * ((st0.metaAreas.length - ma0) - 1) ≤ maxNewGroups ru cuL cu15 cu19 m63Paid + 6) :
    ma0 ≤ st2.metaAreas.length ∧
    st2.groups.length + (k + 1) + freeMetaSupply st2 = m0 + 101 * (st2.metaAreas.length - ma0) ∧
    101 * ((st2.metaAreas.length - ma0) - 1) ≤ maxNewGroups ru cuL cu15 cu19 m63Paid + 6 := by
  unfold freeMetaSupply at hmb0 ⊢
  rcases hmeta with ⟨hma_eq, hcnt_eq⟩ | ⟨hf0, ha0, hma_inc, hf2, ha2⟩
  · exact ⟨by omega, by omega, by rw [hma_eq]; exact hmc0⟩
  · have hgrp_b := newGroups_le_maxNewGroups hm0 hwf0 htwf0 hcaps0
    rw [hf0, ha0] at hmb0; rw [hf2, ha2, hma_inc]
    simp only [List.length_nil] at hmb0 ⊢
    have hsub : (st0.metaAreas.length + 1 - ma0) - 1 = st0.metaAreas.length - ma0 := by omega
    rw [hsub]; generalize maxNewGroups ru cuL cu15 cu19 m63Paid = M at hgrp_b ⊢
    exact ⟨by omega, by omega, by omega⟩

set_option maxHeartbeats 400000 in
private theorem allocSlotStepTrace_deser_aux (gid0 ma0 m0 : Nat)
    {ru : Nat → Nat} {cuL : Nat → Nat → Nat} {cu15 : Nat → Nat} {cu19 m63Paid : Nat}
    {sc req : Nat} {st0 st1 : MallocngState}
    (htr : AllocSlotStepTrace sc req st0 st1) :
    ∀ (k : Nat) (tagOf0 : Nat → Nat),
      sc < 48 →
      k + allocSlotMaxDepth sc ≤ 6 →
      ZeroMaskNoFree st0 →
      ma0 ≤ st0.metaAreas.length →
      (st0.groups.filter (fun g => decide (g.groupId < gid0))).length ≤ m0 →
      st0.groups.length + k + freeMetaSupply st0 = m0 + 101 * (st0.metaAreas.length - ma0) →
      NewGroupWf gid0 st0 →
      NewSlotNewChild gid0 st0 →
      InitMap0HasParent st0 →
      SlotTagWf gid0 tagOf0 st0 →
      DeserCapsOk gid0 tagOf0 ru cuL cu15 cu19 m63Paid st0 →
      101 * ((st0.metaAreas.length - ma0) - 1) ≤ maxNewGroups ru cuL cu15 cu19 m63Paid + 6 →
      SlotChildSound st1 →
      (∀ g1 ∈ st1.groups,
        (∀ g0 ∈ st0.groups, g1.groupId ≠ g0.groupId ∨ g1.mapPages ≠ g0.mapPages) →
        gid0 ≤ g1.groupId) →
      ma0 ≤ st1.metaAreas.length ∧
      (st1.groups.filter (fun g => decide (g.groupId < gid0))).length ≤ m0 ∧
      st1.groups.length + k + freeMetaSupply st1 = m0 + 101 * (st1.metaAreas.length - ma0) ∧
      NewGroupWf gid0 st1 ∧
      NewSlotNewChild gid0 st1 ∧
      (∃ tagOf1 : Nat → Nat,
        SlotTagWf gid0 tagOf1 st1 ∧
        DeserCapsOk gid0 tagOf1 ru cuL cu15 cu19 m63Paid st1) ∧
      101 * ((st1.metaAreas.length - ma0) - 1) ≤ maxNewGroups ru cuL cu15 cu19 m63Paid + 6 ∧
      (st1.groups.map GroupDesc.physBytes).sum + (newMedPhysSum gid0 st0 + newOtherPhysSum gid0 st0) =
        (st0.groups.map GroupDesc.physBytes).sum + (newMedPhysSum gid0 st1 + newOtherPhysSum gid0 st1) ∧
      mappedGroupCount st1 + (newMedCountSum gid0 st0 + newOtherCountSum gid0 st0) =
        mappedGroupCount st0 + (newMedCountSum gid0 st1 + newOtherCountSum gid0 st1) ∧
      (∀ d < sc, (∀ g0 ∈ st0.groups, g0.sc = d → groupFreeSlots g0 = 0) →
        ∀ g1 ∈ st1.groups, g1.sc = d → groupFreeSlots g1 = 0) := by
  induction htr with
  | @reuse sc req st st' hgrps hma hcnt =>
    intro k tagOf0 _ _ _ hma0 hm0 hmb0 hwf0 hnc0 _ htwf0 hcaps0 hmc0 _ _
    obtain ⟨hold, hpb, hmc, hmp, hop, hmcs, hocs, hwf_p, hnc_p, _, _, htwf_p, hcaps_p⟩ :=
      groupsSlotRel_deser_pres (tagOf := tagOf0) (ru := ru) (cuL := cuL) (cu15 := cu15)
        (cu19 := cu19) (m63Paid := m63Paid) (gid0 := gid0) (s0 := st) (s1 := st') hgrps
    have hfms : freeMetaSupply st' = freeMetaSupply st := by unfold freeMetaSupply; omega
    have hlen : st'.groups.length = st.groups.length := hgrps.1
    refine ⟨by omega, by omega, by omega, hwf_p hwf0, hnc_p hnc0,
      ⟨tagOf0, htwf_p htwf0, hcaps_p hcaps0⟩, by rw [hma]; exact hmc0,
      by omega, by omega, fun d _ h0 g1 hg1 hsc1 => ?_⟩
    obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hg1
    have hi0 := hgrps.1 ▸ hi1; obtain ⟨_, e2, _, _, _, e6⟩ := hgrps.2 i hi1 hi0
    have hfr : groupFreeSlots (st'.groups[i]'hi1) = groupFreeSlots (st.groups[i]'hi0) := by
      unfold groupFreeSlots; rw [e6]
    rw [hfr]; exact h0 _ (List.getElem_mem hi0) (e2 ▸ hsc1)
  | @rootMmap sc req cnt' pgLen st st' prevGroups newG
      hsc hreq_sc hcnt' hmp hng hprev hgrps' hmeta hfull hgt2048 hchoice =>
    intro k tagOf0 _ hk6 hz0 hma0 hm0 hmb0 hwf0 hnc0 _ htwf0 hcaps0 hmc0 hsnd1 hnew_gid
    have hgid_ng : gid0 ≤ newG.groupId := by
      have hnd1 := hsnd1.1
      rw [hgrps', List.map_append, List.map_singleton, List.nodup_append] at hnd1
      refine hnew_gid newG (by rw [hgrps']; exact List.mem_append_right _ (List.mem_singleton_self _))
        fun g0 hg0 => Or.inl fun heq => ?_
      obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
      have hi1 : i < prevGroups.length := hprev.1.symm ▸ hi0
      exact hnd1.2.2 _ (List.mem_map_of_mem (List.getElem_mem hi1)) _ (List.mem_singleton.mpr rfl)
        ((hprev.2 i hi1 hi0).1.trans heq.symm)
    obtain ⟨hold1, _, hwf1, hnc1, htwf1, hcaps1, hpb_eq, hmc_eq⟩ :=
      deser_rootMmap_step hsc hreq_sc hcnt' hmp hng hprev hgrps' hfull hgt2048 hchoice
        hz0 hwf0 hnc0 htwf0 hcaps0 hsnd1 hgid_ng
    let stMeta : MallocngState := { st' with groups := st.groups }
    obtain ⟨hma1, hmb_m, hmc1⟩ := metaSupplyStep_balance (st0 := st) (st2 := stMeta)
      (by omega : k ≤ 6) rfl hmeta.1 hma0 hm0 hmb0 hwf0 htwf0 hcaps0 hmc0
    have hlen1 : st'.groups.length = st.groups.length + 1 := by
      rw [hgrps', List.length_append, List.length_singleton, hprev.1]
    have hmb1 : st'.groups.length + k + freeMetaSupply st' = m0 + 101 * (st'.metaAreas.length - ma0) := by
      change st.groups.length + (k + 1) + freeMetaSupply st' = m0 + 101 * (st'.metaAreas.length - ma0) at hmb_m
      omega
    refine ⟨hma1, by omega, hmb1, hwf1, hnc1, ⟨tagOf0, htwf1, hcaps1⟩, hmc1, hpb_eq, hmc_eq,
      fun d hd h0 g1 hg1 hsc1 => ?_⟩
    rw [hgrps', List.mem_append] at hg1
    rcases hg1 with hp1 | hn1
    · obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hp1
      have hi0 := hprev.1 ▸ hi1; obtain ⟨_, e2, _, _, _, e6⟩ := hprev.2 i hi1 hi0
      have hfr : groupFreeSlots (prevGroups[i]'hi1) = groupFreeSlots (st.groups[i]'hi0) := by
        unfold groupFreeSlots; rw [e6]
      rw [hfr]; exact h0 _ (List.getElem_mem hi0) (e2 ▸ hsc1)
    · simp only [List.mem_singleton] at hn1; subst g1; rw [hng.1] at hsc1; omega
  | @nested sc req cnt pSc preq pPos pIdx st st2 st3 st' pHdr3 pg' childG
      hsc_bounds hcnt_bds hcnt_eq hfit2048 hpreq hfull_sc hrel2 _ hrec _ hcommit ih =>
    intro k tagOf0 hsc48 hk6 hz0 hma0 hm0 hmb0 hwf0 hnc0 him0 htwf0 hcaps0 hmc0 hsnd1 hnew_gid
    obtain ⟨hg2, _, hmasks2, hmeta2⟩ := hrel2
    obtain ⟨hpPos, hpg_sc, hpIdx_lt, hpSlot, hpg_gid, hpg_sc', _, hpg_mp, _,
      hpg_slots, hch_sc, hch_mp, _, hch_slots, hgrps', hma', hcnt'⟩ := hcommit
    obtain ⟨hold20, hpb20, hmc20, hmp20, hop20, hmcs20, hocs20,
      hwf20, hnc20, him20, _, htwf20, hcaps20⟩ :=
      groupsSlotRel_deser_pres (tagOf := tagOf0) (ru := ru) (cuL := cuL) (cu15 := cu15)
        (cu19 := cu19) (m63Paid := m63Paid) (gid0 := gid0) (s0 := st) (s1 := st2) hg2
    obtain ⟨_, _, hdepth_lt⟩ := allocSlotMaxDepth_rec hsc48 hcnt_bds.1 (by omega) (by omega)
    have hdepth_p : allocSlotMaxDepth pSc < allocSlotMaxDepth sc := by rw [hpreq.2, hpreq.1]; exact hdepth_lt
    have hz2 : ZeroMaskNoFree st2 := zeroMaskNoFree_of_groupsSlotRel hg2 hmasks2 hz0
    obtain ⟨hma2, hmb2, hmc2⟩ := metaSupplyStep_balance (by omega : k ≤ 6) hg2.1 hmeta2
      hma0 hm0 hmb0 hwf0 htwf0 hcaps0 hmc0
    have hpSlot_eq : (st3.groups[pPos]'hpPos).slots[pIdx]'hpIdx_lt = .free pHdr3 := by
      rw [List.getElem?_eq_getElem hpIdx_lt] at hpSlot; injection hpSlot
    have hnd_split : (st3.groups.map GroupDesc.groupId).Nodup ∧
        childG.groupId ∉ st3.groups.map GroupDesc.groupId := by
      have h1 := hsnd1.1
      rw [hgrps', List.map_append, map_set_eq_of_eq st3.groups hpPos pg' GroupDesc.groupId hpg_gid,
        List.map_singleton, List.nodup_append] at h1
      exact ⟨h1.1, fun hm => h1.2.2 _ hm _ (List.mem_singleton.mpr rfl) rfl⟩
    have hpPos_set : pPos < (st3.groups.set pPos pg').length := by simp [hpPos]
    have hpg'_in1 : pg' ∈ st'.groups := by
      rw [hgrps']; exact List.mem_append_left _ (by simpa using List.getElem_mem hpPos_set)
    have hpIdx_pg' : pIdx < pg'.slots.length := by rw [hpg_slots, List.length_set]; exact hpIdx_lt
    have hpg'_sl : pg'.slots[pIdx]'hpIdx_pg' =
        .nestedGroup st3.nextGroupId ((st3.groups[pPos]'hpPos).stride - 4) 0 := by simp [hpg_slots]
    have lift_st3_slot : ∀ q3 ∈ st3.groups, ∀ k (hk3 : k < q3.slots.length) cgid r o,
        q3.slots[k]'hk3 = .nestedGroup cgid r o →
        ∃ q1 ∈ st'.groups, q1.groupId = q3.groupId ∧ q1.sc = q3.sc ∧
          (q1.groupId ≠ pg'.groupId ∨ k ≠ pIdx) ∧
          ∃ (hk1 : k < q1.slots.length), q1.slots[k]'hk1 = .nestedGroup cgid r o := by
      intro q3 hq3 k hk3 cgid r o heq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq3
      by_cases hjp : j = pPos
      · subst hjp
        have hkne : k ≠ pIdx := fun he => by subst he; rw [hpSlot_eq] at heq; nomatch heq
        refine ⟨pg', hpg'_in1, hpg_gid, hpg_sc', Or.inr hkne,
          by rw [hpg_slots, List.length_set]; exact hk3, ?_⟩
        simp only [hpg_slots, List.getElem_set_ne (Ne.symm hkne)]; exact heq
      · have hj' : j < (st3.groups.set pPos pg').length := by simp [hj]
        have hset : (st3.groups.set pPos pg')[j]'hj' = st3.groups[j]'hj := List.getElem_set_ne (Ne.symm hjp) hj'
        have hne_gid : (st3.groups[j]'hj).groupId ≠ pg'.groupId := fun hid => by
          rw [hpg_gid] at hid
          have hid_map : (st3.groups.map GroupDesc.groupId)[j]'(by simp [hj]) =
              (st3.groups.map GroupDesc.groupId)[pPos]'(by simp [hpPos]) := by simpa using hid
          exact hjp ((List.Nodup.getElem_inj_iff hnd_split.1).mp hid_map)
        exact ⟨st3.groups[j]'hj, by rw [hgrps']; exact List.mem_append_left _ (hset ▸ List.getElem_mem hj'),
          rfl, rfl, Or.inl hne_gid, hk3, heq⟩
    have htr_rec := trace_new_map0_sc_ge hrec
    have him2 := him20 him0
    have not_st2_map0 : ∀ g2 ∈ st2.groups, g2.mapPages = 0 → g2.groupId ≠ st3.nextGroupId := by
      intro g2 hg2_in g2mp0 heq_id
      obtain ⟨q2, hq2, k0, hk0, r0, o0, hq2_sl⟩ := him2 g2 hg2_in g2mp0
      rw [heq_id] at hq2_sl
      obtain ⟨q3, hq3, _, hk3, hq3_sl⟩ := htr_rec.2 q2 hq2 k0 hk0 st3.nextGroupId r0 o0 hq2_sl
      obtain ⟨q1, hq1, _, _, hdiff, hk1, hq1_sl⟩ := lift_st3_slot q3 hq3 k0 hk3 st3.nextGroupId r0 o0 hq3_sl
      obtain ⟨hid_eq, hk_eq⟩ := hsnd1.2.2 q1 hq1 pg' hpg'_in1 k0 hk1 pIdx hpIdx_pg'
        st3.nextGroupId r0 o0 ((st3.groups[pPos]'hpPos).stride - 4) 0 hq1_sl hpg'_sl
      rcases hdiff with h1 | h2
      · exact h1 hid_eq
      · exact h2 hk_eq
    have hch_gid : childG.groupId = st3.nextGroupId := by
      obtain ⟨cg, hcg_in, hcg_id, hcg_sc, hcg_mp0⟩ :=
        hsnd1.2.1 pg' hpg'_in1 pIdx hpIdx_pg' st3.nextGroupId _ 0 hpg'_sl
      rw [hpg_sc', hpg_sc] at hcg_sc; rw [hgrps', List.mem_append] at hcg_in
      rcases hcg_in with hs3 | hc
      · exfalso
        have hx3_ex : ∃ x ∈ st3.groups, x.groupId = st3.nextGroupId ∧ x.sc < pSc ∧ x.mapPages = 0 := by
          rcases List.mem_or_eq_of_mem_set hs3 with hin | rfl
          · exact ⟨cg, hin, hcg_id, hcg_sc, hcg_mp0⟩
          · exact ⟨st3.groups[pPos]'hpPos, List.getElem_mem hpPos, hpg_gid ▸ hcg_id,
              hpg_sc' ▸ hcg_sc, hpg_mp ▸ hcg_mp0⟩
        obtain ⟨x, hx3, xid, xsc, xmp0⟩ := hx3_ex
        rcases htr_rec.1 x hx3 xmp0 with ⟨g2, hg2_in, e1, _, g2mp0⟩ | hpSc_le
        · exact not_st2_map0 g2 hg2_in g2mp0 (e1.symm.trans xid)
        · omega
      · simp only [List.mem_singleton] at hc; subst cg; exact hcg_id
    have hch_ge : gid0 ≤ childG.groupId := by
      refine hnew_gid childG (by rw [hgrps']; exact List.mem_append_right _ (List.mem_singleton_self _))
        fun g0 hg0 => ?_
      by_cases hmp0_g0 : g0.mapPages = 0
      · refine Or.inl fun heq => ?_
        obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
        have hi2 : i < st2.groups.length := hg2.1.symm ▸ hi0
        obtain ⟨e1, _, _, e4, _⟩ := hg2.2 i hi2 hi0
        exact not_st2_map0 (st2.groups[i]'hi2) (List.getElem_mem hi2) (e4.trans hmp0_g0)
          (e1.trans (heq.symm.trans hch_gid))
      · exact Or.inr (by rw [hch_mp]; exact fun h => hmp0_g0 h.symm)
    have hsnd3 : SlotChildSound st3 := by
      refine ⟨hnd_split.1, fun pg3 hpg3 k hk3 cgid r o heq => ?_,
        fun p1 hp1 p2 hp2 k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2 => ?_⟩
      · obtain ⟨q1, hq1, _, eq1_sc, hdiff, hk1, hq1_sl⟩ := lift_st3_slot pg3 hpg3 k hk3 cgid r o heq
        obtain ⟨cg1, hcg1, ec_id, ec_sc, ec_mp0⟩ := hsnd1.2.1 q1 hq1 k hk1 cgid r o hq1_sl
        rw [hgrps', List.mem_append] at hcg1
        rcases hcg1 with hs3 | hc
        · rcases List.mem_or_eq_of_mem_set hs3 with hin | rfl
          · exact ⟨cg1, hin, ec_id, eq1_sc ▸ ec_sc, ec_mp0⟩
          · exact ⟨st3.groups[pPos]'hpPos, List.getElem_mem hpPos, hpg_gid ▸ ec_id,
              hpg_sc' ▸ eq1_sc ▸ ec_sc, hpg_mp ▸ ec_mp0⟩
        · exfalso; simp only [List.mem_singleton] at hc; subst cg1
          have hcid : cgid = st3.nextGroupId := ec_id.symm.trans hch_gid
          subst hcid
          obtain ⟨hid_eq, hk_eq⟩ := hsnd1.2.2 q1 hq1 pg' hpg'_in1 k hk1 pIdx hpIdx_pg'
            st3.nextGroupId r o _ 0 hq1_sl hpg'_sl
          rcases hdiff with h1 | h2
          · exact h1 hid_eq
          · exact h2 hk_eq
      · obtain ⟨q1, hq1, e1_id, _, _, hk1', eq1'⟩ := lift_st3_slot p1 hp1 k1 hk1 cgid r1 o1 e1
        obtain ⟨q2, hq2, e2_id, _, _, hk2', eq2'⟩ := lift_st3_slot p2 hp2 k2 hk2 cgid r2 o2 e2
        obtain ⟨hid, hkeq⟩ := hsnd1.2.2 q1 hq1 q2 hq2 k1 hk1' k2 hk2' cgid r1 o1 r2 o2 eq1' eq2'
        exact ⟨e1_id.symm.trans (hid.trans e2_id), hkeq⟩
    have hnew_gid3 : ∀ g3 ∈ st3.groups,
        (∀ g2 ∈ st2.groups, g3.groupId ≠ g2.groupId ∨ g3.mapPages ≠ g2.mapPages) →
        gid0 ≤ g3.groupId := by
      intro g3 hg3 hnot2
      have hnot0 : ∀ g0 ∈ st.groups, g3.groupId ≠ g0.groupId ∨ g3.mapPages ≠ g0.mapPages := by
        intro g0 hg0; obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
        have hi2 : i < st2.groups.length := hg2.1.symm ▸ hi0
        obtain ⟨e1, _, _, e4, _⟩ := hg2.2 i hi2 hi0
        rcases hnot2 _ (List.getElem_mem hi2) with h1 | h2
        · exact Or.inl (fun h => h1 (h.trans e1.symm))
        · exact Or.inr (fun h => h2 (h.trans e4.symm))
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg3
      by_cases hjp : j = pPos
      · subst hjp
        have hg_pg' := hnew_gid pg' hpg'_in1 fun g0 hg0 => by
          rcases hnot0 g0 hg0 with h1 | h2
          · exact Or.inl (hpg_gid.symm ▸ h1)
          · exact Or.inr (hpg_mp.symm ▸ h2)
        rwa [hpg_gid] at hg_pg'
      · have hj' : j < (st3.groups.set pPos pg').length := by simp [hj]
        have hset : (st3.groups.set pPos pg')[j]'hj' = st3.groups[j]'hj := List.getElem_set_ne (Ne.symm hjp) hj'
        exact hnew_gid _ (by rw [hgrps']; exact List.mem_append_left _ (hset ▸ List.getElem_mem hj')) hnot0
    obtain ⟨hma3, hold3, hmb3, hwf3, hnc3, ⟨tagOf3, htwf3, hcaps3⟩, hmc3, hpb3, hmc_cnt3, hlow3⟩ :=
      ih (k + 1) tagOf0 (by omega) (by omega) hz2 hma2 (hold20 ▸ hm0) hmb2
        (hwf20 hwf0) (hnc20 hnc0) him2 (htwf20 htwf0) (hcaps20 hcaps0) hmc2 hsnd3 hnew_gid3
    let pg3 := st3.groups[pPos]'hpPos
    have hset_len : ∀ (p : GroupDesc → Bool), p pg' = p pg3 →
        (st'.groups.filter p).length = (st3.groups.filter p).length + (if p childG then 1 else 0) :=
      fun p hp => by
        rw [hgrps', List.filter_append, filter_singleton, List.length_append,
          set_filter_len_eq st3.groups hpPos pg' p hp]
        cases p childG <;> simp
    have hset_sum : ∀ (p : GroupDesc → Bool) (f : GroupDesc → Nat), p pg' = p pg3 → f pg' = f pg3 →
        ((st'.groups.filter p).map f).sum = ((st3.groups.filter p).map f).sum +
          (if p childG then f childG else 0) :=
      fun p f hp hf => by
        rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append,
          set_filter_sum_eq st3.groups hpPos pg' p f hp hf]
        cases p childG <;> simp
    have hmeta1 : ma0 ≤ st'.metaAreas.length ∧
        st'.groups.length + k + freeMetaSupply st' = m0 + 101 * (st'.metaAreas.length - ma0) ∧
        101 * ((st'.metaAreas.length - ma0) - 1) ≤ maxNewGroups ru cuL cu15 cu19 m63Paid + 6 := by
      have hlen1 : st'.groups.length = st3.groups.length + 1 := by
        rw [hgrps', List.length_append, List.length_set, List.length_singleton]
      have hfms1 : freeMetaSupply st' = freeMetaSupply st3 := by unfold freeMetaSupply; omega
      exact ⟨by omega, by omega, by rw [hma']; exact hmc3⟩
    have hold1 : (st'.groups.filter (fun g => decide (g.groupId < gid0))).length ≤ m0 := by
      rw [hset_len _ (by simp [pg3, hpg_gid])]
      simp only [show ¬ childG.groupId < gid0 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact hold3
    have hlow1 : ∀ d < sc, (∀ g0 ∈ st.groups, g0.sc = d → groupFreeSlots g0 = 0) →
        ∀ g1 ∈ st'.groups, g1.sc = d → groupFreeSlots g1 = 0 := by
      intro d hd h0 g1 hg1 hsc1
      have h3 : ∀ g3 ∈ st3.groups, g3.sc = d → groupFreeSlots g3 = 0 :=
        hlow3 d (by omega) fun g2 hg2_in hsc2 => by
          obtain ⟨i, hi2, rfl⟩ := List.getElem_of_mem hg2_in
          have hi0 := hg2.1 ▸ hi2; obtain ⟨_, e2, _, _, _, e6⟩ := hg2.2 i hi2 hi0
          have hfr : groupFreeSlots (st2.groups[i]'hi2) = groupFreeSlots (st.groups[i]'hi0) := by
            unfold groupFreeSlots; rw [e6]
          rw [hfr]; exact h0 _ (List.getElem_mem hi0) (e2 ▸ hsc2)
      rw [hgrps', List.mem_append] at hg1
      rcases hg1 with hs3 | hc
      · rcases List.mem_or_eq_of_mem_set hs3 with hin | rfl
        · exact h3 g1 hin hsc1
        · rw [hpg_sc', hpg_sc] at hsc1; have := hsc_bounds.2.2.2.1; omega
      · simp only [List.mem_singleton] at hc; subst g1; rw [hch_sc] at hsc1; omega
    have hfree0_sc3 : ∀ g3 ∈ st3.groups, g3.sc = sc → groupFreeSlots g3 = 0 := by
      have hz_sc0 : ∀ g0 ∈ st.groups, g0.sc = sc → groupFreeSlots g0 = 0 := fun g0 hg0 hsc0 =>
        groupFreeSlots_zero_of_classFreeSlots_zero (hz0 sc hsc48 hfull_sc) hg0 hsc0
      refine hlow3 sc hsc_bounds.2.2.2.1 fun g2 hg2_in hsc2 => ?_
      obtain ⟨i, hi2, rfl⟩ := List.getElem_of_mem hg2_in
      have hi0 := hg2.1 ▸ hi2; obtain ⟨_, e2, _, _, _, e6⟩ := hg2.2 i hi2 hi0
      have hfr : groupFreeSlots (st2.groups[i]'hi2) = groupFreeSlots (st.groups[i]'hi0) := by
        unfold groupFreeSlots; rw [e6]
      rw [hfr]; exact hz_sc0 _ (List.getElem_mem hi0) (e2 ▸ hsc2)
    have hpSc_props : isMedSc pSc = true ∧
        (sc = 15 → (cnt = 2 ∧ pSc = 19) ∨ (cnt = 4 ∧ pSc = 23)) ∧
        (sc = 19 → cnt = 2 ∧ pSc = 23) ∧
        (sc ≠ 15 → sc ≠ 19 → 0 < minCntTo sc pSc ∧ minCntTo sc pSc ≤ cnt) := by
      by_cases hle8 : sc ≤ 8
      · have hj := exactSmallCntIdx_lt_3 sc (st.usageByClass.getD sc 0#64).toNat
        have hce : cnt = (smallCntTabBytes.getD (3 * sc + exactSmallCntIdx sc (st.usageByClass.getD sc 0#64).toNat) 0#8).toNat := by
          rw [hcnt_eq]; unfold exactAllocSlotCnt; simp [hle8]
        have hf := small_nested_props_fin ⟨sc, by omega⟩ ⟨_, hj⟩ (hce ▸ hfit2048)
        dsimp only at hf; rw [← hce, ← hpreq.1, ← hpreq.2] at hf
        exact ⟨hf.1, fun h => by omega, fun h => by omega, fun _ _ => hf.2⟩
      · obtain ⟨km, hkm5, hk_med⟩ := exactAllocSlotCnt_eq_medIterCnt (sc := sc)
          (inUse := (st.usageByClass.getD sc 0#64).toNat) (by omega)
        have hce : cnt = medIterCnt sc km := hcnt_eq.trans hk_med
        have hf := med_nested_props_fin ⟨sc, by omega⟩ ⟨km, by omega⟩ (show 9 ≤ sc by omega) (hce ▸ hfit2048)
        dsimp only at hf; rw [← hce, ← hpreq.1, ← hpreq.2] at hf
        exact ⟨hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
    have hpg'_len : pg'.slots.length = pg3.slots.length := by rw [hpg_slots, List.length_set]
    have hch_len : childG.slots.length = cnt := by rw [hch_slots, List.length_replicate]
    have hpg'_pb : pg'.physBytes = pg3.physBytes := by unfold GroupDesc.physBytes; rw [hpg_mp]
    have hwf1 : NewGroupWf gid0 st' := by
      refine ⟨fun g hg => ?_, fun g hg hge h48 => ?_⟩
      · rw [hgrps', List.mem_append] at hg
        rcases hg with hs3 | hc
        · rcases List.mem_or_eq_of_mem_set hs3 with hin | heq
          · exact hwf3.1 g hin
          · subst g; rw [hpg_sc']; exact hwf3.1 pg3 (List.getElem_mem hpPos)
        · simp only [List.mem_singleton] at hc; subst g; exact Or.inl (hch_sc ▸ hsc48)
      · rw [hgrps', List.mem_append] at hg
        rcases hg with hs3 | hc
        · rcases List.mem_or_eq_of_mem_set hs3 with hin | heq
          · exact hwf3.2 g hin hge h48
          · subst g
            have hp_wf := hwf3.2 pg3 (List.getElem_mem hpPos) (hpg_gid ▸ hge) (hpg_sc' ▸ h48)
            rw [hpg_sc', hpg_mp, hpg'_pb, hpg'_len]
            exact ⟨hp_wf.1, fun _ _ _ => hpg_sc ▸ hpSc_props.1, hp_wf.2.2.1, hp_wf.2.2.2⟩
        · simp only [List.mem_singleton] at hc; subst g
          refine ⟨by rw [hch_len]; omega, fun sl hsl hns => ?_, fun _ => ?_, fun hmp_pos => by rw [hch_mp] at hmp_pos; omega⟩
          · rw [hch_slots] at hsl; rw [List.eq_of_mem_replicate hsl] at hns; cases hns
          · rw [hch_sc, hch_len]
            have hpSc_eq : sizeToClass (cnt * sizeClassStride sc + 12) = pSc := by rw [← hpreq.1, hpreq.2]
            dsimp only; rw [hpSc_eq]
            exact ⟨hsc_bounds.1, hsc_bounds.2.1, hsc_bounds.2.2.1, hpSc_props.1,
              hpSc_props.2.1, hpSc_props.2.2.1, hpSc_props.2.2.2⟩
    have hnc1 : NewSlotNewChild gid0 st' := by
      intro pg1 hpg1 hge k1 hk1 cgid r o heq
      rw [hgrps', List.mem_append] at hpg1
      rcases hpg1 with hs3 | hc
      · rcases List.mem_or_eq_of_mem_set hs3 with hin | heq_pg
        · exact hnc3 pg1 hin hge k1 hk1 cgid r o heq
        · subst pg1
          by_cases hkp : k1 = pIdx
          · subst hkp; rw [hpg'_sl] at heq; injection heq with hid_eq; rw [← hid_eq, ← hch_gid]; exact hch_ge
          · have hk1_orig : k1 < pg3.slots.length := by rwa [hpg'_len] at hk1
            have heq_orig : pg3.slots[k1]'hk1_orig = .nestedGroup cgid r o := by
              simp only [hpg_slots, List.getElem_set_ne (Ne.symm hkp)] at heq; exact heq
            exact hnc3 pg3 (List.getElem_mem hpPos) (hpg_gid ▸ hge) k1 hk1_orig cgid r o heq_orig
      · simp only [List.mem_singleton] at hc; subst pg1
        have hm := heq ▸ List.getElem_mem hk1; rw [hch_slots] at hm
        have := List.eq_of_mem_replicate hm; nomatch this
    let ct := childTag pg3 (tagOf3 pg3.groupId)
    let tagOf1 : Nat → Nat := fun id => if id = childG.groupId then ct else tagOf3 id
    have htag_st3 : ∀ g ∈ st3.groups, tagOf1 g.groupId = tagOf3 g.groupId := fun g hg => by
      have hne : g.groupId ≠ childG.groupId := fun he => hnd_split.2 (he ▸ List.mem_map_of_mem hg)
      dsimp only [tagOf1]; simp [hne]
    have htag_pg' : tagOf1 pg'.groupId = tagOf3 pg3.groupId := by
      rw [hpg_gid]; exact htag_st3 pg3 (List.getElem_mem hpPos)
    have hct_pg' : childTag pg' (tagOf1 pg'.groupId) = ct := by
      dsimp only [ct]; rw [htag_pg']; unfold childTag; rw [hpg_sc', hpg_mp, hpg'_len]
    have hct_lt7 : ct < 7 := childTag_lt_7 pg3 (tagOf3 pg3.groupId)
    have hct_psc : tagParentSc ct = pSc := by
      dsimp only [ct]; rw [tagParentSc_childTag (hpg_sc ▸ hpSc_props.1)]; exact hpg_sc
    have htag_ch_eq : tagOf1 childG.groupId = ct := by dsimp only [tagOf1]; simp
    have htwf1 : SlotTagWf gid0 tagOf1 st' := by
      refine ⟨fun g hg hge hmp0 => ?_, fun pg1 hpg1 hge cgid preq0 off0 hmem => ?_⟩
      · rw [hgrps', List.mem_append] at hg
        rcases hg with hs3 | hc
        · rcases List.mem_or_eq_of_mem_set hs3 with hin | heq_g
          · exact htwf3.1 g hin hge hmp0 |> fun h => by rwa [htag_st3 g hin]
          · subst g; rw [htag_pg', hpg_sc', hpg'_len]
            exact htwf3.1 pg3 (List.getElem_mem hpPos) (hpg_gid ▸ hge) (hpg_mp ▸ hmp0)
        · simp only [List.mem_singleton] at hc; subst g
          rw [htag_ch_eq, hch_sc, hch_len, hct_psc, hpreq.2, hpreq.1]; exact ⟨hct_lt7, rfl⟩
      · rw [hgrps', List.mem_append] at hpg1
        rcases hpg1 with hs3 | hc
        · rcases List.mem_or_eq_of_mem_set hs3 with hin | heq_pg
          · obtain ⟨k1, hk1, heq⟩ := List.getElem_of_mem hmem
            obtain ⟨cg3, hcg3, ec_id, _, _⟩ := hsnd3.2.1 pg1 hin k1 hk1 cgid preq0 off0 heq
            have htag_c : tagOf1 cgid = tagOf3 cgid := ec_id ▸ htag_st3 cg3 hcg3
            rw [htag_c, htag_st3 pg1 hin]
            exact htwf3.2 pg1 hin hge cgid preq0 off0 hmem
          · subst pg1; obtain ⟨k1, hk1, heq⟩ := List.getElem_of_mem hmem
            by_cases hkp : k1 = pIdx
            · subst hkp; rw [hpg'_sl] at heq; injection heq with hid_eq
              rw [← hid_eq, ← hch_gid, hct_pg', htag_ch_eq]
            · have hk1_orig : k1 < pg3.slots.length := by rwa [hpg'_len] at hk1
              have heq_orig : pg3.slots[k1]'hk1_orig = .nestedGroup cgid preq0 off0 := by
                simp only [hpg_slots, List.getElem_set_ne (Ne.symm hkp)] at heq; exact heq
              obtain ⟨cg3, hcg3, ec_id, _, _⟩ := hsnd3.2.1 pg3 (List.getElem_mem hpPos) k1 hk1_orig cgid preq0 off0 heq_orig
              have htag_c : tagOf1 cgid = tagOf3 cgid := ec_id ▸ htag_st3 cg3 hcg3
              rw [htag_c, hct_pg']
              exact htwf3.2 pg3 (List.getElem_mem hpPos) (hpg_gid ▸ hge)
                cgid preq0 off0 (heq_orig ▸ List.getElem_mem hk1_orig)
        · simp only [List.mem_singleton] at hc; subst pg1
          rw [hch_slots] at hmem; have := List.eq_of_mem_replicate hmem; nomatch this
    have hpg'_user : groupUserSlots pg' = groupUserSlots pg3 := by
      unfold groupUserSlots; rw [hpg_slots]
      rw [filter_set_false_eq isUserSlot pg3.slots hpIdx_lt (by rw [hpSlot_eq]; rfl) rfl]
    have hch_user0 : groupUserSlots childG = 0 := by
      unfold groupUserSlots; rw [hch_slots, (replicate_free_user_nested_zero cnt).1]
    have h63_eq : mmap63NewCount gid0 st' = mmap63NewCount gid0 st3 := by
      unfold mmap63NewCount; rw [hset_len _ (by simp [pg3, hpg_gid, hpg_sc'])]
      have hne : childG.sc ≠ MMAP_SC := by rw [hch_sc]; unfold MMAP_SC; omega
      simp [beq_false_of_ne hne]
    have hnr_ch : ∀ r, isNewRootAt gid0 r childG = false := fun r => by unfold isNewRootAt; simp [hch_mp]
    have hnr_pg : ∀ r, isNewRootAt gid0 r pg' = isNewRootAt gid0 r pg3 := fun r => by
      unfold isNewRootAt; dsimp only [pg3]; rw [hpg_gid, hpg_sc', hpg_mp]
    have hrp_eq3 : ∀ r, newRootPhysAt gid0 r st' = newRootPhysAt gid0 r st3 := fun r => by
      unfold newRootPhysAt; rw [hset_sum _ _ (hnr_pg r) hpg'_pb, hnr_ch r]; simp
    have hrc_eq3 : ∀ r, newRootCountAt gid0 r st' = newRootCountAt gid0 r st3 := fun r => by
      unfold newRootCountAt; rw [hset_len _ (hnr_pg r), hnr_ch r]; simp
    have hru_eq3 : ∀ r, newRootUserAt gid0 r st' = newRootUserAt gid0 r st3 := fun r => by
      unfold newRootUserAt; rw [hset_sum _ _ (hnr_pg r) hpg'_user, hnr_ch r]; simp
    have htag_lf : ∀ c t, st3.groups.filter (isNewLeafAt gid0 tagOf1 c t) =
        st3.groups.filter (isNewLeafAt gid0 tagOf3 c t) := fun c t =>
      List.filter_congr fun g hg => by unfold isNewLeafAt; rw [htag_st3 g hg]
    have htag_15f : ∀ t, st3.groups.filter (isNewNested15At gid0 tagOf1 t) =
        st3.groups.filter (isNewNested15At gid0 tagOf3 t) := fun t =>
      List.filter_congr fun g hg => by unfold isNewNested15At; rw [htag_st3 g hg]
    have hlu_eq3 : ∀ c t, newLeafUserAt gid0 tagOf1 c t st' = newLeafUserAt gid0 tagOf3 c t st3 := fun c t => by
      unfold newLeafUserAt
      rw [hset_sum _ _ (by unfold isNewLeafAt; dsimp only [pg3]; rw [hpg_gid, hpg_sc', hpg_mp]) hpg'_user, htag_lf c t]
      cases isNewLeafAt gid0 tagOf1 c t childG <;> simp [hch_user0]
    have h15u_eq3 : ∀ t, newNested15UserAt gid0 tagOf1 t st' = newNested15UserAt gid0 tagOf3 t st3 := fun t => by
      unfold newNested15UserAt
      rw [hset_sum _ _ (by unfold isNewNested15At; dsimp only [pg3]; rw [hpg_gid, hpg_sc', hpg_mp]) hpg'_user, htag_15f t]
      cases isNewNested15At gid0 tagOf1 t childG <;> simp [hch_user0]
    have h19u_eq3 : newNested19User gid0 st' = newNested19User gid0 st3 := by
      unfold newNested19User
      rw [hset_sum _ _ (by unfold isNewNested19; dsimp only [pg3]; rw [hpg_gid, hpg_sc', hpg_mp]) hpg'_user]
      cases isNewNested19 gid0 childG <;> simp [hch_user0]
    have hlc_step : ∀ c t, newLeafCountAt gid0 tagOf1 c t st' = newLeafCountAt gid0 tagOf3 c t st3 +
        (if isNewLeafAt gid0 tagOf1 c t childG then 1 else 0) := fun c t => by
      unfold newLeafCountAt
      rw [hset_len _ (by unfold isNewLeafAt; dsimp only [pg3]; rw [hpg_gid, hpg_sc', hpg_mp]), htag_lf c t]
    have h15c_step : ∀ t, newNested15CountAt gid0 tagOf1 t st' = newNested15CountAt gid0 tagOf3 t st3 +
        (if isNewNested15At gid0 tagOf1 t childG then 1 else 0) := fun t => by
      unfold newNested15CountAt
      rw [hset_len _ (by unfold isNewNested15At; dsimp only [pg3]; rw [hpg_gid, hpg_sc', hpg_mp]), htag_15f t]
    have h19c_step : newNested19Count gid0 st' = newNested19Count gid0 st3 +
        (if isNewNested19 gid0 childG then 1 else 0) := by
      unfold newNested19Count
      rw [hset_len _ (by unfold isNewNested19; dsimp only [pg3]; rw [hpg_gid, hpg_sc', hpg_mp])]
    have hcaps1 : DeserCapsOk gid0 tagOf1 ru cuL cu15 cu19 m63Paid st' := by
      refine ⟨h63_eq ▸ hcaps3.1, fun r hr => hru_eq3 r ▸ hcaps3.2.1 r hr,
        fun c hc t ht => ⟨hlu_eq3 c t ▸ (hcaps3.2.2.1 c hc t ht).1, ?_⟩,
        fun t ht => ⟨h15u_eq3 t ▸ (hcaps3.2.2.2.1 t ht).1, ?_⟩,
        h19u_eq3 ▸ hcaps3.2.2.2.2.1, ?_,
        fun r hr ho => by rw [hrp_eq3 r, hrc_eq3 r]; exact hcaps3.2.2.2.2.2.2.1 r hr ho,
        fun r hr => hrp_eq3 r ▸ hcaps3.2.2.2.2.2.2.2 r hr⟩
      · rw [hlc_step c t]
        by_cases hch_l : isNewLeafAt gid0 tagOf1 c t childG = true
        · simp only [hch_l, ↓reduceIte]
          unfold isNewLeafAt at hch_l; rw [htag_ch_eq, hch_sc] at hch_l
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hch_l
          obtain ⟨⟨⟨⟨⟨_, _⟩, hsc_eq⟩, h15_ne⟩, h19_ne⟩, hct_eq⟩ := hch_l
          subst c; subst t
          obtain ⟨hk_pos, _⟩ := hpSc_props.2.2.2 h15_ne h19_ne
          have hmed_f : isMedSc sc = false := by
            unfold isMedSc; simp [h15_ne, h19_ne, show sc ≠ 23 by omega]
          have hm := len_mul_le_sum (xs := st3.groups.filter (isNewLeafAt gid0 tagOf3 sc ct))
            (w := groupUserSlots) (minCntTo sc pSc) fun g3 hgf => by
              obtain ⟨hg3_in, hl3⟩ := List.mem_filter.mp hgf
              unfold isNewLeafAt at hl3; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl3
              obtain ⟨⟨⟨⟨⟨hg3_ge, hg3_mp0⟩, hg3_sc⟩, _⟩, _⟩, hg3_tag⟩ := hl3
              have hg3_wf := hwf3.2 g3 hg3_in hg3_ge (by rw [hg3_sc]; omega)
              have hn0 : groupNestedSlots g3 = 0 := no_nested_zero fun sl hsl hns => by
                have := hg3_wf.2.1 sl hsl hns; rw [hg3_sc, hmed_f] at this; cases this
              have hfr0 := hfree0_sc3 g3 hg3_in hg3_sc
              have hp := slot_len_partition g3.slots
              have hlen_u : g3.slots.length = groupUserSlots g3 := by
                unfold groupFreeSlots groupUserSlots groupNestedSlots at *; omega
              have hpsc_g3 := (htwf3.1 g3 hg3_in hg3_ge hg3_mp0).2
              rw [hg3_tag, hct_psc, hg3_sc] at hpsc_g3
              have hmin_le := ((hg3_wf.2.2.1 hg3_mp0).2.2.2.2.2.2 (hg3_sc ▸ h15_ne) (hg3_sc ▸ h19_ne)).2
              rw [hg3_sc, ← hpsc_g3, hlen_u] at hmin_le; exact hmin_le
          have hd := div_of_mul_le hk_pos (Nat.le_trans hm (hcaps3.2.2.1 sc hc ct ht).1)
          unfold maxLeafCount; rw [hct_psc]; simp only [Nat.ne_of_gt hk_pos, ↓reduceIte]
          unfold newLeafCountAt; omega
        · simp only [hch_l, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact (hcaps3.2.2.1 c hc t ht).2
      · rw [h15c_step t]
        by_cases hch_15 : isNewNested15At gid0 tagOf1 t childG = true
        · simp only [hch_15, ↓reduceIte]
          unfold isNewNested15At at hch_15; rw [htag_ch_eq, hch_sc] at hch_15
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hch_15
          rcases hch_15 with ⟨⟨_, hsc15⟩, hct_eq⟩; subst hsc15; subst t
          have hns_le := nested15_slots_le hsnd3 hwf3 hnc3 htwf3 hcaps3 ht
          unfold newNested15UserAt at hns_le
          rcases hpSc_props.2.1 rfl with ⟨_, hp19⟩ | ⟨_, hp23⟩
          · have hct45 : ct = 4 ∨ ct = 5 := by
              dsimp only [ct, pg3]; unfold childTag; rw [hpg_sc, hp19]
              simp only [Nat.reduceEqDiff, ↓reduceIte]; split <;> simp
            have hm := len_mul_le_sum (xs := st3.groups.filter (isNewNested15At gid0 tagOf3 ct))
              (w := fun g => groupUserSlots g + groupNestedSlots g) 2 fun g3 hgf => by
                obtain ⟨hg3_in, hn3⟩ := List.mem_filter.mp hgf
                unfold isNewNested15At at hn3; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn3
                have hpsc_g3 := (htwf3.1 g3 hg3_in hn3.1.1.1 hn3.1.1.2).2
                rw [hn3.2, hct_psc, hp19] at hpsc_g3
                have hg3_15 := ((hwf3.2 g3 hg3_in hn3.1.1.1 (by rw [hn3.1.2]; omega)).2.2.1 hn3.1.1.2).2.2.2.2.1 hn3.1.2
                have hl2 : g3.slots.length = 2 := by
                  rcases hg3_15 with ⟨hl, _⟩ | ⟨_, h23⟩
                  · exact hl
                  · rw [← hpsc_g3] at h23; omega
                have hfr0 := hfree0_sc3 g3 hg3_in hn3.1.2
                have hp := slot_len_partition g3.slots
                unfold groupFreeSlots groupUserSlots groupNestedSlots at *; omega
            rw [map_add_sum] at hm
            rcases hct45 with h4 | h5
            · rw [h4] at hm hns_le ⊢; simp only [↓reduceIte] at hns_le
              have hd := div_of_mul_le (by decide : 0 < 2) (Nat.le_trans hm hns_le)
              unfold maxN15At newNested15CountAt; simp only [↓reduceIte]; omega
            · rw [h5] at hm hns_le ⊢; simp only [↓reduceIte, Nat.reduceEqDiff] at hns_le
              have hd := div_of_mul_le (by decide : 0 < 2) (Nat.le_trans hm hns_le)
              unfold maxN15At newNested15CountAt; simp only [↓reduceIte, Nat.reduceEqDiff]; omega
          · have hct6 : ct = 6 := by
              dsimp only [ct, pg3]; unfold childTag; rw [hpg_sc, hp23]; simp
            have hm := len_mul_le_sum (xs := st3.groups.filter (isNewNested15At gid0 tagOf3 ct))
              (w := fun g => groupUserSlots g + groupNestedSlots g) 4 fun g3 hgf => by
                obtain ⟨hg3_in, hn3⟩ := List.mem_filter.mp hgf
                unfold isNewNested15At at hn3; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn3
                have hpsc_g3 := (htwf3.1 g3 hg3_in hn3.1.1.1 hn3.1.1.2).2
                rw [hn3.2, hct_psc, hp23] at hpsc_g3
                have hg3_15 := ((hwf3.2 g3 hg3_in hn3.1.1.1 (by rw [hn3.1.2]; omega)).2.2.1 hn3.1.1.2).2.2.2.2.1 hn3.1.2
                have hl4 : g3.slots.length = 4 := by
                  rcases hg3_15 with ⟨_, h19⟩ | ⟨hl, _⟩
                  · rw [← hpsc_g3] at h19; omega
                  · exact hl
                have hfr0 := hfree0_sc3 g3 hg3_in hn3.1.2
                have hp := slot_len_partition g3.slots
                unfold groupFreeSlots groupUserSlots groupNestedSlots at *; omega
            rw [map_add_sum, hct6] at hm; rw [hct6] at hns_le ⊢
            simp only [↓reduceIte, Nat.reduceEqDiff] at hns_le
            have hd := div_of_mul_le (by decide : 0 < 4) (Nat.le_trans hm hns_le)
            unfold maxN15At newNested15CountAt; simp only [↓reduceIte, Nat.reduceEqDiff]; omega
        · simp only [hch_15, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact (hcaps3.2.2.2.1 t ht).2
      · rw [h19c_step]
        by_cases hch_19 : isNewNested19 gid0 childG = true
        · simp only [hch_19, ↓reduceIte]
          unfold isNewNested19 at hch_19; rw [hch_sc] at hch_19
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hch_19
          have hsc19 := hch_19.2; subst hsc19
          have hns_le := nested19_slots_le hsnd3 hnc3 htwf3 hcaps3
          unfold newNested19User at hns_le
          have hm := len_mul_le_sum (xs := st3.groups.filter (isNewNested19 gid0))
            (w := fun g => groupUserSlots g + groupNestedSlots g) 2 fun g3 hgf => by
              obtain ⟨hg3_in, hn3⟩ := List.mem_filter.mp hgf
              unfold isNewNested19 at hn3; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn3
              have hl2 := (((hwf3.2 g3 hg3_in hn3.1.1 (by rw [hn3.2]; omega)).2.2.1 hn3.1.2).2.2.2.2.2.1 hn3.2).1
              have hfr0 := hfree0_sc3 g3 hg3_in hn3.2
              have hp := slot_len_partition g3.slots
              unfold groupFreeSlots groupUserSlots groupNestedSlots at *; omega
          rw [map_add_sum] at hm
          have hd := div_of_mul_le (by decide : 0 < 2) (Nat.le_trans hm hns_le)
          unfold maxN19 newNested19Count; omega
        · simp only [hch_19, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hcaps3.2.2.2.2.2.1
    have hpb3' : (st'.groups.map GroupDesc.physBytes).sum = (st3.groups.map GroupDesc.physBytes).sum := by
      rw [hgrps', List.map_append, List.sum_append]
      have hms := map_sum_set_eq st3.groups hpPos pg' GroupDesc.physBytes
      have hch_pb : childG.physBytes = 0 := by unfold GroupDesc.physBytes; rw [hch_mp]
      simp only [List.map_singleton, List.sum_singleton, hch_pb, Nat.add_zero]
      dsimp only [pg3] at hpg'_pb; omega
    have hmc3' : mappedGroupCount st' = mappedGroupCount st3 := by
      unfold mappedGroupCount; rw [hset_len _ (by simp [pg3, hpg_mp])]; simp [hch_mp]
    have hmp_eq3 : newMedPhysSum gid0 st' = newMedPhysSum gid0 st3 := by
      unfold newMedPhysSum; rw [hrp_eq3 15, hrp_eq3 19, hrp_eq3 23]
    have hop_eq3 : newOtherPhysSum gid0 st' = newOtherPhysSum gid0 st3 :=
      sumBelow_congr 48 fun r _ => by split <;> simp [hrp_eq3 r]
    have hmcs_eq3 : newMedCountSum gid0 st' = newMedCountSum gid0 st3 := by
      unfold newMedCountSum; rw [hrc_eq3 15, hrc_eq3 19, hrc_eq3 23]
    have hocs_eq3 : newOtherCountSum gid0 st' = newOtherCountSum gid0 st3 :=
      sumBelow_congr 48 fun r _ => by split <;> simp [hrc_eq3 r]
    exact ⟨hmeta1.1, hold1, hmeta1.2.1, hwf1, hnc1, ⟨tagOf1, htwf1, hcaps1⟩, hmeta1.2.2,
      by omega, by omega, hlow1⟩

/-- Unified `0-sorry` conservation across `AllocSlotStepTrace sc req st0 st1` for all `sc < 48`. -/
theorem allocSlotStepTrace_deser_step (gid0 ma0 m0 : Nat)
    {tagOf0 : Nat → Nat} {ru : Nat → Nat} {cuL : Nat → Nat → Nat} {cu15 : Nat → Nat} {cu19 m63Paid : Nat}
    {sc req : Nat} {st0 st1 : MallocngState}
    (hsc48 : sc < 48) (htr : AllocSlotStepTrace sc req st0 st1)
    (hz0 : ZeroMaskNoFree st0)
    (hma0 : ma0 ≤ st0.metaAreas.length)
    (hm0 : (st0.groups.filter (fun g => decide (g.groupId < gid0))).length ≤ m0)
    (hmb0 : st0.groups.length + freeMetaSupply st0 = m0 + 101 * (st0.metaAreas.length - ma0))
    (hwf0 : NewGroupWf gid0 st0) (hnc0 : NewSlotNewChild gid0 st0) (him0 : InitMap0HasParent st0)
    (htwf0 : SlotTagWf gid0 tagOf0 st0)
    (hcaps0 : DeserCapsOk gid0 tagOf0 ru cuL cu15 cu19 m63Paid st0)
    (hmc0 : 101 * ((st0.metaAreas.length - ma0) - 1) ≤ maxNewGroups ru cuL cu15 cu19 m63Paid + 6)
    (hsnd1 : SlotChildSound st1)
    (hnew_gid : ∀ g1 ∈ st1.groups,
      (∀ g0 ∈ st0.groups, g1.groupId ≠ g0.groupId ∨ g1.mapPages ≠ g0.mapPages) →
      gid0 ≤ g1.groupId) :
    ma0 ≤ st1.metaAreas.length ∧
    (st1.groups.filter (fun g => decide (g.groupId < gid0))).length ≤ m0 ∧
    st1.groups.length + freeMetaSupply st1 = m0 + 101 * (st1.metaAreas.length - ma0) ∧
    NewGroupWf gid0 st1 ∧
    NewSlotNewChild gid0 st1 ∧
    (∃ tagOf1 : Nat → Nat,
      SlotTagWf gid0 tagOf1 st1 ∧
      DeserCapsOk gid0 tagOf1 ru cuL cu15 cu19 m63Paid st1) ∧
    101 * ((st1.metaAreas.length - ma0) - 1) ≤ maxNewGroups ru cuL cu15 cu19 m63Paid + 6 ∧
    (st1.groups.map GroupDesc.physBytes).sum + (newMedPhysSum gid0 st0 + newOtherPhysSum gid0 st0) =
      (st0.groups.map GroupDesc.physBytes).sum + (newMedPhysSum gid0 st1 + newOtherPhysSum gid0 st1) ∧
    mappedGroupCount st1 + (newMedCountSum gid0 st0 + newOtherCountSum gid0 st0) =
      mappedGroupCount st0 + (newMedCountSum gid0 st1 + newOtherCountSum gid0 st1) := by
  have hd6 : 0 + allocSlotMaxDepth sc ≤ 6 := by simpa using allocSlotMaxDepth_le_6 sc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ :=
    allocSlotStepTrace_deser_aux gid0 ma0 m0 htr 0 tagOf0 hsc48 hd6 hz0 hma0 hm0
      (by simpa using hmb0) hwf0 hnc0 him0 htwf0 hcaps0 hmc0 hsnd1 hnew_gid
  exact ⟨h1, h2, by simpa using h3, h4, h5, h6, h7, h8, h9⟩

end LibsignalBinary.Proofs.Protocol.PoolAlloc5d1
