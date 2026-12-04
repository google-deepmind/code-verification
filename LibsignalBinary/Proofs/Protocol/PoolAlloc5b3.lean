/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc1
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a

/-!
# Pure `DeserPoolPred` `rootMmap` Conservation (`Protocol.PoolAlloc5b3`)

Part of [LibsignalBinary](../../../README.md).

Proves `deser_rootMmap_step` across `AllocSlotStepTrace.rootMmap` for `DeserPoolPred`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5b3

open VerifiedLibraries.Mallocng.Pure (MallocngState GroupDesc SlotStatus MMAP_SC sizeClassStride
  GroupsSlotRel exactSmallCntIdx_lt_3 exactAllocSlotCnt isGuardedCntOverride
  isGuardedCntOverride_iff mappedGroupCount)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (groupFreeSlots)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a (ZeroMaskNoFree medIterCnt
  exactAllocSlotCnt_eq_medIterCnt large_root_pgLen_fin proc_pageAlignUp_eq)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a (isMedSc isMedSc_iff medSlotWeight
  maxMedSlab isNewRootAt newRootPhysAt)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (isOtherRootSc isNestedSlot
  groupUserSlots groupNestedSlots slot_len_partition
  otherSlotPhys otherSlotS6400 maxOtherSlabPhys maxOtherSlabS6400
  sumBelow_congr sumBelow_bump isNewLeafAt isNewNested15At isNewNested19
  newRootCountAt newRootUserAt newLeafUserAt newLeafCountAt newNested15UserAt
  newNested15CountAt newNested19User newNested19Count newOtherPhysSum newOtherCountSum
  newMedPhysSum newMedCountSum mmap63NewCount NewGroupWf SlotTagWf
  maxOtherRootCount maxMedRootSlots DeserCapsOk)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b1 (SlotChildSound NewSlotNewChild
  medRoot_user_add_nested_le)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b2 (stride_le_2032_of_med med_root_exact_fin
  small_root_789_fin stride_lt48_fin other_root_slab_props replicate_free_user_nested_zero
  groupsSlotRel_filter_eq groupsSlotRel_deser_pres)

export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (groupFreeSlots_zero_of_classFreeSlots_zero filter_singleton no_nested_zero
   sum_bound_of_pointwise len_mul_le_sum)
export LibsignalBinary.Proofs.Common.PoolPotentialCore (div_of_mul_le)

set_option maxHeartbeats 400000 in
theorem deser_rootMmap_step {gid0 sc req cnt' pgLen : Nat}
    {tagOf : Nat → Nat} {ru : Nat → Nat} {cuL : Nat → Nat → Nat} {cu15 : Nat → Nat} {cu19 m63Paid : Nat}
    {st st' : MallocngState} {prevGroups : List GroupDesc} {newG : GroupDesc}
    (hsc : 7 ≤ sc ∧ sc < 48) (hreq_sc : req + 4 ≤ sizeClassStride sc)
    (hcnt' : 1 ≤ cnt' ∧ cnt' ≤ 32)
    (hmp : 0 < newG.mapPages ∧ newG.physBytes = pgLen)
    (hng : newG.sc = sc ∧ newG.lastIdx = cnt' - 1 ∧ newG.slots = List.replicate cnt' (SlotStatus.free none))
    (hprev : GroupsSlotRel st.groups prevGroups) (hgrps' : st'.groups = prevGroups ++ [newG])
    (hfull : ∀ g0 ∈ st.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32)
    (hgt2048 : 2048 < exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat * sizeClassStride sc + 16)
    (hchoice :
      (isGuardedCntOverride sc (exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat) cnt' = true ∧
        pgLen = Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16)) ∨
      (cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
        (pgLen < sizeClassStride sc + 16 ∨ (sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))))
    (hz0 : ZeroMaskNoFree st) (hwf0 : NewGroupWf gid0 st) (hnc0 : NewSlotNewChild gid0 st)
    (htwf0 : SlotTagWf gid0 tagOf st) (hcaps0 : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st)
    (hsnd1 : SlotChildSound st') (hgid_ng : gid0 ≤ newG.groupId) :
    (st'.groups.filter (fun g => decide (g.groupId < gid0))).length =
      (st.groups.filter (fun g => decide (g.groupId < gid0))).length ∧
    SlotChildSound st ∧ NewGroupWf gid0 st' ∧ NewSlotNewChild gid0 st' ∧ SlotTagWf gid0 tagOf st' ∧
    DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st' ∧
    (st'.groups.map GroupDesc.physBytes).sum + (newMedPhysSum gid0 st + newOtherPhysSum gid0 st) =
      (st.groups.map GroupDesc.physBytes).sum + (newMedPhysSum gid0 st' + newOtherPhysSum gid0 st') ∧
    mappedGroupCount st' + (newMedCountSum gid0 st + newOtherCountSum gid0 st) =
      mappedGroupCount st + (newMedCountSum gid0 st' + newOtherCountSum gid0 st') := by
  let stPrev : MallocngState := { st' with groups := prevGroups }
  obtain ⟨hold_p, hpb_p, _, _, _, _, _, hwf_p, hnc_p, _, hsnd_back, htwf_p, _⟩ :=
    groupsSlotRel_deser_pres (tagOf := tagOf) (ru := ru) (cuL := cuL) (cu15 := cu15)
      (cu19 := cu19) (m63Paid := m63Paid) (gid0 := gid0) (s0 := st) (s1 := stPrev) hprev
  have hsnd0 : SlotChildSound st := hsnd_back ⟨by have h1 := hsnd1.1; rw [hgrps', List.map_append, List.nodup_append] at h1; exact h1.1,
    fun pg hpg k hk cgid r o heq => by
      obtain ⟨cg, hcg, eid, esc, emp0⟩ := hsnd1.2.1 pg (by rw [hgrps']; exact List.mem_append_left _ hpg) k hk cgid r o heq
      rw [hgrps', List.mem_append] at hcg; rcases hcg with hp | hn
      · exact ⟨cg, hp, eid, esc, emp0⟩
      · simp only [List.mem_singleton] at hn; subst cg; exact absurd emp0 (Nat.ne_of_gt hmp.1),
    fun p1 hp1 p2 hp2 k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2 =>
      hsnd1.2.2 p1 (by rw [hgrps']; exact List.mem_append_left _ hp1)
        p2 (by rw [hgrps']; exact List.mem_append_left _ hp2) k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2⟩
  have hold1 : (st'.groups.filter (fun g => decide (g.groupId < gid0))).length =
      (st.groups.filter (fun g => decide (g.groupId < gid0))).length := by
    rw [hgrps', List.filter_append, filter_singleton, List.length_append]
    change (stPrev.groups.filter _).length + _ = _; rw [hold_p]; simp [show ¬ newG.groupId < gid0 by omega]
  have hnc1 : NewSlotNewChild gid0 st' := fun pg hpg hge k hk cgid r o heq => by
    rw [hgrps', List.mem_append] at hpg; rcases hpg with hp | hn
    · exact (hnc_p hnc0) pg hp hge k hk cgid r o heq
    · simp only [List.mem_singleton] at hn; subst pg
      have hm := heq ▸ List.getElem_mem hk; rw [hng.2.2] at hm; exact absurd (List.eq_of_mem_replicate hm) (by intro h; cases h)
  have htwf1 : SlotTagWf gid0 tagOf st' := by
    have hp := htwf_p htwf0
    refine ⟨fun g hg hge hmp0 => ?_, fun pg hpg hge cgid preq off hmem => ?_⟩
    · rw [hgrps', List.mem_append] at hg; rcases hg with h | hn
      · exact hp.1 g h hge hmp0
      · simp only [List.mem_singleton] at hn; subst g; exact absurd hmp0 (Nat.ne_of_gt hmp.1)
    · rw [hgrps', List.mem_append] at hpg; rcases hpg with h | hn
      · exact hp.2 pg h hge cgid preq off hmem
      · simp only [List.mem_singleton] at hn; subst pg; rw [hng.2.2] at hmem; cases List.eq_of_mem_replicate hmem
  have hng_user0 : groupUserSlots newG = 0 := by unfold groupUserSlots; rw [hng.2.2, (replicate_free_user_nested_zero cnt').1]
  have h63_eq : mmap63NewCount gid0 st' = mmap63NewCount gid0 st := by
    have h0 := (groupsSlotRel_filter_eq hprev (fun g => decide (gid0 ≤ g.groupId) && (g.sc == MMAP_SC)) (fun _ => 0)
      fun _ _ e1 e2 _ _ => ⟨by simp [e1, e2], rfl⟩).2
    unfold mmap63NewCount; rw [hgrps', List.filter_append, filter_singleton, List.length_append, h0]
    simp [beq_false_of_ne (show newG.sc ≠ MMAP_SC by rw [hng.1]; unfold MMAP_SC; omega)]
  have hru_eq : ∀ r, newRootUserAt gid0 r st' = newRootUserAt gid0 r st := fun r => by
    have h0 := (groupsSlotRel_filter_eq hprev (isNewRootAt gid0 r) groupUserSlots fun _ _ e1 e2 e3 e4 =>
      ⟨by unfold isNewRootAt; rw [e1, e2, e3], by unfold groupUserSlots; rw [e4]⟩).1
    unfold newRootUserAt; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append, h0]
    cases isNewRootAt gid0 r newG <;> simp [hng_user0]
  have hlu_eq : ∀ c t, newLeafUserAt gid0 tagOf c t st' = newLeafUserAt gid0 tagOf c t st ∧
      newLeafCountAt gid0 tagOf c t st' = newLeafCountAt gid0 tagOf c t st := fun c t => by
    have hp := groupsSlotRel_filter_eq hprev (isNewLeafAt gid0 tagOf c t) groupUserSlots
      fun _ _ e1 e2 e3 e4 => ⟨by unfold isNewLeafAt; rw [e1, e2, e3], by unfold groupUserSlots; rw [e4]⟩
    have hnf : isNewLeafAt gid0 tagOf c t newG = false := by unfold isNewLeafAt; simp [Nat.ne_of_gt hmp.1]
    unfold newLeafUserAt newLeafCountAt; rw [hgrps', List.filter_append, filter_singleton, hnf]; simp [hp.1, hp.2]
  have h15_eq : ∀ t, newNested15UserAt gid0 tagOf t st' = newNested15UserAt gid0 tagOf t st ∧
      newNested15CountAt gid0 tagOf t st' = newNested15CountAt gid0 tagOf t st := fun t => by
    have hp := groupsSlotRel_filter_eq hprev (isNewNested15At gid0 tagOf t) groupUserSlots
      fun _ _ e1 e2 e3 e4 => ⟨by unfold isNewNested15At; rw [e1, e2, e3], by unfold groupUserSlots; rw [e4]⟩
    have hnf : isNewNested15At gid0 tagOf t newG = false := by unfold isNewNested15At; simp [Nat.ne_of_gt hmp.1]
    unfold newNested15UserAt newNested15CountAt; rw [hgrps', List.filter_append, filter_singleton, hnf]; simp [hp.1, hp.2]
  have h19_eq : newNested19User gid0 st' = newNested19User gid0 st ∧
      newNested19Count gid0 st' = newNested19Count gid0 st := by
    have hp := groupsSlotRel_filter_eq hprev (isNewNested19 gid0) groupUserSlots
      fun _ _ e1 e2 e3 e4 => ⟨by unfold isNewNested19; rw [e1, e2, e3], by unfold groupUserSlots; rw [e4]⟩
    have hnf : isNewNested19 gid0 newG = false := by unfold isNewNested19; simp [Nat.ne_of_gt hmp.1]
    unfold newNested19User newNested19Count; rw [hgrps', List.filter_append, filter_singleton, hnf]; simp [hp.1, hp.2]
  have hrp_step : ∀ r, newRootPhysAt gid0 r st' = newRootPhysAt gid0 r st + (if r = sc then pgLen else 0) := fun r => by
    have h0 := (groupsSlotRel_filter_eq hprev (isNewRootAt gid0 r) GroupDesc.physBytes
      fun _ _ e1 e2 e3 _ => ⟨by unfold isNewRootAt; rw [e1, e2, e3], by unfold GroupDesc.physBytes; rw [e3]⟩).1
    unfold newRootPhysAt; rw [hgrps', List.filter_append, filter_singleton, List.map_append, List.sum_append, h0]
    by_cases hr : r = sc
    · subst hr; simp [show isNewRootAt gid0 r newG = true by unfold isNewRootAt; simp [hmp.1, hgid_ng, hng.1], hmp.2]
    · simp [hr, show isNewRootAt gid0 r newG = false by unfold isNewRootAt; simp [hng.1, Ne.symm hr]]
  have hrc_step : ∀ r, newRootCountAt gid0 r st' = newRootCountAt gid0 r st + (if r = sc then 1 else 0) := fun r => by
    have h0 := (groupsSlotRel_filter_eq hprev (isNewRootAt gid0 r) (fun _ => 0)
      fun _ _ e1 e2 e3 _ => ⟨by unfold isNewRootAt; rw [e1, e2, e3], rfl⟩).2
    unfold newRootCountAt; rw [hgrps', List.filter_append, filter_singleton, List.length_append, h0]
    by_cases hr : r = sc
    · subst hr; simp [show isNewRootAt gid0 r newG = true by unfold isNewRootAt; simp [hmp.1, hgid_ng, hng.1]]
    · simp [hr, show isNewRootAt gid0 r newG = false by unfold isNewRootAt; simp [hng.1, Ne.symm hr]]
  have hpb1 : (st'.groups.map GroupDesc.physBytes).sum = (st.groups.map GroupDesc.physBytes).sum + pgLen := by
    rw [hgrps', List.map_append, List.sum_append]; change (stPrev.groups.map _).sum + _ = _; rw [hpb_p]; simp [hmp.2]
  have hmc1 : mappedGroupCount st' = mappedGroupCount st + 1 := by
    have h0 := (groupsSlotRel_filter_eq hprev (fun g => decide (0 < g.mapPages)) (fun _ => 0) fun _ _ _ _ e3 _ => ⟨by simp [e3], rfl⟩).2
    unfold mappedGroupCount; rw [hgrps', List.filter_append, filter_singleton, List.length_append, h0]; simp [hmp.1]
  have hfree0_sc : ∀ g ∈ st.groups, g.sc = sc → groupFreeSlots g = 0 := fun g hg hsc_g =>
    groupFreeSlots_zero_of_classFreeSlots_zero (hz0 sc hsc.2 hfull) hg hsc_g
  have hng_len : newG.slots.length = cnt' := by rw [hng.2.2, List.length_replicate]
  have hng_no_nest : ∀ sl ∈ newG.slots, isNestedSlot sl = true → isMedSc newG.sc = true := fun sl hsl hns => by
    rw [hng.2.2] at hsl; rw [List.eq_of_mem_replicate hsl] at hns; cases hns
  by_cases hmed : isMedSc sc = true
  · have hstr2032 := stride_le_2032_of_med hmed
    have hov : isGuardedCntOverride sc (exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat) cnt' = true ∧
        pgLen = Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16) := by
      rcases hchoice with hg | ⟨_, hpg_eq, hsub⟩
      · exact hg
      · exfalso; have h4k : Arm64.Process.pageAlignUp (req + 20) = 4096 := by simp only [proc_pageAlignUp_eq]; omega
        rcases hsub with _ | ⟨_, _⟩ <;> rw [hpg_eq, h4k] at * <;> omega
    have hsc_cases := (isMedSc_iff sc).mp hmed
    have hmod3 : sc % 4 = 3 := by rcases hsc_cases with h | h | h <;> rw [h]
    have hcnt'_eq : cnt' = exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat := by
      have h1 := hov.1; unfold isGuardedCntOverride at h1; rw [hmod3] at h1; simpa using h1
    rw [← hcnt'_eq] at hgt2048
    obtain ⟨k, hk5, hk_med⟩ := exactAllocSlotCnt_eq_medIterCnt (sc := sc) (inUse := (st.usageByClass.getD sc 0#64).toNat) (by omega)
    have hcnt'_med : cnt' = medIterCnt sc k := hcnt'_eq.trans hk_med
    have hsc_mem : sc ∈ ([15, 19, 23] : List Nat) := by rcases hsc_cases with h | h | h <;> rw [h] <;> simp
    have hpg_props : pgLen = medSlotWeight sc * cnt' ∧ pgLen ≤ maxMedSlab sc ∧ 4096 ≤ pgLen := by
      rw [hov.2]; rw [hcnt'_med] at hgt2048 ⊢; exact med_root_exact_fin ⟨k, by omega⟩ sc hsc_mem hgt2048
    have hwf1 : NewGroupWf gid0 st' := by
      have hp := hwf_p hwf0
      refine ⟨fun g hg => ?_, fun g hg hge h48 => ?_⟩
      · rw [hgrps', List.mem_append] at hg
        rcases hg with h | hn
        · exact hp.1 g h
        · simp only [List.mem_singleton] at hn; subst g; exact Or.inl (hng.1 ▸ hsc.2)
      rw [hgrps', List.mem_append] at hg; rcases hg with h | hn
      · exact hp.2 g h hge h48
      · simp only [List.mem_singleton] at hn; subst g
        refine ⟨by rw [hng_len]; exact hcnt'.1, hng_no_nest, fun hmp0 => absurd hmp0 (Nat.ne_of_gt hmp.1),
          fun _ => ⟨hng.1 ▸ hsc.1, fun _ => by rw [hmp.2, hng.1, hng_len]; exact hpg_props,
            fun ho => by unfold isOtherRootSc at ho; simp [hng.1, hmed] at ho⟩⟩
    have hphys_st0 : newRootPhysAt gid0 sc st ≤ medSlotWeight sc * maxMedRootSlots ru cuL cu15 cu19 sc := by
      have hpt : newRootPhysAt gid0 sc st ≤ medSlotWeight sc * ((st.groups.filter (isNewRootAt gid0 sc)).map
          (fun g => groupUserSlots g + groupNestedSlots g)).sum :=
        sum_bound_of_pointwise (medSlotWeight sc) fun g hgf => by
          obtain ⟨hg_in, hrt⟩ := List.mem_filter.mp hgf
          unfold isNewRootAt at hrt; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrt
          have heq_pb := (((hwf0.2 g hg_in hrt.1.2 (hrt.2 ▸ hsc.2)).2.2.2 hrt.1.1).2.1 (hrt.2 ▸ hmed)).1
          have hpart := slot_len_partition g.slots; have hfr0 := hfree0_sc g hg_in hrt.2
          have hlen_eq : g.slots.length = groupUserSlots g + groupNestedSlots g := by
            unfold groupFreeSlots groupUserSlots groupNestedSlots at *; omega
          rw [hrt.2, hlen_eq] at heq_pb; omega
      have hsp : ∀ gs : List GroupDesc, (gs.map (fun g => groupUserSlots g + groupNestedSlots g)).sum =
          (gs.map groupUserSlots).sum + (gs.map groupNestedSlots).sum := fun gs => by
        induction gs with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      rw [hsp] at hpt
      exact Nat.le_trans hpt (Nat.mul_le_mul_left _ (medRoot_user_add_nested_le hsnd0 hwf0 hnc0 htwf0 hcaps0 hmed))
    have hcaps1 : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st' :=
      ⟨h63_eq ▸ hcaps0.1, fun r hr => hru_eq r ▸ hcaps0.2.1 r hr,
        fun c hc t ht => by rw [(hlu_eq c t).1, (hlu_eq c t).2]; exact hcaps0.2.2.1 c hc t ht,
        fun t ht => by rw [(h15_eq t).1, (h15_eq t).2]; exact hcaps0.2.2.2.1 t ht,
        h19_eq.1 ▸ hcaps0.2.2.2.2.1, h19_eq.2 ▸ hcaps0.2.2.2.2.2.1,
        fun r hr ho => by
          have hne : r ≠ sc := fun he => by subst he; unfold isOtherRootSc at ho; simp [hmed] at ho
          rw [hrp_step r, hrc_step r]; simp only [hne, ↓reduceIte, Nat.add_zero]; exact hcaps0.2.2.2.2.2.2.1 r hr ho,
        fun r hr => by
          rw [hrp_step r]; by_cases hr_eq : r = sc
          · subst hr_eq; simp only [↓reduceIte]; omega
          · simp only [hr_eq, ↓reduceIte, Nat.add_zero]; exact hcaps0.2.2.2.2.2.2.2 r hr⟩
    have hmp1 : newMedPhysSum gid0 st' = newMedPhysSum gid0 st + pgLen := by
      unfold newMedPhysSum; rw [hrp_step 15, hrp_step 19, hrp_step 23]; rcases hsc_cases with h | h | h <;> rw [h] <;> simp <;> omega
    have hop1 : newOtherPhysSum gid0 st' = newOtherPhysSum gid0 st := sumBelow_congr 48 fun r _ => by
      split
      · rename_i ho; rw [hrp_step r]; simp [show r ≠ sc from fun he => by subst he; unfold isOtherRootSc at ho; simp [hmed] at ho]
      · rfl
    have hmcs1 : newMedCountSum gid0 st' = newMedCountSum gid0 st + 1 := by
      unfold newMedCountSum; rw [hrc_step 15, hrc_step 19, hrc_step 23]; rcases hsc_cases with h | h | h <;> rw [h] <;> simp <;> omega
    have hocs1 : newOtherCountSum gid0 st' = newOtherCountSum gid0 st := sumBelow_congr 48 fun r _ => by
      split
      · rename_i ho; rw [hrc_step r]; simp [show r ≠ sc from fun he => by subst he; unfold isOtherRootSc at ho; simp [hmed] at ho]
      · rfl
    exact ⟨hold1, hsnd0, hwf1, hnc1, htwf1, hcaps1, by omega, by omega⟩
  · have hmed_f : isMedSc sc = false := Bool.eq_false_iff.mpr hmed
    have ho_sc : isOtherRootSc sc = true := by unfold isOtherRootSc; rw [decide_eq_true hsc.2, hmed_f]; rfl
    have hng_oth : pgLen ≤ maxOtherSlabPhys sc ∧ 4096 ≤ pgLen ∧
        pgLen ≤ otherSlotPhys sc * cnt' ∧ 12800 ≤ otherSlotS6400 sc * cnt' ∧
        (sc = 7 → 31 ≤ cnt') ∧ (sc = 8 → 28 ≤ cnt') ∧ (sc = 9 → 24 ≤ cnt') := by
      by_cases hle9 : sc ≤ 9
      · have hstr160 : sizeClassStride sc ≤ 160 := by rcases (by omega : sc = 7 ∨ sc = 8 ∨ sc = 9) with rfl | rfl | rfl <;> decide
        have hov : isGuardedCntOverride sc (exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat) cnt' = true ∧
            pgLen = Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16) := by
          rcases hchoice with hg | ⟨_, hpg_eq, hsub⟩
          · exact hg
          · exfalso; have h4k : Arm64.Process.pageAlignUp (req + 20) = 4096 := by simp only [proc_pageAlignUp_eq]; omega
            rcases hsub with _ | ⟨_, _⟩ <;> rw [hpg_eq, h4k] at * <;> omega
        have sf := small_root_789_fin
        rcases (by omega : sc = 7 ∨ sc = 8 ∨ sc = 9) with rfl | rfl | rfl
        · have hj := exactSmallCntIdx_lt_3 7 (st.usageByClass.getD 7 0#64).toNat
          have hce : exactAllocSlotCnt 7 (st.usageByClass.getD 7 0#64).toNat = 31 := by
            unfold exactAllocSlotCnt at hgt2048 ⊢; simp at hgt2048 ⊢; exact sf.1 ⟨_, hj⟩ hgt2048
          rw [hce] at hov; have hc31 : cnt' = 31 := sf.2.2.2.1 ⟨cnt', by omega⟩ hov.1
          subst hc31; rw [hov.2, sf.2.2.2.2.2.2.1]; decide
        · have hj := exactSmallCntIdx_lt_3 8 (st.usageByClass.getD 8 0#64).toNat
          have hce : exactAllocSlotCnt 8 (st.usageByClass.getD 8 0#64).toNat = 28 := by
            unfold exactAllocSlotCnt at hgt2048 ⊢; simp at hgt2048 ⊢; exact sf.2.1 ⟨_, hj⟩ hgt2048
          rw [hce] at hov; have hc28 : cnt' = 28 := sf.2.2.2.2.1 ⟨cnt', by omega⟩ hov.1
          subst hc28; rw [hov.2, sf.2.2.2.2.2.2.2.1]; decide
        · obtain ⟨k, hk5, hce⟩ := exactAllocSlotCnt_eq_medIterCnt (sc := 9) (inUse := (st.usageByClass.getD 9 0#64).toNat) (by omega)
          rw [hce] at hgt2048 hov; rw [sf.2.2.1 ⟨k, by omega⟩ hgt2048] at hov
          have hc24 : cnt' = 24 := sf.2.2.2.2.2.1 ⟨cnt', by omega⟩ hov.1
          subst hc24; rw [hov.2, sf.2.2.2.2.2.2.2.2]; decide
      · have h10 : 10 ≤ sc := by omega
        rcases hchoice with ⟨hov, rfl⟩ | ⟨rfl, rfl, _⟩
        · have h1m : Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16) ≤ 1048576 := by
            by_cases h25 : 25 ≤ sc
            · obtain ⟨k, hk5, hce⟩ := exactAllocSlotCnt_eq_medIterCnt (sc := sc) (inUse := (st.usageByClass.getD sc 0#64).toNat) (by omega)
              rw [hce] at hov
              have hmem : cnt' ∈ [medIterCnt sc k, 2, 3, 5] := by
                rcases (isGuardedCntOverride_iff.mp hov).untyped with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> simp
              exact (large_root_pgLen_fin ⟨sc, hsc.2⟩ ⟨k, by omega⟩ (by dsimp; omega) cnt' hmem hov).1
            · have hstr_le : sizeClassStride sc ≤ 2560 := (by decide : ∀ s : Fin 25, sizeClassStride s.val ≤ 2560) ⟨sc, by omega⟩
              simp only [proc_pageAlignUp_eq]; have := Nat.mul_le_mul hcnt'.2 hstr_le; omega
          obtain ⟨hp1, hp2, hp3, hp4⟩ := other_root_slab_props h10 hsc.2 ho_sc hcnt'.1 hcnt'.2
          exact ⟨hp3 h1m, hp2, hp1, hp4, by omega, by omega, by omega⟩
        · obtain ⟨hp1, hp2, hp3, hp4⟩ := other_root_slab_props h10 hsc.2 ho_sc (Nat.le_refl 1) (by omega)
          have hstr_b : sizeClassStride sc ≤ 163824 := stride_lt48_fin ⟨sc, hsc.2⟩
          have hle_1 : Arm64.Process.pageAlignUp (req + 20) ≤ Arm64.Process.pageAlignUp (1 * sizeClassStride sc + 16) := by
            simp only [proc_pageAlignUp_eq, Nat.one_mul]; omega
          have h1m : Arm64.Process.pageAlignUp (1 * sizeClassStride sc + 16) ≤ 1048576 := by
            simp only [proc_pageAlignUp_eq, Nat.one_mul]; omega
          exact ⟨Nat.le_trans hle_1 (hp3 h1m), by simp only [proc_pageAlignUp_eq]; omega,
            Nat.le_trans hle_1 hp1, hp4, by omega, by omega, by omega⟩
    have hwf1 : NewGroupWf gid0 st' := by
      have hp := hwf_p hwf0
      refine ⟨fun g hg => ?_, fun g hg hge h48 => ?_⟩
      · rw [hgrps', List.mem_append] at hg
        rcases hg with h | hn
        · exact hp.1 g h
        · simp only [List.mem_singleton] at hn; subst g; exact Or.inl (hng.1 ▸ hsc.2)
      rw [hgrps', List.mem_append] at hg; rcases hg with h | hn
      · exact hp.2 g h hge h48
      · simp only [List.mem_singleton] at hn; subst g
        refine ⟨by rw [hng_len]; exact hcnt'.1, hng_no_nest, fun hmp0 => absurd hmp0 (Nat.ne_of_gt hmp.1),
          fun _ => ⟨hng.1 ▸ hsc.1, (fun hm => by rw [hng.1, hmed_f] at hm; cases hm),
            (fun _ => by rw [hmp.2, hng.1, hng_len]; exact hng_oth)⟩⟩
    have huser_eq_len : ∀ g ∈ st.groups.filter (isNewRootAt gid0 sc), g.slots.length = groupUserSlots g := fun g hgf => by
      obtain ⟨hg_in, hrt⟩ := List.mem_filter.mp hgf
      unfold isNewRootAt at hrt; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrt
      have hn0 : groupNestedSlots g = 0 := no_nested_zero fun sl hsl hns => by
        have := (hwf0.2 g hg_in hrt.1.2 (hrt.2 ▸ hsc.2)).2.1 sl hsl hns; rw [hrt.2, hmed_f] at this; cases this
      have hfr0 := hfree0_sc g hg_in hrt.2; have hp := slot_len_partition g.slots
      unfold groupFreeSlots groupUserSlots groupNestedSlots at *; omega
    have hru_sc := hcaps0.2.1 sc hsc.2
    have hphys0 : newRootPhysAt gid0 sc st ≤ otherSlotPhys sc * ru sc :=
      Nat.le_trans (sum_bound_of_pointwise (otherSlotPhys sc) fun g hgf => by
        obtain ⟨hg_in, hrt⟩ := List.mem_filter.mp hgf
        unfold isNewRootAt at hrt; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrt
        have hob := (((hwf0.2 g hg_in hrt.1.2 (hrt.2 ▸ hsc.2)).2.2.2 hrt.1.1).2.2 (hrt.2 ▸ ho_sc)).2.2.1
        rw [hrt.2, huser_eq_len g hgf] at hob; exact hob) (Nat.mul_le_mul_left _ hru_sc)
    have hs6400_0 : 12800 * newRootCountAt gid0 sc st ≤ otherSlotS6400 sc * ru sc := by
      have h1 : 12800 * newRootCountAt gid0 sc st ≤
          ((st.groups.filter (isNewRootAt gid0 sc)).map (fun g => otherSlotS6400 sc * groupUserSlots g)).sum :=
        len_mul_le_sum 12800 fun g hgf => by
          obtain ⟨hg_in, hrt⟩ := List.mem_filter.mp hgf
          unfold isNewRootAt at hrt; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrt
          have hob := (((hwf0.2 g hg_in hrt.1.2 (hrt.2 ▸ hsc.2)).2.2.2 hrt.1.1).2.2 (hrt.2 ▸ ho_sc)).2.2.2.1
          rw [hrt.2, huser_eq_len g hgf] at hob; exact hob
      have h2 := sum_bound_of_pointwise (xs := st.groups.filter (isNewRootAt gid0 sc))
        (f := fun g => otherSlotS6400 sc * groupUserSlots g) (w := groupUserSlots) (otherSlotS6400 sc) fun _ _ => Nat.le_refl _
      exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.mul_le_mul_left _ hru_sc)
    have hcnt0 : newRootCountAt gid0 sc st + 1 ≤ maxOtherRootCount ru sc := by
      unfold maxOtherRootCount; simp only [show ¬ sc < 7 by omega, ho_sc, ↓reduceIte]
      have hdiv : ∀ (k : Nat), 0 < k → (∀ g ∈ st.groups.filter (isNewRootAt gid0 sc), k ≤ g.slots.length) →
          newRootCountAt gid0 sc st ≤ ru sc / k := fun k hk hall =>
        div_of_mul_le hk (Nat.le_trans (len_mul_le_sum (xs := st.groups.filter (isNewRootAt gid0 sc)) (w := groupUserSlots) k
          fun g hgf => (huser_eq_len g hgf) ▸ hall g hgf) hru_sc)
      rcases (by omega : sc = 7 ∨ sc = 8 ∨ sc = 9 ∨ (sc ≠ 7 ∧ sc ≠ 8 ∧ sc ≠ 9)) with rfl | rfl | rfl | ⟨n7, n8, n9⟩
      · have := hdiv 31 (by decide) fun g hgf => by
          obtain ⟨hg_in, hrt⟩ := List.mem_filter.mp hgf; unfold isNewRootAt at hrt; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrt
          exact (((hwf0.2 g hg_in hrt.1.2 (hrt.2 ▸ hsc.2)).2.2.2 hrt.1.1).2.2 (hrt.2 ▸ ho_sc)).2.2.2.2.1 hrt.2
        simp only [↓reduceIte]; omega
      · have := hdiv 28 (by decide) fun g hgf => by
          obtain ⟨hg_in, hrt⟩ := List.mem_filter.mp hgf; unfold isNewRootAt at hrt; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrt
          exact (((hwf0.2 g hg_in hrt.1.2 (hrt.2 ▸ hsc.2)).2.2.2 hrt.1.1).2.2 (hrt.2 ▸ ho_sc)).2.2.2.2.2.1 hrt.2
        simp only [Nat.reduceEqDiff, ↓reduceIte]; omega
      · have := hdiv 24 (by decide) fun g hgf => by
          obtain ⟨hg_in, hrt⟩ := List.mem_filter.mp hgf; unfold isNewRootAt at hrt; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrt
          exact (((hwf0.2 g hg_in hrt.1.2 (hrt.2 ▸ hsc.2)).2.2.2 hrt.1.1).2.2 (hrt.2 ▸ ho_sc)).2.2.2.2.2.2 hrt.2
        simp only [Nat.reduceEqDiff, ↓reduceIte]; omega
      · have := hdiv 1 (by decide) fun g hgf => by
          obtain ⟨hg_in, hrt⟩ := List.mem_filter.mp hgf; unfold isNewRootAt at hrt; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrt
          exact (hwf0.2 g hg_in hrt.1.2 (hrt.2 ▸ hsc.2)).1
        simp only [n7, n8, n9, ↓reduceIte, Nat.div_one] at this ⊢; omega
    have hms6400 : maxOtherSlabS6400 sc = 12800 := by unfold maxOtherSlabS6400; simp [hsc.1, ho_sc]
    have hcaps1 : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st' :=
      ⟨h63_eq ▸ hcaps0.1, fun r hr => hru_eq r ▸ hcaps0.2.1 r hr,
        fun c hc t ht => by rw [(hlu_eq c t).1, (hlu_eq c t).2]; exact hcaps0.2.2.1 c hc t ht,
        fun t ht => by rw [(h15_eq t).1, (h15_eq t).2]; exact hcaps0.2.2.2.1 t ht,
        h19_eq.1 ▸ hcaps0.2.2.2.2.1, h19_eq.2 ▸ hcaps0.2.2.2.2.2.1,
        fun r hr ho => by
          rw [hrp_step r, hrc_step r]; by_cases hr_eq : r = sc
          · subst hr_eq; simp only [↓reduceIte]; exact ⟨by omega, by rw [hms6400]; omega, hcnt0⟩
          · simp only [hr_eq, ↓reduceIte, Nat.add_zero]; exact hcaps0.2.2.2.2.2.2.1 r hr ho,
        fun r hr => by
          have hne : r ≠ sc := fun he => by
            subst he; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            exact hmed (by rcases hr with rfl | rfl | rfl <;> rfl)
          rw [hrp_step r]; simp only [hne, ↓reduceIte, Nat.add_zero]; exact hcaps0.2.2.2.2.2.2.2 r hr⟩
    have hne_m : 15 ≠ sc ∧ 19 ≠ sc ∧ 23 ≠ sc :=
      ⟨(fun h => by subst h; cases hmed_f), (fun h => by subst h; cases hmed_f), (fun h => by subst h; cases hmed_f)⟩
    have hmp1 : newMedPhysSum gid0 st' = newMedPhysSum gid0 st := by
      unfold newMedPhysSum; rw [hrp_step 15, hrp_step 19, hrp_step 23]; simp [hne_m.1, hne_m.2.1, hne_m.2.2]
    have hop1 : newOtherPhysSum gid0 st' = newOtherPhysSum gid0 st + pgLen := by
      unfold newOtherPhysSum
      rw [sumBelow_congr 48 (g := fun r => if r = sc then (if isOtherRootSc r then newRootPhysAt gid0 r st else 0) + pgLen
              else (if isOtherRootSc r then newRootPhysAt gid0 r st else 0)) fun r _ => by
            by_cases he : r = sc
            · subst he; simp [ho_sc, hrp_step]
            · simp [he, hrp_step],
        sumBelow_bump _ hsc.2]
    have hmcs1 : newMedCountSum gid0 st' = newMedCountSum gid0 st := by
      unfold newMedCountSum; rw [hrc_step 15, hrc_step 19, hrc_step 23]; simp [hne_m.1, hne_m.2.1, hne_m.2.2]
    have hocs1 : newOtherCountSum gid0 st' = newOtherCountSum gid0 st + 1 := by
      unfold newOtherCountSum
      rw [sumBelow_congr 48 (g := fun r => if r = sc then (if isOtherRootSc r then newRootCountAt gid0 r st else 0) + 1
              else (if isOtherRootSc r then newRootCountAt gid0 r st else 0)) fun r _ => by
            by_cases he : r = sc
            · subst he; simp [ho_sc, hrc_step]
            · simp [he, hrc_step],
        sumBelow_bump _ hsc.2]
    exact ⟨hold1, hsnd0, hwf1, hnc1, htwf1, hcaps1, by omega, by omega⟩

end LibsignalBinary.Proofs.Protocol.PoolAlloc5b3
