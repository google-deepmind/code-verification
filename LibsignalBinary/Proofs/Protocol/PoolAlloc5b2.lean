/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a

/-!
# Pure `DeserPoolPred` Finite Tables & `GroupsSlotRel` Preservation (`Protocol.PoolAlloc5b2`)

Part of [LibsignalBinary](../../../README.md) —
Phase 2 (Subsystem Proofs).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5b2

open VerifiedLibraries.Mallocng.Pure (MallocngState GroupDesc MMAP_SC sizeClassStride sizeToClass
  GroupsSlotRel smallCntTabBytes isGuardedCntOverride mappedGroupCount)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a (medIterCnt)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a (isMedSc isNewRootAt newRootPhysAt)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (isOtherRootSc groupUserSlots childTag minCntTo
  otherSlotPhys otherSlotS6400 maxOtherSlabPhys sumBelow_congr isNewLeafAt isNewNested15At
  isNewNested19 newRootCountAt newRootUserAt newLeafUserAt newLeafCountAt newNested15UserAt
  newNested15CountAt newNested19User newNested19Count newOtherPhysSum newOtherCountSum
  newMedPhysSum newMedCountSum mmap63NewCount NewGroupWf SlotTagWf DeserCapsOk)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b1 (SlotChildSound InitMap0HasParent NewSlotNewChild)

export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (oldParentClosed_of_newSlotNewChild stride_le_2032_of_med med_root_exact_fin
   stride_lt48_fin replicate_free_user_nested_zero)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (groupsSlotRel_filter_eq groupsSlotRel_map_gid_eq trace_new_map0_sc_ge)

/-! ## 1. Finite `mallocng` Table Facts -/

theorem small_nested_props_fin (sc : Fin 9) (j : Fin 3) :
    let cnt := (smallCntTabBytes.getD (3 * sc.val + j.val) 0#8).toNat
    cnt * sizeClassStride sc.val + 16 ≤ 2048 →
    let pSc := sizeToClass (cnt * sizeClassStride sc.val + 12)
    isMedSc pSc = true ∧ 0 < minCntTo sc.val pSc ∧ minCntTo sc.val pSc ≤ cnt := by revert sc j; decide

theorem med_nested_props_fin (sc : Fin 20) (k : Fin 6) :
    9 ≤ sc.val → let cnt := medIterCnt sc.val k.val; cnt * sizeClassStride sc.val + 16 ≤ 2048 →
    let pSc := sizeToClass (cnt * sizeClassStride sc.val + 12)
    sc.val ≠ 16 ∧ sc.val ≠ 18 ∧ isMedSc pSc = true ∧
    (sc.val = 15 → (cnt = 2 ∧ pSc = 19) ∨ (cnt = 4 ∧ pSc = 23)) ∧
    (sc.val = 19 → cnt = 2 ∧ pSc = 23) ∧
    (sc.val ≠ 15 → sc.val ≠ 19 → 0 < minCntTo sc.val pSc ∧ minCntTo sc.val pSc ≤ cnt) := by revert sc k; decide

theorem small_root_789_fin :
    (∀ j : Fin 3, 2048 < (smallCntTabBytes.getD (3 * 7 + j.val) 0#8).toNat * sizeClassStride 7 + 16 →
      (smallCntTabBytes.getD (3 * 7 + j.val) 0#8).toNat = 31) ∧
    (∀ j : Fin 3, 2048 < (smallCntTabBytes.getD (3 * 8 + j.val) 0#8).toNat * sizeClassStride 8 + 16 →
      (smallCntTabBytes.getD (3 * 8 + j.val) 0#8).toNat = 28) ∧
    (∀ k : Fin 6, 2048 < medIterCnt 9 k.val * sizeClassStride 9 + 16 → medIterCnt 9 k.val = 24) ∧
    (∀ c : Fin 33, isGuardedCntOverride 7 31 c.val = true → c.val = 31) ∧
    (∀ c : Fin 33, isGuardedCntOverride 8 28 c.val = true → c.val = 28) ∧
    (∀ c : Fin 33, isGuardedCntOverride 9 24 c.val = true → c.val = 24) ∧
    Arm64.Process.pageAlignUp (31 * sizeClassStride 7 + 16) = 4096 ∧
    Arm64.Process.pageAlignUp (28 * sizeClassStride 8 + 16) = 4096 ∧
    Arm64.Process.pageAlignUp (24 * sizeClassStride 9 + 16) = 4096 := by decide

theorem other_root_slab_props {r cnt : Nat}
    (hr10 : 10 ≤ r) (_hr48 : r < 48) (ho : isOtherRootSc r = true)
    (hc1 : 1 ≤ cnt) (hc32 : cnt ≤ 32) :
    let pg := Arm64.Process.pageAlignUp (cnt * sizeClassStride r + 16)
    pg ≤ otherSlotPhys r * cnt ∧ 4096 ≤ pg ∧
    (pg ≤ 1048576 → pg ≤ maxOtherSlabPhys r) ∧ 12800 ≤ otherSlotS6400 r * cnt := by
  have hpg_eq : Arm64.Process.pageAlignUp (cnt * sizeClassStride r + 16) = (cnt * sizeClassStride r + 4111) / 4096 * 4096 := rfl
  have hpg32_eq : Arm64.Process.pageAlignUp (32 * sizeClassStride r + 16) = (32 * sizeClassStride r + 4111) / 4096 * 4096 := rfl
  have hosp : otherSlotPhys r = sizeClassStride r + 4112 := by
    unfold otherSlotPhys; simp [show ¬ r < 7 by omega, show r ≠ 7 by omega, show r ≠ 8 by omega, show r ≠ 9 by omega, ho]
  have hoss : otherSlotS6400 r = 12800 := by
    unfold otherSlotS6400; simp [show ¬ r < 7 by omega, show r ≠ 7 by omega, show r ≠ 8 by omega, show r ≠ 9 by omega, ho]
  have hms : maxOtherSlabPhys r = min 1048576 (Arm64.Process.pageAlignUp (32 * sizeClassStride r + 16)) := by
    unfold maxOtherSlabPhys; simp [show ¬ r < 7 by omega, show ¬ r ≤ 9 by omega, ho]
  have hdiv_le := Nat.div_mul_le_self (cnt * sizeClassStride r + 4111) 4096
  have hmono := Nat.mul_le_mul_right 4096
    (Nat.div_le_div_right (c := 4096) (Nat.add_le_add_right (Nat.mul_le_mul_right (sizeClassStride r) hc32) 4111))
  have hc_mul : sizeClassStride r + 4112 ≤ (sizeClassStride r + 4112) * cnt := by simpa using Nat.mul_le_mul_left (sizeClassStride r + 4112) hc1
  dsimp only; rw [hosp, hoss, hms]
  refine ⟨by rw [hpg_eq, Nat.add_mul]; have := Nat.mul_comm cnt (sizeClassStride r); omega,
    by rw [hpg_eq]; omega, fun _ => by rw [hpg_eq, hpg32_eq]; simp only [Nat.min_def]; split <;> omega, by omega⟩

/-! ## 2. `GroupsSlotRel` Preservation (`groupsSlotRel_deser_pres`) -/

theorem groupsSlotRel_deser_pres {gid0 : Nat} {tagOf : Nat → Nat}
    {ru : Nat → Nat} {cuL : Nat → Nat → Nat} {cu15 : Nat → Nat} {cu19 m63Paid : Nat}
    {s0 s1 : MallocngState} (hrel : GroupsSlotRel s0.groups s1.groups) :
    (s1.groups.filter (fun g => decide (g.groupId < gid0))).length =
      (s0.groups.filter (fun g => decide (g.groupId < gid0))).length ∧
    (s1.groups.map GroupDesc.physBytes).sum = (s0.groups.map GroupDesc.physBytes).sum ∧
    mappedGroupCount s1 = mappedGroupCount s0 ∧
    newMedPhysSum gid0 s1 = newMedPhysSum gid0 s0 ∧
    newOtherPhysSum gid0 s1 = newOtherPhysSum gid0 s0 ∧
    newMedCountSum gid0 s1 = newMedCountSum gid0 s0 ∧
    newOtherCountSum gid0 s1 = newOtherCountSum gid0 s0 ∧
    (NewGroupWf gid0 s0 → NewGroupWf gid0 s1) ∧
    (NewSlotNewChild gid0 s0 → NewSlotNewChild gid0 s1) ∧
    (InitMap0HasParent s0 → InitMap0HasParent s1) ∧
    (SlotChildSound s1 → SlotChildSound s0) ∧
    (SlotTagWf gid0 tagOf s0 → SlotTagWf gid0 tagOf s1) ∧
    (DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid s0 →
      DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid s1) := by
  have hf := fun p w hc => groupsSlotRel_filter_eq hrel p w hc
  have h_rp : ∀ r, newRootPhysAt gid0 r s1 = newRootPhysAt gid0 r s0 := fun r =>
    (hf (isNewRootAt gid0 r) GroupDesc.physBytes fun _ _ e1 e2 e3 _ => ⟨by unfold isNewRootAt; rw [e1, e2, e3], by unfold GroupDesc.physBytes; rw [e3]⟩).1
  have h_rc : ∀ r, newRootCountAt gid0 r s1 = newRootCountAt gid0 r s0 := fun r =>
    (hf (isNewRootAt gid0 r) (fun _ => 0) fun _ _ e1 e2 e3 _ => ⟨by unfold isNewRootAt; rw [e1, e2, e3], rfl⟩).2
  have h_ru : ∀ r, newRootUserAt gid0 r s1 = newRootUserAt gid0 r s0 := fun r =>
    (hf (isNewRootAt gid0 r) groupUserSlots fun _ _ e1 e2 e3 e4 => ⟨by unfold isNewRootAt; rw [e1, e2, e3], by unfold groupUserSlots; rw [e4]⟩).1
  have h_lu : ∀ c t, newLeafUserAt gid0 tagOf c t s1 = newLeafUserAt gid0 tagOf c t s0 := fun c t =>
    (hf (isNewLeafAt gid0 tagOf c t) groupUserSlots fun _ _ e1 e2 e3 e4 => ⟨by unfold isNewLeafAt; rw [e1, e2, e3], by unfold groupUserSlots; rw [e4]⟩).1
  have h_lc : ∀ c t, newLeafCountAt gid0 tagOf c t s1 = newLeafCountAt gid0 tagOf c t s0 := fun c t =>
    (hf (isNewLeafAt gid0 tagOf c t) (fun _ => 0) fun _ _ e1 e2 e3 _ => ⟨by unfold isNewLeafAt; rw [e1, e2, e3], rfl⟩).2
  have h_15u : ∀ t, newNested15UserAt gid0 tagOf t s1 = newNested15UserAt gid0 tagOf t s0 := fun t =>
    (hf (isNewNested15At gid0 tagOf t) groupUserSlots fun _ _ e1 e2 e3 e4 => ⟨by unfold isNewNested15At; rw [e1, e2, e3], by unfold groupUserSlots; rw [e4]⟩).1
  have h_15c : ∀ t, newNested15CountAt gid0 tagOf t s1 = newNested15CountAt gid0 tagOf t s0 := fun t =>
    (hf (isNewNested15At gid0 tagOf t) (fun _ => 0) fun _ _ e1 e2 e3 _ => ⟨by unfold isNewNested15At; rw [e1, e2, e3], rfl⟩).2
  have h_19u : newNested19User gid0 s1 = newNested19User gid0 s0 :=
    (hf (isNewNested19 gid0) groupUserSlots fun _ _ e1 e2 e3 e4 => ⟨by unfold isNewNested19; rw [e1, e2, e3], by unfold groupUserSlots; rw [e4]⟩).1
  have h_19c : newNested19Count gid0 s1 = newNested19Count gid0 s0 :=
    (hf (isNewNested19 gid0) (fun _ => 0) fun _ _ e1 e2 e3 _ => ⟨by unfold isNewNested19; rw [e1, e2, e3], rfl⟩).2
  have h_63 : mmap63NewCount gid0 s1 = mmap63NewCount gid0 s0 :=
    (hf (fun g => decide (gid0 ≤ g.groupId) && (g.sc == MMAP_SC)) (fun _ => 0) fun _ _ e1 e2 _ _ => ⟨by simp [e1, e2], rfl⟩).2
  have back : ∀ g1 ∈ s1.groups, ∃ g0 ∈ s0.groups, g1.groupId = g0.groupId ∧ g1.sc = g0.sc ∧ g1.mapPages = g0.mapPages ∧ g1.slots = g0.slots := fun g1 hg1 => by
    obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hg1; have hi0 := hrel.1 ▸ hi1; obtain ⟨e1, e2, _, e4, _, e6⟩ := hrel.2 i hi1 hi0
    exact ⟨s0.groups[i]'hi0, List.getElem_mem hi0, e1, e2, e4, e6⟩
  have fwd : ∀ g0 ∈ s0.groups, ∃ g1 ∈ s1.groups, g1.groupId = g0.groupId ∧ g1.sc = g0.sc ∧ g1.mapPages = g0.mapPages ∧ g1.slots = g0.slots := fun g0 hg0 => by
    obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0; have hi1 := hrel.1.symm ▸ hi0; obtain ⟨e1, e2, _, e4, _, e6⟩ := hrel.2 i hi1 hi0
    exact ⟨s1.groups[i]'hi1, List.getElem_mem hi1, e1, e2, e4, e6⟩
  refine ⟨(hf (fun g => decide (g.groupId < gid0)) (fun _ => 0) fun _ _ e1 _ _ _ => ⟨by simp [e1], rfl⟩).2,
    by simpa using (hf (fun _ => true) GroupDesc.physBytes fun _ _ _ _ e3 _ => ⟨rfl, by unfold GroupDesc.physBytes; rw [e3]⟩).1,
    (hf (fun g => decide (0 < g.mapPages)) (fun _ => 0) fun _ _ _ _ e3 _ => ⟨by simp [e3], rfl⟩).2,
    by unfold newMedPhysSum; rw [h_rp 15, h_rp 19, h_rp 23],
    sumBelow_congr 48 fun r _ => by split <;> simp [h_rp r],
    by unfold newMedCountSum; rw [h_rc 15, h_rc 19, h_rc 23],
    sumBelow_congr 48 fun r _ => by split <;> simp [h_rc r],
    fun hwf0 => ⟨fun g1 hg1 => by obtain ⟨g0, hg0, _, e2, _, _⟩ := back g1 hg1; rw [e2]; exact hwf0.1 g0 hg0,
      fun g1 hg1 hge h48 => by
        obtain ⟨g0, hg0, e1, e2, e3, e4⟩ := back g1 hg1; have epb : g1.physBytes = g0.physBytes := by unfold GroupDesc.physBytes; rw [e3]
        rw [e2, e3, e4, epb]; exact hwf0.2 g0 hg0 (e1 ▸ hge) (e2 ▸ h48)⟩,
    fun hnc0 pg1 hpg1 hge k hk cgid r o heq => by
      obtain ⟨pg0, hpg0, e1, _, _, e4⟩ := back pg1 hpg1; exact hnc0 pg0 hpg0 (e1 ▸ hge) k (e4 ▸ hk) cgid r o (by simpa [e4] using heq),
    fun him0 g1 hg1 hmp0 => by
      obtain ⟨g0, hg0, e1, _, e3, _⟩ := back g1 hg1; obtain ⟨q0, hq0, k0, hk0, r0, o0, hq_sl⟩ := him0 g0 hg0 (e3 ▸ hmp0)
      obtain ⟨q1, hq1, _, _, _, eq4⟩ := fwd q0 hq0; exact ⟨q1, hq1, k0, eq4.symm ▸ hk0, r0, o0, by simpa [eq4, e1] using hq_sl⟩,
    fun hsnd1 => ⟨groupsSlotRel_map_gid_eq hrel ▸ hsnd1.1,
      fun pg0 hpg0 k hk cgid r o heq => by
        obtain ⟨pg1, hpg1, _, ep_sc, _, ep_sl⟩ := fwd pg0 hpg0
        obtain ⟨cg1, hcg1, ec_id, ec_sc, ec_mp⟩ := hsnd1.2.1 pg1 hpg1 k (ep_sl.symm ▸ hk) cgid r o (by simpa [ep_sl] using heq)
        obtain ⟨cg0, hcg0, bc_id, bc_sc, bc_mp, _⟩ := back cg1 hcg1; exact ⟨cg0, hcg0, bc_id.symm.trans ec_id, bc_sc ▸ ep_sc ▸ ec_sc, bc_mp ▸ ec_mp⟩,
      fun p1 hp1 p2 hp2 k1 hk1 k2 hk2 cgid r1 o1 r2 o2 e1 e2 => by
        obtain ⟨q1, hq1, e1_id, _, _, e1_sl⟩ := fwd p1 hp1; obtain ⟨q2, hq2, e2_id, _, _, e2_sl⟩ := fwd p2 hp2
        obtain ⟨hid, hkeq⟩ := hsnd1.2.2 q1 hq1 q2 hq2 k1 (e1_sl.symm ▸ hk1) k2 (e2_sl.symm ▸ hk2) cgid r1 o1 r2 o2 (by simpa [e1_sl] using e1) (by simpa [e2_sl] using e2)
        exact ⟨e1_id.symm.trans (hid.trans e2_id), hkeq⟩⟩,
    fun htwf0 => ⟨fun g1 hg1 hge hmp0 => by obtain ⟨g0, hg0, e1, e2, e3, e4⟩ := back g1 hg1; rw [e1, e2, e4]; exact htwf0.1 g0 hg0 (e1 ▸ hge) (e3 ▸ hmp0),
      fun pg1 hpg1 hge cgid preq off hmem => by
        obtain ⟨pg0, hpg0, e1, e2, e3, e4⟩ := back pg1 hpg1
        rw [show childTag pg1 (tagOf pg1.groupId) = childTag pg0 (tagOf pg0.groupId) by unfold childTag; rw [e1, e2, e3, e4]]
        exact htwf0.2 pg0 hpg0 (e1 ▸ hge) cgid preq off (e4 ▸ hmem)⟩,
    fun hc0 => by unfold DeserCapsOk at hc0 ⊢; simp only [h_63, h_ru, h_lu, h_lc, h_15u, h_15c, h_19u, h_19c, h_rp, h_rc]; exact hc0⟩

end LibsignalBinary.Proofs.Protocol.PoolAlloc5b2
