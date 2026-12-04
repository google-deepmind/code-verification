/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a

/-!
# Pure `DeserPoolPred` Child-Injection & Group-Count Bounds (`Protocol.PoolAlloc5b1`)

Part of [LibsignalBinary](../../../README.md).

Re-exports `SlotChildSound`/`nestedSlots_le_children` from `Common.PoolPotentialCore` and proves
`medRoot_user_add_nested_le`, `nested15_slots_le`, `nested19_slots_le`, and
`newGroups_le_maxNewGroups` for `DeserPoolPred`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5b1

open VerifiedLibraries.Mallocng.Pure (MallocngState GroupDesc MMAP_SC)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (filter_imp_or_len filter_sumBelow_len)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet1a (isMedSc isMedSc_iff medSlotWeight
  maxMedSlab isNewRootAt newRootPhysAt)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (isOtherRootSc groupNestedSlots
  tagParentSc childTag sumBelow sumBelow_mono isNewLeafAt isNewLeafAny isNewNested15At
  isNewNested19 newRootCountAt newRootUserAt newNested15UserAt newNested15CountAt
  newNested19User newNested19Count mmap63NewCount NewGroupWf SlotTagWf
  leafCountSumAt maxN15At maxN19 maxMedRootSlots maxOtherRootCount maxNewGroups DeserCapsOk
  medCount_4096_le_phys)

export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (SlotChildSound InitMap0HasParent NewSlotNewChild mem_eq_of_gid inv_to_slotChildSound)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (slotChildSound_pullback_commit nestedSlots_le_children)

/-! ## 1. Child-Injection Slot Bounds -/

theorem leafAny_len_le {gid0 : Nat} {tagOf : Nat → Nat} {ru : Nat → Nat}
    {cuL : Nat → Nat → Nat} {cu15 : Nat → Nat} {cu19 m63Paid : Nat} {st : MallocngState}
    (hcaps : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st) {t : Nat} (ht : t < 7) :
    (st.groups.filter (isNewLeafAny gid0 tagOf t)).length ≤ leafCountSumAt cuL t := by
  have h1 := filter_sumBelow_len st.groups (isNewLeafAny gid0 tagOf t) GroupDesc.sc 20 fun g _ hp => by
    unfold isNewLeafAny at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.1.2
  refine Nat.le_trans h1 (sumBelow_mono 20 fun c hc => ?_)
  have heq : st.groups.filter (fun g => isNewLeafAny gid0 tagOf t g && (g.sc == c)) =
      st.groups.filter (isNewLeafAt gid0 tagOf c t) :=
    List.filter_congr fun g _ => by
      unfold isNewLeafAny isNewLeafAt
      by_cases hsc : g.sc = c
      · simp only [hsc, decide_eq_true hc, beq_self_eq_true, Bool.and_true]
      · simp [beq_false_of_ne hsc]
  rw [heq]; exact (hcaps.2.2.1 c hc t ht).2

theorem medRoot_user_add_nested_le {gid0 : Nat} {tagOf : Nat → Nat} {ru : Nat → Nat}
    {cuL : Nat → Nat → Nat} {cu15 : Nat → Nat} {cu19 m63Paid : Nat} {st : MallocngState}
    (hsc : SlotChildSound st) (hwf : NewGroupWf gid0 st) (hnc : NewSlotNewChild gid0 st)
    (htwf : SlotTagWf gid0 tagOf st) (hcaps : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st)
    {r : Nat} (hm : isMedSc r = true) :
    newRootUserAt gid0 r st + ((st.groups.filter (isNewRootAt gid0 r)).map groupNestedSlots).sum ≤
      maxMedRootSlots ru cuL cu15 cu19 r := by
  rcases (isMedSc_iff r).mp hm with rfl | rfl | rfl
  · have hu := hcaps.2.1 15 (by omega)
    have hn := nestedSlots_le_children hsc (isNewRootAt gid0 15) (isNewLeafAny gid0 tagOf 0)
      fun pg hpg hrt cg _ hmp0 hsc_lt ⟨k, hk, r0, o0, heq⟩ => by
        unfold isNewRootAt at hrt; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrt
        have hcg_ge := hnc pg hpg hrt.1.2 k hk cg.groupId r0 o0 heq
        have htag := htwf.2 pg hpg hrt.1.2 cg.groupId r0 o0 (heq ▸ List.getElem_mem hk)
        have hct0 : childTag pg (tagOf pg.groupId) = 0 := by unfold childTag; simp [hrt.2, hrt.1.1]
        rw [hct0] at htag; rw [hrt.2] at hsc_lt
        unfold isNewLeafAny; simp [hcg_ge, hmp0, show cg.sc < 20 by omega, show cg.sc ≠ 15 by omega, show cg.sc ≠ 19 by omega, htag]
    have hl := leafAny_len_le hcaps (t := 0) (by omega)
    unfold maxMedRootSlots; simp only [↓reduceIte]; omega
  · have hu := hcaps.2.1 19 (by omega)
    let Q := fun cg => isNewNested15At gid0 tagOf 4 cg || isNewLeafAny gid0 tagOf 4 cg
    have hn := nestedSlots_le_children hsc (isNewRootAt gid0 19) Q
      fun pg hpg hrt cg _ hmp0 hsc_lt ⟨k, hk, r0, o0, heq⟩ => by
        unfold isNewRootAt at hrt; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrt
        have hcg_ge := hnc pg hpg hrt.1.2 k hk cg.groupId r0 o0 heq
        have htag := htwf.2 pg hpg hrt.1.2 cg.groupId r0 o0 (heq ▸ List.getElem_mem hk)
        have hct4 : childTag pg (tagOf pg.groupId) = 4 := by unfold childTag; simp [hrt.2, hrt.1.1]
        rw [hct4] at htag; rw [hrt.2] at hsc_lt
        dsimp only [Q]; by_cases h15 : cg.sc = 15
        · simp [isNewNested15At, hcg_ge, hmp0, h15, htag]
        · simp [isNewLeafAny, hcg_ge, hmp0, show cg.sc < 20 by omega, h15, show cg.sc ≠ 19 by omega, htag]
    have hsp := filter_imp_or_len st.groups Q (isNewNested15At gid0 tagOf 4) (isNewLeafAny gid0 tagOf 4)
      fun _ _ h => by dsimp only [Q] at h; simpa [Bool.or_eq_true] using h
    have hn15 := (hcaps.2.2.2.1 4 (by simp)).2; have hl := leafAny_len_le hcaps (t := 4) (by omega)
    unfold newNested15CountAt at hn15; unfold maxMedRootSlots; simp only [↓reduceIte, Nat.reduceEqDiff]; omega
  · have hu := hcaps.2.1 23 (by omega)
    let Q := fun cg => isNewNested19 gid0 cg || (isNewNested15At gid0 tagOf 6 cg || isNewLeafAny gid0 tagOf 6 cg)
    have hn := nestedSlots_le_children hsc (isNewRootAt gid0 23) Q
      fun pg hpg hrt cg hcg hmp0 hsc_lt ⟨k, hk, r0, o0, heq⟩ => by
        unfold isNewRootAt at hrt; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrt
        have hcg_ge := hnc pg hpg hrt.1.2 k hk cg.groupId r0 o0 heq
        have htag := htwf.2 pg hpg hrt.1.2 cg.groupId r0 o0 (heq ▸ List.getElem_mem hk)
        have hct6 : childTag pg (tagOf pg.groupId) = 6 := by unfold childTag; simp [hrt.2]
        rw [hct6] at htag; rw [hrt.2] at hsc_lt
        have hcg19 : cg.sc ≤ 19 := ((hwf.2 cg hcg hcg_ge (by omega)).2.2.1 hmp0).1
        dsimp only [Q]; by_cases h19 : cg.sc = 19
        · simp [isNewNested19, hcg_ge, hmp0, h19]
        · by_cases h15 : cg.sc = 15
          · simp [isNewNested15At, hcg_ge, hmp0, h15, htag]
          · simp [isNewLeafAny, hcg_ge, hmp0, show cg.sc < 20 by omega, h15, h19, htag]
    have hsp1 := filter_imp_or_len st.groups Q (isNewNested19 gid0)
      (fun cg => isNewNested15At gid0 tagOf 6 cg || isNewLeafAny gid0 tagOf 6 cg)
      fun _ _ h => by dsimp only [Q] at h; simpa [Bool.or_eq_true] using h
    have hsp2 := filter_imp_or_len st.groups (fun cg => isNewNested15At gid0 tagOf 6 cg || isNewLeafAny gid0 tagOf 6 cg)
      (isNewNested15At gid0 tagOf 6) (isNewLeafAny gid0 tagOf 6)
      fun _ _ h => by simpa [Bool.or_eq_true] using h
    have hn19 := hcaps.2.2.2.2.2.1; have hn15 := (hcaps.2.2.2.1 6 (by simp)).2
    have hl := leafAny_len_le hcaps (t := 6) (by omega)
    unfold newNested19Count at hn19; unfold newNested15CountAt at hn15
    unfold maxMedRootSlots; simp only [↓reduceIte, Nat.reduceEqDiff]; omega

theorem nested15_slots_le {gid0 : Nat} {tagOf : Nat → Nat} {ru : Nat → Nat}
    {cuL : Nat → Nat → Nat} {cu15 : Nat → Nat} {cu19 m63Paid : Nat} {st : MallocngState}
    (hsc : SlotChildSound st) (hwf : NewGroupWf gid0 st) (hnc : NewSlotNewChild gid0 st)
    (htwf : SlotTagWf gid0 tagOf st) (hcaps : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st)
    {t : Nat} (ht_in : t ∈ ([4, 5, 6] : List Nat)) :
    newNested15UserAt gid0 tagOf t st +
      ((st.groups.filter (isNewNested15At gid0 tagOf t)).map groupNestedSlots).sum ≤
    (if t = 4 then cu15 4 + leafCountSumAt cuL 1
     else if t = 5 then cu15 5 + leafCountSumAt cuL 3
     else cu15 6 + leafCountSumAt cuL 2) := by
  let ct := if t = 4 then 1 else if t = 5 then 3 else 2
  have hct_lt : ct < 7 := by dsimp only [ct]; repeat (first | split | omega)
  have hu := (hcaps.2.2.2.1 t ht_in).1
  have hn := nestedSlots_le_children hsc (isNewNested15At gid0 tagOf t) (isNewLeafAny gid0 tagOf ct)
    fun pg hpg hp cg _ hmp0 hsc_lt ⟨k, hk, r0, o0, heq⟩ => by
      unfold isNewNested15At at hp; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
      have hcg_ge := hnc pg hpg hp.1.1.1 k hk cg.groupId r0 o0 heq
      have htag := htwf.2 pg hpg hp.1.1.1 cg.groupId r0 o0 (heq ▸ List.getElem_mem hk)
      have hp_psc := (htwf.1 pg hpg hp.1.1.1 hp.1.1.2).2
      have hp_wf := ((hwf.2 pg hpg hp.1.1.1 (by rw [hp.1.2]; omega)).2.2.1 hp.1.1.2).2.2.2.2.1 hp.1.2
      rw [hp.2] at hp_psc htag
      have hct_eq : childTag pg t = ct := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_in
        rcases ht_in with rfl | rfl | rfl <;> (unfold tagParentSc at hp_psc; simp at hp_psc) <;>
          (rcases hp_wf with ⟨hl, h19⟩ | ⟨hl, h23⟩ <;> first | omega | (unfold childTag; simp [hp.1.2, hp.1.1.2, hl]; rfl))
      rw [hct_eq] at htag; rw [hp.1.2] at hsc_lt
      unfold isNewLeafAny
      simp [hcg_ge, hmp0, show cg.sc < 20 by omega, show cg.sc ≠ 15 by omega, show cg.sc ≠ 19 by omega, htag]
  have hl := leafAny_len_le hcaps hct_lt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_in
  rcases ht_in with rfl | rfl | rfl <;>
    (dsimp only [ct] at hn hl; simp only [↓reduceIte, Nat.reduceEqDiff] at hn hl ⊢; omega)

theorem nested19_slots_le {gid0 : Nat} {tagOf : Nat → Nat} {ru : Nat → Nat}
    {cuL : Nat → Nat → Nat} {cu15 : Nat → Nat} {cu19 m63Paid : Nat} {st : MallocngState}
    (hsc : SlotChildSound st) (hnc : NewSlotNewChild gid0 st)
    (htwf : SlotTagWf gid0 tagOf st) (hcaps : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st) :
    newNested19User gid0 st + ((st.groups.filter (isNewNested19 gid0)).map groupNestedSlots).sum ≤
      cu19 + maxN15At cuL cu15 5 + leafCountSumAt cuL 5 := by
  have hu := hcaps.2.2.2.2.1
  let Q := fun cg => isNewNested15At gid0 tagOf 5 cg || isNewLeafAny gid0 tagOf 5 cg
  have hn := nestedSlots_le_children hsc (isNewNested19 gid0) Q
    fun pg hpg hp cg _ hmp0 hsc_lt ⟨k, hk, r0, o0, heq⟩ => by
      unfold isNewNested19 at hp; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
      have hcg_ge := hnc pg hpg hp.1.1 k hk cg.groupId r0 o0 heq
      have htag := htwf.2 pg hpg hp.1.1 cg.groupId r0 o0 (heq ▸ List.getElem_mem hk)
      have hct5 : childTag pg (tagOf pg.groupId) = 5 := by unfold childTag; simp [hp.2, hp.1.2]
      rw [hct5] at htag; rw [hp.2] at hsc_lt
      dsimp only [Q]; by_cases h15 : cg.sc = 15
      · simp [isNewNested15At, hcg_ge, hmp0, h15, htag]
      · simp [isNewLeafAny, hcg_ge, hmp0, show cg.sc < 20 by omega, h15, show cg.sc ≠ 19 by omega, htag]
  have hsp := filter_imp_or_len st.groups Q (isNewNested15At gid0 tagOf 5) (isNewLeafAny gid0 tagOf 5)
    fun _ _ h => by dsimp only [Q] at h; simpa [Bool.or_eq_true] using h
  have hn15 := (hcaps.2.2.2.1 5 (by simp)).2; have hl := leafAny_len_le hcaps (t := 5) (by omega)
  unfold newNested15CountAt at hn15; omega

/-! ## 2. Total Group Count Bound (`newGroups_le_maxNewGroups`) -/

theorem newGroups_le_maxNewGroups {gid0 m0 : Nat} {tagOf : Nat → Nat} {ru : Nat → Nat}
    {cuL : Nat → Nat → Nat} {cu15 : Nat → Nat} {cu19 m63Paid : Nat} {st : MallocngState}
    (hm0 : (st.groups.filter (fun g => decide (g.groupId < gid0))).length ≤ m0)
    (hwf : NewGroupWf gid0 st) (htwf : SlotTagWf gid0 tagOf st)
    (hcaps : DeserCapsOk gid0 tagOf ru cuL cu15 cu19 m63Paid st) :
    st.groups.length ≤ m0 + maxNewGroups ru cuL cu15 cu19 m63Paid := by
  let pOld := fun g : GroupDesc => decide (g.groupId < gid0)
  let p63 := fun g : GroupDesc => decide (gid0 ≤ g.groupId) && (g.sc == MMAP_SC)
  let pMedR := fun g : GroupDesc => decide (0 < g.mapPages) && decide (gid0 ≤ g.groupId) && isMedSc g.sc
  let pOthR := fun g : GroupDesc => decide (0 < g.mapPages) && decide (gid0 ≤ g.groupId) && isOtherRootSc g.sc
  let pN19 := isNewNested19 gid0
  let pN15 := fun g : GroupDesc => decide (gid0 ≤ g.groupId) && decide (g.mapPages = 0) && (g.sc == 15)
  let pLeaf := fun g : GroupDesc => decide (gid0 ≤ g.groupId) && decide (g.mapPages = 0) &&
    decide (g.sc < 20) && decide (g.sc ≠ 15) && decide (g.sc ≠ 19)
  have hcov : st.groups.length ≤ (st.groups.filter pOld).length + (st.groups.filter p63).length +
      (st.groups.filter pMedR).length + (st.groups.filter pOthR).length +
      (st.groups.filter pN19).length + (st.groups.filter pN15).length + (st.groups.filter pLeaf).length := by
    have hall : ∀ g ∈ st.groups, pOld g = true ∨ p63 g = true ∨ pMedR g = true ∨ pOthR g = true ∨
        pN19 g = true ∨ pN15 g = true ∨ pLeaf g = true := fun g hg => by
      by_cases hlt : g.groupId < gid0
      · exact Or.inl (decide_eq_true hlt)
      · have hge : gid0 ≤ g.groupId := by omega
        rcases hwf.1 g hg with h48 | h63
        · by_cases hmp : 0 < g.mapPages
          · by_cases hm : isMedSc g.sc = true
            · exact Or.inr (Or.inr (Or.inl (by simp [pMedR, hmp, hge, hm])))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [pOthR, isOtherRootSc, hmp, hge, h48, hm]))))
          · have hm0' : g.mapPages = 0 := by omega
            have h19_le := ((hwf.2 g hg hge h48).2.2.1 hm0').1
            by_cases h19 : g.sc = 19
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [pN19, isNewNested19, hge, hm0', h19])))))
            · by_cases h15 : g.sc = 15
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [pN15, hge, hm0', h15]))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [pLeaf, hge, hm0', show g.sc < 20 by omega, h15, h19]))))))
        · exact Or.inr (Or.inl (by simp [p63, hge, h63]))
    clear * - hall; generalize st.groups = gs at hall
    induction gs with
    | nil => simp
    | cons g tl ih =>
      have ih' := ih fun y hy => hall y (List.mem_cons_of_mem _ hy)
      have hg := hall g List.mem_cons_self
      have hinc : ∀ p : GroupDesc → Bool, ((g :: tl).filter p).length = (if p g then 1 else 0) + (tl.filter p).length :=
        fun p => by rw [List.filter_cons]; cases p g <;> simp [Nat.add_comm]
      rw [List.length_cons, hinc pOld, hinc p63, hinc pMedR, hinc pOthR, hinc pN19, hinc pN15, hinc pLeaf]
      rcases hg with h | h | h | h | h | h | h <;> simp only [h, ↓reduceIte] <;> omega
  have hleaf_b : (st.groups.filter pLeaf).length ≤ sumBelow (fun t => leafCountSumAt cuL t) 7 := by
    refine Nat.le_trans (filter_sumBelow_len st.groups pLeaf (fun g => tagOf g.groupId) 7 fun g hg hp => by
      dsimp only [pLeaf] at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact (htwf.1 g hg hp.1.1.1.1 hp.1.1.1.2).1) (sumBelow_mono 7 fun t ht => ?_)
    have heq : st.groups.filter (fun g => pLeaf g && (tagOf g.groupId == t)) = st.groups.filter (isNewLeafAny gid0 tagOf t) :=
      List.filter_congr fun _ _ => rfl
    rw [heq]; exact leafAny_len_le hcaps ht
  have hn15_b : (st.groups.filter pN15).length ≤ maxN15At cuL cu15 4 + maxN15At cuL cu15 5 + maxN15At cuL cu15 6 := by
    have hsp1 := filter_imp_or_len st.groups pN15 (isNewNested15At gid0 tagOf 4)
      (fun g => isNewNested15At gid0 tagOf 5 g || isNewNested15At gid0 tagOf 6 g) fun g hg hp => by
        dsimp only [pN15] at hp; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
        obtain ⟨ht7, ht_psc⟩ := htwf.1 g hg hp.1.1 hp.1.2
        have hwf15 := ((hwf.2 g hg hp.1.1 (by rw [hp.2]; omega)).2.2.1 hp.1.2).2.2.2.2.1 hp.2
        have ht_ge4 : 4 ≤ tagOf g.groupId := by
          unfold tagParentSc at ht_psc
          rcases hwf15 with ⟨_, h19⟩ | ⟨_, h23⟩ <;> (try rw [h19] at ht_psc) <;> (try rw [h23] at ht_psc) <;> (split at ht_psc <;> omega)
        rcases (by omega : tagOf g.groupId = 4 ∨ tagOf g.groupId = 5 ∨ tagOf g.groupId = 6) with h4 | h5 | h6
        · exact Or.inl (by simp [isNewNested15At, hp.1.1, hp.1.2, hp.2, h4])
        · exact Or.inr (by simp [isNewNested15At, hp.1.1, hp.1.2, hp.2, h5])
        · exact Or.inr (by simp [isNewNested15At, hp.1.1, hp.1.2, hp.2, h6])
    have hsp2 := filter_imp_or_len st.groups (fun g => isNewNested15At gid0 tagOf 5 g || isNewNested15At gid0 tagOf 6 g)
      (isNewNested15At gid0 tagOf 5) (isNewNested15At gid0 tagOf 6) fun _ _ h => by simpa [Bool.or_eq_true] using h
    have b4 := (hcaps.2.2.2.1 4 (by simp)).2; have b5 := (hcaps.2.2.2.1 5 (by simp)).2; have b6 := (hcaps.2.2.2.1 6 (by simp)).2
    unfold newNested15CountAt at b4 b5 b6; omega
  have hoth_b : (st.groups.filter pOthR).length ≤ sumBelow (maxOtherRootCount ru) 48 := by
    refine Nat.le_trans (filter_sumBelow_len st.groups pOthR GroupDesc.sc 48 fun g _ hp => by
      dsimp only [pOthR] at hp; unfold isOtherRootSc at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2.1)
      (sumBelow_mono 48 fun r hr => ?_)
    by_cases ho : isOtherRootSc r = true
    · have heq : st.groups.filter (fun g => pOthR g && (g.sc == r)) = st.groups.filter (isNewRootAt gid0 r) :=
        List.filter_congr fun g _ => by
          dsimp only [pOthR]; unfold isNewRootAt
          by_cases hsc : g.sc = r
          · simp [hsc, ho]
          · simp [beq_false_of_ne hsc]
      rw [heq]; exact (hcaps.2.2.2.2.2.2.1 r hr ho).2.2
    · have hnil : st.groups.filter (fun g => pOthR g && (g.sc == r)) = [] :=
        List.filter_eq_nil_iff.mpr fun g _ => by
          by_cases hsc : g.sc = r
          · dsimp only [pOthR]; simp [hsc, Bool.eq_false_iff.mpr ho]
          · simp [beq_false_of_ne hsc]
      rw [hnil]; exact Nat.zero_le _
  have hmed_b : (st.groups.filter pMedR).length ≤
      28 + maxMedRootSlots ru cuL cu15 cu19 15 / 8 +
        maxMedRootSlots ru cuL cu15 cu19 19 / 4 + maxMedRootSlots ru cuL cu15 cu19 23 / 2 := by
    have hsp1 := filter_imp_or_len st.groups pMedR (isNewRootAt gid0 15)
      (fun g => isNewRootAt gid0 19 g || isNewRootAt gid0 23 g) fun g _ hp => by
        dsimp only [pMedR] at hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        rcases (isMedSc_iff g.sc).mp hp.2 with h15 | h19 | h23
        · exact Or.inl (by simp [isNewRootAt, hp.1.1, hp.1.2, h15])
        · exact Or.inr (by simp [isNewRootAt, hp.1.1, hp.1.2, h19])
        · exact Or.inr (by simp [isNewRootAt, hp.1.1, hp.1.2, h23])
    have hsp2 := filter_imp_or_len st.groups (fun g => isNewRootAt gid0 19 g || isNewRootAt gid0 23 g)
      (isNewRootAt gid0 19) (isNewRootAt gid0 23) fun _ _ h => by simpa [Bool.or_eq_true] using h
    have c15 := medCount_4096_le_phys hwf (by decide : isMedSc 15 = true)
    have c19 := medCount_4096_le_phys hwf (by decide : isMedSc 19 = true)
    have c23 := medCount_4096_le_phys hwf (by decide : isMedSc 23 = true)
    have p15 := hcaps.2.2.2.2.2.2.2 15 (by simp); have p19 := hcaps.2.2.2.2.2.2.2 19 (by simp); have p23 := hcaps.2.2.2.2.2.2.2 23 (by simp)
    have hw : medSlotWeight 15 = 512 ∧ maxMedSlab 15 = 16384 ∧ medSlotWeight 19 = 1024 ∧
        maxMedSlab 19 = 32768 ∧ medSlotWeight 23 = 2048 ∧ maxMedSlab 23 = 65536 := by decide
    rw [hw.1, hw.2.1] at p15; rw [hw.2.2.1, hw.2.2.2.1] at p19; rw [hw.2.2.2.2.1, hw.2.2.2.2.2] at p23
    have d15 : newRootCountAt gid0 15 st ≤ 4 + maxMedRootSlots ru cuL cu15 cu19 15 / 8 := by omega
    have d19 : newRootCountAt gid0 19 st ≤ 8 + maxMedRootSlots ru cuL cu15 cu19 19 / 4 := by omega
    have d23 : newRootCountAt gid0 23 st ≤ 16 + maxMedRootSlots ru cuL cu15 cu19 23 / 2 := by omega
    unfold newRootCountAt at d15 d19 d23; omega
  have h63_b := hcaps.1; unfold mmap63NewCount at h63_b
  have hn19_b := hcaps.2.2.2.2.2.1; unfold newNested19Count at hn19_b
  dsimp only [pOld, p63, pN19] at hcov; unfold maxNewGroups; dsimp only; omega

end LibsignalBinary.Proofs.Protocol.PoolAlloc5b1
