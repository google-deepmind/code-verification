/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolProfile
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolStep
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolSlab
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolPaid
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolIds

/-!
# Profile-Parametric Pure Slab Accounting (`SlabPoolProfileSlab`)

Generalizes `SlabPoolSlab` and `SlabPoolPaid` to arbitrary valid `SlabPoolProfile`
configurations (including burst-slack profiles):
1. `nestedParentCapAt` and `nestedParentCapAt_mono` (reusing `nestedParentCapWith 1173`).
2. `AllocSlotStepTrace_slab_step_exact` (tightened with `exactMaxRootCnt c`).
3. `nestedParentSlotsAt_le_capAt` (arbitrary small-class slack `slack`).
4. `slabBounds_of_paidUserSlotsAt` and `slabPoolInv_of_paidUserSlotsAt`.

Imports **only** `ProofLib.Core.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Parameterized `nestedParentCapAt` & Exact `AllocSlotStepTrace` Step -/

/-- Parameterized `nestedParentCap` with configurable small-class slack `slack`.
    Definitionally equal to `nestedParentCapWith 1173 slack paid r` and to
    `nestedParentCap paid r` at `slack = TEMP_SLACK` (`172`). -/
@[expose] def nestedParentCapAt (slack : Nat) (paid : List Nat) (r : Nat) : Nat :=
  nestedParentCapWith 1173 slack paid r

theorem nestedParentCapAt_mono {slack : Nat} {paid1 paid2 : List Nat}
    (hle : ∀ c < 48, paid1.getD c 0 ≤ paid2.getD c 0) (r : Nat) :
    nestedParentCapAt slack paid1 r ≤ nestedParentCapAt slack paid2 r := by
  unfold nestedParentCapAt nestedParentCapWith
  have h0 := hle 0 (by omega); have h1 := hle 1 (by omega); have h2 := hle 2 (by omega)
  have h3 := hle 3 (by omega); have h4 := hle 4 (by omega); have h5 := hle 5 (by omega)
  have h6 := hle 6 (by omega)
  split
  · split
    · exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) 1173
    · split
      · exact Nat.add_le_add_left (Nat.add_le_add (Nat.div_le_div_right (by omega))
          (Nat.div_le_div_right (by omega))) 1173
      · split
        · exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega)))
            (Nat.div_le_div_right (by omega))) (Nat.div_le_div_right (by omega))) 1173
        · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- Combined structural step lemma across `AllocSlotStepTrace sc req st0 st1` (`sc < 48`),
    tightened with `exactMaxRootCnt c` for the newly opened group at class `c`, needing zero
    intermediate `MallocngStateInv` assumptions. -/
theorem AllocSlotStepTrace_slab_step_exact {sc req : Nat} {st0 st1 : MallocngState}
    (hsc48 : sc < 48)
    (htr : AllocSlotStepTrace sc req st0 st1) :
    ((∀ g ∈ st0.groups, RootGroupValid g) → ∀ g ∈ st1.groups, RootGroupValid g) ∧
    PrefixNestedRel st0.groups st1.groups ∧
    (∀ (j : Nat) (hj : j < st1.groups.length), st0.groups.length ≤ j →
      let gj := st1.groups[j]'hj
      sc ≤ gj.sc ∧
      (gj.mapPages = 0 → gj.sc ≤ 8 →
        gj.sc = sc ∧ gj.lastIdx + 1 = exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat)) ∧
    (∀ T,
      (T ≤ sc ∨ (sc ≤ 6 ∧
        exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat = smallB0Cnt sc ∧
        T = (if sc = 0 then 15 else if sc ≤ 2 then 19 else 23))) →
      parentSlotsGt st1 T + childGroupsGe st0 T = parentSlotsGt st0 T + childGroupsGe st1 T) ∧
    (∀ c < 48,
      usageAtSc st1 c = usageAtSc st0 c ∨
      ((∀ g0 ∈ st0.groups, g0.sc = c → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
        usageAtSc st1 c ≤ usageAtSc st0 c + exactMaxRootCnt c)) ∧
    (∀ c < 48,
      coldRootSlotsAt st1 c = coldRootSlotsAt st0 c ∨
      (9 ≤ c ∧ c ≤ 27 ∧ (st0.usageByClass.getD c 0#64).toNat < 128 ∧
        coldRootSlotsAt st1 c ≤ usageAtSc st0 c + 32)) ∧
    (∀ c,
      (c < sc → coldSmallNestedSlotsAt st1 c = coldSmallNestedSlotsAt st0 c) ∧
      (c ≤ 8 →
        coldSmallNestedSlotsAt st1 c = coldSmallNestedSlotsAt st0 c ∨
        (1 ≤ c ∧ (st0.usageByClass.getD c 0#64).toNat < 124 ∧
          coldSmallNestedSlotsAt st1 c ≤ usageAtSc st0 c + 31))) := by
  induction htr with
  | reuse hgrps _ _ =>
    obtain ⟨hu, hcr, hcs, hps, hcg, hrv⟩ := GroupsSlotRel_slab_eq hgrps
    exact ⟨hrv, PrefixNestedRel.of_slotRel hgrps, fun j hj _ => absurd hj (by rw [hgrps.1]; omega),
      fun T _ => by rw [hps T, hcg T], fun c _ => Or.inl (hu c), fun c _ => Or.inl (hcr c),
      fun c => ⟨fun _ => hcs c, fun _ => Or.inl (hcs c)⟩⟩
  | @rootMmap sc req cnt' pgLen st st' prevGroups newG
      hsc hreq_sc hcnt' hmp hng hprev hgrps' _ hfull hgt2048 hchoice =>
    have hprev_st : GroupsSlotRel st.groups ({ st with groups := prevGroups }).groups := hprev
    obtain ⟨hu0, hcr0, hcs0, hps0, hcg0, hrv0⟩ := GroupsSlotRel_slab_eq hprev_st
    obtain ⟨hrv_new, hcold_new⟩ := newRootGroup_valid hsc hreq_sc hcnt' hmp ⟨hng.1, hng.2.1⟩ hgt2048 hchoice
    have hn_nest : newG.nestedSlotCount = 0 := by
      unfold GroupDesc.nestedSlotCount; rw [hng.2.2]; exact nestedSlotCount_replicate_free cnt'
    have hn_sm : isColdSmallNested newG = false := by unfold isColdSmallNested; simp [Nat.ne_of_gt hmp.1]
    have hcs_eq : ∀ c, coldSmallNestedSlotsAt st' c = coldSmallNestedSlotsAt st c := fun c => by
      have hcs_prev : ((prevGroups.filter (fun g => (g.sc == c) && isColdSmallNested g)).map
          (fun g => g.lastIdx + 1)).sum = coldSmallNestedSlotsAt st c := hcs0 c
      unfold coldSmallNestedSlotsAt; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hcs_prev]
      simp [hn_sm]; rfl
    refine ⟨fun hr g hg => ?_,
      (PrefixNestedRel.of_slotRel hprev).trans (hgrps' ▸ PrefixNestedRel.append_one prevGroups newG),
      fun j hj hge => ?_, fun T _ => ?_, fun c _ => ?_, fun c _ => ?_,
      fun c => ⟨fun _ => hcs_eq c, fun _ => Or.inl (hcs_eq c)⟩⟩
    · rw [hgrps', List.mem_append, List.mem_singleton] at hg
      exact hg.elim (hrv0 hr _) (fun he => he ▸ hrv_new)
    · have hj_eq : j = prevGroups.length := by rw [hgrps'] at hj; simp at hj; have := hprev.1; omega
      have hgj : st'.groups[j]'hj = newG := by simp only [hgrps']; subst hj_eq; simp
      dsimp only []; rw [hgj, hng.1]; exact ⟨Nat.le_refl _, fun h0 => absurd h0 (Nat.ne_of_gt hmp.1)⟩
    · have hp1 : parentSlotsGt st' T = parentSlotsGt { st with groups := prevGroups } T := by
        unfold parentSlotsGt; rw [hgrps', List.filter_append, List.map_append, List.sum_append]
        by_cases hb : (decide (T < newG.sc) && decide (newG.sc < 48)) = true
        · simp [hb, hn_nest]
        · simp [Bool.eq_false_iff.mpr hb]
      have hc1 : childGroupsGe st' T = childGroupsGe { st with groups := prevGroups } T := by
        unfold childGroupsGe; rw [hgrps', List.filter_append]; simp [Nat.ne_of_gt hmp.1]
      rw [hp1, hc1, hps0 T, hcg0 T]
    · have hu_prev : ((prevGroups.filter (·.sc == c)).map (fun g => g.lastIdx + 1)).sum =
          usageAtSc st c := hu0 c
      unfold usageAtSc; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hu_prev]
      by_cases hcs_eq : sc = c
      · subst hcs_eq; right; refine ⟨hfull, ?_⟩
        have hmax_cnt : cnt' ≤ exactMaxRootCnt sc := by
          rcases hchoice with ⟨hov, _⟩ | ⟨h1, _⟩
          · exact guardedRootMmap_cnt_le_exactMax ⟨hsc.2, hgt2048, hov⟩
          · have hge1 := (by decide : ∀ s : Fin 48, 1 ≤ exactMaxRootCnt s.val) ⟨sc, hsc.2⟩
            dsimp only [] at hge1; omega
        simp only [hng.1, beq_self_eq_true, List.filter_cons, ↓reduceIte, List.filter_nil,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        change usageAtSc st sc + (newG.lastIdx + 1 + 0) ≤ usageAtSc st sc + exactMaxRootCnt sc; omega
      · left; simp only [hng.1, beq_false_of_ne hcs_eq, List.filter_cons, Bool.false_eq_true,
          ↓reduceIte, List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero]; rfl
    · have hcr_prev : ((prevGroups.filter (fun g => (g.sc == c) && isColdRootGroup g)).map
          (fun g => g.lastIdx + 1)).sum = coldRootSlotsAt st c := hcr0 c
      unfold coldRootSlotsAt; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hcr_prev]
      by_cases hb : ((newG.sc == c) && isColdRootGroup newG) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hb
        have hc_eq : c = sc := hb.1.symm.trans hng.1; subst hc_eq
        obtain ⟨h9, h27, hin128⟩ := hcold_new hb.2; right; refine ⟨h9, h27, hin128, ?_⟩
        have hle := coldRootSlotsAt_le_usageAtSc st c
        simp only [hb.1, hb.2, beq_self_eq_true, Bool.and_self, List.filter_cons, ↓reduceIte,
          List.filter_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
      · left; simp only [Bool.eq_false_iff.mpr hb, List.filter_cons, Bool.false_eq_true,
          ↓reduceIte, List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero]; rfl
  | @nested sc req cnt pSc preq pPos pIdx st st2 st3 st' pHdr3 pg' childG
      hsc_bounds hcnt_bds hcnt_eq hfit2048 hpreq hfull_sc hrel2 _ hrec _ hcommit ih =>
    have hpSc48 : pSc < 48 := by omega
    obtain ⟨ih_rv, ih_pref, ih_new, ih_cross, ih_u, ih_cr, ih_cs⟩ := ih hpSc48
    obtain ⟨hu2, hcr2, hcs2, hps2, hcg2, hrv2⟩ := GroupsSlotRel_slab_eq hrel2.1
    obtain ⟨hpPos, hpg_sc, hpIdx, hsl_opt, hpg_id, hpg'_sc, hpg'_li, hpg'_mp, hpg'_str,
      hpg'_sl, hch_sc, hch_mp, hch_li, hch_sl, hgrps', _, _⟩ := hcommit
    have hsl_free : (st3.groups[pPos]'hpPos).slots[pIdx]'hpIdx = .free pHdr3 := by
      rw [List.getElem?_eq_getElem hpIdx] at hsl_opt; injection hsl_opt
    have hpg'_nest : pg'.nestedSlotCount = (st3.groups[pPos]'hpPos).nestedSlotCount + 1 := by
      unfold GroupDesc.nestedSlotCount; rw [hpg'_sl]
      exact nestedSlotCount_set_free_to_nested _ hpIdx pHdr3 _ _ _ hsl_free
    have hch_nest : childG.nestedSlotCount = 0 := by
      unfold GroupDesc.nestedSlotCount; rw [hch_sl]; exact nestedSlotCount_replicate_free cnt
    have hch_rv : RootGroupValid childG := fun _ hpos => absurd hpos (by rw [hch_mp]; omega)
    have hch_cr : isColdRootGroup childG = false := by unfold isColdRootGroup; simp [hch_mp]
    have hch_li1 : childG.lastIdx + 1 = cnt := by omega
    have hpSc10 : 10 ≤ pSc := by
      by_cases h8 : sc ≤ 8
      · have h448 := (newSmallNested_valid (inUse := (st.usageByClass.getD sc 0#64).toNat) h8).2.2.1
        have hstr := sizeToClass_stride_ge (n := preq) (by unfold MMAP_THRESHOLD; omega)
        have hpSc15 : ¬ pSc < 15 := fun hlt => by
          have hle400 : sizeClassStride pSc ≤ 400 :=
            (by decide : ∀ s : Fin 15, sizeClassStride s.val ≤ 400) ⟨pSc, hlt⟩
          rw [← hpreq.2] at hstr; rw [← hcnt_eq] at h448; omega
        omega
      · omega
    have hder := AllocSlotStepTrace.derived hpSc48 hrec
    have hfull2_iff : ∀ c,
        (∀ g2 ∈ st2.groups, g2.sc = c → g2.availMask = 0#32 ∧ g2.freedMask = 0#32) →
        (∀ g0 ∈ st.groups, g0.sc = c → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) := by
      intro c hf2 g0 hg0 hgc
      obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
      have hi2 : i < st2.groups.length := hrel2.1.1 ▸ hi0
      have hsc_eq := (hrel2.1.2 i hi2 hi0).2.1
      have hmasks := hrel2.2.2.1 i hi2 hi0
      have hf := hf2 _ (List.getElem_mem hi2) (hsc_eq.trans hgc)
      exact ⟨hmasks.1.symm.trans hf.1, hmasks.2.symm.trans hf.2⟩
    refine ⟨fun hr g hg => ?_,
      (PrefixNestedRel.of_slotRel hrel2.1).trans
        (ih_pref.trans (hgrps' ▸ PrefixNestedRel.set_append_one hpPos hpIdx pHdr3 hsl_free pg' childG _
          ⟨hpg_id, hpg'_sc, hpg'_li, hpg'_mp, hpg'_str, hpg'_sl⟩)),
      fun j hj hge => ?_, fun T hT => ?_, fun c hc48 => ?_, fun c hc48 => ?_,
      fun c => ⟨fun hlt => ?_, fun hc8 => ?_⟩⟩
    · rw [hgrps', List.mem_append, List.mem_singleton] at hg
      rcases hg with hset | rfl
      · rcases List.mem_or_eq_of_mem_set hset with hm3 | rfl
        · exact ih_rv (hrv2 hr) _ hm3
        · have h0 := ih_rv (hrv2 hr) _ (List.getElem_mem hpPos)
          unfold RootGroupValid GroupDesc.physBytes at h0 ⊢
          rw [hpg'_sc, hpg'_li, hpg'_mp]; exact h0
      · exact hch_rv
    · have hj0 := hj
      rw [hgrps'] at hj; simp only [List.length_append, List.length_set, List.length_singleton] at hj
      by_cases hj3 : j < st3.groups.length
      · have hj_set : j < (st3.groups.set pPos pg').length := by simpa using hj3
        have hge2 : st2.groups.length ≤ j := hrel2.1.1 ▸ hge
        have hnew3 := ih_new j hj3 hge2
        have hsc_j : (st'.groups[j]'hj0).sc = (st3.groups[j]'hj3).sc := by
          simp only [hgrps', List.getElem_append_left hj_set]
          by_cases hjp : j = pPos
          · subst hjp; simp [hpg'_sc]
          · simp [List.getElem_set_ne (Ne.symm hjp)]
        dsimp only []
        exact ⟨by rw [hsc_j]; have := hnew3.1; omega,
          fun _ h8 => absurd h8 (by rw [hsc_j]; have := hnew3.1; omega)⟩
      · have hj_eq : j = st3.groups.length := by omega
        have hgj : st'.groups[j]'hj0 = childG := by
          simp only [hgrps']; subst hj_eq; simp
        dsimp only []; simp only [hgj]
        exact ⟨by rw [hch_sc]; omega, fun _ _ => ⟨hch_sc, hch_li1.trans hcnt_eq⟩⟩
    · rcases hT with hT_le | ⟨hsc6, hb0, rfl⟩
      · have hcr3 := ih_cross T (Or.inl (by omega))
        have hp_step : parentSlotsGt st' T = parentSlotsGt st3 T + 1 := by
          unfold parentSlotsGt; rw [hgrps', List.filter_append, List.map_append, List.sum_append]
          have hs := filter_set_nested_add1 st3.groups hpPos pg'
            (fun g => decide (T < g.sc) && decide (g.sc < 48)) (by simp [hpg'_sc]) hpg'_nest
          have hp_true : (decide (T < (st3.groups[pPos]'hpPos).sc) &&
              decide ((st3.groups[pPos]'hpPos).sc < 48)) = true := by rw [hpg_sc]; simp; omega
          rw [hs, hp_true]
          by_cases hcb : (decide (T < childG.sc) && decide (childG.sc < 48)) = true
          · simp [hcb, hch_nest]
          · simp [Bool.eq_false_iff.mpr hcb]
        have hc_step : childGroupsGe st' T = childGroupsGe st3 T + 1 := by
          unfold childGroupsGe; rw [hgrps', List.filter_append, List.length_append]
          have hl := filter_set_map_eq st3.groups hpPos pg'
            (fun g => (g.mapPages == 0) && decide (T ≤ g.sc)) (fun _ => ()) (by simp [hpg'_mp, hpg'_sc]) rfl
          have hlen_eq : ((st3.groups.set pPos pg').filter (fun g => (g.mapPages == 0) && decide (T ≤ g.sc))).length =
              (st3.groups.filter (fun g => (g.mapPages == 0) && decide (T ≤ g.sc))).length := by
            simpa using congrArg List.length hl
          rw [hlen_eq]; simp [hch_mp, hch_sc, hT_le]
        rw [hp_step, hc_step, ← hcg2 T, ← hps2 T]; omega
      · let T0 := if sc = 0 then 15 else if sc ≤ 2 then 19 else 23
        have hj3 := exactSmallCntIdx_lt_3 sc (st.usageByClass.getD sc 0#64).toNat
        have hcnt_tab : cnt = (smallCntTabBytes.getD
            (3 * sc + exactSmallCntIdx sc (st.usageByClass.getD sc 0#64).toNat) 0#8).toNat := by
          rw [hcnt_eq]; unfold exactAllocSlotCnt; simp [show sc ≤ 8 by omega]
        obtain ⟨_, _, _, hp_tab⟩ := small_nested_table_bounds (by omega : sc ≤ 8) hj3
        have hpSc_eq : pSc = T0 :=
          hpreq.2.trans (hpreq.1 ▸ hcnt_tab ▸ (hp_tab (hcnt_tab ▸ hfit2048)).2 hsc6 (hcnt_tab.symm.trans (hcnt_eq.trans hb0)))
        have hcr3 := ih_cross T0 (Or.inl (by omega))
        have hc_lt : childG.sc < T0 := by
          rw [hch_sc]; dsimp only [T0]; by_cases h0 : sc = 0
          · simp [h0]
          · by_cases h2 : sc ≤ 2 <;> simp [h0, h2] <;> omega
        have hp_step : parentSlotsGt st' T0 = parentSlotsGt st3 T0 := by
          unfold parentSlotsGt; rw [hgrps', List.filter_append, List.map_append, List.sum_append]
          have hs := filter_set_nested_add1 st3.groups hpPos pg'
            (fun g => decide (T0 < g.sc) && decide (g.sc < 48)) (by simp [hpg'_sc]) hpg'_nest
          have hp_false : (decide (T0 < (st3.groups[pPos]'hpPos).sc) &&
              decide ((st3.groups[pPos]'hpPos).sc < 48)) = false := by rw [hpg_sc, hpSc_eq]; simp
          rw [hs, hp_false]; simp [show ¬ T0 < childG.sc by omega]
        have hc_step : childGroupsGe st' T0 = childGroupsGe st3 T0 := by
          unfold childGroupsGe; rw [hgrps', List.filter_append, List.length_append]
          have hl := filter_set_map_eq st3.groups hpPos pg'
            (fun g => (g.mapPages == 0) && decide (T0 ≤ g.sc)) (fun _ => ()) (by simp [hpg'_mp, hpg'_sc]) rfl
          have hlen_eq : ((st3.groups.set pPos pg').filter (fun g => (g.mapPages == 0) && decide (T0 ≤ g.sc))).length =
              (st3.groups.filter (fun g => (g.mapPages == 0) && decide (T0 ≤ g.sc))).length := by
            simpa using congrArg List.length hl
          rw [hlen_eq]; simp [show ¬ T0 ≤ childG.sc by omega]
        change parentSlotsGt st' T0 + childGroupsGe st T0 = parentSlotsGt st T0 + childGroupsGe st' T0
        rw [hp_step, hc_step, ← hcg2 T0, ← hps2 T0]; exact hcr3
    · have hu_set : (((st3.groups.set pPos pg').filter (·.sc == c)).map (fun g => g.lastIdx + 1)).sum =
          usageAtSc st3 c :=
        filter_set_map_sum_eq st3.groups hpPos pg' (·.sc == c) (fun g => g.lastIdx + 1)
          (by simp [hpg'_sc]) (by simp [hpg'_li])
      unfold usageAtSc
      rw [hgrps', List.filter_append, List.map_append, List.sum_append, hu_set]
      by_cases hcs_eq : sc = c
      · subst hcs_eq
        have hu3_eq : usageAtSc st3 sc = usageAtSc st sc :=
          (hder.2.2.2.1 sc hsc_bounds.2.2.2.1).1.trans (hu2 sc)
        have hsc_lt28 : sc < 28 := by
          have hstr_le : sizeClassStride sc ≤ 2032 := by
            have := Nat.mul_le_mul_right (sizeClassStride sc) hcnt_bds.1
            omega
          exact (by decide : ∀ s : Fin 48, sizeClassStride s.val ≤ 2032 → s.val < 28) ⟨sc, hsc48⟩ hstr_le
        have hem : exactMaxRootCnt sc = 32 := by unfold exactMaxRootCnt; simp [hsc_lt28]
        right; refine ⟨hfull_sc, ?_⟩
        rw [hu3_eq]
        simp only [hch_sc, beq_self_eq_true, List.filter_cons, ↓reduceIte, List.filter_nil,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        change usageAtSc st sc + (childG.lastIdx + 1 + 0) ≤ usageAtSc st sc + exactMaxRootCnt sc; omega
      · simp only [hch_sc, beq_false_of_ne hcs_eq, List.filter_cons, Bool.false_eq_true,
          ↓reduceIte, List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero]
        change usageAtSc st3 c = usageAtSc st c ∨ _
        rcases ih_u c hc48 with heq | ⟨hf2, hle⟩
        · exact Or.inl (heq.trans (hu2 c))
        · exact Or.inr ⟨hfull2_iff c hf2, by rw [hu2 c] at hle; exact hle⟩
    · have hcr_set : (((st3.groups.set pPos pg').filter (fun g => (g.sc == c) && isColdRootGroup g)).map
          (fun g => g.lastIdx + 1)).sum = coldRootSlotsAt st3 c :=
        filter_set_map_sum_eq st3.groups hpPos pg' (fun g => (g.sc == c) && isColdRootGroup g)
          (fun g => g.lastIdx + 1)
          (by unfold isColdRootGroup; rw [hpg'_sc, hpg'_li, hpg'_mp]) (by rw [hpg'_li])
      have hcr_eq : coldRootSlotsAt st' c = coldRootSlotsAt st3 c := by
        unfold coldRootSlotsAt; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hcr_set]
        simp [hch_cr]; rfl
      rw [hcr_eq]
      rcases ih_cr c hc48 with heq | ⟨h9, h27, hin, hle⟩
      · exact Or.inl (heq.trans (hcr2 c))
      · rw [hrel2.2.1] at hin; rw [hu2 c] at hle; exact Or.inr ⟨h9, h27, hin, hle⟩
    · have hcs_set : (((st3.groups.set pPos pg').filter (fun g => (g.sc == c) && isColdSmallNested g)).map
          (fun g => g.lastIdx + 1)).sum = coldSmallNestedSlotsAt st3 c :=
        filter_set_map_sum_eq st3.groups hpPos pg' (fun g => (g.sc == c) && isColdSmallNested g)
          (fun g => g.lastIdx + 1)
          (by unfold isColdSmallNested; rw [hpg'_sc, hpg'_li, hpg'_mp]) (by rw [hpg'_li])
      have hne : (childG.sc == c) = false := beq_false_of_ne (by rw [hch_sc]; omega)
      have h3 : coldSmallNestedSlotsAt st3 c = coldSmallNestedSlotsAt st c := ((ih_cs c).1 (by omega)).trans (hcs2 c)
      unfold coldSmallNestedSlotsAt; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hcs_set]
      simp [hne, h3]; rfl
    · have hcs_set : (((st3.groups.set pPos pg').filter (fun g => (g.sc == c) && isColdSmallNested g)).map
          (fun g => g.lastIdx + 1)).sum = coldSmallNestedSlotsAt st3 c :=
        filter_set_map_sum_eq st3.groups hpPos pg' (fun g => (g.sc == c) && isColdSmallNested g)
          (fun g => g.lastIdx + 1)
          (by unfold isColdSmallNested; rw [hpg'_sc, hpg'_li, hpg'_mp]) (by rw [hpg'_li])
      have h3 : coldSmallNestedSlotsAt st3 c = coldSmallNestedSlotsAt st c := ((ih_cs c).1 (by omega)).trans (hcs2 c)
      unfold coldSmallNestedSlotsAt; rw [hgrps', List.filter_append, List.map_append, List.sum_append, hcs_set, h3]
      by_cases hcs_eq : sc = c
      · subst hcs_eq
        obtain ⟨_, _, _, _, hcold_imp⟩ := newSmallNested_valid (inUse := (st.usageByClass.getD sc 0#64).toNat) hc8
        by_cases hb : isColdSmallNested childG = true
        · have hne_b0 : cnt ≠ smallB0Cnt sc := by
            unfold isColdSmallNested at hb; rw [hch_mp, hch_sc, hch_li1] at hb; simp at hb; exact hb.2
          obtain ⟨h1, hin124⟩ := hcold_imp (hcnt_eq ▸ hne_b0); right; refine ⟨h1, hin124, ?_⟩
          have hle := coldSmallNestedSlotsAt_le_usageAtSc st sc
          simp only [hch_sc, beq_self_eq_true, hb, Bool.and_self, List.filter_cons, ↓reduceIte,
            List.filter_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          change coldSmallNestedSlotsAt st sc + (childG.lastIdx + 1 + 0) ≤ usageAtSc st sc + 31; omega
        · left; simp [hch_sc, Bool.eq_false_iff.mpr hb]; rfl
      · left; simp [hch_sc, beq_false_of_ne hcs_eq]; rfl

/-! ## 2. Parametric Nested Parent Cap & `slabBounds_of_paidUserSlotsAt` -/

theorem nestedParentSlotsAt_le_capAt {slack : Nat} {st : MallocngState} {paid : List Nat}
    (hinv : MallocngStateInv st) (hpool : PoolStructInv st)
    (hrv : ∀ g ∈ st.groups, RootGroupValid g) (hmed : ∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc st c ≤ 159)
    (hsnc : ∀ g ∈ st.groups, SmallNestedChildValid st g)
    (hcs : ∀ c ≤ 8, coldSmallNestedSlotsAt st c ≤ if 1 ≤ c then 154 else 0)
    (hu_s : ∀ s ≤ 6, usageAtSc st s ≤ paid.getD s 0 + slack) :
    (∀ r, nestedParentSlotsAt st r ≤ nestedParentCapAt slack paid r) ∧
    (st.groups.filter (·.mapPages == 0)).length ≤
      1173 + ((List.range 7).map (fun s => (paid.getD s 0 + slack) / smallB0Cnt s)).sum := by
  have hgid_nd := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgw_all := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpar_inv := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let isB0Small (g : GroupDesc) : Bool :=
    (g.mapPages == 0) && decide (g.sc ≤ 6) && (g.lastIdx + 1 == smallB0Cnt g.sc)
  let isOtherNested (g : GroupDesc) : Bool := (g.mapPages == 0) && !isB0Small g
  have hchild_props : ∀ cg ∈ st.groups, cg.mapPages = 0 →
      ∃ pg ∈ st.groups, ∃ idx, cg.parentSlot = some (pg.groupId, idx) ∧
        14 ≤ pg.sc ∧ pg.sc ≤ 23 ∧
        (cg.sc ∈ [7, 8] → cg.lastIdx + 1 ≠ smallB0Cnt cg.sc) ∧
        (isB0Small cg = true →
          pg.sc = (if cg.sc = 0 then 15 else if cg.sc ≤ 2 then 19 else 23)) := by
    intro cg hcg_m hmp
    have hps_ne : cg.parentSlot ≠ none := fun hn => by
      have := (hgw_all cg hcg_m).2.2.2.2.2.2.2.2.2.2.1.mp hn; omega
    cases hps : cg.parentSlot with
    | none => exact False.elim (hps_ne hps)
    | some pair =>
      rcases pair with ⟨pid, pidx⟩
      obtain ⟨pg, hpg_m, hpg_id, hpidx, preq, off, hsl⟩ := hpar_inv cg hcg_m pid pidx hps
      have hpsc23 := (hpool.nested_gid_lt cg hcg_m pg hpg_m pidx (hpg_id ▸ hps)).2
      have hpsc48 : pg.sc < 48 := by omega
      have hpg_multi : pg.lastIdx ≠ 0 ∨ pg.mapPages = 0 := by
        by_cases hpm : pg.mapPages = 0
        · exact Or.inr hpm
        · refine Or.inl fun h0 => ?_
          have h4096 := (hrv pg hpg_m hpsc48 (by omega)).2.1
          have hw23 := (by decide : ∀ s : Fin 24, steadyRootSlotWeight s.val ≤ 4064) ⟨pg.sc, by omega⟩
          rw [h0] at h4096; dsimp only [] at hw23; omega
      have hpg_str : pg.stride = sizeClassStride pg.sc :=
        groupStride_multi_slot hpsc48 hpg_multi
      have hcg_nb := hpool.nested_sc_bound cg hcg_m hmp
      have hcg_str : cg.stride = sizeClassStride cg.sc :=
        groupStride_multi_slot (by omega) (Or.inr hmp)
      have hcg_fit := (hgw_all cg hcg_m).2.2.2.2.2.2.2.2.2.2.2.2.1 hmp
      have hw := groupWf_slot (hgw_all pg hpg_m) pidx hpidx; rw [hsl] at hw
      obtain ⟨cg', hcg'_m, hcg'_id, _, _, _, _, _, hpreq_eq⟩ := hw.2.2.2.2
      obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hcg_m
      obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hcg'_m
      cases nodup_getElem_inj GroupDesc.groupId hgid_nd hi1 hi2 hcg'_id.symm
      have hfit_p : ((st.groups[i1]'hi1).lastIdx + 1) * sizeClassStride (st.groups[i1]'hi1).sc + 16 ≤
          sizeClassStride pg.sc := by
        have h1 := hw.2.2.2.1; have h2 := hcg_fit.2.1
        rw [hcg_str] at h2; rw [hpg_str] at h1; omega
      have hpsc14 : 14 ≤ pg.sc := Classical.byContradiction fun hlt14 => by
        have h320 := (by decide : ∀ r : Fin 14, sizeClassStride r.val ≤ 320) ⟨pg.sc, by omega⟩
        dsimp only [] at h320
        by_cases h8 : (st.groups[i1]'hi1).sc ≤ 8
        · have := (hsnc _ hcg_m hmp h8).2.1; omega
        · have hs9 : 9 ≤ (st.groups[i1]'hi1).sc ∧ (st.groups[i1]'hi1).sc < 20 := ⟨by omega, by omega⟩
          have h160 := (by decide : ∀ s : Fin 20, 9 ≤ s.val → 160 ≤ sizeClassStride s.val)
            ⟨(st.groups[i1]'hi1).sc, hs9.2⟩ hs9.1
          dsimp only [] at h160
          have hmul : 2 * 160 ≤ ((st.groups[i1]'hi1).lastIdx + 1) * sizeClassStride (st.groups[i1]'hi1).sc :=
            Nat.mul_le_mul (by have := hcg_nb.2.2.2; omega) h160
          omega
      have hnot78 : (st.groups[i1]'hi1).sc ∈ [7, 8] →
          (st.groups[i1]'hi1).lastIdx + 1 ≠ smallB0Cnt (st.groups[i1]'hi1).sc := by
        intro hm78 heq_b0
        have h2032 := (by decide : ∀ r : Fin 24, sizeClassStride r.val ≤ 2032) ⟨pg.sc, by omega⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm78
        have hs7 : 7 ≤ (st.groups[i1]'hi1).sc ∧ (st.groups[i1]'hi1).sc < 9 := by
          rcases hm78 with h | h <;> omega
        have hgt := (by decide : ∀ s : Fin 9, 7 ≤ s.val → 2033 ≤ smallB0Cnt s.val * sizeClassStride s.val + 16)
          ⟨(st.groups[i1]'hi1).sc, hs7.2⟩ hs7.1
        dsimp only [] at h2032 hgt; rw [heq_b0] at hfit_p; omega
      have hps_id : (st.groups[i1]'hi1).parentSlot = some (pg.groupId, pidx) := by
        rw [hpg_id]; exact hps
      refine ⟨pg, hpg_m, pidx, by rw [hpg_id], hpsc14, hpsc23, hnot78, fun hb => ?_⟩
      simp only [isB0Small, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
      have hle_T := (hsnc _ hcg_m hmp (by omega)).2.2.2 hb.1.2 hb.2 pg hpg_m pidx hps_id
      have hge_T := (by decide : ∀ (s : Fin 7) (r : Fin 24),
        smallB0Cnt s.val * sizeClassStride s.val + 16 ≤ sizeClassStride r.val →
        (if s.val = 0 then 15 else if s.val ≤ 2 then 19 else 23) ≤ r.val)
        ⟨(st.groups[i1]'hi1).sc, by omega⟩ ⟨pg.sc, by omega⟩ (hb.2 ▸ hfit_p)
      dsimp only [] at hge_T; omega
  have hfilter_imp_len : ∀ (p q : GroupDesc → Bool) (xs : List GroupDesc),
      (∀ g ∈ xs, p g = true → q g = true) → (xs.filter p).length ≤ (xs.filter q).length := by
    intro p q xs; induction xs with
    | nil => simp
    | cons x tl ih =>
      intro h; have htl := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      by_cases hp : p x = true
      · simp [hp, h x List.mem_cons_self hp, htl]
      · cases hq : q x <;> simp [Bool.eq_false_iff.mpr hp, hq] <;> omega
  have hother_le : (st.groups.filter isOtherNested).length ≤ 1173 := by
    have hsum := filter_sum_by_sc isOtherNested (fun _ => 1) 1 19 st.groups fun g hg hb => by
      simp only [isOtherNested, isB0Small, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
      have hnb := hpool.nested_sc_bound g hg hb.1
      refine ⟨?_, by omega⟩
      by_cases hz : g.sc = 0
      · have h30 := (hsnc g hg hb.1 (by omega)).2.2.1 hz
        simp [hb.1, hz, h30] at hb; exact absurd (rfl : 30 = smallB0Cnt 0) hb
      · omega
    rw [map_one_sum] at hsum; rw [hsum]
    refine Nat.le_trans (list_map_sum_le _ (fun c => if c ≤ 8 then 38 else 79) _ fun c hc => ?_) (by decide)
    rw [map_one_sum]; have hcr := List.mem_range'.mp hc
    by_cases hc8 : c ≤ 8
    · simp only [hc8, ↓reduceIte]
      have hsub := hfilter_imp_len (fun g => (g.sc == c) && isOtherNested g)
        (fun g => (g.sc == c) && isColdSmallNested g) st.groups fun g hg hb => by
          simp only [isOtherNested, isB0Small, isColdSmallNested, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb ⊢
          refine ⟨hb.1, ⟨⟨hb.2.1, decide_eq_true (hb.1 ▸ hc8)⟩, ?_⟩⟩
          by_cases h6 : c ≤ 6
          · simp [hb.2.1, decide_eq_true (hb.1 ▸ h6)] at hb; exact beq_false_of_ne hb.2
          · obtain ⟨_, _, _, _, _, _, hn78, _⟩ := hchild_props g hg hb.2.1
            exact beq_false_of_ne (hn78 (by simp; omega))
      have h4 := filter_len_mul_le_sum 4 (fun g => (g.sc == c) && isColdSmallNested g)
        (fun g => g.lastIdx + 1) st.groups fun g hg hb => by
          simp only [isColdSmallNested, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
          exact (hsnc g hg hb.2.1.1 hb.2.1.2).1
      have hcs_c := hcs c hc8; simp only [show 1 ≤ c by omega, ↓reduceIte] at hcs_c
      unfold coldSmallNestedSlotsAt at hcs_c; omega
    · simp only [hc8, ↓reduceIte]
      have hsub := hfilter_imp_len (fun g => (g.sc == c) && isOtherNested g)
        (fun g => (g.sc == c) && (g.mapPages == 0)) st.groups fun g _ hb => by
          simp only [isOtherNested, Bool.and_eq_true] at hb ⊢; exact ⟨hb.1, hb.2.1⟩
      have h2 := filter_len_mul_le_sum 2 (fun g => (g.sc == c) && (g.mapPages == 0))
        (fun g => g.lastIdx + 1) st.groups fun g hg hb => by
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          have := (hpool.nested_sc_bound g hg hb.2).2.2.2; omega
      have hm_c := hmed c (by omega) (by omega); unfold nestedSlotsAtSc at hm_c; omega
  have hb0_le : ∀ s ≤ 6, (st.groups.filter (fun g => (g.sc == s) && isB0Small g)).length ≤
      (paid.getD s 0 + slack) / smallB0Cnt s := fun s hs6 => by
    have hpos : 0 < smallB0Cnt s := by
      have := (by decide : ∀ x : Fin 7, 18 ≤ smallB0Cnt x.val) ⟨s, by omega⟩; dsimp only [] at this; omega
    rw [Nat.le_div_iff_mul_le hpos, Nat.mul_comm]
    have hmul := filter_len_mul_le_sum (smallB0Cnt s) (fun g => (g.sc == s) && isB0Small g)
      (fun g => g.lastIdx + 1) st.groups fun g _ hb => by
        simp only [isB0Small, Bool.and_eq_true, beq_iff_eq] at hb; rw [hb.1] at hb; omega
    have hsub := filter_sub_sum_le (fun g => (g.sc == s) && isB0Small g) (·.sc == s) (fun g => g.lastIdx + 1)
      st.groups fun _ _ hb => (Bool.and_eq_true _ _).mp hb |>.1
    have hu := hu_s s hs6; unfold usageAtSc at hu; omega
  refine ⟨fun r => ?_, ?_⟩
  · let lhs := (st.groups.filter (fun g : GroupDesc => g.sc == r)).flatMap groupNestedChildIds
    have hlhs_len : lhs.length = nestedParentSlotsAt st r := by
      unfold lhs nestedParentSlotsAt; rw [List.length_flatMap]; congr 1
      exact List.map_congr_left fun g _ => groupNestedChildIds_length g
    have hlhs_nd : lhs.Nodup := (flatMap_filter_sublist _ _ st.groups).nodup (allNestedChildIds_nodup hinv)
    rw [← hlhs_len]; unfold nestedParentCapAt nestedParentCapWith
    by_cases hr : 14 ≤ r ∧ r ≤ 23
    · simp only [hr, and_self, ↓reduceIte]
      let pPar (g : GroupDesc) : Bool :=
        isB0Small g && (r == if g.sc = 0 then 15 else if g.sc ≤ 2 then 19 else 23)
      have hsub : lhs.length ≤
          ((st.groups.filter isOtherNested ++ st.groups.filter pPar).map GroupDesc.groupId).length := by
        refine nodup_len_le_of_sub hlhs_nd fun cgid hm => ?_
        obtain ⟨pg, hpg_f, hcid⟩ := List.mem_flatMap.mp hm
        have hpg_m := (List.mem_filter.mp hpg_f).1
        have hpg_r : pg.sc = r := by simpa using (List.mem_filter.mp hpg_f).2
        obtain ⟨idx, hidx, _, _, hsl⟩ := (groupNestedChildIds_mem_iff pg cgid).mp hcid
        have hw := groupWf_slot (hgw_all pg hpg_m) idx hidx; rw [hsl] at hw
        obtain ⟨cg, hcg_m, hcg_id, _, hcg_mp, hcg_ps, _⟩ := hw.2.2.2.2
        obtain ⟨pg0, hpg0_m, idx0, hps0, _, _, _, hb0_par⟩ := hchild_props cg hcg_m hcg_mp
        obtain ⟨p1, hp1, rfl⟩ := List.getElem_of_mem hpg_m
        obtain ⟨p2, hp2, rfl⟩ := List.getElem_of_mem hpg0_m
        rw [hcg_ps] at hps0; injection hps0 with hp_eq; injection hp_eq with hid_eq _
        cases nodup_getElem_inj GroupDesc.groupId hgid_nd hp1 hp2 hid_eq
        rw [List.map_append, List.mem_append]
        by_cases hb0 : isB0Small cg = true
        · exact Or.inr (List.mem_map.mpr ⟨cg, List.mem_filter.mpr
            ⟨hcg_m, by simp [pPar, hb0, hpg_r.symm.trans (hb0_par hb0)]⟩, hcg_id⟩)
        · exact Or.inl (List.mem_map.mpr ⟨cg, List.mem_filter.mpr
            ⟨hcg_m, by simp [isOtherNested, hcg_mp, Bool.eq_false_iff.mpr hb0]⟩, hcg_id⟩)
      rw [List.length_map, List.length_append] at hsub
      have hpPar_sum := filter_sum_by_sc pPar (fun _ => 1) 0 7 st.groups fun g _ hb => by
        simp only [pPar, isB0Small, Bool.and_eq_true, decide_eq_true_eq] at hb; omega
      rw [map_one_sum, ← List.range_eq_range'] at hpPar_sum
      let parOf (s : Nat) : Nat := if s = 0 then 15 else if s ≤ 2 then 19 else 23
      have hpPar_le : (st.groups.filter pPar).length ≤
          ((List.range 7).map (fun s => if r = parOf s then (paid.getD s 0 + slack) / smallB0Cnt s else 0)).sum := by
        rw [hpPar_sum]; refine list_map_sum_le _ _ _ fun s hs => ?_
        rw [map_one_sum]; have hsr := List.mem_range.mp hs
        by_cases he : r = parOf s
        · simp only [he, ↓reduceIte]
          exact Nat.le_trans (hfilter_imp_len (fun g => (g.sc == s) && pPar g)
            (fun g => (g.sc == s) && isB0Small g) st.groups fun g _ hb => by
              simp only [pPar, Bool.and_eq_true] at hb ⊢; exact ⟨hb.1, hb.2.1⟩) (hb0_le s (by omega))
        · simp only [he, ↓reduceIte, Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro g _ hb; simp only [pPar, Bool.and_eq_true, beq_iff_eq] at hb
          exact he (hb.2.2.trans (by dsimp only [parOf]; rw [hb.1]))
      have hp_eval : parOf 0 = 15 ∧ parOf 1 = 19 ∧ parOf 2 = 19 ∧ parOf 3 = 23 ∧
          parOf 4 = 23 ∧ parOf 5 = 23 ∧ parOf 6 = 23 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hc_eval : smallB0Cnt 0 = 30 ∧ smallB0Cnt 1 = 31 ∧ smallB0Cnt 2 = 20 ∧ smallB0Cnt 3 = 31 ∧
          smallB0Cnt 4 = 25 ∧ smallB0Cnt 5 = 21 ∧ smallB0Cnt 6 = 18 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl] at hpPar_le
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hp_eval.1, hp_eval.2.1, hp_eval.2.2.1, hp_eval.2.2.2.1, hp_eval.2.2.2.2.1, hp_eval.2.2.2.2.2.1, hp_eval.2.2.2.2.2.2,
        hc_eval.1, hc_eval.2.1, hc_eval.2.2.1, hc_eval.2.2.2.1, hc_eval.2.2.2.2.1, hc_eval.2.2.2.2.2.1, hc_eval.2.2.2.2.2.2] at hpPar_le
      by_cases e15 : r = 15
      · subst e15; simp only [↓reduceIte, Nat.reduceEqDiff] at hpPar_le ⊢; omega
      · by_cases e19 : r = 19
        · subst e19; simp only [↓reduceIte, Nat.reduceEqDiff] at hpPar_le ⊢; omega
        · by_cases e23 : r = 23
          · subst e23; simp only [↓reduceIte, Nat.reduceEqDiff] at hpPar_le ⊢; omega
          · simp only [↓reduceIte, e15, e19, e23] at hpPar_le ⊢; omega
    · simp only [hr, ↓reduceIte, Nat.le_zero, List.length_eq_zero_iff]
      refine List.eq_nil_iff_forall_not_mem.mpr fun cgid hm => hr ?_
      obtain ⟨pg, hpg_f, hcid⟩ := List.mem_flatMap.mp hm
      have hpg_m := (List.mem_filter.mp hpg_f).1
      have hpg_r : pg.sc = r := by simpa using (List.mem_filter.mp hpg_f).2
      obtain ⟨idx, hidx, _, _, hsl⟩ := (groupNestedChildIds_mem_iff pg cgid).mp hcid
      have hw := groupWf_slot (hgw_all pg hpg_m) idx hidx; rw [hsl] at hw
      obtain ⟨cg, hcg_m, _, _, hcg_mp, hcg_ps, _⟩ := hw.2.2.2.2
      obtain ⟨pg0, hpg0_m, _, hps0, h14, h23, _, _⟩ := hchild_props cg hcg_m hcg_mp
      obtain ⟨p1, hp1, rfl⟩ := List.getElem_of_mem hpg_m
      obtain ⟨p2, hp2, rfl⟩ := List.getElem_of_mem hpg0_m
      rw [hcg_ps] at hps0; injection hps0 with hp_eq; injection hp_eq with hid_eq _
      cases nodup_getElem_inj GroupDesc.groupId hgid_nd hp1 hp2 hid_eq; omega
  · have hpart : (st.groups.filter (·.mapPages == 0)).length =
        (st.groups.filter isOtherNested).length + (st.groups.filter isB0Small).length := by
      have hp := filter_len_partition isB0Small (st.groups.filter (·.mapPages == 0))
      rw [List.filter_filter, List.filter_filter] at hp
      have he1 : (fun a => isB0Small a && (a.mapPages == 0)) = isB0Small :=
        funext fun g => by unfold isB0Small; cases (g.mapPages == 0) <;> simp
      have he2 : (fun a => (!isB0Small a) && (a.mapPages == 0)) = isOtherNested :=
        funext fun g => by unfold isOtherNested; rw [Bool.and_comm]
      rw [he1, he2] at hp; omega
    have hb0_sum := filter_sum_by_sc isB0Small (fun _ => 1) 0 7 st.groups fun g _ hb => by
      simp only [isB0Small, Bool.and_eq_true, decide_eq_true_eq] at hb; omega
    rw [map_one_sum, ← List.range_eq_range'] at hb0_sum
    have hb0_tot : (st.groups.filter isB0Small).length ≤
        ((List.range 7).map (fun s => (paid.getD s 0 + slack) / smallB0Cnt s)).sum := by
      rw [hb0_sum]; refine list_map_sum_le _ _ _ fun s hs => ?_
      rw [map_one_sum]; exact hb0_le s (by have := List.mem_range.mp hs; omega)
    omega

private theorem map_mul_const_sum {α : Type} (f : α → Nat) (k : Nat) :
    ∀ (xs : List α), (xs.map (fun x => f x * k)).sum = (xs.map f).sum * k
  | [] => by simp
  | _ :: tl => by simp [map_mul_const_sum f k tl, Nat.add_mul]

private theorem const_mul_map_sum {α : Type} (k : Nat) (f : α → Nat) :
    ∀ (xs : List α), k * (xs.map f).sum = (xs.map (fun x => k * f x)).sum
  | [] => by simp
  | _ :: tl => by simp [const_mul_map_sum k f tl, Nat.mul_add]

private theorem map_const_sum {α : Type} (v : Nat) :
    ∀ (xs : List α), (xs.map (fun _ => v)).sum = xs.length * v
  | [] => by simp
  | _ :: tl => by simp [map_const_sum v tl, Nat.add_mul]; omega

private theorem map_add_sum {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum
  | [] => by simp
  | _ :: tl => by simp [map_add_sum f g tl]; omega

private theorem getD_0_to_6_sum_le (xs : List Nat) :
    xs.getD 0 0 + xs.getD 1 0 + xs.getD 2 0 + xs.getD 3 0 + xs.getD 4 0 + xs.getD 5 0 + xs.getD 6 0 ≤ xs.sum := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;> simp [List.getD] <;> omega

private theorem steadyRootSlotWeight_sum_7_17 :
    ((List.range' 7 11).map steadyRootSlotWeight).sum = 7848 := by decide

private theorem steadyRootSlotWeight_sum_18_27 :
    ((List.range' 18 10).map steadyRootSlotWeight).sum = 40736 := by decide

private theorem steadyRootSlotWeight_sum_28_36 :
    ((List.range' 28 9).map steadyRootSlotWeight).sum = 186496 := by decide

private theorem steadyRootSlotWeight_sum_37_47 :
    ((List.range' 37 11).map steadyRootSlotWeight).sum = 1355904 := by decide

private theorem exactMaxRootCnt_weight_sum_28_47 :
    ((List.range' 28 20).map (fun c => exactMaxRootCnt c * steadyRootSlotWeight c)).sum = 25938048 := by decide

private theorem exactMaxRootCnt_sum_28_47 :
    ((List.range' 28 20).map exactMaxRootCnt).sum = 444 := by decide

private theorem tempSlackAt_weight_sum_7_27 (cfg : SlabPoolProfile) (hb : cfg.useBurst = true) :
    ((List.range' 7 21).map (fun c => cfg.tempSlackAt c * steadyRootSlotWeight c)).sum =
      7848 * cfg.smallSlack0_6 + 40736 * (cfg.maxTempUsed + cfg.med1TempMax + 32) := by
  rw [show List.range' 7 21 = List.range' 7 11 ++ List.range' 18 10 from rfl,
    List.map_append, List.sum_append]
  have h1 : ((List.range' 7 11).map (fun c => cfg.tempSlackAt c * steadyRootSlotWeight c)).sum =
      cfg.smallSlack0_6 * ((List.range' 7 11).map steadyRootSlotWeight).sum := by
    rw [const_mul_map_sum]
    exact congrArg List.sum (List.map_congr_left fun c hc => by
      have hm := List.mem_range'.mp hc
      unfold SlabPoolProfile.tempSlackAt SlabPoolProfile.smallSlack0_6
      simp [hb, show c ≤ 17 by omega])
  have h2 : ((List.range' 18 10).map (fun c => cfg.tempSlackAt c * steadyRootSlotWeight c)).sum =
      (cfg.maxTempUsed + cfg.med1TempMax + 32) * ((List.range' 18 10).map steadyRootSlotWeight).sum := by
    rw [const_mul_map_sum]
    exact congrArg List.sum (List.map_congr_left fun c hc => by
      have hm := List.mem_range'.mp hc
      unfold SlabPoolProfile.tempSlackAt
      simp [hb, show ¬ c ≤ 17 by omega, show c ≤ 27 by omega])
  rw [h1, h2, steadyRootSlotWeight_sum_7_17, steadyRootSlotWeight_sum_18_27]; omega

private theorem tempSlackAt_weight_sum_28_47 (cfg : SlabPoolProfile) (hb : cfg.useBurst = true) :
    ((List.range' 28 20).map (fun c => cfg.tempSlackAt c * steadyRootSlotWeight c)).sum =
      1542400 * cfg.maxTempUsed + 186496 * cfg.med2TempMax + 25938048 := by
  have heq1 : ((List.range' 28 20).map (fun c => cfg.tempSlackAt c * steadyRootSlotWeight c)).sum =
      ((List.range' 28 20).map (fun c =>
        (cfg.maxTempUsed + (if c ≤ 36 then cfg.med2TempMax else 0)) * steadyRootSlotWeight c +
        exactMaxRootCnt c * steadyRootSlotWeight c)).sum :=
    congrArg List.sum (List.map_congr_left fun c hc => by
      have hm := List.mem_range'.mp hc
      unfold SlabPoolProfile.tempSlackAt
      simp only [hb, ↓reduceIte, show ¬ c ≤ 17 by omega, show ¬ c ≤ 27 by omega]
      by_cases h36 : c ≤ 36 <;> simp [h36, Nat.add_mul])
  rw [heq1, map_add_sum, exactMaxRootCnt_weight_sum_28_47,
    show List.range' 28 20 = List.range' 28 9 ++ List.range' 37 11 from rfl,
    List.map_append, List.sum_append]
  have h28 : ((List.range' 28 9).map (fun c =>
      (cfg.maxTempUsed + (if c ≤ 36 then cfg.med2TempMax else 0)) * steadyRootSlotWeight c)).sum =
      (cfg.maxTempUsed + cfg.med2TempMax) * ((List.range' 28 9).map steadyRootSlotWeight).sum := by
    rw [const_mul_map_sum]
    exact congrArg List.sum (List.map_congr_left fun c hc => by
      have hm := List.mem_range'.mp hc; simp [show c ≤ 36 by omega])
  have h37 : ((List.range' 37 11).map (fun c =>
      (cfg.maxTempUsed + (if c ≤ 36 then cfg.med2TempMax else 0)) * steadyRootSlotWeight c)).sum =
      cfg.maxTempUsed * ((List.range' 37 11).map steadyRootSlotWeight).sum := by
    rw [const_mul_map_sum]
    exact congrArg List.sum (List.map_congr_left fun c hc => by
      have hm := List.mem_range'.mp hc; simp [show ¬ c ≤ 36 by omega])
  rw [h28, h37, steadyRootSlotWeight_sum_28_36, steadyRootSlotWeight_sum_37_47]; omega

private theorem tempSlackAt_sum_28_47 (cfg : SlabPoolProfile) (hb : cfg.useBurst = true) :
    ((List.range' 28 20).map (fun c => cfg.tempSlackAt c)).sum =
      20 * cfg.maxTempUsed + 9 * cfg.med2TempMax + 444 := by
  have heq1 : ((List.range' 28 20).map (fun c => cfg.tempSlackAt c)).sum =
      ((List.range' 28 20).map (fun c =>
        (cfg.maxTempUsed + (if c ≤ 36 then cfg.med2TempMax else 0)) + exactMaxRootCnt c)).sum :=
    congrArg List.sum (List.map_congr_left fun c hc => by
      have hm := List.mem_range'.mp hc
      unfold SlabPoolProfile.tempSlackAt
      simp only [hb, ↓reduceIte, show ¬ c ≤ 17 by omega, show ¬ c ≤ 27 by omega]
      by_cases h36 : c ≤ 36 <;> simp [h36])
  rw [heq1, map_add_sum, exactMaxRootCnt_sum_28_47,
    show List.range' 28 20 = List.range' 28 9 ++ List.range' 37 11 from rfl,
    List.map_append, List.sum_append]
  have h28 : ((List.range' 28 9).map (fun c => cfg.maxTempUsed + (if c ≤ 36 then cfg.med2TempMax else 0))).sum =
      9 * (cfg.maxTempUsed + cfg.med2TempMax) := by
    have : (List.range' 28 9).map (fun c => cfg.maxTempUsed + (if c ≤ 36 then cfg.med2TempMax else 0)) =
        (List.range' 28 9).map (fun _ => cfg.maxTempUsed + cfg.med2TempMax) :=
      List.map_congr_left fun c hc => by have hm := List.mem_range'.mp hc; simp [show c ≤ 36 by omega]
    rw [this, map_const_sum, List.length_range']
  have h37 : ((List.range' 37 11).map (fun c => cfg.maxTempUsed + (if c ≤ 36 then cfg.med2TempMax else 0))).sum =
      11 * cfg.maxTempUsed := by
    have : (List.range' 37 11).map (fun c => cfg.maxTempUsed + (if c ≤ 36 then cfg.med2TempMax else 0)) =
        (List.range' 37 11).map (fun _ => cfg.maxTempUsed) :=
      List.map_congr_left fun c hc => by have hm := List.mem_range'.mp hc; simp [show ¬ c ≤ 36 by omega]
    rw [this, map_const_sum, List.length_range']
  rw [h28, h37]; omega

theorem slabBounds_of_paidUserSlotsAt {cfg : SlabPoolProfile} {st : MallocngState} {paid : List Nat}
    (hcfg : cfg.Valid)
    (hinv : MallocngStateInv st) (hpool : PoolStructInv st)
    (hrv : ∀ g ∈ st.groups, RootGroupValid g) (hsnc : ∀ g ∈ st.groups, SmallNestedChildValid st g)
    (hmed : ∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc st c ≤ 159)
    (hcr : ∀ c < 48, coldRootSlotsAt st c ≤ if 9 ≤ c ∧ c ≤ 27 then 159 else 0)
    (hcs : ∀ c ≤ 8, coldSmallNestedSlotsAt st c ≤ if 1 ≤ c then 154 else 0)
    (hu : ∀ c < 48, usageAtSc st c ≤ paid.getD c 0 + nestedParentCapAt cfg.smallSlack0_6 paid c + cfg.tempSlackAt c)
    (hpaid_cnt : paid.sum ≤ cfg.permCountMax + cfg.structCountMax)
    (hpaid_wt : paidWeightSum paid ≤ cfg.permWeightMax + cfg.structWeightMax)
    (hmmap_cnt : (st.groups.filter (·.sc == MMAP_SC)).length ≤ cfg.mmapCountMax) :
    slottedRootPhysUsed st ≤ cfg.bounds.maxSlottedPhys ∧
    slottedMappedGroupCount st ≤ cfg.bounds.maxSlottedMappedGroups ∧
    st.groups.length ≤ cfg.maxGroups := by
  let slack := cfg.tempSlack
  let smallSlack := cfg.smallSlack0_6
  let med1Slack := cfg.maxTempUsed + cfg.med1TempMax + 32
  let paidCnt := cfg.permCountMax + cfg.structCountMax
  let paidWt := cfg.permWeightMax + cfg.structWeightMax
  let nestedMax := 1173 + (paidCnt + 7 * smallSlack) / 18
  let hwCombMax :=
    if cfg.useBurst then
      (106 * paidWt + 2429517600 + 101336 * smallSlack) / 100 +
        7848 * smallSlack + 40736 * med1Slack
    else
      (106 * paidWt + 2429517600 + 101336 * slack) / 100 + 48584 * slack
  let slottedPhysTail :=
    if cfg.useBurst then
      1542400 * cfg.maxTempUsed + 186496 * cfg.med2TempMax + 25938048
    else
      1542400 * slack
  let slottedMapTail :=
    if cfg.useBurst then
      20 * cfg.maxTempUsed + 9 * cfg.med2TempMax + 444
    else
      20 * slack
  obtain ⟨_, _, hcfg_phys, hcfg_map, hcfg_grps, _⟩ := hcfg; clear ‹_ ∧ _›
  change hwCombMax + slottedPhysTail ≤ cfg.bounds.maxSlottedPhys at hcfg_phys
  change 3021 + slottedMapTail + hwCombMax / 8192 ≤ cfg.bounds.maxSlottedMappedGroups at hcfg_map
  change cfg.bounds.maxSlottedMappedGroups + nestedMax + cfg.mmapCountMax ≤ cfg.maxGroups at hcfg_grps
  have hslack06 : ∀ s ≤ 6, cfg.tempSlackAt s = smallSlack := fun s hs => by
    unfold SlabPoolProfile.tempSlackAt
    dsimp only [smallSlack]; unfold SlabPoolProfile.smallSlack0_6
    cases cfg.useBurst <;> simp [show s ≤ 17 by omega]
  have hnested_cnt : (st.groups.filter (·.mapPages == 0)).length ≤ nestedMax := by
    have hu_s : ∀ s ≤ 6, usageAtSc st s ≤ paid.getD s 0 + smallSlack := fun s hs => by
      have := hu s (by omega); rw [hslack06 s hs] at this
      unfold nestedParentCapAt nestedParentCapWith at this
      simpa [show ¬(14 ≤ s ∧ s ≤ 23) by omega] using this
    obtain ⟨_, hnested_le⟩ := nestedParentSlotsAt_le_capAt (slack := smallSlack) hinv hpool hrv hmed hsnc hcs hu_s
    have hq18 : 18 * ((List.range 7).map (fun s => (paid.getD s 0 + smallSlack) / smallB0Cnt s)).sum ≤
        ((List.range 7).map (fun s => paid.getD s 0 + smallSlack)).sum := by
      rw [const_mul_map_sum]; refine list_map_sum_le _ _ _ fun s hs => ?_
      have hc18 := (by decide : ∀ i : Fin 7, 18 ≤ smallB0Cnt i.val) ⟨s, List.mem_range.mp hs⟩
      rw [Nat.mul_comm 18]; exact Nat.le_trans (Nat.mul_le_mul_left _ hc18) (Nat.div_mul_le_self _ _)
    have h06_sum : ((List.range 7).map (fun s => paid.getD s 0 + smallSlack)).sum ≤ paid.sum + 7 * smallSlack := by
      rw [map_add_sum]; have h1 := getD_0_to_6_sum_le paid
      have h2 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
      rw [h2] at *; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega
    dsimp only [nestedMax, paidCnt, smallSlack] at *
    generalize ((List.range 7).map (fun s => (paid.getD s 0 + cfg.smallSlack0_6) / smallB0Cnt s)).sum = qSum at hnested_le hq18; omega
  let F (c : Nat) : Nat := usageAtSc st c * steadyRootSlotWeight c
  let P (c : Nat) : Nat := paid.getD c 0 * steadyRootSlotWeight c
  have hp_split : ((List.range' 0 7).map P).sum + (((List.range' 7 21).map P).sum +
      ((List.range' 28 20).map P).sum) = paidWeightSum paid := by
    unfold paidWeightSum P
    rw [List.range_eq_range', show 48 = 7 + (21 + 20) from rfl, ← List.range'_append, ← List.range'_append,
      List.map_append, List.map_append, List.sum_append, List.sum_append]
  have hnpc : 100 * ((List.range' 7 21).map (fun c => nestedParentCapAt smallSlack paid c * steadyRootSlotWeight c)).sum ≤
      106 * ((List.range' 0 7).map P).sum + 2429517600 + 101336 * smallSlack := by
    have h := nestedParentCapWith_weight_bound 1173 smallSlack 7 21 paid (by decide) (by decide)
    dsimp only [nestedParentCapAt, P] at h ⊢
    omega
  have hw_comb_and_28 :
      ((List.range' 7 21).map F).sum + ((List.range' 28 20).map P).sum ≤ hwCombMax ∧
      ((List.range' 28 20).map F).sum ≤ ((List.range' 28 20).map P).sum + slottedPhysTail := by
    cases hb : cfg.useBurst with
    | false =>
      have hss_eq : smallSlack = slack := by
        dsimp only [smallSlack]; unfold SlabPoolProfile.smallSlack0_6; simp [hb, slack]
      have hta_eq : ∀ c, cfg.tempSlackAt c = slack := fun c => by
        unfold SlabPoolProfile.tempSlackAt; simp [hb, slack]
      have hw7_27 : ((List.range' 7 21).map F).sum ≤ ((List.range' 7 21).map P).sum +
          ((List.range' 7 21).map (fun c => nestedParentCapAt smallSlack paid c * steadyRootSlotWeight c)).sum +
          48584 * slack := by
        have hle := list_map_sum_le F (fun c => (P c + nestedParentCapAt smallSlack paid c * steadyRootSlotWeight c) +
          slack * steadyRootSlotWeight c) (List.range' 7 21) fun c hc => by
            have := Nat.mul_le_mul_right (steadyRootSlotWeight c) (hu c (by have := List.mem_range'.mp hc; omega))
            rw [hta_eq c] at this
            dsimp only [F, P, smallSlack]; rw [Nat.add_mul, Nat.add_mul] at this; exact this
        rw [map_add_sum, map_add_sum, ← const_mul_map_sum slack steadyRootSlotWeight,
          show ((List.range' 7 21).map steadyRootSlotWeight).sum = 48584 by decide] at hle
        omega
      have hw28_47 : ((List.range' 28 20).map F).sum ≤ ((List.range' 28 20).map P).sum + 1542400 * slack := by
        have hle := list_map_sum_le F (fun c => P c + slack * steadyRootSlotWeight c) (List.range' 28 20) fun c hc => by
          have hm := List.mem_range'.mp hc; have huc := hu c (by omega)
          rw [hta_eq c] at huc; unfold nestedParentCapAt nestedParentCapWith at huc
          simp only [show ¬(14 ≤ c ∧ c ≤ 23) by omega, ↓reduceIte, Nat.add_zero] at huc
          have := Nat.mul_le_mul_right (steadyRootSlotWeight c) huc; dsimp only [F, P]; rw [Nat.add_mul] at this; exact this
        rw [map_add_sum, ← const_mul_map_sum slack steadyRootSlotWeight,
          show ((List.range' 28 20).map steadyRootSlotWeight).sum = 1542400 by decide] at hle
        omega
      dsimp only [hwCombMax, slottedPhysTail, paidWt]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [hss_eq] at hnpc hw7_27; omega
    | true =>
      have hw7_27 : ((List.range' 7 21).map F).sum ≤ ((List.range' 7 21).map P).sum +
          ((List.range' 7 21).map (fun c => nestedParentCapAt smallSlack paid c * steadyRootSlotWeight c)).sum +
          (7848 * smallSlack + 40736 * med1Slack) := by
        have hle := list_map_sum_le F (fun c => (P c + nestedParentCapAt smallSlack paid c * steadyRootSlotWeight c) +
          cfg.tempSlackAt c * steadyRootSlotWeight c) (List.range' 7 21) fun c hc => by
            have := Nat.mul_le_mul_right (steadyRootSlotWeight c) (hu c (by have := List.mem_range'.mp hc; omega))
            dsimp only [F, P, smallSlack]; rw [Nat.add_mul, Nat.add_mul] at this; exact this
        rw [map_add_sum, map_add_sum, tempSlackAt_weight_sum_7_27 cfg hb] at hle
        dsimp only [smallSlack, med1Slack]; omega
      have hw28_47 : ((List.range' 28 20).map F).sum ≤ ((List.range' 28 20).map P).sum +
          (1542400 * cfg.maxTempUsed + 186496 * cfg.med2TempMax + 25938048) := by
        have hle := list_map_sum_le F (fun c => P c + cfg.tempSlackAt c * steadyRootSlotWeight c)
          (List.range' 28 20) fun c hc => by
            have hm := List.mem_range'.mp hc; have huc := hu c (by omega)
            unfold nestedParentCapAt nestedParentCapWith at huc
            simp only [show ¬(14 ≤ c ∧ c ≤ 23) by omega, ↓reduceIte, Nat.add_zero] at huc
            have := Nat.mul_le_mul_right (steadyRootSlotWeight c) huc; dsimp only [F, P]; rw [Nat.add_mul] at this; exact this
        rw [map_add_sum, tempSlackAt_weight_sum_28_47 cfg hb] at hle
        omega
      dsimp only [hwCombMax, slottedPhysTail, paidWt]
      simp only [hb, ↓reduceIte]
      omega
  obtain ⟨hw_comb, hw28_47⟩ := hw_comb_and_28
  let pMap (g : GroupDesc) : Bool := decide (g.sc < 48) && decide (0 < g.mapPages)
  have hphys_eq : slottedRootPhysUsed st = ((st.groups.filter pMap).map GroupDesc.physBytes).sum := by
    unfold slottedRootPhysUsed
    suffices h : ∀ gs : List GroupDesc, ((gs.filter (fun g => decide (g.sc < 48))).map GroupDesc.physBytes).sum =
        ((gs.filter pMap).map GroupDesc.physBytes).sum from h st.groups
    intro gs; induction gs with
    | nil => rfl
    | cons g tl ih =>
      dsimp only [pMap] at ih ⊢; simp only [List.filter_cons]
      by_cases h48 : g.sc < 48
      · by_cases hm : 0 < g.mapPages <;> simp [h48, hm, GroupDesc.physBytes, ih, show ¬0 < g.mapPages → g.mapPages = 0 by omega]
      · simp [h48, ih]
  have hphys_sc := filter_sum_by_sc pMap GroupDesc.physBytes 7 41 st.groups fun g hg hb => by
    simp only [pMap, Bool.and_eq_true, decide_eq_true_eq] at hb; exact ⟨(hrv g hg hb.1 hb.2).1, by omega⟩
  have hphys_le : slottedRootPhysUsed st ≤ cfg.bounds.maxSlottedPhys := by
    rw [hphys_eq, hphys_sc, show List.range' 7 41 = List.range' 7 21 ++ List.range' 28 20 from rfl,
      List.map_append, List.sum_append]
    have hsub : ∀ cs : List Nat, ((cs.map (fun c => ((st.groups.filter (fun g => (g.sc == c) && pMap g)).map GroupDesc.physBytes).sum)).sum) ≤ (cs.map F).sum :=
      fun cs => list_map_sum_le _ _ cs fun c _ => by
        refine Nat.le_trans (list_map_sum_le _ (fun g => (g.lastIdx + 1) * steadyRootSlotWeight c) _ fun g hg => ?_) ?_
        · obtain ⟨hgm, hgb⟩ := List.mem_filter.mp hg
          simp only [pMap, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgb
          exact hgb.1 ▸ (hrv g hgm hgb.2.1 hgb.2.2).2.2.1
        · rw [map_mul_const_sum (fun g : GroupDesc => g.lastIdx + 1) (steadyRootSlotWeight c)]; unfold F usageAtSc
          exact Nat.mul_le_mul_right _ (filter_sub_sum_le _ _ _ st.groups fun g _ hb => (Bool.and_eq_true _ _).mp hb |>.1)
    have := hsub (List.range' 7 21); have := hsub (List.range' 28 20); omega
  let isSteady (g : GroupDesc) : Bool := (!isColdRootGroup g) && pMap g
  have hmap_part : slottedMappedGroupCount st =
      (st.groups.filter isColdRootGroup).length + (st.groups.filter isSteady).length := by
    have hp := filter_len_partition isColdRootGroup (st.groups.filter pMap)
    rw [List.filter_filter, List.filter_filter] at hp
    have he1 : (fun g => isColdRootGroup g && pMap g) = isColdRootGroup := funext fun g => by
      unfold isColdRootGroup pMap; cases decide (g.sc < 48) <;> cases decide (0 < g.mapPages) <;> simp
    rw [he1] at hp; exact hp
  have hcold_le : (st.groups.filter isColdRootGroup).length ≤ 3021 := by
    have hc_sc := filter_sum_by_sc isColdRootGroup (fun _ => 1) 9 19 st.groups fun g hg hb => by
      unfold isColdRootGroup at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have := (hrv g hg hb.1.1 hb.1.2).2.2.2 hb.2; omega
    rw [map_one_sum] at hc_sc; rw [hc_sc]
    refine Nat.le_trans (list_map_sum_le _ (fun _ => 159) _ fun c hc => ?_) (by decide)
    rw [map_one_sum]; have hm := List.mem_range'.mp hc
    have h1 := filter_len_mul_le_sum 1 (fun g => (g.sc == c) && isColdRootGroup g) (fun g => g.lastIdx + 1) st.groups fun _ _ _ => by omega
    have h2 := hcr c (by omega); simp only [show 9 ≤ c ∧ c ≤ 27 by omega, and_self, ↓reduceIte] at h2
    unfold coldRootSlotsAt at h2; omega
  have hst_sc := filter_sum_by_sc isSteady (fun _ => 1) 7 41 st.groups fun g hg hb => by
    simp only [isSteady, pMap, Bool.and_eq_true, decide_eq_true_eq] at hb; exact ⟨(hrv g hg hb.2.1 hb.2.2).1, by omega⟩
  rw [map_one_sum, show List.range' 7 41 = List.range' 7 21 ++ List.range' 28 20 from rfl, List.map_append, List.sum_append] at hst_sc
  have hst7_27 : 8192 * ((List.range' 7 21).map (fun c => ((st.groups.filter (fun g => (g.sc == c) && isSteady g)).map (fun _ => 1)).sum)).sum ≤
      ((List.range' 7 21).map F).sum := by
    rw [const_mul_map_sum]; refine list_map_sum_le _ _ _ fun c _ => ?_
    rw [map_one_sum]
    refine Nat.le_trans (filter_len_mul_le_sum 8192 _ (fun g => (g.lastIdx + 1) * steadyRootSlotWeight c) st.groups fun g _ hb => ?_) ?_
    · simp only [isSteady, isColdRootGroup, pMap, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hb
      rw [← hb.1]; simp [hb.2.2.1, hb.2.2.2] at hb; omega
    · unfold F usageAtSc; rw [← map_mul_const_sum]
      exact filter_sub_sum_le _ _ _ st.groups fun g _ hb => (Bool.and_eq_true _ _).mp hb |>.1
  have hst28_47 : ((List.range' 28 20).map (fun c => ((st.groups.filter (fun g => (g.sc == c) && isSteady g)).map (fun _ => 1)).sum)).sum ≤
      ((List.range' 28 20).map (fun c => paid.getD c 0)).sum + slottedMapTail := by
    refine Nat.le_trans (list_map_sum_le _ (fun c => paid.getD c 0 + cfg.tempSlackAt c) (List.range' 28 20) fun c hc => ?_) ?_
    · rw [map_one_sum]; have hm := List.mem_range'.mp hc
      have h1 := filter_len_mul_le_sum 1 (fun g => (g.sc == c) && isSteady g) (fun g => g.lastIdx + 1) st.groups fun _ _ _ => by omega
      have h2 := filter_sub_sum_le (fun g => (g.sc == c) && isSteady g) (·.sc == c) (fun g => g.lastIdx + 1) st.groups fun _ _ hb => (Bool.and_eq_true _ _).mp hb |>.1
      have h3 := hu c (by omega); unfold nestedParentCapAt nestedParentCapWith at h3
      simp only [show ¬(14 ≤ c ∧ c ≤ 23) by omega, ↓reduceIte, Nat.add_zero] at h3
      unfold usageAtSc at h3; omega
    · rw [map_add_sum]
      suffices hst : ((List.range' 28 20).map cfg.tempSlackAt).sum = slottedMapTail by
        rw [hst]; exact Nat.le_refl _
      cases hb : cfg.useBurst with
      | false =>
        dsimp only [slottedMapTail]; simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have heq : (List.range' 28 20).map cfg.tempSlackAt = (List.range' 28 20).map (fun _ => slack) :=
          List.map_congr_left fun _ _ => by unfold SlabPoolProfile.tempSlackAt; simp [hb, slack]
        rw [heq, map_const_sum slack, List.length_range']
      | true =>
        dsimp only [slottedMapTail]; simp only [hb, ↓reduceIte]
        exact tempSlackAt_sum_28_47 cfg hb
  have hp28_8192 : 8192 * ((List.range' 28 20).map (fun c => paid.getD c 0)).sum ≤ ((List.range' 28 20).map P).sum := by
    rw [const_mul_map_sum]; refine list_map_sum_le _ _ _ fun c hc => ?_
    have hm := List.mem_range'.mp hc
    have hw8 := (by decide : ∀ s : Fin 48, 28 ≤ s.val → 8192 ≤ steadyRootSlotWeight s.val) ⟨c, by omega⟩ (by dsimp only []; omega)
    dsimp only [P] at hw8 ⊢; rw [Nat.mul_comm 8192]; exact Nat.mul_le_mul_left _ hw8
  have hmap_le : slottedMappedGroupCount st ≤ cfg.bounds.maxSlottedMappedGroups := by omega
  have hgrps_part : st.groups.length = slottedMappedGroupCount st +
      (st.groups.filter (·.mapPages == 0)).length + (st.groups.filter (·.sc == MMAP_SC)).length := by
    have hgw := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold slottedMappedGroupCount
    suffices h : ∀ gs : List GroupDesc, (∀ g ∈ gs, (g.sc < 48 ∨ g.sc = MMAP_SC) ∧ (g.sc = MMAP_SC → 0 < g.mapPages)) →
        gs.length = (gs.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))).length +
          (gs.filter (·.mapPages == 0)).length + (gs.filter (·.sc == MMAP_SC)).length from
      h st.groups fun g hg => ⟨(hgw g hg).2.2.2.2.2.2.2.2.1, fun h63 => ((hgw g hg).2.2.2.2.2.2.2.2.2.1 h63).2.1⟩
    intro gs hgs; induction gs with
    | nil => rfl
    | cons g tl ih =>
      obtain ⟨hor, hm63⟩ := hgs g List.mem_cons_self
      have htl := ih fun x hx => hgs x (List.mem_cons_of_mem _ hx)
      rcases hor with h48 | h63
      · have hn63 : (g.sc == MMAP_SC) = false := beq_false_of_ne (by unfold MMAP_SC; omega)
        by_cases hm : g.mapPages = 0 <;> simp [h48, hm, hn63, show ¬g.mapPages = 0 → 0 < g.mapPages by omega] <;> omega
      · have hm := hm63 h63
        simp [h63, show ¬MMAP_SC < 48 by decide, hm, show ¬g.mapPages = 0 by omega]; omega
  exact ⟨hphys_le, hmap_le, by omega⟩

theorem slabPoolInv_of_paidUserSlotsAt {cfg : SlabPoolProfile} {st : MallocngState}
    {paid : List Nat} {physTotal slotsTotal : Nat}
    (hcfg : cfg.Valid)
    (hinv : MallocngStateInv st) (hpool : PoolStructInv st)
    (hpc : cfg.bounds.physInit ≤ physTotal + heapPhysUsed st)
    (hsc : cfg.bounds.slotsInit ≤ slotsTotal + heapSlotsUsed st)
    (hma : st.metaAreas.length ≤ cfg.invMaxMetaAreas)
    (hrv : ∀ g ∈ st.groups, RootGroupValid g) (hsnc : ∀ g ∈ st.groups, SmallNestedChildValid st g)
    (hmed : ∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc st c ≤ 159)
    (hcr : ∀ c < 48, coldRootSlotsAt st c ≤ if 9 ≤ c ∧ c ≤ 27 then 159 else 0)
    (hcs : ∀ c ≤ 8, coldSmallNestedSlotsAt st c ≤ if 1 ≤ c then 154 else 0)
    (hu : ∀ c < 48, usageAtSc st c ≤ paid.getD c 0 + nestedParentCapAt cfg.smallSlack0_6 paid c + cfg.tempSlackAt c)
    (hpaid_cnt : paid.sum ≤ cfg.permCountMax + cfg.structCountMax)
    (hpaid_wt : paidWeightSum paid ≤ cfg.permWeightMax + cfg.structWeightMax)
    (hmmap_cnt : (st.groups.filter (·.sc == MMAP_SC)).length ≤ cfg.mmapCountMax) :
    SlabPoolInv cfg.bounds st physTotal slotsTotal := by
  obtain ⟨hphys_le, hmap_le, _⟩ :=
    slabBounds_of_paidUserSlotsAt hcfg hinv hpool hrv hsnc hmed hcr hcs hu hpaid_cnt hpaid_wt hmmap_cnt
  obtain ⟨_, _, _, _, _, _, hma_cfg, hcomb_cfg, _⟩ := hcfg
  exact ⟨hinv, hpool, hpc, hsc, by omega, hphys_le, hmap_le, by omega, hmed⟩

end VerifiedLibraries.Mallocng.Pure

end
