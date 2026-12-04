/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Common.PoolPotentialCore -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc2a

/-!
# Pure `DeserPool` Size-Class, `Vec` Growth, & `alloc_slot` Invariants (`Protocol.PoolAlloc4a`)

Part of [LibsignalBinary](../../../README.md) —
Phase 2 (Subsystem Proofs).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4a

open VerifiedLibraries.Mallocng (SlottedSizeClassChoice)
open VerifiedLibraries.Mallocng.Pure (SlotStatus GroupDesc MallocngState
  MMAP_THRESHOLD sizeClassUnits sizeClassStride sizeToClass sizeToClassFromQ
  smallCntTabBytes exactSmallCntIdx exactSmallCntIdx_lt_3 exactAllocSlotCnt
  isGuardedCntOverride isGuardedCntOverride_iff)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (isFreeSlot medIterCnt
  exactAllocSlotCnt_eq_medIterCnt proc_pageAlignUp_eq)

export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (medSlotWeight isUserSlot isNestedSlot groupUserSlots groupNestedSlots)
export LibsignalBinary.Proofs.Common.PoolPotentialCore
  (slot_len_partition OldParentClosed)

/-! ## 1. Headline Decoder Pool Budget Constants -/

@[expose] def KEY_CODEC_POOL_PHYS : Nat := 33554432
@[expose] def KEY_CODEC_SMALL_PHYS : Nat := 16777216
@[expose] def KEY_CODEC_POOL_SLOTS : Nat := 2048
@[expose] def TRY_FROM_POOL_PHYS : Nat := 67108864
@[expose] def TRY_FROM_POOL_SLOTS : Nat := 8192

/-! ## 2. `mallocng` Size-Class Slab & Nesting-DAG Bounds (`0 ≤ sc < 48`) -/

@[expose] def maxClassRootPgLen (c : Nat) : Nat :=
  if c < 7 then 0
  else if c ≤ 10 then 4096
  else if c ≤ 14 then 8192
  else if c ≤ 18 then 16384
  else if c ≤ 22 then 32768
  else if c ≤ 26 then 65536
  else if c ≤ 30 then 131072
  else if c ≤ 34 then 262144
  else if c ≤ 38 then 524288
  else if c < 48 then 1048576
  else 0

@[expose] def isMedParentSc (c : Nat) : Bool :=
  c == 15 || c == 19 || c == 23

@[expose] def minNestedCnt (c : Nat) : Nat :=
  [30, 15, 10, 7, 6, 5, 4, 7, 6, 3, 5, 2, 7, 3, 5, 2, 2, 3, 2, 2].getD c 2

@[expose] def nestedCapSumBelow15 (uCap : Nat) : Nat :=
  ((List.range 15).map (fun d => 1 + uCap / minNestedCnt d)).sum

@[expose] def maxNestedCount (uCap c : Nat) : Nat :=
  let s15 := nestedCapSumBelow15 uCap
  let g15 := 1 + (uCap + s15) / 2
  let g17 := 1 + uCap / 3
  if c < 15 then 1 + uCap / minNestedCnt c
  else if c = 15 then g15
  else if c = 17 then g17
  else if c = 19 then 1 + (uCap + s15 + g15 + g17) / 2
  else 0

@[expose] def maxNestedSumBelow (uCap n : Nat) : Nat :=
  ((List.range n).map (maxNestedCount uCap)).sum

@[expose] def maxMedRootPhysAt (uCap c : Nat) : Nat :=
  if c = 15 then 16384 + 512 * (uCap + maxNestedSumBelow uCap 15)
  else if c = 19 then 32768 + 1024 * (uCap + maxNestedSumBelow uCap 19)
  else if c = 23 then 65536 + 2048 * (uCap + maxNestedSumBelow uCap 20)
  else 0

@[expose] def nonMedRootBaseSum : Nat :=
  (((List.range 48).filter (fun c => !isMedParentSc c)).map maxClassRootPgLen).sum

theorem nonMedRootBaseSum_eq : nonMedRootBaseSum = 13500416 := by decide

/-! ## 3. Closed-Form 15-Tier `Vec<u8>` Growth Potentials -/

@[expose] def slotReqWeight (req : Nat) : Nat :=
  if req = 0 ∨ MMAP_THRESHOLD ≤ req then 0
  else
    let s0 := sizeToClass req
    let sMax := if s0 < 32 then s0 + 1 else s0
    sizeClassStride sMax + 4112

@[expose] def slotReqCnt (req : Nat) : Nat :=
  if 1 ≤ req ∧ req < MMAP_THRESHOLD then 1 else 0

private theorem sizeClassUnits_mono_fin (s1 s2 : Fin 48) :
    s1.val ≤ s2.val → sizeClassUnits s1.val ≤ sizeClassUnits s2.val := by
  revert s1 s2; decide

private theorem sizeToClassFromQ_mono {q1 q2 : Nat} (hle : q1 ≤ q2) (hq2 : q2 < 8191) :
    sizeToClassFromQ q1 ≤ sizeToClassFromQ q2 := by
  refine Classical.byContradiction fun hlt => ?_
  have h1 := VerifiedLibraries.Mallocng.Pure.sizeToClassFromQ_lt_48 (by omega : q1 < 8191)
  have h2 := VerifiedLibraries.Mallocng.Pure.sizeToClassFromQ_lt_48 hq2
  have hu2 := VerifiedLibraries.Mallocng.Pure.sizeToClassFromQ_units_ge hq2
  have hp1 := VerifiedLibraries.Mallocng.Pure.sizeToClassFromQ_prev_units_lt (by omega : q1 < 8191) (by omega)
  have hm := sizeClassUnits_mono_fin ⟨sizeToClassFromQ q2, h2⟩ ⟨sizeToClassFromQ q1 - 1, by omega⟩ (by dsimp; omega)
  dsimp only at hm; omega

private theorem sizeClassStride_mono_fin (s1 s2 : Fin 48) :
    s1.val ≤ s2.val → sizeClassStride s1.val ≤ sizeClassStride s2.val := by
  revert s1 s2; decide

theorem slotReqWeight_ge_choice {req sc : Nat} (h1 : 1 ≤ req) (hlt : req < MMAP_THRESHOLD)
    (hsc48 : sc < 48) (hch : SlottedSizeClassChoice req sc) :
    sizeClassStride sc + 4112 ≤ slotReqWeight req ∧ slotReqCnt req = 1 := by
  have hnot : ¬ (req = 0 ∨ MMAP_THRESHOLD ≤ req) := by omega
  have hs0_lt : sizeToClass req < 48 := VerifiedLibraries.Mallocng.Pure.sizeToClass_lt_48 hlt
  let sMax := if sizeToClass req < 32 then sizeToClass req + 1 else sizeToClass req
  have hsMax_lt : sMax < 48 := by dsimp [sMax]; split <;> omega
  have hsc_le : sc ≤ sMax := by
    rcases hch with rfl | ⟨h32, _, _, rfl⟩
    · dsimp [sMax]; split <;> omega
    · dsimp [sMax]; simp [h32]
  have hstr := sizeClassStride_mono_fin ⟨sc, hsc48⟩ ⟨sMax, hsMax_lt⟩ hsc_le
  unfold slotReqWeight slotReqCnt
  simp only [hnot, ↓reduceIte, h1, hlt, and_self]
  exact ⟨by dsimp [sMax] at hstr; omega, trivial⟩

theorem slotReqWeight_mono_below {r1 r2 : Nat} (h1 : 1 ≤ r1) (hle : r1 ≤ r2)
    (hlt2 : r2 < MMAP_THRESHOLD) :
    slotReqWeight r1 ≤ slotReqWeight r2 := by
  have hn1 : ¬ (r1 = 0 ∨ MMAP_THRESHOLD ≤ r1) := by omega
  have hn2 : ¬ (r2 = 0 ∨ MMAP_THRESHOLD ≤ r2) := by omega
  have hstc_le : sizeToClass r1 ≤ sizeToClass r2 :=
    sizeToClassFromQ_mono (by omega) (by unfold MMAP_THRESHOLD at hlt2; omega)
  have hs1_48 := VerifiedLibraries.Mallocng.Pure.sizeToClass_lt_48 (by omega : r1 < MMAP_THRESHOLD)
  have hs2_48 := VerifiedLibraries.Mallocng.Pure.sizeToClass_lt_48 hlt2
  let m1 := if sizeToClass r1 < 32 then sizeToClass r1 + 1 else sizeToClass r1
  let m2 := if sizeToClass r2 < 32 then sizeToClass r2 + 1 else sizeToClass r2
  have hstr := sizeClassStride_mono_fin ⟨m1, by dsimp [m1]; split <;> omega⟩
    ⟨m2, by dsimp [m2]; split <;> omega⟩ (by dsimp [m1, m2]; split <;> split <;> omega)
  unfold slotReqWeight; simp only [hn1, hn2, ↓reduceIte]
  exact Nat.add_le_add_right hstr 4112

theorem slotReqWeight_le_max (req : Nat) : slotReqWeight req ≤ 135168 := by
  by_cases h : req = 0 ∨ MMAP_THRESHOLD ≤ req
  · unfold slotReqWeight; simp [h]
  · have hm := slotReqWeight_mono_below (by omega) (by omega : req ≤ MMAP_THRESHOLD - 1)
      (by unfold MMAP_THRESHOLD; omega)
    have htop : slotReqWeight (MMAP_THRESHOLD - 1) = 135168 := by decide
    omega

@[expose] def vecGrowTierTable : List (Nat × Nat) :=
  [(8, 8320), (16, 8352), (32, 8416), (64, 8544), (128, 8864),
   (256, 9568), (512, 10912), (1024, 13664), (2048, 19104), (4096, 26912),
   (8192, 45632), (16384, 83104), (32768, 157984), (65536, 270336), (131052, 270336)]

@[expose] def vecGrowTierPot (cap : Nat) : Nat :=
  ((vecGrowTierTable.filter (fun p => decide (cap < p.1))).map Prod.snd).sum

@[expose] def vecGrowCntPot (cap : Nat) : Nat :=
  2 * (vecGrowTierTable.filter (fun p => decide (cap < p.1))).length

@[expose] def vecMmapSlackPot (cap : Nat) : Nat :=
  4096 * ([131072, 262144, 524288, 1048576, 2097152].filter (fun t => decide (cap < t))).length

theorem vecGrowPot_zero :
    vecGrowTierPot 0 = 950048 ∧ vecGrowCntPot 0 = 30 ∧ vecMmapSlackPot 0 = 20480 := by
  decide

private theorem filter_sub_sum_le_imp {α : Type} (xs : List α) (f : α → Nat)
    (p1 p2 : α → Bool) (himp : ∀ x ∈ xs, p2 x = true → p1 x = true) :
    ((xs.filter p2).map f).sum ≤ ((xs.filter p1).map f).sum := by
  induction xs with
  | nil => simp
  | cons y rest ih =>
    have ih' := ih (fun z hz => himp z (List.mem_cons_of_mem y hz))
    cases hp2 : p2 y
    · cases hp1 : p1 y <;> simp [hp2, hp1] <;> omega
    · simp [hp2, himp y List.mem_cons_self hp2]; omega

private theorem filter_sub_drop_at {α : Type} (xs : List α) (f : α → Nat)
    (p1 p2 : α → Bool) (himp : ∀ x ∈ xs, p2 x = true → p1 x = true) :
    ∀ {x0 : α}, x0 ∈ xs → p1 x0 = true → p2 x0 = false →
      ((xs.filter p2).map f).sum + f x0 ≤ ((xs.filter p1).map f).sum := by
  induction xs with
  | nil => intro x0 hx0; cases hx0
  | cons a rest ih =>
    intro x0 hx0 hp1_x0 hp2_x0
    rcases List.mem_cons.mp hx0 with rfl | hmem
    · have hm := filter_sub_sum_le_imp rest f p1 p2 (fun z hz => himp z (List.mem_cons_of_mem x0 hz))
      simp [hp2_x0, hp1_x0]; omega
    · have ih' := ih (fun z hz => himp z (List.mem_cons_of_mem a hz)) hmem hp1_x0 hp2_x0
      cases hp2 : p2 a
      · cases hp1 : p1 a <;> simp [hp2, hp1] <;> omega
      · simp [hp2, himp a List.mem_cons_self hp2]; omega

private theorem map_const_sum {α : Type} (c : Nat) (ls : List α) :
    (ls.map (fun _ => c)).sum = c * ls.length := by
  induction ls with
  | nil => rfl
  | cons _ tl ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ]; omega

private theorem tier_weight_check :
    ∀ p ∈ vecGrowTierTable, 2 * slotReqWeight (min (2 * p.1) (MMAP_THRESHOLD - 1)) ≤ p.2 := by
  decide

private theorem vecGrowTierTable_take14_chain_fin (i : Fin 13) :
    ((vecGrowTierTable.take 14)[i.val + 1]'(by simp [vecGrowTierTable]; omega)).1 ≤
      2 * ((vecGrowTierTable.take 14)[i.val]'(by simp [vecGrowTierTable]; omega)).1 := by
  revert i; decide

private theorem exists_pow2_tier {n : Nat} (h8 : 8 ≤ n) (hlt : n < 131052) :
    ∃ p0 ∈ vecGrowTierTable, p0.1 ≤ n ∧ n < 2 * p0.1 := by
  let rec go (xs : List (Nat × Nat)) (t : Nat)
      (hchain : ∀ (i : Nat) (h : i + 1 < xs.length), (xs[i + 1]'h).1 ≤ 2 * (xs[i]'(by omega)).1)
      (ht_lo : xs ≠ [] → (xs.head!).1 ≤ n)
      (ht_hi : xs ≠ [] → n < 2 * (xs.getLast!).1) :
      xs ≠ [] → ∃ p0 ∈ xs, p0.1 ≤ n ∧ n < 2 * p0.1 := fun hne => by
    match xs with
    | [] => exact absurd rfl hne
    | [a] => exact ⟨a, by simp, ht_lo hne, ht_hi hne⟩
    | a :: b :: rest =>
      by_cases hb : b.1 ≤ n
      · obtain ⟨p0, hp0, h1, h2⟩ := go (b :: rest) t
          (fun i hi => hchain (i + 1) (Nat.succ_lt_succ hi))
          (fun _ => hb) (fun _ => by simpa using ht_hi hne) (by simp)
        exact ⟨p0, List.mem_cons_of_mem a hp0, h1, h2⟩
      · have hba := hchain 0 (by simp)
        exact ⟨a, List.mem_cons_self, ht_lo hne, by simp at hba; omega⟩
  have h14 : ∀ p ∈ vecGrowTierTable.take 14, p ∈ vecGrowTierTable := fun p hp =>
    List.mem_of_mem_take hp
  obtain ⟨p0, hp0, h1, h2⟩ := go (vecGrowTierTable.take 14) 0
    (fun i hi => vecGrowTierTable_take14_chain_fin ⟨i, by simp [vecGrowTierTable] at hi; omega⟩)
    (by intro _; exact h8) (by intro _; change n < 2 * 65536; omega) (by decide)
  exact ⟨p0, h14 p0 hp0, h1, h2⟩

theorem vecGrowPot_step {oldCap len newCap : Nat}
    (hlt : oldCap < len) (hlen_cap : len ≤ 2097152)
    (hnc : Nat.max 8 (Nat.max (2 * oldCap) len) ≤ newCap) :
    vecGrowTierPot newCap + slotReqWeight len + slotReqWeight newCap ≤ vecGrowTierPot oldCap ∧
    vecGrowCntPot newCap + slotReqCnt len + slotReqCnt newCap ≤ vecGrowCntPot oldCap ∧
    (MMAP_THRESHOLD ≤ oldCap → vecMmapSlackPot newCap + 4096 ≤ vecMmapSlackPot oldCap) ∧
    (oldCap < MMAP_THRESHOLD → vecMmapSlackPot newCap ≤ vecMmapSlackPot oldCap) := by
  have hnc8 : 8 ≤ newCap := Nat.le_trans (Nat.le_max_left _ _) hnc
  have hnc2 : 2 * oldCap ≤ newCap :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hnc)
  have hnc_len : len ≤ newCap :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hnc)
  have hmmap_mono : vecMmapSlackPot newCap ≤ vecMmapSlackPot oldCap := by
    unfold vecMmapSlackPot
    have hs := filter_sub_sum_le_imp [131072, 262144, 524288, 1048576, 2097152] (fun _ => 4096)
      (fun t => decide (oldCap < t)) (fun t => decide (newCap < t))
      (fun t _ h => by simp only [decide_eq_true_eq] at h ⊢; omega)
    rwa [map_const_sum, map_const_sum] at hs
  have hmmap_step : MMAP_THRESHOLD ≤ oldCap →
      vecMmapSlackPot newCap + 4096 ≤ vecMmapSlackPot oldCap := fun hge => by
    have hex_m : ∃ t ∈ [131072, 262144, 524288, 1048576, 2097152], oldCap < t ∧ t ≤ newCap := by
      unfold MMAP_THRESHOLD at hge
      by_cases h1 : oldCap < 131072; · exact ⟨131072, by simp, h1, by omega⟩
      by_cases h2 : oldCap < 262144; · exact ⟨262144, by simp, h2, by omega⟩
      by_cases h3 : oldCap < 524288; · exact ⟨524288, by simp, h3, by omega⟩
      by_cases h4 : oldCap < 1048576; · exact ⟨1048576, by simp, h4, by omega⟩
      exact ⟨2097152, by simp, by omega, by omega⟩
    obtain ⟨t0, ht0_in, ht0_gt, ht0_le⟩ := hex_m
    have hsum := filter_sub_drop_at [131072, 262144, 524288, 1048576, 2097152] (fun _ => 4096)
      (fun t => decide (oldCap < t)) (fun t => decide (newCap < t))
      (fun t _ h => by simp only [decide_eq_true_eq] at h ⊢; omega)
      ht0_in (decide_eq_true ht0_gt) (decide_eq_false (by omega))
    unfold vecMmapSlackPot; rwa [map_const_sum, map_const_sum] at hsum
  by_cases hold_ge : MMAP_THRESHOLD ≤ oldCap
  · have htab_le : ∀ p ∈ vecGrowTierTable, p.1 ≤ 131052 := by decide
    have hfnil : ∀ c, MMAP_THRESHOLD ≤ c → vecGrowTierTable.filter (fun p => decide (c < p.1)) = [] :=
      fun c hc => List.filter_eq_nil_iff.mpr fun p hp => by
        have := htab_le p hp; unfold MMAP_THRESHOLD at hc; simp; omega
    have hw1 : slotReqWeight len = 0 := by unfold slotReqWeight; simp [show MMAP_THRESHOLD ≤ len by omega]
    have hw2 : slotReqWeight newCap = 0 := by unfold slotReqWeight; simp [show MMAP_THRESHOLD ≤ newCap by omega]
    have hc1 : slotReqCnt len = 0 := by unfold slotReqCnt; split <;> omega
    have hc2 : slotReqCnt newCap = 0 := by unfold slotReqCnt; split <;> omega
    unfold vecGrowTierPot vecGrowCntPot
    rw [hfnil newCap (by omega), hfnil oldCap hold_ge]
    exact ⟨by simp [hw1, hw2], by simp [hc1, hc2], hmmap_step, fun h => absurd h (Nat.not_lt.mpr hold_ge)⟩
  · have hold_lt : oldCap < MMAP_THRESHOLD := Nat.lt_of_not_ge hold_ge
    have hex_p : ∃ p0 ∈ vecGrowTierTable, oldCap < p0.1 ∧ p0.1 ≤ newCap ∧
        (MMAP_THRESHOLD ≤ newCap → p0.2 = 270336) ∧
        (newCap < MMAP_THRESHOLD → newCap ≤ 2 * p0.1) := by
      by_cases hn_ge : MMAP_THRESHOLD ≤ newCap
      · exact ⟨(131052, 270336), by simp [vecGrowTierTable],
          by unfold MMAP_THRESHOLD at hold_lt; exact hold_lt,
          by unfold MMAP_THRESHOLD at hn_ge; exact hn_ge, fun _ => rfl, fun h => by omega⟩
      · obtain ⟨p0, hp0, h1, h2⟩ := exists_pow2_tier hnc8 (by unfold MMAP_THRESHOLD at hn_ge; omega)
        exact ⟨p0, hp0, by omega, h1, fun h => absurd h hn_ge, fun _ => by omega⟩
    obtain ⟨p0, hp0_in, hp0_gt, hp0_le, hp0_mm, hp0_2⟩ := hex_p
    have hdrop_w := filter_sub_drop_at vecGrowTierTable Prod.snd
      (fun p => decide (oldCap < p.1)) (fun p => decide (newCap < p.1))
      (fun p _ h => by simp only [decide_eq_true_eq] at h ⊢; omega)
      hp0_in (decide_eq_true hp0_gt) (decide_eq_false (by omega))
    have hdrop_c := filter_sub_drop_at vecGrowTierTable (fun _ => 2)
      (fun p => decide (oldCap < p.1)) (fun p => decide (newCap < p.1))
      (fun p _ h => by simp only [decide_eq_true_eq] at h ⊢; omega)
      hp0_in (decide_eq_true hp0_gt) (decide_eq_false (by omega))
    have hw_chk := tier_weight_check p0 hp0_in
    have hw_cost : slotReqWeight len + slotReqWeight newCap ≤ p0.2 := by
      by_cases hnc_mm : MMAP_THRESHOLD ≤ newCap
      · have hw_nc0 : slotReqWeight newCap = 0 := by unfold slotReqWeight; simp [hnc_mm]
        have := slotReqWeight_le_max len; have := hp0_mm hnc_mm; omega
      · have hlt_nc : newCap < MMAP_THRESHOLD := Nat.lt_of_not_ge hnc_mm
        have hbd : newCap ≤ min (2 * p0.1) (MMAP_THRESHOLD - 1) := by have := hp0_2 hlt_nc; omega
        have hlt_min : min (2 * p0.1) (MMAP_THRESHOLD - 1) < MMAP_THRESHOLD := by
          have := Nat.min_le_right (2 * p0.1) (MMAP_THRESHOLD - 1); unfold MMAP_THRESHOLD at *; omega
        have := slotReqWeight_mono_below (by omega) (Nat.le_trans hnc_len hbd) hlt_min
        have := slotReqWeight_mono_below (by omega) hbd hlt_min; omega
    have hc_cost : slotReqCnt len + slotReqCnt newCap ≤ 2 := by unfold slotReqCnt; split <;> split <;> omega
    refine ⟨by unfold vecGrowTierPot; omega, by unfold vecGrowCntPot; rw [map_const_sum, map_const_sum] at hdrop_c; omega,
      fun h => absurd h (Nat.not_le.mpr hold_lt), fun _ => hmmap_mono⟩

/-! ## 4. Finite `mallocng` `rootMmap` & `nested` Table Lemmas -/

private theorem small_nested_table_fin (s : Fin 9) (j : Fin 3) :
    let cnt := (smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat
    2 ≤ cnt → cnt * sizeClassStride s.val + 16 ≤ 2048 →
      minNestedCnt s.val ≤ cnt ∧
      isMedParentSc (sizeToClass (cnt * sizeClassStride s.val + 12)) = true := by
  revert s j; decide

private theorem med_nested_table_fin (s : Fin 20) (k : Fin 6) :
    9 ≤ s.val → s.val ≠ 16 → s.val ≠ 18 →
    let cnt := medIterCnt s.val k.val
    2 ≤ cnt → cnt * sizeClassStride s.val + 16 ≤ 2048 →
      minNestedCnt s.val ≤ cnt ∧
      isMedParentSc (sizeToClass (cnt * sizeClassStride s.val + 12)) = true := by
  revert s k; decide

theorem nested_step_props {sc inUse cnt preq pSc : Nat}
    (hsc_bds : sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18)
    (hcnt2 : 2 ≤ cnt) (hcnt_eq : cnt = exactAllocSlotCnt sc inUse)
    (hfit2048 : cnt * sizeClassStride sc + 16 ≤ 2048)
    (hpreq : preq = cnt * sizeClassStride sc + 12 ∧ pSc = sizeToClass preq) :
    minNestedCnt sc ≤ cnt ∧ isMedParentSc pSc = true := by
  by_cases h8 : sc ≤ 8
  · have hj := exactSmallCntIdx_lt_3 sc inUse
    have hce : cnt = (smallCntTabBytes.getD (3 * sc + exactSmallCntIdx sc inUse) 0#8).toNat := by
      rw [hcnt_eq]; unfold exactAllocSlotCnt; simp [h8]
    have hf := small_nested_table_fin ⟨sc, by omega⟩ ⟨_, hj⟩ (hce ▸ hcnt2) (hce ▸ hfit2048)
    dsimp only at hf; rwa [← hce, ← hpreq.1, ← hpreq.2] at hf
  · obtain ⟨k, hk5, hkm⟩ := exactAllocSlotCnt_eq_medIterCnt (sc := sc) (inUse := inUse) (by omega)
    have hce : cnt = medIterCnt sc k := hcnt_eq.trans hkm
    have hf := med_nested_table_fin ⟨sc, by omega⟩ ⟨k, by omega⟩ (by dsimp; omega)
      hsc_bds.2.1 hsc_bds.2.2 (hce ▸ hcnt2) (hce ▸ hfit2048)
    dsimp only at hf; rwa [← hce, ← hpreq.1, ← hpreq.2] at hf

private theorem small_root_pg_fin (s : Fin 9) (j : Fin 3) :
    7 ≤ s.val →
    let cnt := (smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat
    2048 < cnt * sizeClassStride s.val + 16 →
    ∀ cnt' ∈ [cnt, 2, 3, 5],
      isGuardedCntOverride s.val cnt cnt' = true →
      let pg := Arm64.Process.pageAlignUp (cnt' * sizeClassStride s.val + 16)
      pg ≤ maxClassRootPgLen s.val ∧ pg ≤ cnt' * sizeClassStride s.val + 4112 := by
  revert s j; decide

private theorem med_root_pg_fin (s : Fin 48) (k : Fin 6) :
    9 ≤ s.val →
    let cnt := medIterCnt s.val k.val
    2048 < cnt * sizeClassStride s.val + 16 →
    ∀ cnt' ∈ [cnt, 2, 3, 5],
      isGuardedCntOverride s.val cnt cnt' = true →
      let pg := Arm64.Process.pageAlignUp (cnt' * sizeClassStride s.val + 16)
      pg ≤ maxClassRootPgLen s.val ∧
      pg ≤ cnt' * sizeClassStride s.val + 4112 ∧
      (isMedParentSc s.val = true → pg = medSlotWeight s.val * cnt') := by
  revert s k; decide

private theorem stride_le_2032_of_le_23_fin (s : Fin 24) : sizeClassStride s.val ≤ 2032 := by
  revert s; decide

private theorem maxRootPg_ge_stride_fin (s : Fin 48) :
    24 ≤ s.val →
    sizeClassStride s.val + 16 ≤ maxClassRootPgLen s.val ∧
    Arm64.Process.pageAlignUp (sizeClassStride s.val + 16) ≤ maxClassRootPgLen s.val := by
  revert s; decide

theorem rootMmap_pgLen_props {sc inUse req cnt' pgLen : Nat}
    (hsc : 7 ≤ sc ∧ sc < 48) (hreq_sc : req + 4 ≤ sizeClassStride sc)
    (hgt2048 : 2048 < exactAllocSlotCnt sc inUse * sizeClassStride sc + 16)
    (hchoice :
      (isGuardedCntOverride sc (exactAllocSlotCnt sc inUse) cnt' = true ∧
        pgLen = Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16)) ∨
      (cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
        (pgLen < sizeClassStride sc + 16 ∨ (sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen)))) :
    pgLen ≤ maxClassRootPgLen sc ∧
    pgLen ≤ cnt' * sizeClassStride sc + 4112 ∧
    (isMedParentSc sc = true → pgLen = medSlotWeight sc * cnt') := by
  rcases hchoice with ⟨hov, rfl⟩ | ⟨rfl, rfl, hsing⟩
  · have hmem : cnt' ∈ [exactAllocSlotCnt sc inUse, 2, 3, 5] := by
      rcases (isGuardedCntOverride_iff.mp hov).untyped with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> simp
    by_cases h8 : sc ≤ 8
    · have hj := exactSmallCntIdx_lt_3 sc inUse
      have hce : exactAllocSlotCnt sc inUse =
          (smallCntTabBytes.getD (3 * sc + exactSmallCntIdx sc inUse) 0#8).toNat := by
        unfold exactAllocSlotCnt; simp [h8]
      rw [hce] at hgt2048 hmem hov
      obtain ⟨h1, h2⟩ := small_root_pg_fin ⟨sc, by omega⟩ ⟨_, hj⟩ hsc.1 hgt2048 cnt' hmem hov
      exact ⟨h1, h2, fun hm => by unfold isMedParentSc at hm; simp [beq_iff_eq] at hm; omega⟩
    · obtain ⟨k, hk5, hkm⟩ := exactAllocSlotCnt_eq_medIterCnt (sc := sc) (inUse := inUse) (by omega)
      rw [hkm] at hgt2048 hmem hov
      exact med_root_pg_fin ⟨sc, hsc.2⟩ ⟨k, by omega⟩ (by dsimp; omega) hgt2048 cnt' hmem hov
  · have hgt23 : 23 < sc := Classical.byContradiction fun hle23 => by
      have hstr2032 : sizeClassStride sc ≤ 2032 := stride_le_2032_of_le_23_fin ⟨sc, by omega⟩
      have hpg4096 : Arm64.Process.pageAlignUp (req + 20) = 4096 := by rw [proc_pageAlignUp_eq]; omega
      rw [hpg4096] at hsing; rcases hsing with _ | ⟨_, _⟩ <;> omega
    have hnot_med : isMedParentSc sc = false := by unfold isMedParentSc; simp; omega
    obtain ⟨hb1, hb2⟩ := maxRootPg_ge_stride_fin ⟨sc, hsc.2⟩ (by dsimp; omega)
    dsimp only at hb1 hb2
    refine ⟨?_, by rw [proc_pageAlignUp_eq]; omega, fun hm => by rw [hnot_med] at hm; nomatch hm⟩
    rcases hsing with hlt_s | ⟨_, _⟩
    · exact Nat.le_trans (Nat.le_of_lt hlt_s) hb1
    · exact Nat.le_trans (by simp only [proc_pageAlignUp_eq]; omega) hb2

/-! ## 5. Group Projections & Structural Shape Invariant `NewSlottedGroupWf` -/

@[expose] def isOldGrp (gid0 : Nat) (g : GroupDesc) : Bool := decide (g.groupId < gid0)
@[expose] def isNewGrp (gid0 : Nat) (g : GroupDesc) : Bool := decide (gid0 ≤ g.groupId)

@[expose] def oldSlottedPhys (gid0 : Nat) (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => decide (g.sc < 48) && isOldGrp gid0 g)).map GroupDesc.physBytes).sum

@[expose] def oldMappedSlottedCnt (gid0 : Nat) (st : MallocngState) : Nat :=
  (st.groups.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages) && isOldGrp gid0 g)).length

@[expose] def oldGroupsLen (gid0 : Nat) (st : MallocngState) : Nat :=
  (st.groups.filter (isOldGrp gid0)).length

@[expose] def newNestedCountAt (gid0 c : Nat) (st : MallocngState) : Nat :=
  (st.groups.filter (fun g => (g.mapPages == 0) && (g.sc == c) && isNewGrp gid0 g)).length

@[expose] def newRootPhysAt (gid0 c : Nat) (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => decide (0 < g.mapPages) && (g.sc == c) && isNewGrp gid0 g)).map
    GroupDesc.physBytes).sum

@[expose] def newRootMappedAt (gid0 c : Nat) (st : MallocngState) : Nat :=
  (st.groups.filter (fun g => decide (0 < g.mapPages) && (g.sc == c) && isNewGrp gid0 g)).length

@[expose] def newClassUserAt (gid0 c : Nat) (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => (g.sc == c) && isNewGrp gid0 g)).map groupUserSlots).sum

@[expose] def newClassNestedSlotsAt (gid0 c : Nat) (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => (g.sc == c) && isNewGrp gid0 g)).map groupNestedSlots).sum

@[expose] def newTotalSlottedUser (gid0 : Nat) (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => decide (g.sc < 48) && isNewGrp gid0 g)).map groupUserSlots).sum

@[expose] def NewSlottedGroupWf (g : GroupDesc) : Prop :=
  1 ≤ g.slots.length ∧
  (g.mapPages = 0 →
    g.sc ≤ 19 ∧ g.sc ≠ 16 ∧ g.sc ≠ 18 ∧ minNestedCnt g.sc ≤ g.slots.length) ∧
  (0 < g.mapPages →
    7 ≤ g.sc ∧
    g.physBytes ≤ maxClassRootPgLen g.sc ∧
    g.physBytes ≤ g.slots.length * sizeClassStride g.sc + 4112 ∧
    (isMedParentSc g.sc = true → g.physBytes = medSlotWeight g.sc * g.slots.length)) ∧
  (∀ sl ∈ g.slots, isNestedSlot sl = true → isMedParentSc g.sc = true)

@[expose] def DeserClassCapsOk (gid0 uCap : Nat) (cumW cumCnt : List Nat)
    (st : MallocngState) : Prop :=
  cumW.length = 48 ∧
  cumCnt.length = 48 ∧
  newTotalSlottedUser gid0 st ≤ uCap ∧
  (∀ c < 48,
    newClassUserAt gid0 c st ≤ cumCnt.getD c 0 ∧
    newClassUserAt gid0 c st * (sizeClassStride c + 4112) ≤ cumW.getD c 0) ∧
  (∀ c < 20, newNestedCountAt gid0 c st ≤ maxNestedCount uCap c) ∧
  (∀ c, 20 ≤ c → c < 48 → newNestedCountAt gid0 c st = 0) ∧
  (∀ c < 48, isMedParentSc c = false →
    newRootPhysAt gid0 c st ≤ maxClassRootPgLen c + cumW.getD c 0 ∧
    newRootMappedAt gid0 c st ≤ (if c < 7 then 0 else 1 + cumCnt.getD c 0)) ∧
  (∀ c < 48, isMedParentSc c = true →
    newRootPhysAt gid0 c st ≤ maxMedRootPhysAt uCap c ∧
    newRootMappedAt gid0 c st ≤ maxMedRootPhysAt uCap c / 4096)

@[expose] def newSlottedPhysSum (gid0 : Nat) (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => decide (0 < g.mapPages) && isNewGrp gid0 g && decide (g.sc < 48))).map
    GroupDesc.physBytes).sum

@[expose] def newSlottedRootsLen (gid0 : Nat) (st : MallocngState) : Nat :=
  (st.groups.filter (fun g => decide (0 < g.mapPages) && isNewGrp gid0 g && decide (g.sc < 48))).length

@[expose] def newSlottedGroupsLen (gid0 : Nat) (st : MallocngState) : Nat :=
  (st.groups.filter (fun g => isNewGrp gid0 g && decide (g.sc < 48))).length

@[expose] def maxNewSlottedPhys (uCap wCap : Nat) : Nat :=
  nonMedRootBaseSum + wCap + maxMedRootPhysAt uCap 15 +
    maxMedRootPhysAt uCap 19 + maxMedRootPhysAt uCap 23

@[expose] def maxNewSlottedRoots (uCap : Nat) : Nat :=
  38 + uCap + (maxMedRootPhysAt uCap 15 / 4096 +
    maxMedRootPhysAt uCap 19 / 4096 + maxMedRootPhysAt uCap 23 / 4096)

@[expose] def maxNewSlottedGroups (uCap : Nat) : Nat :=
  maxNestedSumBelow uCap 20 + maxNewSlottedRoots uCap

end LibsignalBinary.Proofs.Protocol.PoolAlloc4a
