/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort

/-!
# Generic ISA-Free `libc++` Stable Sort & In-Place Merge Pure Theory

Polymorphic pure theory for LLVM `libc++` `<__algorithm/stable_sort.h>` and
`<__algorithm/inplace_merge.h>` over an arbitrary element type `α` and boolean strict weak order
`lt : α → α → Bool` satisfying `StrictWeakOrder lt`:

1. **Equivalence & Stability**: `swEquiv`, equivalence/congruence lemmas, `StableSortedBy`, and
   uniqueness `stableSortedBy_unique`.
2. **Stable Merge**: `stableMerge` (left-biased on equivalent keys) with length, permutation,
   sortedness, stability (`stableMerge_filter`), right-to-left snoc steps, prefix stripping, and
   divide-and-conquer `stableMerge_split`.
3. **Stable Insertion & Canonical Stable Sort**: `stableInsertRight` and `stableSort` with
   full functional correctness, uniqueness, idempotence, and top-down merge correspondence
   (`stableMerge_stableSort_append`, `stableSort_take_drop_merge`).
4. **Binary-Search & Rotate Splits for `__inplace_merge`**: `listRotate`,
   `stableMerge_of_upperBound_split` (`len1 < len2`), and `stableMerge_of_lowerBound_split`
   (`len1 ≥ len2`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Pure.StableSort

open VerifiedLibraries.Libcxx.Pure.Introsort

variable {α : Type}

/-! ## 1. Equivalence & Stability Predicates -/

/-- Strict-weak-order equivalence: `a` and `b` are incomparable under `lt`. -/
@[expose] public def swEquiv (lt : α → α → Bool) (a b : α) : Bool :=
  !(lt a b) && !(lt b a)

public theorem swEquiv_eq_true_iff {lt : α → α → Bool} {a b : α} :
    swEquiv lt a b = true ↔ lt a b = false ∧ lt b a = false := by
  simp [swEquiv]

public theorem swEquiv_comm (lt : α → α → Bool) (a b : α) :
    swEquiv lt a b = swEquiv lt b a := by
  simp [swEquiv, Bool.and_comm]

public theorem swEquiv_refl {lt : α → α → Bool} (hord : StrictWeakOrder lt) (a : α) :
    swEquiv lt a a = true := by
  simp [swEquiv, hord.irrefl a]

public theorem swEquiv_symm {lt : α → α → Bool} {a b : α} (h : swEquiv lt a b = true) :
    swEquiv lt b a = true := by
  rwa [swEquiv_comm]

public theorem swEquiv_trans {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {a b c : α} (hab : swEquiv lt a b = true) (hbc : swEquiv lt b c = true) :
    swEquiv lt a c = true := by
  rw [swEquiv_eq_true_iff] at hab hbc ⊢
  exact hord.trans_incomp a b c hab.1 hab.2 hbc.1 hbc.2

public theorem lt_congr_left {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {a a' b : α} (heq : swEquiv lt a a' = true) : lt a b = lt a' b := by
  rw [swEquiv_eq_true_iff] at heq
  cases h : lt a b with
  | true => exact (hord.lt_of_le_of_lt heq.1 h).symm
  | false =>
    cases h' : lt a' b with
    | false => rfl
    | true => have hc := hord.lt_of_le_of_lt heq.2 h'; rw [h] at hc; cases hc

public theorem lt_congr_right {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {a b b' : α} (heq : swEquiv lt b b' = true) : lt a b = lt a b' := by
  rw [swEquiv_eq_true_iff] at heq
  cases h : lt a b with
  | true => exact (hord.lt_of_lt_of_le h heq.2).symm
  | false =>
    cases h' : lt a b' with
    | false => rfl
    | true => have hc := hord.lt_of_lt_of_le h' heq.1; rw [h] at hc; cases hc

public theorem lt_congr {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {a a' b b' : α} (ha : swEquiv lt a a' = true) (hb : swEquiv lt b b' = true) :
    lt a b = lt a' b' :=
  (lt_congr_left hord ha).trans (lt_congr_right hord hb)

/-- `ys` is a stable sort of `xs` under `lt`: a sorted permutation of `xs` preserving the
    relative order of every equivalence class under `swEquiv lt`. -/
@[expose] public def StableSortedBy (lt : α → α → Bool) (xs ys : List α) : Prop :=
  ys.Perm xs ∧ SortedBy lt ys ∧ ∀ k : α, ys.filter (swEquiv lt k) = xs.filter (swEquiv lt k)

private theorem eq_of_perm_sorted_filter {lt : α → α → Bool}
    (hord : StrictWeakOrder lt) {ys₁ ys₂ : List α}
    (hperm : ys₁.Perm ys₂) (h1 : SortedBy lt ys₁) (h2 : SortedBy lt ys₂)
    (hfilt : ∀ k : α, ys₁.filter (swEquiv lt k) = ys₂.filter (swEquiv lt k)) : ys₁ = ys₂ := by
  induction ys₁ generalizing ys₂ with
  | nil => exact hperm.symm.eq_nil.symm
  | cons a as ih =>
    cases ys₂ with
    | nil => cases hperm.eq_nil
    | cons b bs =>
      have h1' := List.pairwise_cons.mp h1
      have h2' := List.pairwise_cons.mp h2
      have hlab : lt a b = false := by
        rcases List.mem_cons.mp (hperm.subset (List.mem_cons_self ..)) with hEq | ha'
        · rw [hEq]; exact hord.irrefl b
        · exact h2'.1 a ha'
      have hlba : lt b a = false := by
        rcases List.mem_cons.mp (hperm.symm.subset (List.mem_cons_self ..)) with hEq | hb'
        · rw [hEq]; exact hord.irrefl a
        · exact h1'.1 b hb'
      have heq_ab : swEquiv lt a b = true := swEquiv_eq_true_iff.mpr ⟨hlab, hlba⟩
      have hfa := hfilt a
      simp only [List.filter_cons, swEquiv_refl hord a, heq_ab, ↓reduceIte] at hfa
      injection hfa with hab _; subst hab
      congr 1
      apply ih hperm.cons_inv h1'.2 h2'.2
      intro k
      have hfk := hfilt k
      simp only [List.filter_cons] at hfk
      cases hka : swEquiv lt k a with
      | true => simp only [hka, ↓reduceIte] at hfk; exact (List.cons.inj hfk).2
      | false => simp only [hka, Bool.false_eq_true, ↓reduceIte] at hfk; exact hfk

public theorem stableSortedBy_unique {lt : α → α → Bool}
    (hord : StrictWeakOrder lt) {xs ys₁ ys₂ : List α}
    (h1 : StableSortedBy lt xs ys₁) (h2 : StableSortedBy lt xs ys₂) : ys₁ = ys₂ :=
  eq_of_perm_sorted_filter hord (h1.1.trans h2.1.symm) h1.2.1 h2.2.1
    (fun k => (h1.2.2 k).trans (h2.2.2 k).symm)

public theorem stableSortedBy_nil (lt : α → α → Bool) : StableSortedBy lt [] [] :=
  ⟨List.Perm.refl [], sortedBy_nil lt, fun _ => rfl⟩

public theorem stableSortedBy_singleton (lt : α → α → Bool) (x : α) :
    StableSortedBy lt [x] [x] :=
  ⟨List.Perm.refl [x], sortedBy_singleton lt x, fun _ => rfl⟩

public theorem stableSortedBy_of_sorted {lt : α → α → Bool} {xs : List α}
    (hs : SortedBy lt xs) : StableSortedBy lt xs xs :=
  ⟨List.Perm.refl xs, hs, fun _ => rfl⟩

/-! ## 2. `stableMerge` -/

/-- Functional specification of stable merge on two lists: takes `y` from the right list iff
    `lt y x = true`, preserving left-before-right order on equivalent elements. -/
@[expose] public def stableMerge (lt : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    if lt y x then y :: stableMerge lt (x :: xs) ys
    else x :: stableMerge lt xs (y :: ys)

public theorem stableMerge_nil_left (lt : α → α → Bool) (ys : List α) :
    stableMerge lt [] ys = ys := by simp [stableMerge]

public theorem stableMerge_nil_right (lt : α → α → Bool) (xs : List α) :
    stableMerge lt xs [] = xs := by cases xs <;> simp [stableMerge]

public theorem stableMerge_length (lt : α → α → Bool) (xs ys : List α) :
    (stableMerge lt xs ys).length = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [stableMerge]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [stableMerge]
    | cons y ys ihy =>
      simp only [stableMerge]; split
      · simp only [List.length_cons, ihy]; omega
      · simp only [List.length_cons, ihx]; omega

public theorem stableMerge_perm (lt : α → α → Bool) (xs ys : List α) :
    (stableMerge lt xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [stableMerge]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [stableMerge]
    | cons y ys ihy =>
      simp only [stableMerge]; split
      · exact (ihy.cons y).trans List.perm_middle.symm
      · exact (ihx (y :: ys)).cons x

public theorem stableMerge_mem {lt : α → α → Bool} {xs ys : List α} {z : α} :
    z ∈ stableMerge lt xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  rw [(stableMerge_perm lt xs ys).mem_iff, List.mem_append]

public theorem stableMerge_sorted {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs ys : List α} (hxs : SortedBy lt xs) (hys : SortedBy lt ys) :
    SortedBy lt (stableMerge lt xs ys) := by
  induction xs generalizing ys with
  | nil => simpa [stableMerge] using hys
  | cons x xs ihx =>
    induction ys with
    | nil => simpa [stableMerge] using hxs
    | cons y ys ihy =>
      have hxs' := List.pairwise_cons.mp hxs
      have hys' := List.pairwise_cons.mp hys
      simp only [stableMerge]; split
      · rename_i hyx
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ihy hys'.2⟩
        rcases stableMerge_mem.mp hz with hzx | hzy
        · rcases List.mem_cons.mp hzx with hEq | hzx'
          · rw [hEq]; exact hord.asymm y x hyx
          · exact hord.le_trans (hord.asymm y x hyx) (hxs'.1 z hzx')
        · exact hys'.1 z hzy
      · rename_i hyx
        simp only [Bool.not_eq_true] at hyx
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ihx hxs'.2 hys⟩
        rcases stableMerge_mem.mp hz with hzx | hzy
        · exact hxs'.1 z hzx
        · rcases List.mem_cons.mp hzy with hEq | hzy'
          · rw [hEq]; exact hyx
          · exact hord.le_trans hyx (hys'.1 z hzy')

public theorem stableMerge_filter {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs ys : List α} (hxs : SortedBy lt xs) (hys : SortedBy lt ys) (k : α) :
    (stableMerge lt xs ys).filter (swEquiv lt k) =
      xs.filter (swEquiv lt k) ++ ys.filter (swEquiv lt k) := by
  induction xs generalizing ys with
  | nil => simp [stableMerge]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [stableMerge]
    | cons y ys ihy =>
      have hxs' := List.pairwise_cons.mp hxs
      have hys' := List.pairwise_cons.mp hys
      simp only [stableMerge]; split
      · rename_i hyx
        rw [List.filter_cons, ihy hys'.2]
        cases hky : swEquiv lt k y with
        | false => rw [List.filter_cons (x := y) (xs := ys)]; simp [hky]
        | true =>
          have hnil : (x :: xs).filter (swEquiv lt k) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz hkz
            have hyz : lt y z = true := by
              rcases List.mem_cons.mp hz with hEq | hz'
              · rw [hEq]; exact hyx
              · exact hord.lt_of_lt_of_le hyx (hxs'.1 z hz')
            rw [(swEquiv_eq_true_iff.mp (swEquiv_trans hord (swEquiv_symm hky) hkz)).1] at hyz
            cases hyz
          rw [hnil, List.nil_append, List.filter_cons (x := y) (xs := ys)]; simp [hky]
      · rw [List.filter_cons, ihx hxs'.2 hys, List.filter_cons (x := x) (xs := xs)]
        cases swEquiv lt k x <;> simp

public theorem stableMerge_prefix_le {lt : α → α → Bool} {p xs ys : List α} {y : α}
    (hp : ∀ x ∈ p, lt y x = false) :
    stableMerge lt (p ++ xs) (y :: ys) = p ++ stableMerge lt xs (y :: ys) := by
  induction p with
  | nil => rfl
  | cons a p' ih =>
    have ha : lt y a = false := hp a (List.mem_cons_self ..)
    simp only [List.cons_append, stableMerge, ha, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun x hx => hp x (List.mem_cons_of_mem a hx))]

public theorem stableMerge_append_left_le {lt : α → α → Bool} {a xs ys : List α}
    (h : ∀ x ∈ a, ∀ y ∈ ys, lt y x = false) :
    stableMerge lt (a ++ xs) ys = a ++ stableMerge lt xs ys := by
  cases ys with
  | nil => simp [stableMerge_nil_right]
  | cons y ys' => exact stableMerge_prefix_le (fun x hx => h x hx y (List.mem_cons_self ..))

public theorem stableMerge_append_right_lt {lt : α → α → Bool} {xs b ys : List α}
    (h : ∀ y ∈ b, ∀ x ∈ xs, lt y x = true) :
    stableMerge lt xs (b ++ ys) = b ++ stableMerge lt xs ys := by
  cases xs with
  | nil => simp [stableMerge]
  | cons x xs' =>
    induction b with
    | nil => simp
    | cons y bs ih =>
      have hyx : lt y x = true := h y (List.mem_cons_self ..) x (List.mem_cons_self ..)
      simp only [List.cons_append, stableMerge, hyx, ↓reduceIte]
      rw [ih (fun y' hy' x' hx' => h y' (List.mem_cons_of_mem y hy') x' hx')]

public theorem stableMerge_cons_left_le {lt : α → α → Bool} {p : α} {xs ys : List α}
    (h : ∀ y ∈ ys, lt y p = false) :
    stableMerge lt (p :: xs) ys = p :: stableMerge lt xs ys :=
  stableMerge_append_left_le (a := [p]) (fun _ hx y hy => by
    rw [List.mem_singleton.mp hx]; exact h y hy)

public theorem stableMerge_cons_right_lt {lt : α → α → Bool} {xs ys : List α} {p : α}
    (h : ∀ x ∈ xs, lt p x = true) :
    stableMerge lt xs (p :: ys) = p :: stableMerge lt xs ys :=
  stableMerge_append_right_lt (b := [p]) (fun _ hy x hx => by
    rw [List.mem_singleton.mp hy]; exact h x hx)

/-- General divide-and-conquer split for `stableMerge`: if every element of `a1` is `≤` every
    element of `b2`, and every element of `b1` is `<` every element of `a2`, then `stableMerge`
    distributes over the split. -/
public theorem stableMerge_split {lt : α → α → Bool} {a1 a2 b1 b2 : List α}
    (h12 : ∀ x ∈ a1, ∀ y ∈ b2, lt y x = false)
    (h21 : ∀ y ∈ b1, ∀ x ∈ a2, lt y x = true) :
    stableMerge lt (a1 ++ a2) (b1 ++ b2) = stableMerge lt a1 b1 ++ stableMerge lt a2 b2 := by
  induction a1 generalizing b1 with
  | nil => simp only [List.nil_append, stableMerge_nil_left]; exact stableMerge_append_right_lt h21
  | cons x a1' iha =>
    induction b1 with
    | nil =>
      simp only [List.nil_append, stableMerge_nil_right]
      exact stableMerge_append_left_le (a := x :: a1') h12
    | cons y bs ihb =>
      simp only [List.cons_append, stableMerge]
      by_cases hyx : lt y x = true
      · simp only [hyx, ↓reduceIte, List.cons_append]
        congr 1; exact ihb (fun y' hy' x' hx' => h21 y' (List.mem_cons_of_mem y hy') x' hx')
      · simp only [Bool.not_eq_true] at hyx
        simp only [hyx, Bool.false_eq_true, ↓reduceIte, List.cons_append]
        congr 1; exact iha (fun x' hx' y' hy' => h12 x' (List.mem_cons_of_mem x hx') y' hy') h21

public theorem stableMerge_snoc_lt {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs ys : List α} {x y : α} (hys : SortedBy lt (ys ++ [y])) (hyx : lt y x = true) :
    stableMerge lt (xs ++ [x]) (ys ++ [y]) = stableMerge lt xs (ys ++ [y]) ++ [x] := by
  have hsplit := stableMerge_split (lt := lt) (a1 := xs) (a2 := [x]) (b1 := ys ++ [y]) (b2 := [])
    (fun _ _ _ h => False.elim (List.not_mem_nil h))
    (fun b hb a ha => by
      rw [List.mem_singleton.mp ha]
      rcases List.mem_append.mp hb with hb' | hb'
      · exact hord.lt_of_le_of_lt ((List.pairwise_append.mp hys).2.2 b hb' y (by simp)) hyx
      · rw [List.mem_singleton.mp hb']; exact hyx)
  simpa [stableMerge_nil_right] using hsplit

public theorem stableMerge_snoc_ge {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs ys : List α} {x y : α} (hxs : SortedBy lt (xs ++ [x])) (hyx : lt y x = false) :
    stableMerge lt (xs ++ [x]) (ys ++ [y]) = stableMerge lt (xs ++ [x]) ys ++ [y] := by
  have hsplit := stableMerge_split (lt := lt) (a1 := xs ++ [x]) (a2 := []) (b1 := ys) (b2 := [y])
    (fun a ha b hb => by
      rw [List.mem_singleton.mp hb]
      rcases List.mem_append.mp ha with ha' | ha'
      · exact hord.le_trans ((List.pairwise_append.mp hxs).2.2 a ha' x (by simp)) hyx
      · rw [List.mem_singleton.mp ha']; exact hyx)
    (fun _ _ _ h => False.elim (List.not_mem_nil h))
  simpa [stableMerge_nil_left] using hsplit

/-! ## 3. `stableInsertRight` & `stableSort` -/

/-- Insert `x` at the rightmost valid position in a sorted list `ys`, placing `x` after all
    elements `y` with `lt x y = false` so equivalent elements preserve relative order. -/
@[expose] public def stableInsertRight (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: stableInsertRight lt x ys

/-- Canonical stable sort defined by left-to-right stable insertion. Under `StrictWeakOrder lt`,
    this is the unique list satisfying `StableSortedBy lt xs` and agrees identically with
    top-down merge sort (`stableMerge`). -/
@[expose] public def stableSort (lt : α → α → Bool) (xs : List α) : List α :=
  xs.foldl (fun acc x => stableInsertRight lt x acc) []

public theorem stableInsertRight_length (lt : α → α → Bool) (x : α) (ys : List α) :
    (stableInsertRight lt x ys).length = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [stableInsertRight]; split <;> simp [ih]

public theorem stableInsertRight_perm (lt : α → α → Bool) (x : α) (ys : List α) :
    (stableInsertRight lt x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact List.Perm.refl [x]
  | cons y ys ih =>
    simp only [stableInsertRight]; split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

public theorem stableInsertRight_mem {lt : α → α → Bool} {x z : α} {ys : List α} :
    z ∈ stableInsertRight lt x ys ↔ z = x ∨ z ∈ ys := by
  rw [(stableInsertRight_perm lt x ys).mem_iff, List.mem_cons]

public theorem stableInsertRight_sorted {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {x : α} {ys : List α} (hys : SortedBy lt ys) :
    SortedBy lt (stableInsertRight lt x ys) := by
  induction ys with
  | nil => exact sortedBy_singleton lt x
  | cons y ys ih =>
    have hys' := List.pairwise_cons.mp hys
    simp only [stableInsertRight]; split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hys⟩
      rcases List.mem_cons.mp hz with hEq | hzy
      · rw [hEq]; exact hord.asymm x y hxy
      · exact hord.le_trans (hord.asymm x y hxy) (hys'.1 z hzy)
    · rename_i hxy
      simp only [Bool.not_eq_true] at hxy
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hys'.2⟩
      rcases stableInsertRight_mem.mp hz with hEq | hzy
      · rw [hEq]; exact hxy
      · exact hys'.1 z hzy

public theorem stableInsertRight_filter {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {x : α} {ys : List α} (hys : SortedBy lt ys) (k : α) :
    (stableInsertRight lt x ys).filter (swEquiv lt k) =
      ys.filter (swEquiv lt k) ++ [x].filter (swEquiv lt k) := by
  induction ys with
  | nil => simp [stableInsertRight]
  | cons y ys ih =>
    have hys' := List.pairwise_cons.mp hys
    simp only [stableInsertRight]; split
    · rename_i hxy
      cases hkx : swEquiv lt k x with
      | false => rw [List.filter_cons (x := x) (xs := y :: ys)]; simp [hkx]
      | true =>
        have hnil : (y :: ys).filter (swEquiv lt k) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz hkz
          have hxz : lt x z = true := by
            rcases List.mem_cons.mp hz with hEq | hz'
            · rw [hEq]; exact hxy
            · exact hord.lt_of_lt_of_le hxy (hys'.1 z hz')
          rw [(swEquiv_eq_true_iff.mp (swEquiv_trans hord (swEquiv_symm hkx) hkz)).1] at hxz
          cases hxz
        rw [List.filter_cons, hnil]; simp [hkx]
    · rw [List.filter_cons, ih hys'.2, List.filter_cons (x := y) (xs := ys)]
      cases swEquiv lt k y <;> simp

public theorem stableInsertRight_of_all_lt {lt : α → α → Bool} {x : α} {ys : List α}
    (hlt : ∀ z ∈ ys, lt x z = true) : stableInsertRight lt x ys = x :: ys := by
  cases ys with
  | nil => rfl
  | cons y ys => simp [stableInsertRight, hlt y (List.mem_cons_self ..)]

public theorem stableInsertRight_split_mid {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {x y : α} {pfx sfx : List α} (hsorted : SortedBy lt (pfx ++ y :: sfx))
    (hnotlt : lt x y = false) (hsfx : ∀ z ∈ sfx, lt x z = true) :
    stableInsertRight lt x (pfx ++ y :: sfx) = pfx ++ y :: x :: sfx := by
  induction pfx with
  | nil =>
    simp only [List.nil_append, stableInsertRight, hnotlt, Bool.false_eq_true, ↓reduceIte]
    rw [stableInsertRight_of_all_lt hsfx]
  | cons a pfx ih =>
    have hsorted' := List.pairwise_cons.mp (show List.Pairwise _ (a :: (pfx ++ y :: sfx)) from hsorted)
    have hxa : lt x a = false :=
      hord.le_trans (hsorted'.1 y (List.mem_append_right _ (List.mem_cons_self ..))) hnotlt
    simp only [List.cons_append, stableInsertRight, hxa, Bool.false_eq_true, ↓reduceIte]
    congr 1; exact ih hsorted'.2

public theorem stableInsertRight_snoc_true {lt : α → α → Bool} {x y : α}
    (hlt : lt x y = true) (init : List α) :
    stableInsertRight lt x (init ++ [y]) = stableInsertRight lt x init ++ [y] := by
  induction init with
  | nil => simp [stableInsertRight, hlt]
  | cons z zs ih => simp only [List.cons_append, stableInsertRight]; cases lt x z <;> simp [ih]

public theorem stableInsertRight_snoc_false {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {x y : α} {init : List α} (hsorted : SortedBy lt (init ++ [y])) (hnotlt : lt x y = false) :
    stableInsertRight lt x (init ++ [y]) = init ++ [y, x] :=
  stableInsertRight_split_mid hord hsorted hnotlt (fun _ hz => False.elim (List.not_mem_nil hz))

public theorem stableInsertRight_eq_take_drop {lt : α → α → Bool} {x : α} {ys : List α} {k : Nat}
    (hle : ∀ z ∈ ys.take k, lt x z = false) (hlt : ∀ z ∈ ys.drop k, lt x z = true) :
    stableInsertRight lt x ys = ys.take k ++ x :: ys.drop k := by
  have haux : ∀ (pfx sfx : List α), (∀ z ∈ pfx, lt x z = false) → (∀ z ∈ sfx, lt x z = true) →
      stableInsertRight lt x (pfx ++ sfx) = pfx ++ x :: sfx := by
    intro pfx sfx hp hs
    induction pfx with
    | nil => exact stableInsertRight_of_all_lt hs
    | cons z zs ih =>
      have hz : lt x z = false := hp z (List.mem_cons_self ..)
      simp only [List.cons_append, stableInsertRight, hz, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun w hw => hp w (List.mem_cons_of_mem z hw))]
  have h := haux (ys.take k) (ys.drop k) hle hlt
  rwa [List.take_append_drop] at h

public theorem stableSort_nil (lt : α → α → Bool) : stableSort lt [] = [] := rfl

public theorem stableSort_singleton (lt : α → α → Bool) (x : α) :
    stableSort lt [x] = [x] := rfl

public theorem stableSort_pair (lt : α → α → Bool) (a b : α) :
    stableSort lt [a, b] = if lt b a then [b, a] else [a, b] := by
  simp only [stableSort, List.foldl_cons, List.foldl_nil, stableInsertRight]

public theorem stableSort_snoc (lt : α → α → Bool) (xs : List α) (x : α) :
    stableSort lt (xs ++ [x]) = stableInsertRight lt x (stableSort lt xs) := by
  simp only [stableSort, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem foldl_stableInsertRight_length (lt : α → α → Bool) (acc xs : List α) :
    (xs.foldl (fun a x => stableInsertRight lt x a) acc).length = acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.length_cons, ih, stableInsertRight_length]; omega

public theorem stableSort_length (lt : α → α → Bool) (xs : List α) :
    (stableSort lt xs).length = xs.length := by
  simpa [stableSort] using foldl_stableInsertRight_length lt [] xs

private theorem foldl_stableInsertRight_perm (lt : α → α → Bool) (acc xs : List α) :
    (xs.foldl (fun a x => stableInsertRight lt x a) acc).Perm (acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (((stableInsertRight_perm lt x acc).append_right xs).trans
      (by simpa [List.cons_append] using List.perm_middle.symm))

public theorem stableSort_perm (lt : α → α → Bool) (xs : List α) :
    (stableSort lt xs).Perm xs := by
  simpa [stableSort] using foldl_stableInsertRight_perm lt [] xs

public theorem stableSort_mem {lt : α → α → Bool} {xs : List α} {x : α} :
    x ∈ stableSort lt xs ↔ x ∈ xs :=
  (stableSort_perm lt xs).mem_iff

private theorem foldl_stableInsertRight_sorted {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {acc : List α} (hacc : SortedBy lt acc) (xs : List α) :
    SortedBy lt (xs.foldl (fun a x => stableInsertRight lt x a) acc) := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih => exact ih (stableInsertRight_sorted hord hacc)

public theorem stableSort_sorted {lt : α → α → Bool} (hord : StrictWeakOrder lt) (xs : List α) :
    SortedBy lt (stableSort lt xs) :=
  foldl_stableInsertRight_sorted hord (sortedBy_nil lt) xs

private theorem foldl_stableInsertRight_filter {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {acc : List α} (hacc : SortedBy lt acc) (xs : List α) (k : α) :
    (xs.foldl (fun a x => stableInsertRight lt x a) acc).filter (swEquiv lt k) =
      acc.filter (swEquiv lt k) ++ xs.filter (swEquiv lt k) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (stableInsertRight_sorted hord hacc), stableInsertRight_filter hord hacc k,
      List.append_assoc]
    congr 1; simp only [List.filter_cons, List.filter_nil]; cases swEquiv lt k x <;> simp

public theorem stableSort_filter {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    (xs : List α) (k : α) :
    (stableSort lt xs).filter (swEquiv lt k) = xs.filter (swEquiv lt k) := by
  simpa [stableSort] using foldl_stableInsertRight_filter hord (sortedBy_nil lt) xs k

public theorem stableSort_stableSortedBy {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    (xs : List α) : StableSortedBy lt xs (stableSort lt xs) :=
  ⟨stableSort_perm lt xs, stableSort_sorted hord xs, stableSort_filter hord xs⟩

public theorem stableSort_eq_of_stableSortedBy {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs ys : List α} (h : StableSortedBy lt xs ys) : stableSort lt xs = ys :=
  stableSortedBy_unique hord (stableSort_stableSortedBy hord xs) h

public theorem stableSort_of_sorted {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs : List α} (hs : SortedBy lt xs) : stableSort lt xs = xs :=
  stableSort_eq_of_stableSortedBy hord (stableSortedBy_of_sorted hs)

public theorem stableSort_idem {lt : α → α → Bool} (hord : StrictWeakOrder lt) (xs : List α) :
    stableSort lt (stableSort lt xs) = stableSort lt xs :=
  stableSort_of_sorted hord (stableSort_sorted hord xs)

public theorem stableMerge_stableInsertRight_right {lt : α → α → Bool}
    (hord : StrictWeakOrder lt) (x : α) (us vs : List α) :
    stableMerge lt us (stableInsertRight lt x vs) =
      stableInsertRight lt x (stableMerge lt us vs) := by
  induction us generalizing vs with
  | nil => simp [stableMerge]
  | cons u us ihu =>
    induction vs with
    | nil =>
      simp only [stableInsertRight, stableMerge]; split
      · rfl
      · have h := ihu []; simp only [stableInsertRight, stableMerge_nil_right] at h; rw [h]
    | cons v vs ihv =>
      cases hvu : lt v u <;> cases hxv : lt x v <;> cases hxu : lt x u
      · have h := ihu (v :: vs)
        simp only [stableInsertRight, stableMerge, hvu, hxv, hxu, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [h]
      · have hc := hord.lt_of_lt_of_le hxu hvu; rw [hxv] at hc; cases hc
      · have h := ihu (v :: vs)
        simp only [stableInsertRight, stableMerge, hvu, hxv, hxu, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [h]
      · simp only [stableInsertRight, stableMerge, hvu, hxv, hxu, Bool.false_eq_true, ↓reduceIte]
      · simp only [stableInsertRight, stableMerge, hvu, hxv, Bool.false_eq_true, ↓reduceIte, ihv]
      · simp only [stableInsertRight, stableMerge, hvu, hxv, Bool.false_eq_true, ↓reduceIte, ihv]
      · have hc := hord.trans x v u hxv hvu; rw [hxu] at hc; cases hc
      · simp only [stableInsertRight, stableMerge, hvu, hxv, hxu, ↓reduceIte]

private theorem foldl_stableMerge_right {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    (us acc xs : List α) :
    stableMerge lt us (xs.foldl (fun a x => stableInsertRight lt x a) acc) =
      xs.foldl (fun a x => stableInsertRight lt x a) (stableMerge lt us acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (stableInsertRight lt x acc), stableMerge_stableInsertRight_right hord x us acc]

public theorem stableMerge_stableSort_append {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    (xs ys : List α) :
    stableMerge lt (stableSort lt xs) (stableSort lt ys) = stableSort lt (xs ++ ys) := by
  unfold stableSort
  rw [List.foldl_append, foldl_stableMerge_right hord, stableMerge_nil_right]

public theorem stableSort_take_drop_merge {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    (xs : List α) (k : Nat) :
    stableMerge lt (stableSort lt (xs.take k)) (stableSort lt (xs.drop k)) = stableSort lt xs := by
  rw [stableMerge_stableSort_append hord, List.take_append_drop]

/-! ## 4. Binary-Search (`lower_bound`/`upper_bound`) & Rotate Splits for `__inplace_merge` -/

/-- Left-rotation of a list `xs` by `k` elements (`std::rotate` model): moves `xs.take k` after
    `xs.drop k`. -/
@[expose] public def listRotate (xs : List α) (k : Nat) : List α :=
  xs.drop k ++ xs.take k

public theorem listRotate_length (xs : List α) (k : Nat) :
    (listRotate xs k).length = xs.length := by
  simp only [listRotate, List.length_append, List.length_drop, List.length_take]; omega

public theorem listRotate_perm (xs : List α) (k : Nat) : (listRotate xs k).Perm xs :=
  List.perm_append_comm.trans (by rw [List.take_append_drop])

public theorem listRotate_append (a b : List α) : listRotate (a ++ b) a.length = b ++ a := by
  simp [listRotate]

public theorem listRotate_zero (xs : List α) : listRotate xs 0 = xs := by simp [listRotate]

public theorem listRotate_length_self (xs : List α) : listRotate xs xs.length = xs := by
  simp [listRotate]

public theorem listRotate_inplaceMerge_layout (a1 a2 b1 b2 : List α) :
    a1 ++ listRotate (a2 ++ b1) a2.length ++ b2 = (a1 ++ b1) ++ (a2 ++ b2) := by
  simp [listRotate_append, List.append_assoc]

/-- `libc++` `__inplace_merge` split for the `len1 < len2` branch:
    split the sorted right half `ys = b1 ++ p :: b2` at its midpoint `p`, and locate the
    `upper_bound` `k1` of `p` in `xs` (`∀ x ∈ xs.take k1, lt p x = false` and
    `∀ x ∈ xs.drop k1, lt p x = true`). -/
public theorem stableMerge_of_upperBound_split {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs b1 b2 : List α} {p : α} {k1 : Nat} (hys : SortedBy lt (b1 ++ p :: b2))
    (hle : ∀ x ∈ xs.take k1, lt p x = false) (hlt : ∀ x ∈ xs.drop k1, lt p x = true) :
    stableMerge lt xs (b1 ++ p :: b2) =
      stableMerge lt (xs.take k1) b1 ++ stableMerge lt (xs.drop k1) (p :: b2) := by
  have hys' := List.pairwise_append.mp hys
  have hpb2 := List.pairwise_cons.mp hys'.2.1
  have h := stableMerge_split (lt := lt) (a1 := xs.take k1) (a2 := xs.drop k1) (b1 := b1)
    (b2 := p :: b2)
    (fun x hx y hy => by
      rcases List.mem_cons.mp hy with hEq | hy'
      · rw [hEq]; exact hle x hx
      · exact hord.le_trans (hle x hx) (hpb2.1 y hy'))
    (fun y hy x hx => hord.lt_of_le_of_lt (hys'.2.2 y hy p (List.mem_cons_self ..)) (hlt x hx))
  rwa [List.take_append_drop] at h

/-- Pivot-factored corollary of `stableMerge_of_upperBound_split`. -/
public theorem stableMerge_of_upperBound_split_pivot {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {xs b1 b2 : List α} {p : α} {k1 : Nat} (hys : SortedBy lt (b1 ++ p :: b2))
    (hle : ∀ x ∈ xs.take k1, lt p x = false) (hlt : ∀ x ∈ xs.drop k1, lt p x = true) :
    stableMerge lt xs (b1 ++ p :: b2) =
      stableMerge lt (xs.take k1) b1 ++ p :: stableMerge lt (xs.drop k1) b2 := by
  rw [stableMerge_of_upperBound_split hord hys hle hlt, stableMerge_cons_right_lt hlt]

/-- `libc++` `__inplace_merge` split for the `len1 ≥ len2` branch:
    split the sorted left half `xs = a1 ++ p :: a2` at its midpoint `p`, and locate the
    `lower_bound` `k2` of `p` in `ys` (`∀ y ∈ ys.take k2, lt y p = true` and
    `∀ y ∈ ys.drop k2, lt y p = false`). -/
public theorem stableMerge_of_lowerBound_split {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {a1 a2 ys : List α} {p : α} {k2 : Nat} (hxs : SortedBy lt (a1 ++ p :: a2))
    (hlt : ∀ y ∈ ys.take k2, lt y p = true) (hle : ∀ y ∈ ys.drop k2, lt y p = false) :
    stableMerge lt (a1 ++ p :: a2) ys =
      stableMerge lt a1 (ys.take k2) ++ stableMerge lt (p :: a2) (ys.drop k2) := by
  have hxs' := List.pairwise_append.mp hxs
  have hpa2 := List.pairwise_cons.mp hxs'.2.1
  have h := stableMerge_split (lt := lt) (a1 := a1) (a2 := p :: a2) (b1 := ys.take k2)
    (b2 := ys.drop k2)
    (fun x hx y hy => hord.le_trans (hxs'.2.2 x hx p (List.mem_cons_self ..)) (hle y hy))
    (fun y hy x hx => by
      rcases List.mem_cons.mp hx with hEq | hx'
      · rw [hEq]; exact hlt y hy
      · exact hord.lt_of_lt_of_le (hlt y hy) (hpa2.1 x hx'))
  rwa [List.take_append_drop] at h

/-- Pivot-factored corollary of `stableMerge_of_lowerBound_split`. -/
public theorem stableMerge_of_lowerBound_split_pivot {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {a1 a2 ys : List α} {p : α} {k2 : Nat} (hxs : SortedBy lt (a1 ++ p :: a2))
    (hlt : ∀ y ∈ ys.take k2, lt y p = true) (hle : ∀ y ∈ ys.drop k2, lt y p = false) :
    stableMerge lt (a1 ++ p :: a2) ys =
      stableMerge lt a1 (ys.take k2) ++ p :: stableMerge lt a2 (ys.drop k2) := by
  rw [stableMerge_of_lowerBound_split hord hxs hlt hle, stableMerge_cons_left_le hle]

end VerifiedLibraries.Libcxx.Pure.StableSort
