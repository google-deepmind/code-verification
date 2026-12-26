/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Pure Binary Search Specification (`VerifiedLibraries.MuslRust.Proofs.Pure.Bsearch`)

ISA-free pure model of stock musl `bsearch(key, base, nel, width, cmp)`:
- `pureBsearch (cmpOrd : Nat → Ordering) (lo nel : Nat) : Option Nat` mirrors musl's exact
  `(base, nel)` midpoint recurrence (`mid = lo + nel / 2`, left `nel' = nel / 2`, right
  `lo' = mid + 1`, `nel' = nel - 1 - nel / 2`).
- `pureBsearchOrd (cmpOrd : Nat → Ordering) (lo hi : Nat) : Option Nat` provides the equivalent
  half-open interval view `[lo, hi)`.
- `bsearchResPtr (base size : BitVec 64) : Option Nat → BitVec 64` computes the returned element
  pointer (`base + idx * size` on `some idx`, `0#64` on `none`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Pure

public section

/-- Pure musl `bsearch` recurrence on starting index `lo` and remaining element count `nel`.
    Matches `try = base + (nel / 2) * width`; `< 0` searches `(lo, nel / 2)`, `> 0` searches
    `(lo + nel / 2 + 1, nel - 1 - nel / 2)`, `= 0` returns `some (lo + nel / 2)`. -/
@[expose] def pureBsearch (cmpOrd : Nat → Ordering) (lo : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
      let half := (k + 1) / 2
      let mid := lo + half
      match cmpOrd mid with
      | .lt => pureBsearch cmpOrd lo half
      | .eq => some mid
      | .gt => pureBsearch cmpOrd (mid + 1) (k - half)
termination_by nel => nel
decreasing_by all_goals omega

/-- Equivalent half-open interval `[lo, hi)` binary search. -/
@[expose] def pureBsearchOrd (cmpOrd : Nat → Ordering) (lo hi : Nat) : Option Nat :=
  pureBsearch cmpOrd lo (hi - lo)

/-- Pointer returned by `bsearch` given base address `base`, element stride `size`, and
    search result `res`. -/
@[expose] def bsearchResPtr (base size : BitVec 64) : Option Nat → BitVec 64
  | some idx => base + BitVec.ofNat 64 idx * size
  | none => 0#64

theorem pureBsearch_zero (cmpOrd : Nat → Ordering) (lo : Nat) :
    pureBsearch cmpOrd lo 0 = none := by
  simp [pureBsearch]

theorem pureBsearch_pos (cmpOrd : Nat → Ordering) (lo nel : Nat) (h : 0 < nel) :
    pureBsearch cmpOrd lo nel =
      let half := nel / 2
      let mid := lo + half
      match cmpOrd mid with
      | .lt => pureBsearch cmpOrd lo half
      | .eq => some mid
      | .gt => pureBsearch cmpOrd (mid + 1) (nel - 1 - half) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : nel ≠ 0)
  simp [pureBsearch]

/-- Any `some idx` returned by `pureBsearch` lies in `[lo, lo + nel)` and satisfies
    `cmpOrd idx = .eq`. -/
theorem pureBsearch_sound (cmpOrd : Nat → Ordering) :
    ∀ (nel lo idx : Nat),
      pureBsearch cmpOrd lo nel = some idx →
      lo ≤ idx ∧ idx < lo + nel ∧ cmpOrd idx = .eq := by
  intro nel
  induction nel using Nat.strongRecOn with
  | ind nel ih =>
    intro lo idx hEq
    cases nel with
    | zero => simp [pureBsearch] at hEq
    | succ k =>
      simp only [pureBsearch] at hEq
      cases hCmp : cmpOrd (lo + (k + 1) / 2) with
      | lt =>
        rw [hCmp] at hEq
        obtain ⟨hLo, hHi, hFound⟩ := ih ((k + 1) / 2) (by omega) lo idx hEq
        exact ⟨hLo, by omega, hFound⟩
      | eq =>
        rw [hCmp] at hEq
        injection hEq with hIdx
        subst hIdx
        exact ⟨by omega, by omega, hCmp⟩
      | gt =>
        rw [hCmp] at hEq
        obtain ⟨hLo, hHi, hFound⟩ := ih (k - (k + 1) / 2) (by omega) (lo + (k + 1) / 2 + 1) idx hEq
        exact ⟨by omega, by omega, hFound⟩

/-- Monotonicity predicate for a sorted comparator (`key` vs `arr[i]`):
    if `i ≤ j` and `key` is not greater than `arr[i]`, then `key` is not greater than `arr[j]`,
    and symmetrically for `.gt`. -/
@[expose] def CmpAntitone (cmpOrd : Nat → Ordering) (lo hi : Nat) : Prop :=
  ∀ i j, lo ≤ i → i < j → j < hi →
    (cmpOrd i = .lt → cmpOrd j = .lt) ∧
    (cmpOrd j = .gt → cmpOrd i = .gt) ∧
    (cmpOrd i = .eq → cmpOrd j ≠ .gt) ∧
    (cmpOrd j = .eq → cmpOrd i ≠ .lt)

/-- Completeness: on a sorted range `[lo, lo + nel)`, if `pureBsearch` returns `none`, then
    no index in `[lo, lo + nel)` compares equal to the key. -/
theorem pureBsearch_none_complete (cmpOrd : Nat → Ordering) :
    ∀ (nel lo : Nat),
      CmpAntitone cmpOrd lo (lo + nel) →
      pureBsearch cmpOrd lo nel = none →
      ∀ i, lo ≤ i → i < lo + nel → cmpOrd i ≠ .eq := by
  intro nel
  induction nel using Nat.strongRecOn with
  | ind nel ih =>
    intro lo hMono hNone i hLo hHi hEq
    cases nel with
    | zero => omega
    | succ k =>
      simp only [pureBsearch] at hNone
      let half := (k + 1) / 2
      let mid := lo + half
      cases hCmp : cmpOrd mid with
      | eq => rw [hCmp] at hNone; contradiction
      | lt =>
        rw [hCmp] at hNone
        have hLt : i < mid := by
          rcases Nat.lt_or_ge i mid with hLt | hGe
          · exact hLt
          · rcases Nat.eq_or_lt_of_le hGe with rfl | hGt
            · rw [hCmp] at hEq; contradiction
            · have := (hMono mid i (by omega) hGt hHi).1 hCmp
              rw [this] at hEq; contradiction
        have hMonoL : CmpAntitone cmpOrd lo (lo + half) := fun a b ha hab hb =>
          hMono a b ha hab (by omega)
        exact ih half (by omega) lo hMonoL hNone i hLo hLt hEq
      | gt =>
        rw [hCmp] at hNone
        have hGt : mid < i := by
          rcases Nat.lt_or_ge mid i with hGt | hLe
          · exact hGt
          · rcases Nat.eq_or_lt_of_le hLe with rfl | hLt
            · rw [hCmp] at hEq; contradiction
            · have := (hMono i mid hLo hLt (by omega)).2.1 hCmp
              rw [this] at hEq; contradiction
        have hMonoR : CmpAntitone cmpOrd (mid + 1) (mid + 1 + (k - half)) := fun a b ha hab hb =>
          hMono a b (by omega) hab (by omega)
        exact ih (k - half) (by omega) (mid + 1) hMonoR hNone i (by omega) (by omega) hEq

end

end VerifiedLibraries.MuslRust.Pure
