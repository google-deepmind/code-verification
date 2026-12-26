/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure

/-!
# Pure `strcspn` / `strpbrk` Model (`VerifiedLibraries.Musl.Proofs.Pure.StrCspn`)

ISA-free pure specification model and lemmas for Zig 0.17.1 / musl `strcspn` and `strpbrk`:
- `strcspnLen bs rej`: length of the longest initial prefix of `bs` containing no byte in `rej`
- `strpbrkOffset? bs acc`: byte offset of the first byte of `bs` in `acc`, or `none`
- Exact boundary and prefix characterizations (`strcspnLen_nil_left`, `strcspnLen_nil_right`,
  `strcspnLen_cons`, `strcspnLen_le`, `strcspnLen_of_prefix_hit`, `strcspnLen_of_none`,
  `strcspnLen_eq_of_prefix`, `strcspnLen_not_mem_lt`, `strcspnLen_not_mem_lt_bang`,
  `strcspnLen_mem_at`, `strcspnLen_eq_length_iff`, `strpbrkOffset?_nil_left`,
  `strpbrkOffset?_nil_right`, `strpbrkOffset?_eq_none_iff`, `strpbrkOffset?_eq_some_iff`).

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

public section

/-! ## 1. `strcspn` Pure Model -/

/-- Length of the longest initial prefix of `bs` containing no byte in `rej`. -/
@[expose] def strcspnLen (bs rej : List (BitVec 8)) : Nat :=
  (bs.takeWhile (fun b => !rej.contains b)).length

theorem strcspnLen_nil_left (rej : List (BitVec 8)) : strcspnLen [] rej = 0 := rfl

theorem strcspnLen_nil_right (bs : List (BitVec 8)) : strcspnLen bs [] = bs.length := by
  unfold strcspnLen
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.takeWhile_cons, List.contains_nil, Bool.not_false, ↓reduceIte,
      List.length_cons]
    exact congrArg (· + 1) ih

theorem strcspnLen_cons (b : BitVec 8) (tl rej : List (BitVec 8)) :
    strcspnLen (b :: tl) rej = if b ∈ rej then 0 else strcspnLen tl rej + 1 := by
  unfold strcspnLen
  by_cases hb : b ∈ rej
  · simp only [List.takeWhile_cons, List.contains_iff_mem.mpr hb, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.length_nil, hb]
  · have hcf : rej.contains b = false :=
      Bool.eq_false_iff.mpr fun h => hb (List.contains_iff_mem.mp h)
    simp only [List.takeWhile_cons, hcf, Bool.not_false, ↓reduceIte, List.length_cons, hb]

theorem strcspnLen_le (bs rej : List (BitVec 8)) : strcspnLen bs rej ≤ bs.length := by
  induction bs with
  | nil => simp [strcspnLen]
  | cons b tl ih =>
    rw [strcspnLen_cons, List.length_cons]
    split <;> omega

theorem strcspnLen_of_prefix_hit {bs rej : List (BitVec 8)} {idx : Nat}
    (hlt : idx < bs.length)
    (hmiss : ∀ i (_ : i < idx), bs[i]'(by omega) ∉ rej)
    (hhit : bs[idx]'hlt ∈ rej) :
    strcspnLen bs rej = idx := by
  induction idx generalizing bs with
  | zero =>
    cases bs with
    | nil => nomatch hlt
    | cons b tl =>
      simp only [List.getElem_cons_zero] at hhit
      simp only [strcspnLen_cons, hhit, ↓reduceIte]
  | succ k ih =>
    cases bs with
    | nil => nomatch hlt
    | cons b tl =>
      have hb_out : b ∉ rej := hmiss 0 (Nat.zero_lt_succ k)
      simp only [strcspnLen_cons, hb_out, ↓reduceIte]
      rw [ih (Nat.lt_of_succ_lt_succ hlt)
        (fun i hi => hmiss (i + 1) (Nat.succ_lt_succ hi))
        (by simpa using hhit)]

theorem strcspnLen_of_none {bs rej : List (BitVec 8)}
    (hmiss : ∀ i (hi : i < bs.length), bs[i]'hi ∉ rej) :
    strcspnLen bs rej = bs.length := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    have hb_out : b ∉ rej := hmiss 0 (Nat.zero_lt_succ _)
    simp only [strcspnLen_cons, hb_out, ↓reduceIte, List.length_cons]
    rw [ih (fun i hi => hmiss (i + 1) (Nat.succ_lt_succ hi))]

theorem strcspnLen_eq_of_prefix {bs rej : List (BitVec 8)} {k : Nat}
    (hle : k ≤ bs.length)
    (hmiss : ∀ i (_ : i < k), bs[i]'(by omega) ∉ rej)
    (hend : (hlt : k < bs.length) → bs[k]'hlt ∈ rej) :
    strcspnLen bs rej = k := by
  by_cases hlt : k < bs.length
  · exact strcspnLen_of_prefix_hit hlt hmiss (hend hlt)
  · have hEq : k = bs.length := by omega
    subst hEq
    exact strcspnLen_of_none fun i hi => hmiss i hi

theorem strcspnLen_not_mem_lt {bs rej : List (BitVec 8)} {i : Nat}
    (hi : i < strcspnLen bs rej) :
    bs[i]'(Nat.lt_of_lt_of_le hi (strcspnLen_le bs rej)) ∉ rej := by
  induction bs generalizing i with
  | nil => simp [strcspnLen] at hi
  | cons b tl ih =>
    rw [strcspnLen_cons] at hi
    by_cases hb : b ∈ rej
    · simp only [hb, ↓reduceIte] at hi
      omega
    · simp only [hb, ↓reduceIte] at hi
      cases i with
      | zero => exact hb
      | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem strcspnLen_not_mem_lt_bang {bs rej : List (BitVec 8)} {i : Nat}
    (hi : i < strcspnLen bs rej) :
    bs[i]! ∉ rej := by
  have hlt : i < bs.length := Nat.lt_of_lt_of_le hi (strcspnLen_le bs rej)
  rw [getElem!_pos bs i hlt]
  exact strcspnLen_not_mem_lt hi

theorem strcspnLen_mem_at {bs rej : List (BitVec 8)}
    (hlt : strcspnLen bs rej < bs.length) :
    bs[strcspnLen bs rej]'hlt ∈ rej := by
  induction bs with
  | nil => simp [strcspnLen] at hlt
  | cons b tl ih =>
    by_cases hb : b ∈ rej
    · have hstep : strcspnLen (b :: tl) rej = 0 := by simp [strcspnLen_cons, hb]
      simpa [hstep] using hb
    · have hstep : strcspnLen (b :: tl) rej = strcspnLen tl rej + 1 := by
        simp [strcspnLen_cons, hb]
      have hlt' : strcspnLen tl rej < tl.length := by
        rw [hstep, List.length_cons] at hlt; omega
      simpa [hstep] using ih hlt'

theorem strcspnLen_eq_length_iff (bs rej : List (BitVec 8)) :
    strcspnLen bs rej = bs.length ↔ ∀ b ∈ bs, b ∉ rej := by
  constructor
  · intro h b hb
    rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
    exact strcspnLen_not_mem_lt (h ▸ hi)
  · intro hnone
    exact strcspnLen_of_none fun i hi => hnone _ (List.getElem_mem hi)

/-! ## 2. `strpbrk` Pure Model -/

/-- Byte offset of the first byte of `bs` belonging to `acc`, or `none` if none matches. -/
@[expose] def strpbrkOffset? (bs acc : List (BitVec 8)) : Option Nat :=
  let k := strcspnLen bs acc
  if k < bs.length then some k else none

theorem strpbrkOffset?_nil_left (acc : List (BitVec 8)) :
    strpbrkOffset? [] acc = none := rfl

theorem strpbrkOffset?_nil_right (bs : List (BitVec 8)) :
    strpbrkOffset? bs [] = none := by
  simp [strpbrkOffset?, strcspnLen_nil_right]

theorem strpbrkOffset?_eq_none_iff (bs acc : List (BitVec 8)) :
    strpbrkOffset? bs acc = none ↔ ∀ b ∈ bs, b ∉ acc := by
  unfold strpbrkOffset?
  have hle := strcspnLen_le bs acc
  constructor
  · intro h
    have hEq : strcspnLen bs acc = bs.length := by
      by_cases hlt : strcspnLen bs acc < bs.length
      · simp [hlt] at h
      · omega
    exact (strcspnLen_eq_length_iff bs acc).mp hEq
  · intro hnone
    have hEq := (strcspnLen_eq_length_iff bs acc).mpr hnone
    simp [hEq]

theorem strpbrkOffset?_eq_some_iff (bs acc : List (BitVec 8)) (k : Nat) :
    strpbrkOffset? bs acc = some k ↔
      ∃ hlt : k < bs.length,
        (∀ i (_ : i < k), bs[i]'(by omega) ∉ acc) ∧ bs[k]'hlt ∈ acc := by
  unfold strpbrkOffset?
  constructor
  · intro h
    by_cases hlt : strcspnLen bs acc < bs.length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨hlt, fun i hi => strcspnLen_not_mem_lt hi, strcspnLen_mem_at hlt⟩
    · simp [hlt] at h
  · rintro ⟨hlt, hmiss, hhit⟩
    have hEq : strcspnLen bs acc = k := strcspnLen_of_prefix_hit hlt hmiss hhit
    simp [hEq, hlt]

end

end VerifiedLibraries.Musl.Pure
