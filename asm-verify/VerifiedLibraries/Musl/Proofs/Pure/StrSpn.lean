/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure

/-!
# Pure `strspn` Model (`VerifiedLibraries.Musl.Proofs.Pure.StrSpn`)

ISA-free pure specification model and lemmas for Zig 0.17.1 / musl `strspn`:
- `strspnLen bs acc`: length of the longest prefix of `bs` whose bytes all belong to `acc`
- Exact boundary and prefix characterizations (`strspnLen_nil_left`, `strspnLen_nil_right`,
  `strspnLen_le`, `strspnLen_of_prefix_miss`, `strspnLen_of_all`, `strspnLen_mem_lt`,
  `strspnLen_not_mem_at`, `strspnLen_eq_length_iff`).

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

public section

/-- Length of the longest prefix of `bs` whose bytes all belong to `acc`. -/
@[expose] def strspnLen (bs acc : List (BitVec 8)) : Nat :=
  (bs.takeWhile (fun b => acc.contains b)).length

theorem strspnLen_nil_left (acc : List (BitVec 8)) : strspnLen [] acc = 0 := rfl

theorem strspnLen_nil_right (bs : List (BitVec 8)) : strspnLen bs [] = 0 := by
  cases bs <;> rfl

theorem strspnLen_le (bs acc : List (BitVec 8)) : strspnLen bs acc ≤ bs.length := by
  unfold strspnLen
  induction bs with
  | nil => simp
  | cons b tl ih =>
    simp only [List.takeWhile_cons, List.length_cons]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem strspnLen_of_prefix_miss {bs acc : List (BitVec 8)} {idx : Nat}
    (hlt : idx < bs.length)
    (hhit : ∀ i (_ : i < idx), bs[i]'(by omega) ∈ acc)
    (hmiss : bs[idx]'hlt ∉ acc) :
    strspnLen bs acc = idx := by
  unfold strspnLen
  induction idx generalizing bs with
  | zero =>
    cases bs with
    | nil => nomatch hlt
    | cons b tl =>
      have hc : acc.contains b = false :=
        Bool.eq_false_iff.mpr fun h => hmiss (List.contains_iff_mem.mp h)
      simp only [List.takeWhile_cons, hc, Bool.false_eq_true, ↓reduceIte, List.length_nil]
  | succ k ih =>
    cases bs with
    | nil => nomatch hlt
    | cons b tl =>
      have hb_in : b ∈ acc := hhit 0 (Nat.zero_lt_succ k)
      have hc : acc.contains b = true := List.contains_iff_mem.mpr hb_in
      simp only [List.takeWhile_cons, hc, ↓reduceIte, List.length_cons]
      rw [ih (Nat.lt_of_succ_lt_succ hlt)
        (fun i hi => hhit (i + 1) (Nat.succ_lt_succ hi))
        (by simpa using hmiss)]

theorem strspnLen_of_all {bs acc : List (BitVec 8)}
    (hhit : ∀ i (hi : i < bs.length), bs[i]'hi ∈ acc) :
    strspnLen bs acc = bs.length := by
  unfold strspnLen
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    have hb_in : b ∈ acc := hhit 0 (Nat.zero_lt_succ _)
    have hc : acc.contains b = true := List.contains_iff_mem.mpr hb_in
    simp only [List.takeWhile_cons, hc, ↓reduceIte, List.length_cons]
    rw [ih (fun i hi => hhit (i + 1) (Nat.succ_lt_succ hi))]

theorem strspnLen_mem_lt {bs acc : List (BitVec 8)} {i : Nat}
    (hi : i < strspnLen bs acc) :
    bs[i]'(Nat.lt_of_lt_of_le hi (strspnLen_le bs acc)) ∈ acc := by
  induction bs generalizing i with
  | nil => simp [strspnLen] at hi
  | cons b tl ih =>
    unfold strspnLen at hi
    by_cases hb : b ∈ acc
    · simp only [List.takeWhile_cons, List.contains_iff_mem.mpr hb, ↓reduceIte,
        List.length_cons] at hi
      cases i with
      | zero => exact hb
      | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)
    · have hcf : acc.contains b = false :=
        Bool.eq_false_iff.mpr fun h => hb (List.contains_iff_mem.mp h)
      simp only [List.takeWhile_cons, hcf, Bool.false_eq_true, ↓reduceIte, List.length_nil] at hi
      omega

theorem strspnLen_not_mem_at {bs acc : List (BitVec 8)}
    (hlt : strspnLen bs acc < bs.length) :
    bs[strspnLen bs acc]'hlt ∉ acc := by
  induction bs with
  | nil => simp [strspnLen] at hlt
  | cons b tl ih =>
    by_cases hb : b ∈ acc
    · have hstep : strspnLen (b :: tl) acc = strspnLen tl acc + 1 := by
        simp only [strspnLen, List.takeWhile_cons, List.contains_iff_mem.mpr hb, ↓reduceIte,
          List.length_cons]
      have hlt' : strspnLen tl acc < tl.length := by
        rw [hstep, List.length_cons] at hlt; omega
      have := ih hlt'
      simpa [hstep] using this
    · have hcf : acc.contains b = false :=
        Bool.eq_false_iff.mpr fun h => hb (List.contains_iff_mem.mp h)
      have hstep : strspnLen (b :: tl) acc = 0 := by
        simp only [strspnLen, List.takeWhile_cons, hcf, Bool.false_eq_true, ↓reduceIte,
          List.length_nil]
      simpa [hstep] using hb

theorem strspnLen_eq_length_iff (bs acc : List (BitVec 8)) :
    strspnLen bs acc = bs.length ↔ ∀ b ∈ bs, b ∈ acc := by
  constructor
  · intro h b hb
    rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
    exact strspnLen_mem_lt (h ▸ hi)
  · intro hall
    exact strspnLen_of_all fun i hi => hall _ (List.getElem_mem hi)

end

end VerifiedLibraries.Musl.Pure
