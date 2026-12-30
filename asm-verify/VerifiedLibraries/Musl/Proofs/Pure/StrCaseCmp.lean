/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure
public import VerifiedLibraries.Musl.Proofs.Pure.Ctype
public import VerifiedLibraries.Musl.Proofs.Pure.StrCmp

/-!
# Pure Case-Insensitive String-Comparison Models (`VerifiedLibraries.Musl.Proofs.Pure.StrCaseCmp`)

ISA-free pure specification models and lemmas for Zig 0.17.1 / musl `strcasecmp` and `strncasecmp`:
- Re-exports `asciiLower` from `VerifiedLibraries.Musl.Proofs.Pure.Ctype`
- `cStrcasecmp`: exact 32-bit sign result (`0#32`, `1#32`, `0xffffffff#32`) on NUL-free byte lists
- `cStrncasecmp`: exact 32-bit sign result (`0#32`, `1#32`, `0xffffffff#32`) on the first `n` bytes
  of NUL-free byte lists (`cStrcasecmp (s1.take n) (s2.take n)`)
- `cStrncasecmpBuf`: exact 32-bit sign result on arbitrary byte buffers stopping at `n` bytes, the
  first NUL byte, or the first differing ASCII-lowercased byte
- Congruence, symmetry / antisymmetry, zero-iff, and prefix-characterization lemmas.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Musl.Proofs.Pure.{Ctype,StrCmp}`
(`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

open AtomSep.Pure

public section

/-- Exact 32-bit sign result (`0#32`, `1#32`, or `0xffffffff#32`) returned by Zig/musl
    `strcasecmp` on NUL-free byte lists `s1` and `s2`. -/
@[expose] def cStrcasecmp (s1 s2 : List (BitVec 8)) : BitVec 32 :=
  pureStrcmpVal (s1.map asciiLower) (s2.map asciiLower)

/-- Exact 32-bit sign result (`0#32`, `1#32`, or `0xffffffff#32`) returned by Zig/musl
    `strncasecmp` on NUL-free byte lists `s1` and `s2` up to `n` bytes. -/
@[expose] def cStrncasecmp (s1 s2 : List (BitVec 8)) (n : Nat) : BitVec 32 :=
  cStrcasecmp (s1.take n) (s2.take n)

/-- Exact 32-bit sign result (`0#32`, `1#32`, or `0xffffffff#32`) returned by Zig/musl
    `strncasecmp` on arbitrary byte buffers `bs1`, `bs2` with bound `n`, stopping at `n` bytes,
    the first NUL byte, or the first differing ASCII-lowercased byte. -/
@[expose] def cStrncasecmpBuf (bs1 bs2 : List (BitVec 8)) (n : Nat) : BitVec 32 :=
  pureStrncmpVal n (bs1.map asciiLower) (bs2.map asciiLower)

theorem not_mem_zero_map_asciiLower {s : List (BitVec 8)} (h : 0#8 ∉ s) :
    0#8 ∉ s.map asciiLower := by
  intro hm
  rcases List.mem_map.mp hm with ⟨b, hb, hEq⟩
  exact h (((asciiLower_eq_zero_iff b).mp hEq) ▸ hb)

theorem cStrcasecmp_self (s : List (BitVec 8)) : cStrcasecmp s s = 0#32 :=
  pureStrcmpVal_self (s.map asciiLower)

theorem cStrncasecmp_zero (s1 s2 : List (BitVec 8)) : cStrncasecmp s1 s2 0 = 0#32 := rfl

theorem cStrncasecmp_self (s : List (BitVec 8)) (n : Nat) : cStrncasecmp s s n = 0#32 :=
  cStrcasecmp_self (s.take n)

theorem cStrncasecmpBuf_zero (bs1 bs2 : List (BitVec 8)) : cStrncasecmpBuf bs1 bs2 0 = 0#32 := rfl

theorem cStrncasecmpBuf_self (bs : List (BitVec 8)) (n : Nat) : cStrncasecmpBuf bs bs n = 0#32 :=
  pureStrncmpVal_self n (bs.map asciiLower)

theorem cStrcasecmp_sign (s1 s2 : List (BitVec 8)) :
    (cStrcasecmp s1 s2 = 0#32 ↔ s1.map asciiLower = s2.map asciiLower) ∧
    ((cStrcasecmp s1 s2).toInt < 0 ↔ bytesLt (s1.map asciiLower) (s2.map asciiLower) = true) ∧
    (0 < (cStrcasecmp s1 s2).toInt ↔ bytesLt (s2.map asciiLower) (s1.map asciiLower) = true) :=
  pureStrcmpVal_sign (s1.map asciiLower) (s2.map asciiLower)

theorem cStrcasecmp_eq_zero_iff (s1 s2 : List (BitVec 8)) :
    cStrcasecmp s1 s2 = 0#32 ↔ s1.map asciiLower = s2.map asciiLower :=
  (cStrcasecmp_sign s1 s2).1

theorem cStrncasecmp_sign (s1 s2 : List (BitVec 8)) (n : Nat) :
    (cStrncasecmp s1 s2 n = 0#32 ↔ (s1.take n).map asciiLower = (s2.take n).map asciiLower) ∧
    ((cStrncasecmp s1 s2 n).toInt < 0 ↔
      bytesLt ((s1.take n).map asciiLower) ((s2.take n).map asciiLower) = true) ∧
    (0 < (cStrncasecmp s1 s2 n).toInt ↔
      bytesLt ((s2.take n).map asciiLower) ((s1.take n).map asciiLower) = true) :=
  cStrcasecmp_sign (s1.take n) (s2.take n)

theorem cStrncasecmp_eq_zero_iff (s1 s2 : List (BitVec 8)) (n : Nat) :
    cStrncasecmp s1 s2 n = 0#32 ↔ (s1.take n).map asciiLower = (s2.take n).map asciiLower :=
  (cStrncasecmp_sign s1 s2 n).1

theorem cStrcasecmp_congr {s1 s1' s2 s2' : List (BitVec 8)}
    (h1 : s1.map asciiLower = s1'.map asciiLower)
    (h2 : s2.map asciiLower = s2'.map asciiLower) :
    cStrcasecmp s1 s2 = cStrcasecmp s1' s2' := by
  unfold cStrcasecmp; rw [h1, h2]

theorem cStrncasecmp_congr {s1 s1' s2 s2' : List (BitVec 8)} {n : Nat}
    (h1 : (s1.take n).map asciiLower = (s1'.take n).map asciiLower)
    (h2 : (s2.take n).map asciiLower = (s2'.take n).map asciiLower) :
    cStrncasecmp s1 s2 n = cStrncasecmp s1' s2' n := by
  unfold cStrncasecmp cStrcasecmp; rw [h1, h2]

private theorem pureStrcmpVal_antisymm :
    ∀ (xs ys : List (BitVec 8)), pureStrcmpVal ys xs = -pureStrcmpVal xs ys
  | [], [] => by decide
  | [], _ :: _ => by unfold pureStrcmpVal; decide
  | _ :: _, [] => by unfold pureStrcmpVal; decide
  | a :: xs, b :: ys => by
    unfold pureStrcmpVal
    by_cases hab : a = b
    · subst hab; simp [pureStrcmpVal_antisymm xs ys]
    · have h1 : (a == b) = false := beq_eq_false_iff_ne.mpr hab
      have h2 : (b == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm hab)
      have hnat : a.toNat ≠ b.toNat := fun h => hab (BitVec.eq_of_toNat_eq h)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : a.toNat < b.toNat
      · have hgt : ¬(b.toNat < a.toNat) := by omega
        simp only [hlt, hgt, ↓reduceIte]; decide
      · have hgt : b.toNat < a.toNat := by omega
        simp only [hlt, hgt, ↓reduceIte]; decide

theorem cStrcasecmp_antisymm (s1 s2 : List (BitVec 8)) :
    cStrcasecmp s2 s1 = -cStrcasecmp s1 s2 :=
  pureStrcmpVal_antisymm (s1.map asciiLower) (s2.map asciiLower)

theorem cStrcasecmp_symm_eq_zero (s1 s2 : List (BitVec 8)) :
    cStrcasecmp s1 s2 = 0#32 ↔ cStrcasecmp s2 s1 = 0#32 := by
  rw [cStrcasecmp_eq_zero_iff, cStrcasecmp_eq_zero_iff, eq_comm]

theorem cStrncasecmp_antisymm (s1 s2 : List (BitVec 8)) (n : Nat) :
    cStrncasecmp s2 s1 n = -cStrncasecmp s1 s2 n :=
  cStrcasecmp_antisymm (s1.take n) (s2.take n)

theorem cStrncasecmp_symm_eq_zero (s1 s2 : List (BitVec 8)) (n : Nat) :
    cStrncasecmp s1 s2 n = 0#32 ↔ cStrncasecmp s2 s1 n = 0#32 := by
  rw [cStrncasecmp_eq_zero_iff, cStrncasecmp_eq_zero_iff, eq_comm]

theorem cStrncasecmpBuf_nulTerm_eq (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat)
    (h1 : 0#8 ∉ s1) (h2 : 0#8 ∉ s2) :
    cStrncasecmpBuf (s1 ++ 0#8 :: t1) (s2 ++ 0#8 :: t2) n = cStrncasecmp s1 s2 n := by
  unfold cStrncasecmpBuf cStrncasecmp cStrcasecmp
  rw [List.map_append, List.map_cons, List.map_append, List.map_cons, asciiLower_zero]
  rw [pureStrncmpVal_nulTerm_eq n (s1.map asciiLower) (s2.map asciiLower)
        (t1.map asciiLower) (t2.map asciiLower)
        (not_mem_zero_map_asciiLower h1) (not_mem_zero_map_asciiLower h2)]
  rw [List.map_take, List.map_take]

theorem cStrncasecmpBuf_eq_take (bs1 bs2 : List (BitVec 8)) (n : Nat) :
    cStrncasecmpBuf bs1 bs2 n = cStrncasecmpBuf (bs1.take n) (bs2.take n) n := by
  unfold cStrncasecmpBuf
  rw [List.map_take, List.map_take]
  exact pureStrncmpVal_eq_take n (bs1.map asciiLower) (bs2.map asciiLower)

theorem cStrncasecmpBuf_of_prefix_eq (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (h : (bs1.take n).map asciiLower = (bs2.take n).map asciiLower) :
    cStrncasecmpBuf bs1 bs2 n = 0#32 := by
  unfold cStrncasecmpBuf
  refine pureStrncmpVal_of_prefix_eq n (bs1.map asciiLower) (bs2.map asciiLower) ?_
  rw [← List.map_take, ← List.map_take, h]

theorem cStrncasecmpBuf_noNul_eq_cStrncasecmp (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (h1 : n ≤ bs1.length) (h2 : n ≤ bs2.length)
    (hno : 0#8 ∉ bs1.take n ∨ 0#8 ∉ bs2.take n) :
    cStrncasecmpBuf bs1 bs2 n = cStrncasecmp bs1 bs2 n := by
  unfold cStrncasecmpBuf cStrncasecmp cStrcasecmp
  have hno' : 0#8 ∉ (bs1.map asciiLower).take n ∨ 0#8 ∉ (bs2.map asciiLower).take n := by
    rw [← List.map_take, ← List.map_take]
    exact hno.imp not_mem_zero_map_asciiLower not_mem_zero_map_asciiLower
  rw [pureStrncmpVal_noNul_eq_pureStrcmpVal n (bs1.map asciiLower) (bs2.map asciiLower)
        (by simpa using h1) (by simpa using h2) hno',
      ← List.map_take, ← List.map_take]

theorem cStrcasecmp_of_prefix_eq_nul
    (s1 s2 t1 t2 : List (BitVec 8)) (idx : Nat)
    (h1 : idx < (s1 ++ 0#8 :: t1).length) (h2 : idx < (s2 ++ 0#8 :: t2).length)
    (hno1 : 0#8 ∉ s1) (hno2 : 0#8 ∉ s2)
    (hpre : ∀ j (_ : j < idx),
      asciiLower ((s1 ++ 0#8 :: t1)[j]'(by omega)) =
        asciiLower ((s2 ++ 0#8 :: t2)[j]'(by omega)) ∧
      (s1 ++ 0#8 :: t1)[j]'(by omega) ≠ 0#8)
    (hget1 : (s1 ++ 0#8 :: t1)[idx]'h1 = 0#8)
    (hget2 : (s2 ++ 0#8 :: t2)[idx]'h2 = 0#8) :
    cStrcasecmp s1 s2 = 0#32 := by
  unfold cStrcasecmp
  have h1' : idx < (s1.map asciiLower ++ 0#8 :: t1.map asciiLower).length := by
    simpa [List.length_append] using h1
  have h2' : idx < (s2.map asciiLower ++ 0#8 :: t2.map asciiLower).length := by
    simpa [List.length_append] using h2
  have hmap1 : (s1.map asciiLower ++ 0#8 :: t1.map asciiLower) = (s1 ++ 0#8 :: t1).map asciiLower := by
    simp [List.map_append, asciiLower_zero]
  have hmap2 : (s2.map asciiLower ++ 0#8 :: t2.map asciiLower) = (s2 ++ 0#8 :: t2).map asciiLower := by
    simp [List.map_append, asciiLower_zero]
  refine pureStrcmpVal_of_prefix_eq_nul (s1.map asciiLower) (s2.map asciiLower)
    (t1.map asciiLower) (t2.map asciiLower) idx h1' h2'
    (not_mem_zero_map_asciiLower hno1) (not_mem_zero_map_asciiLower hno2) ?_ ?_ ?_
  · intro j hj
    have hp := hpre j hj
    have hg1 : (s1.map asciiLower ++ 0#8 :: t1.map asciiLower)[j]'(by omega) =
        asciiLower ((s1 ++ 0#8 :: t1)[j]'(by omega)) := by
      simp only [hmap1, List.getElem_map]
    have hg2 : (s2.map asciiLower ++ 0#8 :: t2.map asciiLower)[j]'(by omega) =
        asciiLower ((s2 ++ 0#8 :: t2)[j]'(by omega)) := by
      simp only [hmap2, List.getElem_map]
    rw [hg1, hg2]
    exact ⟨hp.1, fun hz => hp.2 ((asciiLower_eq_zero_iff _).mp hz)⟩
  · simp only [hmap1, List.getElem_map, hget1, asciiLower_zero]
  · simp only [hmap2, List.getElem_map, hget2, asciiLower_zero]

theorem cStrcasecmp_of_prefix_diff
    (s1 s2 t1 t2 : List (BitVec 8)) (idx : Nat)
    (h1 : idx < (s1 ++ 0#8 :: t1).length) (h2 : idx < (s2 ++ 0#8 :: t2).length)
    (hno1 : 0#8 ∉ s1) (hno2 : 0#8 ∉ s2)
    (hpre : ∀ j (_ : j < idx),
      asciiLower ((s1 ++ 0#8 :: t1)[j]'(by omega)) =
        asciiLower ((s2 ++ 0#8 :: t2)[j]'(by omega)) ∧
      (s1 ++ 0#8 :: t1)[j]'(by omega) ≠ 0#8)
    (hne : asciiLower ((s1 ++ 0#8 :: t1)[idx]'h1) ≠ asciiLower ((s2 ++ 0#8 :: t2)[idx]'h2)) :
    cStrcasecmp s1 s2 =
      byteCmpSign32 (asciiLower ((s1 ++ 0#8 :: t1)[idx]'h1))
        (asciiLower ((s2 ++ 0#8 :: t2)[idx]'h2)) := by
  unfold cStrcasecmp
  have h1' : idx < (s1.map asciiLower ++ 0#8 :: t1.map asciiLower).length := by
    simpa [List.length_append] using h1
  have h2' : idx < (s2.map asciiLower ++ 0#8 :: t2.map asciiLower).length := by
    simpa [List.length_append] using h2
  have hmap1 : (s1.map asciiLower ++ 0#8 :: t1.map asciiLower) = (s1 ++ 0#8 :: t1).map asciiLower := by
    simp [List.map_append, asciiLower_zero]
  have hmap2 : (s2.map asciiLower ++ 0#8 :: t2.map asciiLower) = (s2 ++ 0#8 :: t2).map asciiLower := by
    simp [List.map_append, asciiLower_zero]
  have hres := pureStrcmpVal_of_prefix_diff (s1.map asciiLower) (s2.map asciiLower)
    (t1.map asciiLower) (t2.map asciiLower) idx h1' h2'
    (not_mem_zero_map_asciiLower hno1) (not_mem_zero_map_asciiLower hno2)
    (fun j hj => by
      have hp := hpre j hj
      have hg1 : (s1.map asciiLower ++ 0#8 :: t1.map asciiLower)[j]'(by omega) =
          asciiLower ((s1 ++ 0#8 :: t1)[j]'(by omega)) := by
        simp only [hmap1, List.getElem_map]
      have hg2 : (s2.map asciiLower ++ 0#8 :: t2.map asciiLower)[j]'(by omega) =
          asciiLower ((s2 ++ 0#8 :: t2)[j]'(by omega)) := by
        simp only [hmap2, List.getElem_map]
      rw [hg1, hg2]
      exact ⟨hp.1, fun hz => hp.2 ((asciiLower_eq_zero_iff _).mp hz)⟩)
    (by
      have hg1 : (s1.map asciiLower ++ 0#8 :: t1.map asciiLower)[idx]'h1' =
          asciiLower ((s1 ++ 0#8 :: t1)[idx]'h1) := by simp only [hmap1, List.getElem_map]
      have hg2 : (s2.map asciiLower ++ 0#8 :: t2.map asciiLower)[idx]'h2' =
          asciiLower ((s2 ++ 0#8 :: t2)[idx]'h2) := by simp only [hmap2, List.getElem_map]
      rw [hg1, hg2]; exact hne)
  have hg1 : (s1.map asciiLower ++ 0#8 :: t1.map asciiLower)[idx]'h1' =
      asciiLower ((s1 ++ 0#8 :: t1)[idx]'h1) := by simp only [hmap1, List.getElem_map]
  have hg2 : (s2.map asciiLower ++ 0#8 :: t2.map asciiLower)[idx]'h2' =
      asciiLower ((s2 ++ 0#8 :: t2)[idx]'h2) := by simp only [hmap2, List.getElem_map]
  rwa [hg1, hg2] at hres

theorem cStrncasecmpBuf_of_prefix_eq_nul
    (bs1 bs2 : List (BitVec 8)) (n idx : Nat)
    (h1 : idx < bs1.length) (h2 : idx < bs2.length)
    (hpre : ∀ j (_ : j < idx),
      asciiLower (bs1[j]'(by omega)) = asciiLower (bs2[j]'(by omega)) ∧
      bs1[j]'(by omega) ≠ 0#8)
    (hget1 : bs1[idx]'h1 = 0#8) (hget2 : bs2[idx]'h2 = 0#8) :
    cStrncasecmpBuf bs1 bs2 n = 0#32 := by
  unfold cStrncasecmpBuf
  refine pureStrncmpVal_of_prefix_eq_nul n (bs1.map asciiLower) (bs2.map asciiLower) idx
    (by simpa using h1) (by simpa using h2) ?_ ?_ ?_
  · intro j hj
    have hp := hpre j hj
    simp only [List.getElem_map]
    exact ⟨hp.1, fun hz => hp.2 ((asciiLower_eq_zero_iff _).mp hz)⟩
  · simp [hget1, asciiLower_zero]
  · simp [hget2, asciiLower_zero]

theorem cStrncasecmpBuf_of_prefix_eq_bound
    (bs1 bs2 : List (BitVec 8)) (n idx : Nat)
    (h1 : idx ≤ bs1.length) (h2 : idx ≤ bs2.length) (hle : n ≤ idx)
    (hpre : ∀ j (_ : j < idx),
      asciiLower (bs1[j]'(by omega)) = asciiLower (bs2[j]'(by omega))) :
    cStrncasecmpBuf bs1 bs2 n = 0#32 := by
  unfold cStrncasecmpBuf
  refine pureStrncmpVal_of_prefix_eq_bound n (bs1.map asciiLower) (bs2.map asciiLower) idx
    (by simpa using h1) (by simpa using h2) hle ?_
  intro j hj
  simp [hpre j hj]

theorem cStrncasecmpBuf_of_prefix_diff
    (bs1 bs2 : List (BitVec 8)) (n idx : Nat)
    (h1 : idx < bs1.length) (h2 : idx < bs2.length) (hlt : idx < n)
    (hpre : ∀ j (_ : j < idx),
      asciiLower (bs1[j]'(by omega)) = asciiLower (bs2[j]'(by omega)) ∧
      bs1[j]'(by omega) ≠ 0#8)
    (hne : asciiLower (bs1[idx]'h1) ≠ asciiLower (bs2[idx]'h2)) :
    cStrncasecmpBuf bs1 bs2 n =
      byteCmpSign32 (asciiLower (bs1[idx]'h1)) (asciiLower (bs2[idx]'h2)) := by
  unfold cStrncasecmpBuf
  have hres := pureStrncmpVal_of_prefix_diff n (bs1.map asciiLower) (bs2.map asciiLower) idx
    (by simpa using h1) (by simpa using h2) hlt
    (fun j hj => by
      have hp := hpre j hj
      simp only [List.getElem_map]
      exact ⟨hp.1, fun hz => hp.2 ((asciiLower_eq_zero_iff _).mp hz)⟩)
    (by simpa using hne)
  simpa using hres

end

end VerifiedLibraries.Musl.Pure
