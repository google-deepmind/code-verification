/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Pure.Ctype

/-!
# Pure Specifications for Case-Insensitive Comparison, String Copy, & Substring Search (`VerifiedLibraries.MuslRust.Proofs.Pure.StrExtra`)

Standalone ISA-free pure models for:
- `strcasecmp` / `strncasecmp` (`cStrcasecmp`, `cStrncasecmp`, `cStrncasecmpBuf`) returning exact
  musl 32-bit byte difference `(asciiLower l).zeroExtend 32 - (asciiLower r).zeroExtend 32`.
- `strcpy` / `strncpy` / `__stpcpy` / `__stpncpy` (`cStrncpyCopyLen`, `cStrncpyBufBytes`,
  `cStrncpyBytes`, `strncpySrcOk`).
- `strstr` (`findSubsliceIdx?`, `strstrPtr`, `hasSubsliceAt`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Pure

public section

/-! ## 1. Case-Insensitive Comparison (`strcasecmp` / `strncasecmp`) -/

/-- Exact musl `strcasecmp(s1, s2)` return value on NUL-free byte lists `s1`, `s2`. -/
@[expose] def cStrcasecmp : List (BitVec 8) → List (BitVec 8) → BitVec 32
  | [], [] => 0#32
  | [], b :: _ => 0#32 - (asciiLower b).zeroExtend 32
  | a :: _, [] => (asciiLower a).zeroExtend 32
  | a :: xs, b :: ys =>
      if asciiLower a == asciiLower b then cStrcasecmp xs ys
      else (asciiLower a).zeroExtend 32 - (asciiLower b).zeroExtend 32

/-- Exact musl `strncasecmp(s1, s2, n)` return value on NUL-free byte lists `s1`, `s2`. -/
@[expose] def cStrncasecmp : List (BitVec 8) → List (BitVec 8) → Nat → BitVec 32
  | _, _, 0 => 0#32
  | [], [], _ + 1 => 0#32
  | [], b :: _, _ + 1 => 0#32 - (asciiLower b).zeroExtend 32
  | a :: _, [], _ + 1 => (asciiLower a).zeroExtend 32
  | a :: xs, b :: ys, k + 1 =>
      if asciiLower a == asciiLower b then cStrncasecmp xs ys k
      else (asciiLower a).zeroExtend 32 - (asciiLower b).zeroExtend 32

/-- Exact musl `strncasecmp(bs1, bs2, n)` on arbitrary byte buffers (may contain `0#8` bytes;
    stops at the first NUL or differing lowered byte or after `n` bytes). -/
@[expose] def cStrncasecmpBuf : List (BitVec 8) → List (BitVec 8) → Nat → BitVec 32
  | _, _, 0 => 0#32
  | a :: xs, b :: ys, k + 1 =>
      if a == 0#8 || b == 0#8 || asciiLower a != asciiLower b then
        (asciiLower a).zeroExtend 32 - (asciiLower b).zeroExtend 32
      else
        cStrncasecmpBuf xs ys k
  | [], [], _ + 1 => 0#32
  | [], b :: _, _ + 1 => 0#32 - (asciiLower b).zeroExtend 32
  | a :: _, [], _ + 1 => (asciiLower a).zeroExtend 32

theorem cStrcasecmp_refl (s : List (BitVec 8)) : cStrcasecmp s s = 0#32 := by
  induction s with
  | nil => rfl
  | cons a xs ih => simp [cStrcasecmp, ih]

theorem cStrncasecmp_zero (s1 s2 : List (BitVec 8)) : cStrncasecmp s1 s2 0 = 0#32 := by
  simp [cStrncasecmp]

theorem cStrncasecmp_refl (s : List (BitVec 8)) (n : Nat) : cStrncasecmp s s n = 0#32 := by
  induction s generalizing n with
  | nil => cases n <;> rfl
  | cons a xs ih =>
    cases n with
    | zero => rfl
    | succ k => simp [cStrncasecmp, ih k]

theorem cStrncasecmpBuf_zero (bs1 bs2 : List (BitVec 8)) : cStrncasecmpBuf bs1 bs2 0 = 0#32 := by
  simp [cStrncasecmpBuf]

theorem cStrncasecmpBuf_cstr (s1 s2 t1 t2 : List (BitVec 8))
    (h1 : 0#8 ∉ s1) (h2 : 0#8 ∉ s2) (n : Nat) :
    cStrncasecmpBuf (s1 ++ [0#8] ++ t1) (s2 ++ [0#8] ++ t2) n = cStrncasecmp s1 s2 n := by
  induction s1 generalizing s2 n with
  | nil =>
    cases n with
    | zero => rfl
    | succ k =>
      cases s2 with
      | nil => simp [cStrncasecmpBuf, cStrncasecmp, asciiLower_zero]
      | cons b ys => simp [cStrncasecmpBuf, cStrncasecmp, asciiLower_zero]
  | cons a xs ih =>
    have ha : a ≠ 0#8 := fun h => h1 (by simp [h])
    have hxs : 0#8 ∉ xs := fun h => h1 (by simp [h])
    cases n with
    | zero => rfl
    | succ k =>
      cases s2 with
      | nil => simp [cStrncasecmpBuf, cStrncasecmp, asciiLower_zero]
      | cons b ys =>
        have hb : b ≠ 0#8 := fun h => h2 (by simp [h])
        have hys : 0#8 ∉ ys := fun h => h2 (by simp [h])
        simp only [List.cons_append, cStrncasecmpBuf, cStrncasecmp]
        have haB : (a == 0#8) = false := beq_false_of_ne ha
        have hbB : (b == 0#8) = false := beq_false_of_ne hb
        rw [haB, hbB]
        simp only [Bool.false_or]
        by_cases hEq : asciiLower a = asciiLower b
        · simp only [hEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          simpa [List.append_assoc] using ih ys hxs hys k
        · simp [hEq]

/-! ## 2. String Copy (`strcpy` / `strncpy` / `__stpcpy` / `__stpncpy`) -/

/-- Number of non-NUL bytes copied from `srcBs` by `strncpy`/`__stpncpy` up to `n`. -/
@[expose] def cStrncpyCopyLen : Nat → List (BitVec 8) → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, b :: bs => if b == 0#8 then 0 else 1 + cStrncpyCopyLen k bs

/-- Exact `n`-byte output written by `strncpy(dst, src, n)` / `__stpncpy(dst, src, n)`:
    the non-NUL prefix of `srcBs` (up to `n` bytes) followed by zero padding to length `n`. -/
@[expose] def cStrncpyBufBytes (srcBs : List (BitVec 8)) (n : Nat) : List (BitVec 8) :=
  let k := cStrncpyCopyLen n srcBs
  srcBs.take k ++ List.replicate (n - k) 0#8

/-- Output bytes written by `strncpy(dst, s ++ [0], n)` on a NUL-free string `s`. -/
@[expose] def cStrncpyBytes (s : List (BitVec 8)) (n : Nat) : List (BitVec 8) :=
  let k := min s.length n
  s.take k ++ List.replicate (n - k) 0#8

/-- Source readability condition for `strncpy`/`__stpncpy`: either `n ≤ srcBs.length` or `srcBs`
    already contains a terminating `0#8`. -/
@[expose] def strncpySrcOk (srcBs : List (BitVec 8)) (n : Nat) : Prop :=
  n ≤ srcBs.length ∨ 0#8 ∈ srcBs

theorem cStrncpyCopyLen_le_n (n : Nat) (srcBs : List (BitVec 8)) :
    cStrncpyCopyLen n srcBs ≤ n := by
  induction n generalizing srcBs with
  | zero => simp [cStrncpyCopyLen]
  | succ k ih =>
    cases srcBs with
    | nil => simp [cStrncpyCopyLen]
    | cons b bs =>
      simp only [cStrncpyCopyLen]
      split
      · omega
      · have := ih bs; omega

theorem cStrncpyCopyLen_le_len (n : Nat) (srcBs : List (BitVec 8)) :
    cStrncpyCopyLen n srcBs ≤ srcBs.length := by
  induction n generalizing srcBs with
  | zero => simp [cStrncpyCopyLen]
  | succ k ih =>
    cases srcBs with
    | nil => simp [cStrncpyCopyLen]
    | cons b bs =>
      simp only [cStrncpyCopyLen, List.length_cons]
      split
      · omega
      · have := ih bs; omega

theorem cStrncpyBufBytes_length (srcBs : List (BitVec 8)) (n : Nat) :
    (cStrncpyBufBytes srcBs n).length = n := by
  unfold cStrncpyBufBytes
  have h1 := cStrncpyCopyLen_le_n n srcBs
  have h2 := cStrncpyCopyLen_le_len n srcBs
  simp only [List.length_append, List.length_take, List.length_replicate]
  omega

theorem cStrncpyCopyLen_cstr (s tail : List (BitVec 8)) (hs : 0#8 ∉ s) (n : Nat) :
    cStrncpyCopyLen n (s ++ [0#8] ++ tail) = min s.length n := by
  induction s generalizing n with
  | nil =>
    cases n <;> simp [cStrncpyCopyLen]
  | cons b bs ih =>
    have hb : b ≠ 0#8 := fun h => hs (by simp [h])
    have hbs : 0#8 ∉ bs := fun h => hs (by simp [h])
    cases n with
    | zero => simp [cStrncpyCopyLen]
    | succ k =>
      simp only [List.cons_append, cStrncpyCopyLen, beq_iff_eq, hb, ↓reduceIte,
        List.length_cons, ih hbs k]
      omega

theorem cStrncpyBufBytes_cstr (s tail : List (BitVec 8)) (hs : 0#8 ∉ s) (n : Nat) :
    cStrncpyBufBytes (s ++ [0#8] ++ tail) n = cStrncpyBytes s n := by
  unfold cStrncpyBufBytes cStrncpyBytes
  rw [cStrncpyCopyLen_cstr s tail hs n]
  dsimp only []
  rw [List.append_assoc, List.take_append_of_le_length (Nat.min_le_left _ _)]

/-! ## 3. Substring Search (`strstr`) -/

/-- True iff `needle` occurs contiguously inside `hay` starting at index `i`. -/
@[expose] def hasSubsliceAt (needle hay : List (BitVec 8)) (i : Nat) : Bool :=
  decide (i + needle.length ≤ hay.length) && ((hay.drop i).take needle.length == needle)

/-- First index `i ≤ hay.length - needle.length` where `needle` occurs in `hay`, or `none`.
    Returns `some 0` when `needle = []`. -/
@[expose] def findSubsliceIdx? (needle hay : List (BitVec 8)) : Option Nat :=
  let rec go (i fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
        if hasSubsliceAt needle hay i then some i
        else go (i + 1) fuel'
  go 0 (hay.length + 1)

/-- Pointer returned by `strstr(hayPtr, needle)` on NUL-free `needle`, `hay`. -/
@[expose] def strstrPtr (hayPtr : BitVec 64) (needle hay : List (BitVec 8)) : BitVec 64 :=
  match findSubsliceIdx? needle hay with
  | some idx => hayPtr + BitVec.ofNat 64 idx
  | none => 0#64

theorem findSubsliceIdx?_nil (hay : List (BitVec 8)) :
    findSubsliceIdx? [] hay = some 0 := by
  simp [findSubsliceIdx?, findSubsliceIdx?.go, hasSubsliceAt]

private theorem findSubsliceIdx?_go_spec (needle hay : List (BitVec 8)) :
    ∀ (fuel i : Nat),
      (∀ idx, findSubsliceIdx?.go needle hay i fuel = some idx →
        i ≤ idx ∧ idx < i + fuel ∧ hasSubsliceAt needle hay idx = true ∧
        ∀ j, i ≤ j → j < idx → hasSubsliceAt needle hay j = false) ∧
      (findSubsliceIdx?.go needle hay i fuel = none →
        ∀ j, i ≤ j → j < i + fuel → hasSubsliceAt needle hay j = false) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i
    refine ⟨fun idx h => by simp [findSubsliceIdx?.go] at h, fun _ j hj1 hj2 => by omega⟩
  | succ f ih =>
    intro i
    obtain ⟨ihSome, ihNone⟩ := ih (i + 1)
    constructor
    · intro idx hEq
      simp only [findSubsliceIdx?.go] at hEq
      split at hEq
      · rename_i hAt
        injection hEq with hIdx
        subst hIdx
        exact ⟨Nat.le_refl _, by omega, hAt, fun j hj1 hj2 => by omega⟩
      · rename_i hNotAt
        have hFalse : hasSubsliceAt needle hay i = false := Bool.eq_false_iff.mpr hNotAt
        obtain ⟨hLo, hHi, hAt, hMin⟩ := ihSome idx hEq
        refine ⟨by omega, by omega, hAt, fun j hj1 hj2 => ?_⟩
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hGt
        · exact hFalse
        · exact hMin j (by omega) hj2
    · intro hNone j hj1 hj2
      simp only [findSubsliceIdx?.go] at hNone
      split at hNone
      · contradiction
      · rename_i hNotAt
        have hFalse : hasSubsliceAt needle hay i = false := Bool.eq_false_iff.mpr hNotAt
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hGt
        · exact hFalse
        · exact ihNone hNone j (by omega) (by omega)

/-- Characterization of `findSubsliceIdx? needle hay = some idx`: `idx` is the least index where
    `hasSubsliceAt needle hay idx = true`. -/
theorem findSubsliceIdx?_eq_some_iff (needle hay : List (BitVec 8)) (idx : Nat) :
    findSubsliceIdx? needle hay = some idx ↔
      hasSubsliceAt needle hay idx = true ∧
      ∀ j, j < idx → hasSubsliceAt needle hay j = false := by
  constructor
  · intro h
    obtain ⟨_, _, hAt, hMin⟩ := (findSubsliceIdx?_go_spec needle hay (hay.length + 1) 0).1 idx h
    exact ⟨hAt, fun j hj => hMin j (Nat.zero_le _) hj⟩
  · rintro ⟨hAt, hMin⟩
    have hBound : idx < hay.length + 1 := by
      simp only [hasSubsliceAt, Bool.and_eq_true, decide_eq_true_eq] at hAt
      omega
    cases hRes : findSubsliceIdx? needle hay with
    | none =>
      have hF := (findSubsliceIdx?_go_spec needle hay (hay.length + 1) 0).2 hRes idx (Nat.zero_le _) (by omega)
      rw [hAt] at hF; contradiction
    | some k =>
      obtain ⟨_, _, hAtK, hMinK⟩ := (findSubsliceIdx?_go_spec needle hay (hay.length + 1) 0).1 k hRes
      have hEq : k = idx := by
        rcases Nat.lt_trichotomy k idx with hLt | hEq | hGt
        · have := hMin k hLt; rw [hAtK] at this; contradiction
        · exact hEq
        · have := hMinK idx (Nat.zero_le _) hGt; rw [hAt] at this; contradiction
      simp [hEq]

/-- Characterization of `findSubsliceIdx? needle hay = none`: `needle` does not occur anywhere
    in `hay`. -/
theorem findSubsliceIdx?_eq_none_iff (needle hay : List (BitVec 8)) :
    findSubsliceIdx? needle hay = none ↔
      ∀ j, hasSubsliceAt needle hay j = false := by
  constructor
  · intro h j
    by_cases hj : j < hay.length + 1
    · exact (findSubsliceIdx?_go_spec needle hay (hay.length + 1) 0).2 h j (Nat.zero_le _) (by omega)
    · simp only [hasSubsliceAt, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; omega
  · intro hAll
    cases hRes : findSubsliceIdx? needle hay with
    | none => rfl
    | some k =>
      obtain ⟨_, _, hAt, _⟩ := (findSubsliceIdx?_go_spec needle hay (hay.length + 1) 0).1 k hRes
      rw [hAll k] at hAt; contradiction

theorem hasSubsliceAt_iff (needle hay : List (BitVec 8)) (i : Nat) :
    hasSubsliceAt needle hay i = true ↔
      ∃ (hLe : i + needle.length ≤ hay.length),
      ∀ k (hk : k < needle.length), hay[i + k]'(by omega) = needle[k]'hk := by
  simp only [hasSubsliceAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hLe, hEq⟩
    refine ⟨hLe, fun k hk => ?_⟩
    have h1 : k < ((hay.drop i).take needle.length).length := by simp; omega
    have hGet : ((hay.drop i).take needle.length)[k]'h1 = needle[k]'hk := by
      simp [hEq]
    simpa only [List.getElem_take, List.getElem_drop] using hGet
  · rintro ⟨hLe, hElem⟩
    refine ⟨hLe, List.ext_getElem ?_ ?_⟩
    · simp; omega
    · intro k h1 h2
      simp only [List.getElem_take, List.getElem_drop]
      exact hElem k h2

end

end VerifiedLibraries.MuslRust.Pure
