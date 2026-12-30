/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairDefs

public meta import Lean

/-! # Sorting-Network Invariants, Packed `(u32, u32)` Lemmas, & Tactics for `quicksort<(u32, u32)>` -/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort.QuicksortU32U32

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure

/-! ## Section 1: Packed `U32Pair` (`BitVec 64`) Ordering & BitVec Helpers -/

public section

@[expose] def pack64 (lo hi : BitVec 32) : BitVec 64 :=
  lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32)
@[expose] def unpack64 (w : BitVec 64) : U32Pair :=
  (w.truncate 32, (w >>> 32).truncate 32)
@[expose] def pairLt64 (a b : BitVec 64) : Bool :=
  let a1 := a.truncate 32
  let b1 := b.truncate 32
  if a1 == b1 then decide (((a >>> 32).truncate 32).toNat < ((b >>> 32).truncate 32).toNat)
  else decide (a1.toNat < b1.toNat)
@[expose] def cmin64 (a b : BitVec 64) : BitVec 64 :=
  if pairLt64 b a then b else a
@[expose] def cmax64 (a b : BitVec 64) : BitVec 64 :=
  if pairLt64 b a then a else b

theorem u32PairLe_refl (a : U32Pair) : u32PairLe a a := Or.inr ⟨rfl, Nat.le_refl _⟩
theorem u32PairLe_trans {a b c : U32Pair} (h1 : u32PairLe a b) (h2 : u32PairLe b c) :
    u32PairLe a c := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Nat.le_trans h1 h2⟩
theorem u32PairLe_of_lt {a b : U32Pair} (h : u32PairLt a b) : u32PairLe a b := by
  rcases h with h | ⟨e, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, Nat.le_of_lt h⟩
theorem u32PairLe_of_not_lt {a b : U32Pair} (h : ¬ u32PairLt b a) : u32PairLe a b := by
  unfold u32PairLt at h; unfold u32PairLe
  by_cases hlt : a.1.toNat < b.1.toNat
  · exact Or.inl hlt
  · by_cases heq : a.1 = b.1
    · right; refine ⟨heq, Nat.le_of_not_lt fun hgt => h (Or.inr ⟨heq.symm, hgt⟩)⟩
    · exfalso; apply h; left
      have hne : a.1.toNat ≠ b.1.toNat := fun h' => heq (BitVec.eq_of_toNat_eq h')
      omega
theorem u32PairLe_total (a b : U32Pair) : u32PairLe a b ∨ u32PairLe b a := by
  by_cases h : u32PairLt b a
  · exact Or.inr (u32PairLe_of_lt h)
  · exact Or.inl (u32PairLe_of_not_lt h)
theorem u32PairLt_iff_not_le {a b : U32Pair} : u32PairLt a b ↔ ¬ u32PairLe b a := by
  unfold u32PairLt u32PairLe
  constructor
  · rintro (h | ⟨e, h⟩) (h2 | ⟨e2, h2⟩)
    · omega
    · rw [e2] at h; omega
    · rw [e] at h2; omega
    · omega
  · intro h
    by_cases hlt : a.1.toNat < b.1.toNat
    · exact Or.inl hlt
    · by_cases heq : a.1 = b.1
      · right; refine ⟨heq, Nat.lt_of_not_ge fun hge => h (Or.inr ⟨heq.symm, hge⟩)⟩
      · exfalso; apply h; left
        have hne : a.1.toNat ≠ b.1.toNat := fun h' => heq (BitVec.eq_of_toNat_eq h')
        omega
theorem u32PairLe_antisymm {a b : U32Pair} (h1 : u32PairLe a b) (h2 : u32PairLe b a) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  dsimp only [u32PairLe] at h1 h2
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · omega
  · rw [e2] at h1; omega
  · rw [e1] at h2; omega
  · have h1' : a2.toNat ≤ b2.toNat := h1
    have h2' : b2.toNat ≤ a2.toNat := h2
    exact Prod.ext e1 (BitVec.eq_of_toNat_eq (Nat.le_antisymm h1' h2'))
theorem pairLt64_eq_true_iff (a b : BitVec 64) :
    pairLt64 a b = true ↔ u32PairLt (unpack64 a) (unpack64 b) := by
  unfold pairLt64 unpack64 u32PairLt
  by_cases heq : a.truncate 32 = b.truncate 32
  · simp only [heq, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, true_and]
    exact ⟨Or.inr, fun h => h.elim (fun hlt => by omega) id⟩
  · have hbeq : (a.truncate 32 == b.truncate 32) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact ⟨Or.inl, fun h => h.elim id (fun ⟨e, _⟩ => absurd e heq)⟩
theorem pairLt64_eq_false_iff (a b : BitVec 64) :
    pairLt64 a b = false ↔ u32PairLe (unpack64 b) (unpack64 a) := by
  rw [← Bool.not_eq_true, pairLt64_eq_true_iff, u32PairLt_iff_not_le]
  exact Classical.not_not
theorem pack64_unpack64 (w : BitVec 64) : pack64 (w.truncate 32) ((w >>> 32).truncate 32) = w := by
  unfold pack64; bv_solve
theorem pack64_truncate (lo hi : BitVec 32) : (pack64 lo hi).truncate 32 = lo := by
  unfold pack64; bv_solve
theorem pack64_hi32 (lo hi : BitVec 32) : ((pack64 lo hi) >>> 32).truncate 32 = hi := by
  unfold pack64; bv_solve
theorem leBytes64_pack64 (lo hi : BitVec 32) :
    Arm64.leBytes64 (pack64 lo hi) = Arm64.leBytes32 lo ++ Arm64.leBytes32 hi := by
  have h1 : (Arm64.leBytes64 (pack64 lo hi)).length = 8 := leBytes64_length _
  have h2 : (Arm64.leBytes32 lo ++ Arm64.leBytes32 hi).length = 8 := by
    simp [leBytes32_length]
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hi8 : i < 8 := by omega
  match i, hi8 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [Arm64.leBytes64, Arm64.leBytes32, pack64, List.cons_append, List.nil_append,
      List.getElem_cons_zero, List.getElem_cons_succ]
    bv_solve
theorem word64OfBytesLE_eq_pack64 (bs : List (BitVec 8)) (off : Nat) :
    Arm64.word64OfBytesLE bs off =
      pack64 (Arm64.word32OfBytesLE bs off) (Arm64.word32OfBytesLE bs (off + 4)) := by
  unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE pack64
  bv_solve
theorem word32OfBytesLE_eq_truncate_word64 (bs : List (BitVec 8)) (off : Nat) :
    Arm64.word32OfBytesLE bs off = (Arm64.word64OfBytesLE bs off).truncate 32 := by
  unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE
  bv_solve
theorem word32OfBytesLE_hi_eq_shr_word64 (bs : List (BitVec 8)) (off : Nat) :
    Arm64.word32OfBytesLE bs (off + 4) = ((Arm64.word64OfBytesLE bs off) >>> 32).truncate 32 := by
  unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE
  bv_solve
theorem unpack64_word64OfBytesLE (bs : List (BitVec 8)) (i : Nat) :
    unpack64 (Arm64.word64OfBytesLE bs (8 * i)) = decodeU32PairAt bs i := by
  unfold unpack64 decodeU32PairAt
  rw [← word32OfBytesLE_eq_truncate_word64, ← word32OfBytesLE_hi_eq_shr_word64]

end

/-! ## Section 2: Knuth's 0-1 Principle & Pure Correctness of `sort9Net` / `sort13Net` -/

public section
@[expose] def cswapList64 (xs : List (BitVec 64)) (i j : Nat) : List (BitVec 64) :=
  let ai := xs.getD i 0#64
  let aj := xs.getD j 0#64
  (xs.set i (cmin64 ai aj)).set j (cmax64 ai aj)
@[expose] def applyNet64 (net : List (Nat × Nat)) (xs : List (BitVec 64)) : List (BitVec 64) :=
  net.foldl (fun acc p => cswapList64 acc p.1 p.2) xs
@[expose] def sort9Net : List (Nat × Nat) :=
  [(0, 3), (1, 7), (2, 5), (4, 8),
   (0, 7), (2, 4), (3, 8), (5, 6),
   (0, 2), (1, 3), (4, 5), (7, 8),
   (1, 4), (3, 6), (5, 7),
   (0, 1), (2, 4), (3, 5), (6, 8),
   (2, 3), (4, 5), (6, 7),
   (1, 2), (3, 4), (5, 6)]
@[expose] def sort13Net : List (Nat × Nat) :=
  [(0, 12), (1, 10), (2, 9), (3, 7), (5, 11), (6, 8),
   (1, 6), (2, 3), (4, 11), (7, 9), (8, 10),
   (0, 4), (1, 2), (3, 6), (7, 8), (9, 10), (11, 12),
   (4, 6), (5, 9), (8, 11), (10, 12),
   (0, 5), (3, 8), (4, 7), (6, 11), (9, 10),
   (0, 1), (2, 5), (6, 9), (7, 8), (10, 11),
   (1, 3), (2, 4), (5, 6), (9, 10),
   (1, 2), (3, 4), (5, 7), (6, 8),
   (2, 3), (4, 5), (6, 7), (8, 9),
   (3, 4), (5, 6)]
end

private theorem list_perm_swap {α : Type} (xs : List α) (i j : Nat) (hi : i < xs.length) (hj : j < xs.length) :
    List.Perm ((xs.set i xs[j]).set j xs[i]) xs := by
  by_cases hij : i = j
  · subst hij
    have hset : xs.set i xs[i] = xs := List.set_getElem_self hi
    simp [hset]
  · classical
    rw [List.perm_iff_count]
    intro a
    have hcnt : ∀ (ys : List α) (k : Nat) (hk : k < ys.length) (v : α),
        (ys.set k v).count a + (if ys[k] == a then 1 else 0) = ys.count a + (if v == a then 1 else 0) := by
      intro ys; induction ys with
      | nil => intro k hk; simp at hk
      | cons y ys ih =>
        intro k hk v
        cases k with
        | zero => simp [List.count_cons]; omega
        | succ k' =>
          simp only [List.set_cons_succ, List.getElem_cons_succ, List.count_cons]
          have := ih k' (by simpa using hk) v
          omega
    have h1 := hcnt xs i hi xs[j]
    have hlen1 : (xs.set i xs[j]).length = xs.length := List.length_set
    have hj1 : j < (xs.set i xs[j]).length := by omega
    have h2 := hcnt (xs.set i xs[j]) j hj1 xs[i]
    have hget : (xs.set i xs[j])[j]'hj1 = xs[j] := List.getElem_set_ne hij hj1
    rw [hget] at h2
    omega
private theorem cswapList64_length (xs : List (BitVec 64)) (i j : Nat) :
    (cswapList64 xs i j).length = xs.length := by
  simp [cswapList64]
private theorem cswapList64_perm (xs : List (BitVec 64)) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) :
    List.Perm (cswapList64 xs i j) xs := by
  unfold cswapList64 cmin64 cmax64
  have hgi : xs.getD i 0#64 = xs[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have hgj : xs.getD j 0#64 = xs[j] := by simp [List.getD_eq_getElem?_getD, hj]
  rw [hgi, hgj]
  by_cases hlt : pairLt64 xs[j] xs[i] = true
  · simp only [hlt, ↓reduceIte]
    exact list_perm_swap xs i j hi hj
  · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
    rw [List.set_getElem_self hi, List.set_getElem_self hj]

public theorem applyNet64_length (net : List (Nat × Nat)) (xs : List (BitVec 64)) :
    (applyNet64 net xs).length = xs.length := by
  induction net generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [applyNet64, List.foldl_cons]
    exact (ih (cswapList64 xs p.1 p.2)).trans (cswapList64_length xs p.1 p.2)

public theorem applyNet64_perm (net : List (Nat × Nat)) (xs : List (BitVec 64))
    (hbnd : ∀ p ∈ net, p.1 < xs.length ∧ p.2 < xs.length) :
    List.Perm (applyNet64 net xs) xs := by
  induction net generalizing xs with
  | nil => exact List.Perm.refl _
  | cons p ps ih =>
    simp only [applyNet64, List.foldl_cons]
    have hp := hbnd p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.1 < (cswapList64 xs p.1 p.2).length ∧ q.2 < (cswapList64 xs p.1 p.2).length := by
      intro q hq; rw [cswapList64_length]; exact hbnd q (List.mem_cons_of_mem _ hq)
    exact (ih (cswapList64 xs p.1 p.2) hps).trans (cswapList64_perm xs p.1 p.2 hp.1 hp.2)

/-! ### Knuth's 0-1 Principle on `Nat` Bitmasks -/
private def maskCswap (m : Nat) (i j : Nat) : Nat :=
  if m.testBit i && !m.testBit j then
    (m ^^^ (1 <<< i)) ^^^ (1 <<< j)
  else m
private def applyNetMask (net : List (Nat × Nat)) (m : Nat) : Nat :=
  net.foldl (fun acc p => maskCswap acc p.1 p.2) m
private def maskSorted (n m : Nat) : Bool :=
  (List.range (n - 1)).all fun i => !m.testBit i || m.testBit (i + 1)
private def maskOfFn : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => (if f k then 1 <<< k else 0) ||| maskOfFn k f
private theorem testBit_one_shiftLeft (i k : Nat) : (1 <<< i).testBit k = decide (k = i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i ≤ k
  · simp only [h, decide_true, Bool.true_and]
    by_cases heq : k = i
    · subst heq; simp
    · have hne : k - i ≠ 0 := by omega
      have htb : Nat.testBit 1 (k - i) = false :=
        Bool.eq_false_iff.mpr fun ht => hne ((Nat.testBit_one_eq_true_iff_self_eq_zero).mp ht)
      simp [heq, htb]
  · simp only [h, decide_false, Bool.false_and]
    have hne : k ≠ i := by omega
    simp [hne]
private theorem maskOfFn_testBit (n : Nat) (f : Nat → Bool) (k : Nat) :
    (maskOfFn n f).testBit k = (decide (k < n) && f k) := by
  induction n with
  | zero => simp [maskOfFn]
  | succ m ih =>
    simp only [maskOfFn, Nat.testBit_or, ih]
    by_cases hk : k = m
    · subst hk
      have hlt : ¬ (k < k) := by omega
      simp only [hlt, decide_false, Bool.false_and, Bool.or_false, Nat.lt_succ_self, decide_true, Bool.true_and]
      cases f k <;> simp
    · have h1 : (if f m = true then 1 <<< m else 0).testBit k = false := by
        cases f m
        · simp
        · simp only [↓reduceIte, testBit_one_shiftLeft]; simp [hk]
      rw [h1, Bool.false_or]
      have hiff : decide (k < m) = decide (k < m + 1) := by
        by_cases h : k < m <;> simp [h] <;> omega
      rw [hiff]
private theorem maskCswap_testBit (m i j k : Nat) (hne : i ≠ j) :
    (maskCswap m i j).testBit k =
      if k = i then (m.testBit i && m.testBit j)
      else if k = j then (m.testBit i || m.testBit j)
      else m.testBit k := by
  unfold maskCswap
  by_cases hsw : (m.testBit i && !m.testBit j) = true
  · simp only [hsw, ↓reduceIte, Nat.testBit_xor, testBit_one_shiftLeft]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsw
    rcases hsw with ⟨hi, hj⟩
    by_cases hki : k = i
    · subst hki; simp [hi, hj, hne]
    · by_cases hkj : k = j
      · subst hkj; simp [hi, hj, Ne.symm hne]
      · simp [hki, hkj]
  · simp only [hsw, Bool.false_eq_true, ↓reduceIte]
    cases hi : m.testBit i <;> cases hj : m.testBit j
    · by_cases hki : k = i
      · subst hki; simp [hi]
      · by_cases hkj : k = j
        · subst hkj; simp [hj, hki]
        · simp [hki, hkj]
    · by_cases hki : k = i
      · subst hki; simp [hi]
      · by_cases hkj : k = j
        · subst hkj; simp [hj, hki]
        · simp [hki, hkj]
    · exfalso; exact hsw (by simp [hi, hj])
    · by_cases hki : k = i
      · subst hki; simp [hi]
      · by_cases hkj : k = j
        · subst hkj; simp [hj, hki]
        · simp [hki, hkj]
private def maskOfThreshold (t : BitVec 64) (xs : List (BitVec 64)) : Nat :=
  maskOfFn xs.length (fun k => pairLt64 t (xs.getD k 0#64))
private theorem maskOfThreshold_testBit (t : BitVec 64) (xs : List (BitVec 64)) (k : Nat) :
    (maskOfThreshold t xs).testBit k =
      (decide (k < xs.length) && pairLt64 t (xs.getD k 0#64)) :=
  maskOfFn_testBit xs.length _ k
private theorem cmin64_threshold (t a b : BitVec 64) :
    pairLt64 t (cmin64 a b) = (pairLt64 t a && pairLt64 t b) := by
  unfold cmin64
  by_cases h : pairLt64 b a = true
  · simp only [h, ↓reduceIte]
    have hlt := (pairLt64_eq_true_iff b a).mp h
    cases hb : pairLt64 t b
    · simp
    · have htb := (pairLt64_eq_true_iff t b).mp hb
      have hta : pairLt64 t a = true := by
        rw [pairLt64_eq_true_iff, u32PairLt_iff_not_le]
        rw [u32PairLt_iff_not_le] at htb
        intro hat; exact htb (u32PairLe_trans (u32PairLe_of_lt hlt) hat)
      simp [hta]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hle := (pairLt64_eq_false_iff b a).mp (Bool.eq_false_iff.mpr h)
    cases ha : pairLt64 t a
    · simp
    · have hta := (pairLt64_eq_true_iff t a).mp ha
      have htb : pairLt64 t b = true := by
        rw [pairLt64_eq_true_iff, u32PairLt_iff_not_le]
        rw [u32PairLt_iff_not_le] at hta
        intro hbt; exact hta (u32PairLe_trans hle hbt)
      simp [htb]
private theorem cmax64_threshold (t a b : BitVec 64) :
    pairLt64 t (cmax64 a b) = (pairLt64 t a || pairLt64 t b) := by
  unfold cmax64
  by_cases h : pairLt64 b a = true
  · simp only [h, ↓reduceIte]
    have hlt := (pairLt64_eq_true_iff b a).mp h
    cases ha : pairLt64 t a
    · have hna := (pairLt64_eq_false_iff t a).mp ha
      have hnb : pairLt64 t b = false := by
        rw [pairLt64_eq_false_iff]
        exact u32PairLe_trans (u32PairLe_of_lt hlt) hna
      simp [hnb]
    · simp
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hle := (pairLt64_eq_false_iff b a).mp (Bool.eq_false_iff.mpr h)
    cases hb : pairLt64 t b
    · have hnb := (pairLt64_eq_false_iff t b).mp hb
      have hna : pairLt64 t a = false := by
        rw [pairLt64_eq_false_iff]
        exact u32PairLe_trans hle hnb
      simp [hna]
    · simp
private theorem maskOfThreshold_cswap (t : BitVec 64) (xs : List (BitVec 64)) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) :
    maskOfThreshold t (cswapList64 xs i j) = maskCswap (maskOfThreshold t xs) i j := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [maskOfThreshold_testBit, maskCswap_testBit _ _ _ _ hne, cswapList64_length]
  simp only [maskOfThreshold_testBit]
  by_cases hki : k = i
  · subst hki
    have hget : (cswapList64 xs k j).getD k 0#64 = cmin64 (xs.getD k 0#64) (xs.getD j 0#64) := by
      unfold cswapList64
      have hk1 : k < ((xs.set k (cmin64 (xs.getD k 0#64) (xs.getD j 0#64))).set j (cmax64 (xs.getD k 0#64) (xs.getD j 0#64))).length := by
        simp [hi]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some,
        List.getElem_set_ne (Ne.symm hne), List.getElem_set_self]
    rw [hget, cmin64_threshold]; simp [hi, hj]
  · by_cases hkj : k = j
    · subst hkj
      have hget : (cswapList64 xs i k).getD k 0#64 = cmax64 (xs.getD i 0#64) (xs.getD k 0#64) := by
        unfold cswapList64
        have hk1 : k < ((xs.set i (cmin64 (xs.getD i 0#64) (xs.getD k 0#64))).set k (cmax64 (xs.getD i 0#64) (xs.getD k 0#64))).length := by
          simp [hj]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some,
          List.getElem_set_self]
      rw [hget, cmax64_threshold]; simp [hi, hj, hki]
    · simp only [hki, hkj, ↓reduceIte]
      by_cases hk : k < xs.length
      · have hget : (cswapList64 xs i j).getD k 0#64 = xs.getD k 0#64 := by
          unfold cswapList64
          have hk1 : k < ((xs.set i (cmin64 (xs.getD i 0#64) (xs.getD j 0#64))).set j (cmax64 (xs.getD i 0#64) (xs.getD j 0#64))).length := by
            simp [hk]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some,
            List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hki)]
          symm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        rw [hget]
      · simp [hk]
private theorem maskOfThreshold_applyNet (t : BitVec 64) (net : List (Nat × Nat)) (xs : List (BitVec 64))
    (hbnd : ∀ p ∈ net, p.1 < xs.length ∧ p.2 < xs.length ∧ p.1 ≠ p.2) :
    maskOfThreshold t (applyNet64 net xs) = applyNetMask net (maskOfThreshold t xs) := by
  induction net generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [applyNet64, applyNetMask, List.foldl_cons]
    have hp := hbnd p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.1 < (cswapList64 xs p.1 p.2).length ∧ q.2 < (cswapList64 xs p.1 p.2).length ∧ q.1 ≠ q.2 := by
      intro q hq; rw [cswapList64_length]; exact hbnd q (List.mem_cons_of_mem _ hq)
    have hstep := ih (cswapList64 xs p.1 p.2) hps
    rw [maskOfThreshold_cswap t xs p.1 p.2 hp.1 hp.2.1 hp.2.2] at hstep
    exact hstep
private theorem pairwise_of_maskSorted (ys : List (BitVec 64))
    (hall : ∀ t : BitVec 64, maskSorted ys.length (maskOfThreshold t ys) = true) :
    List.Pairwise u32PairLe (ys.map unpack64) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map]
  have hmono : ∀ (t : BitVec 64) (a b : Nat), a ≤ b → b < ys.length →
      (maskOfThreshold t ys).testBit a = true → (maskOfThreshold t ys).testBit b = true := by
    intro t a b hab hb ha
    have hms := hall t
    unfold maskSorted at hms
    rw [List.all_eq_true] at hms
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact ha
    | succ b' ih =>
      by_cases hlt : a ≤ b'
      · have hprev := ih hlt (by omega)
        have hstep := hms b' (List.mem_range.mpr (by omega))
        simp [hprev] at hstep
        exact hstep
      · have : a = b' + 1 := by omega
        subst this; exact ha
  apply u32PairLe_of_not_lt
  intro hlt
  have hti : (maskOfThreshold ys[j] ys).testBit i = true := by
    rw [maskOfThreshold_testBit]
    have hgi : ys.getD i 0#64 = ys[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have hp : pairLt64 ys[j] ys[i] = true := (pairLt64_eq_true_iff _ _).mpr hlt
    rw [hgi, hp]; simp [hi]
  have htj := hmono ys[j] i j (Nat.le_of_lt hij) hj hti
  rw [maskOfThreshold_testBit] at htj
  have hgj : ys.getD j 0#64 = ys[j] := by simp [List.getD_eq_getElem?_getD, hj]
  rw [hgj] at htj
  simp only [hj, decide_true, Bool.true_and] at htj
  exact (u32PairLt_iff_not_le.mp ((pairLt64_eq_true_iff _ _).mp htj)) (u32PairLe_refl _)
private def sort9Layer1Masks : List Nat :=
  let pairVals (i j : Nat) : List Nat := [0, 1 <<< j, (1 <<< i) ||| (1 <<< j)]
  (pairVals 0 3).flatMap fun m0 =>
  (pairVals 1 7).flatMap fun m1 =>
  (pairVals 2 5).flatMap fun m2 =>
  (pairVals 4 8).flatMap fun m3 =>
  [0, 1 <<< 6].map fun m4 => m0 ||| m1 ||| m2 ||| m3 ||| m4
private def sort13Layer1Masks : List Nat :=
  let pairVals (i j : Nat) : List Nat := [0, 1 <<< j, (1 <<< i) ||| (1 <<< j)]
  (pairVals 0 12).flatMap fun m0 =>
  (pairVals 1 10).flatMap fun m1 =>
  (pairVals 2 9).flatMap fun m2 =>
  (pairVals 3 7).flatMap fun m3 =>
  (pairVals 5 11).flatMap fun m4 =>
  (pairVals 6 8).flatMap fun m5 =>
  [0, 1 <<< 4].map fun m6 => m0 ||| m1 ||| m2 ||| m3 ||| m4 ||| m5 ||| m6
private theorem sort9_rest_sorted_dec :
    sort9Layer1Masks.all (fun m => maskSorted 9 (applyNetMask (sort9Net.drop 4) m)) = true := by
  decide +kernel
private theorem sort13_rest_sorted_dec :
    sort13Layer1Masks.all (fun m => maskSorted 13 (applyNetMask (sort13Net.drop 6) m)) = true := by
  decide +kernel
private theorem pair_decomp (i j : Nat) (bi bj : Bool) (h : bi = true → bj = true) :
    (let v := (if bi then 1 <<< i else 0) ||| (if bj then 1 <<< j else 0)
     v ∈ ([0, 1 <<< j, (1 <<< i) ||| (1 <<< j)] : List Nat)) := by
  cases bi <;> cases bj
  · simp
  · simp
  · exfalso; exact Bool.false_ne_true (h rfl)
  · simp
private theorem mem_sort9Layer1Masks (m : Nat)
    (hhi : ∀ k, 9 ≤ k → m.testBit k = false)
    (h03 : m.testBit 0 = true → m.testBit 3 = true)
    (h17 : m.testBit 1 = true → m.testBit 7 = true)
    (h25 : m.testBit 2 = true → m.testBit 5 = true)
    (h48 : m.testBit 4 = true → m.testBit 8 = true) :
    m ∈ sort9Layer1Masks := by
  let v0 := (if m.testBit 0 then 1 <<< 0 else 0) ||| (if m.testBit 3 then 1 <<< 3 else 0)
  let v1 := (if m.testBit 1 then 1 <<< 1 else 0) ||| (if m.testBit 7 then 1 <<< 7 else 0)
  let v2 := (if m.testBit 2 then 1 <<< 2 else 0) ||| (if m.testBit 5 then 1 <<< 5 else 0)
  let v3 := (if m.testBit 4 then 1 <<< 4 else 0) ||| (if m.testBit 8 then 1 <<< 8 else 0)
  let v4 := if m.testBit 6 then 1 <<< 6 else 0
  have heq : m = v0 ||| v1 ||| v2 ||| v3 ||| v4 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hbit : ∀ b n, (if b = true then 1 <<< n else 0).testBit k = (b && decide (k = n)) := by
      intro b n; cases b
      · simp
      · simp only [↓reduceIte, Bool.true_and, testBit_one_shiftLeft]
    simp only [v0, v1, v2, v3, v4, Nat.testBit_or, hbit]
    by_cases hk : k < 9
    · match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp
    · rw [hhi k (by omega)]
      have : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 := by omega
      simp [this]
  rw [heq]
  unfold sort9Layer1Masks
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨v0, pair_decomp 0 3 _ _ h03, v1, pair_decomp 1 7 _ _ h17, v2, pair_decomp 2 5 _ _ h25,
    v3, pair_decomp 4 8 _ _ h48, v4, ?_, rfl⟩
  dsimp only [v4]; cases m.testBit 6 <;> simp
private theorem mem_sort13Layer1Masks (m : Nat)
    (hhi : ∀ k, 13 ≤ k → m.testBit k = false)
    (h0 : m.testBit 0 = true → m.testBit 12 = true)
    (h1 : m.testBit 1 = true → m.testBit 10 = true)
    (h2 : m.testBit 2 = true → m.testBit 9 = true)
    (h3 : m.testBit 3 = true → m.testBit 7 = true)
    (h4 : m.testBit 5 = true → m.testBit 11 = true)
    (h5 : m.testBit 6 = true → m.testBit 8 = true) :
    m ∈ sort13Layer1Masks := by
  let v0 := (if m.testBit 0 then 1 <<< 0 else 0) ||| (if m.testBit 12 then 1 <<< 12 else 0)
  let v1 := (if m.testBit 1 then 1 <<< 1 else 0) ||| (if m.testBit 10 then 1 <<< 10 else 0)
  let v2 := (if m.testBit 2 then 1 <<< 2 else 0) ||| (if m.testBit 9 then 1 <<< 9 else 0)
  let v3 := (if m.testBit 3 then 1 <<< 3 else 0) ||| (if m.testBit 7 then 1 <<< 7 else 0)
  let v4 := (if m.testBit 5 then 1 <<< 5 else 0) ||| (if m.testBit 11 then 1 <<< 11 else 0)
  let v5 := (if m.testBit 6 then 1 <<< 6 else 0) ||| (if m.testBit 8 then 1 <<< 8 else 0)
  let v6 := if m.testBit 4 then 1 <<< 4 else 0
  have heq : m = v0 ||| v1 ||| v2 ||| v3 ||| v4 ||| v5 ||| v6 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hbit : ∀ b n, (if b = true then 1 <<< n else 0).testBit k = (b && decide (k = n)) := by
      intro b n; cases b
      · simp
      · simp only [↓reduceIte, Bool.true_and, testBit_one_shiftLeft]
    simp only [v0, v1, v2, v3, v4, v5, v6, Nat.testBit_or, hbit]
    by_cases hk : k < 13
    · match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ => simp
    · rw [hhi k (by omega)]
      have : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 := by omega
      simp [this]
  rw [heq]
  unfold sort13Layer1Masks
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨v0, pair_decomp 0 12 _ _ h0, v1, pair_decomp 1 10 _ _ h1, v2, pair_decomp 2 9 _ _ h2,
    v3, pair_decomp 3 7 _ _ h3, v4, pair_decomp 5 11 _ _ h4, v5, pair_decomp 6 8 _ _ h5, v6, ?_, rfl⟩
  dsimp only [v6]; cases m.testBit 4 <;> simp

public theorem sort9Net_ok (xs : List (BitVec 64)) (hlen : xs.length = 9) :
    (applyNet64 sort9Net xs).length = 9 ∧
    List.Perm (applyNet64 sort9Net xs) xs ∧
    List.Pairwise u32PairLe ((applyNet64 sort9Net xs).map unpack64) := by
  have hbnd : ∀ p ∈ sort9Net, p.1 < xs.length ∧ p.2 < xs.length ∧ p.1 ≠ p.2 := by
    rw [hlen]; decide
  refine ⟨by rw [applyNet64_length, hlen], applyNet64_perm _ _ (fun p hp => ⟨(hbnd p hp).1, (hbnd p hp).2.1⟩), ?_⟩
  apply pairwise_of_maskSorted
  intro t
  rw [applyNet64_length, hlen, maskOfThreshold_applyNet t sort9Net xs hbnd]
  have hsplit : applyNetMask sort9Net (maskOfThreshold t xs) =
      applyNetMask (sort9Net.drop 4) (applyNetMask (sort9Net.take 4) (maskOfThreshold t xs)) := by
    unfold applyNetMask; rw [← List.foldl_append, List.take_append_drop]
  rw [hsplit]
  have hall := List.all_eq_true.mp sort9_rest_sorted_dec
  apply hall
  apply mem_sort9Layer1Masks
  · intro k hk
    simp only [sort9Net, List.take, applyNetMask, List.foldl_cons, List.foldl_nil]
    rw [maskCswap_testBit _ 4 8 k (by decide), maskCswap_testBit _ 2 5 k (by decide),
      maskCswap_testBit _ 1 7 k (by decide), maskCswap_testBit _ 0 3 k (by decide)]
    have hne : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 ∧ k ≠ 5 ∧ k ≠ 7 ∧ k ≠ 8 := by omega
    simp [hne, maskOfThreshold_testBit, hlen, show ¬ (k < 9) by omega]
  all_goals
    simp only [sort9Net, List.take, applyNetMask, List.foldl_cons, List.foldl_nil]
    intro h
    rw [maskCswap_testBit _ 4 8 _ (by decide)] at h ⊢; simp only [Nat.reduceEqDiff, ↓reduceIte] at h ⊢
    try (rw [maskCswap_testBit _ 2 5 _ (by decide)] at h ⊢; simp only [Nat.reduceEqDiff, ↓reduceIte] at h ⊢)
    try (rw [maskCswap_testBit _ 1 7 _ (by decide)] at h ⊢; simp only [Nat.reduceEqDiff, ↓reduceIte] at h ⊢)
    try (rw [maskCswap_testBit _ 0 3 _ (by decide)] at h ⊢; simp only [Nat.reduceEqDiff, ↓reduceIte] at h ⊢)
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact Or.inl h.1

public theorem sort13Net_ok (xs : List (BitVec 64)) (hlen : xs.length = 13) :
    (applyNet64 sort13Net xs).length = 13 ∧
    List.Perm (applyNet64 sort13Net xs) xs ∧
    List.Pairwise u32PairLe ((applyNet64 sort13Net xs).map unpack64) := by
  have hbnd : ∀ p ∈ sort13Net, p.1 < xs.length ∧ p.2 < xs.length ∧ p.1 ≠ p.2 := by
    rw [hlen]; decide
  refine ⟨by rw [applyNet64_length, hlen], applyNet64_perm _ _ (fun p hp => ⟨(hbnd p hp).1, (hbnd p hp).2.1⟩), ?_⟩
  apply pairwise_of_maskSorted
  intro t
  rw [applyNet64_length, hlen, maskOfThreshold_applyNet t sort13Net xs hbnd]
  have hsplit : applyNetMask sort13Net (maskOfThreshold t xs) =
      applyNetMask (sort13Net.drop 6) (applyNetMask (sort13Net.take 6) (maskOfThreshold t xs)) := by
    unfold applyNetMask; rw [← List.foldl_append, List.take_append_drop]
  rw [hsplit]
  have hall := List.all_eq_true.mp sort13_rest_sorted_dec
  apply hall
  apply mem_sort13Layer1Masks
  · intro k hk
    simp only [sort13Net, List.take, applyNetMask, List.foldl_cons, List.foldl_nil]
    rw [maskCswap_testBit _ 6 8 k (by decide), maskCswap_testBit _ 5 11 k (by decide),
      maskCswap_testBit _ 3 7 k (by decide), maskCswap_testBit _ 2 9 k (by decide),
      maskCswap_testBit _ 1 10 k (by decide), maskCswap_testBit _ 0 12 k (by decide)]
    have hne : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 := by omega
    simp [hne, maskOfThreshold_testBit, hlen, show ¬ (k < 13) by omega]
  all_goals
    simp only [sort13Net, List.take, applyNetMask, List.foldl_cons, List.foldl_nil]
    intro h
    rw [maskCswap_testBit _ 6 8 _ (by decide)] at h ⊢; simp only [Nat.reduceEqDiff, ↓reduceIte] at h ⊢
    try (rw [maskCswap_testBit _ 5 11 _ (by decide)] at h ⊢; simp only [Nat.reduceEqDiff, ↓reduceIte] at h ⊢)
    try (rw [maskCswap_testBit _ 3 7 _ (by decide)] at h ⊢; simp only [Nat.reduceEqDiff, ↓reduceIte] at h ⊢)
    try (rw [maskCswap_testBit _ 2 9 _ (by decide)] at h ⊢; simp only [Nat.reduceEqDiff, ↓reduceIte] at h ⊢)
    try (rw [maskCswap_testBit _ 1 10 _ (by decide)] at h ⊢; simp only [Nat.reduceEqDiff, ↓reduceIte] at h ⊢)
    try (rw [maskCswap_testBit _ 0 12 _ (by decide)] at h ⊢; simp only [Nat.reduceEqDiff, ↓reduceIte] at h ⊢)
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact Or.inl h.1

/-! ## Section 3: Public Byte-Slice Helpers & V5 `BufReaches` → `wpBlockTerm` Bridge -/

public section

@[expose] def writeBytesAt (bs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ patch ++ bs.drop (off + patch.length)

theorem updateBytes_eq_writeBytesAt (bs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8)) :
    updateBytes bs off patch = writeBytesAt bs off patch := rfl

theorem writeBytesAt_length {bs patch : List (BitVec 8)} {off : Nat} (hbnd : off + patch.length ≤ bs.length) :
    (writeBytesAt bs off patch).length = bs.length := by
  unfold writeBytesAt
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem decodeU32PairSlice_length_div (bs : List (BitVec 8)) :
    (decodeU32PairSlice bs).length = bs.length / 8 := by
  simp [decodeU32PairSlice]

theorem decodeU32PairSlice_getElem_at (bs : List (BitVec 8)) (i : Nat) (hi : i < (decodeU32PairSlice bs).length) :
    (decodeU32PairSlice bs)[i] = decodeU32PairAt bs i := by
  simp [decodeU32PairSlice]

theorem getD_writeBytesAt_in {bs patch : List (BitVec 8)} {off k : Nat}
    (h1 : off ≤ k) (h2 : k < off + patch.length) (hbnd : off + patch.length ≤ bs.length) :
    (writeBytesAt bs off patch).getD k 0#8 = patch.getD (k - off) 0#8 := by
  unfold writeBytesAt
  have htake : (bs.take off).length = off := by simp; omega
  have hlen : k < (bs.take off ++ patch ++ bs.drop (off + patch.length)).length := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k - off < patch.length by omega), Option.getD_some]
  rw [List.getElem_append_left (by simp only [List.length_append, htake]; omega),
    List.getElem_append_right (by omega)]
  simp [htake]

theorem getD_writeBytesAt_out {bs patch : List (BitVec 8)} {off k : Nat}
    (hout : k < off ∨ off + patch.length ≤ k) (hbnd : off + patch.length ≤ bs.length) :
    (writeBytesAt bs off patch).getD k 0#8 = bs.getD k 0#8 := by
  unfold writeBytesAt
  have htake : (bs.take off).length = off := by simp; omega
  rcases hout with hlt | hge
  · have hlen : k < (bs.take off ++ patch ++ bs.drop (off + patch.length)).length := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [List.getElem_append_left (by simp only [List.length_append, htake]; omega),
      List.getElem_append_left (by omega), List.getElem_take]
  · by_cases hk : k < bs.length
    · have hlen : k < (bs.take off ++ patch ++ bs.drop (off + patch.length)).length := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      rw [List.getElem_append_right (by simp only [List.length_append, htake]; omega), List.getElem_drop]
      congr 1; simp only [List.length_append, htake]; omega
    · have hlen : ¬ k < (bs.take off ++ patch ++ bs.drop (off + patch.length)).length := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]

theorem word32OfBytesLE_writeBytesAt_same {bs : List (BitVec 8)} {off : Nat} (v : BitVec 32)
    (hbnd : off + 4 ≤ bs.length) :
    Arm64.word32OfBytesLE (writeBytesAt bs off (Arm64.leBytes32 v)) off = v := by
  have hplen : (Arm64.leBytes32 v).length = 4 := leBytes32_length v
  unfold Arm64.word32OfBytesLE
  have hg : ∀ d < 4, (writeBytesAt bs off (Arm64.leBytes32 v)).getD (off + d) 0#8 =
      (Arm64.leBytes32 v).getD d 0#8 := by
    intro d hd
    have h := getD_writeBytesAt_in (bs := bs) (patch := Arm64.leBytes32 v) (off := off) (k := off + d)
      (by omega) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using h
  have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, hg 1 (by omega), hg 2 (by omega), hg 3 (by omega)]
  unfold Arm64.leBytes32; simp only [List.getD_eq_getElem?_getD]; bv_solve

theorem word32OfBytesLE_writeBytesAt_disjoint {bs patch : List (BitVec 8)} {off q : Nat}
    (hbnd : off + patch.length ≤ bs.length) (hdisj : q + 4 ≤ off ∨ off + patch.length ≤ q) :
    Arm64.word32OfBytesLE (writeBytesAt bs off patch) q = Arm64.word32OfBytesLE bs q := by
  unfold Arm64.word32OfBytesLE
  have hg : ∀ d < 4, (writeBytesAt bs off patch).getD (q + d) 0#8 = bs.getD (q + d) 0#8 := fun d hd =>
    getD_writeBytesAt_out (by omega) hbnd
  have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, hg 1 (by omega), hg 2 (by omega), hg 3 (by omega)]

theorem writeBytesAt_append {bs p1 p2 : List (BitVec 8)} {off : Nat}
    (hbnd : off + (p1 ++ p2).length ≤ bs.length) :
    writeBytesAt bs off (p1 ++ p2) = writeBytesAt (writeBytesAt bs off p1) (off + p1.length) p2 := by
  unfold writeBytesAt
  have htl : (bs.take off ++ p1).length = off + p1.length := by
    simp only [List.length_append, List.length_take]; simp only [List.length_append] at hbnd; omega
  have hself : (bs.take off ++ p1).take (off + p1.length) = bs.take off ++ p1 :=
    List.take_of_length_le (by rw [htl]; exact Nat.le_refl _)
  have hdrop : (bs.take off ++ p1).drop (off + p1.length + p2.length) = [] :=
    List.drop_eq_nil_of_le (by rw [htl]; omega)
  rw [List.take_append_of_le_length (by rw [htl]; exact Nat.le_refl _), hself,
    List.drop_append, hdrop, List.nil_append, htl, List.drop_drop, List.length_append]
  simp only [List.append_assoc]
  have hidx : off + (p1.length + p2.length) = off + p1.length + (off + p1.length + p2.length - (off + p1.length)) := by omega
  rw [hidx]

theorem take_writeBytesAt_le {bs patch : List (BitVec 8)} {off k : Nat}
    (hk : k ≤ off) (hbnd : off + patch.length ≤ bs.length) :
    (writeBytesAt bs off patch).take k = bs.take k := by
  unfold writeBytesAt
  have htl : (bs.take off).length = off := by simp; omega
  rw [List.take_append_of_le_length (by simp only [List.length_append, htl]; omega),
    List.take_append_of_le_length (by rw [htl]; exact hk), List.take_take, Nat.min_eq_left hk]

theorem drop_writeBytesAt_ge {bs patch : List (BitVec 8)} {off k : Nat}
    (hk : off + patch.length ≤ k) (hbnd : off + patch.length ≤ bs.length) :
    (writeBytesAt bs off patch).drop k = bs.drop k := by
  unfold writeBytesAt
  have htl : (bs.take off ++ patch).length = off + patch.length := by
    simp only [List.length_append, List.length_take]; omega
  rw [List.drop_append, List.drop_eq_nil_of_le (by rw [htl]; exact hk), List.nil_append, htl, List.drop_drop]
  congr 1; omega

theorem word64OfBytesLE_writeBytesAt_same {bs : List (BitVec 8)} {off : Nat} (v : BitVec 64)
    (hbnd : off + 8 ≤ bs.length) :
    Arm64.word64OfBytesLE (writeBytesAt bs off (Arm64.leBytes64 v)) off = v := by
  have hsplit : Arm64.leBytes64 v = Arm64.leBytes32 (v.truncate 32) ++ Arm64.leBytes32 ((v >>> 32).truncate 32) := by
    conv => lhs; rw [← pack64_unpack64 v]
    exact leBytes64_pack64 _ _
  rw [hsplit, writeBytesAt_append (by simp [leBytes32_length]; omega), word64OfBytesLE_eq_pack64]
  have hlen1 : (writeBytesAt bs off (Arm64.leBytes32 (v.truncate 32))).length = bs.length :=
    writeBytesAt_length (by simp [leBytes32_length]; omega)
  have hl1 : (Arm64.leBytes32 (v.truncate 32)).length = 4 := leBytes32_length _
  rw [hl1, word32OfBytesLE_writeBytesAt_disjoint (by rw [hlen1, leBytes32_length]; omega) (Or.inl (by omega)),
    word32OfBytesLE_writeBytesAt_same _ (by omega),
    word32OfBytesLE_writeBytesAt_same _ (by rw [hlen1]; omega),
    pack64_unpack64]

theorem word64OfBytesLE_writeBytesAt_disjoint {bs patch : List (BitVec 8)} {off q : Nat}
    (hbnd : off + patch.length ≤ bs.length) (hdisj : q + 8 ≤ off ∨ off + patch.length ≤ q) :
    Arm64.word64OfBytesLE (writeBytesAt bs off patch) q = Arm64.word64OfBytesLE bs q := by
  rw [word64OfBytesLE_eq_pack64, word64OfBytesLE_eq_pack64,
    word32OfBytesLE_writeBytesAt_disjoint hbnd (by omega),
    word32OfBytesLE_writeBytesAt_disjoint hbnd (by omega)]

theorem leBytes32_word32OfBytesLE (bs : List (BitVec 8)) (off : Nat) (h : off + 4 ≤ bs.length) :
    Arm64.leBytes32 (Arm64.word32OfBytesLE bs off) = (bs.drop off).take 4 := by
  have h1 : (Arm64.leBytes32 (Arm64.word32OfBytesLE bs off)).length = 4 := leBytes32_length _
  have h2 : ((bs.drop off).take 4).length = 4 := by simp; omega
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hgd : ∀ (d : Nat) (hd : d < 4), bs.getD (off + d) 0#8 = bs[off + d]'(by omega) := fun d hd => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have h0 : bs.getD off 0#8 = bs[off]'(by omega) := by
    have := hgd 0 (by omega); simpa using this
  rcases hi4 with rfl | rfl | rfl | rfl <;> (
    simp only [List.getElem_take, List.getElem_drop, Arm64.leBytes32, Arm64.word32OfBytesLE,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero]
    rw [h0, hgd 1 (by omega), hgd 2 (by omega), hgd 3 (by omega)]
    bv_solve)

theorem leBytes64_word64OfBytesLE (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    Arm64.leBytes64 (Arm64.word64OfBytesLE bs off) = (bs.drop off).take 8 := by
  rw [word64OfBytesLE_eq_pack64, leBytes64_pack64,
    leBytes32_word32OfBytesLE bs off (by omega),
    leBytes32_word32OfBytesLE bs (off + 4) (by omega)]
  have h1 : (bs.drop off).take (4 + 4) = (bs.drop off).take 4 ++ ((bs.drop off).drop 4).take 4 := List.take_add
  simpa [List.drop_drop] using h1.symm

theorem decodeU32PairSlice_append (bs1 bs2 : List (BitVec 8)) (h8 : bs1.length % 8 = 0) :
    decodeU32PairSlice (bs1 ++ bs2) = decodeU32PairSlice bs1 ++ decodeU32PairSlice bs2 := by
  have hlen : (bs1.length + bs2.length) / 8 = bs1.length / 8 + bs2.length / 8 := by omega
  apply List.ext_getElem (by simp [decodeU32PairSlice_length_div, hlen])
  intro i hi1 hi2
  simp only [decodeU32PairSlice_getElem_at]
  have hi : i < bs1.length / 8 + bs2.length / 8 := by simp [decodeU32PairSlice_length_div, hlen] at hi1; exact hi1
  by_cases hlt : i < bs1.length / 8
  · rw [List.getElem_append_left (by simp [decodeU32PairSlice_length_div]; exact hlt), decodeU32PairSlice_getElem_at]
    unfold decodeU32PairAt Arm64.word32OfBytesLE
    simp only [Nat.add_assoc]
    have hg : ∀ d < 8, (bs1 ++ bs2).getD (8 * i + d) 0#8 = bs1.getD (8 * i + d) 0#8 := fun d hd => by
      have hidx : 8 * i + d < bs1.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_append]; omega), Option.getD_some,
        List.getElem_append_left hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, hg 1 (by omega), hg 2 (by omega), hg 3 (by omega),
      hg 4 (by omega), hg 5 (by omega), hg 6 (by omega), hg 7 (by omega)]
  · rw [List.getElem_append_right (by simp [decodeU32PairSlice_length_div]; omega), decodeU32PairSlice_getElem_at]
    simp only [decodeU32PairSlice_length_div]
    unfold decodeU32PairAt Arm64.word32OfBytesLE
    simp only [Nat.add_assoc]
    have hg : ∀ d < 8, (bs1 ++ bs2).getD (8 * i + d) 0#8 = bs2.getD (8 * (i - bs1.length / 8) + d) 0#8 := fun d hd => by
      have heq : 8 * i + d = bs1.length + (8 * (i - bs1.length / 8) + d) := by omega
      rw [heq]
      by_cases h2 : 8 * (i - bs1.length / 8) + d < bs2.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_append]; omega), Option.getD_some,
          List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_append]; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    have h0 := hg 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, hg 1 (by omega), hg 2 (by omega), hg 3 (by omega),
      hg 4 (by omega), hg 5 (by omega), hg 6 (by omega), hg 7 (by omega)]

end

/-! ## Section 4: `NetInv` over `BufMem` & Stepping Engine for `sort9` / `sort13` -/

@[expose] public def sliceBase (vBase : BitVec 64) (baseOff : Nat) : BitVec 64 :=
  vBase + BitVec.ofNat 64 (8 * baseOff)

@[expose] public def NetInv (ab0 vBase : BitVec 64) (totalLen baseOff n : Nat)
    (bsPre bsPost : List (BitVec 8))
    (xs : List (BitVec 64)) (sp : List (Option (BitVec 32))) (m : BufMem) : Prop :=
  ∃ (scr bs : List (BitVec 8)),
    m = [BufCell.init ab0 .full scr, BufCell.init vBase .full bs] ∧
    scr.length = 496 ∧ bs.length = 8 * totalLen ∧ 8 * totalLen < 2 ^ 64 ∧
    baseOff + n ≤ totalLen ∧ xs.length = n ∧ sp.length = 64 ∧
    (∀ k < 64, ∀ v, sp.getD k none = some v → Arm64.word32OfBytesLE scr (4 * k) = v) ∧
    (∀ i < n, Arm64.word64OfBytesLE bs (8 * (baseOff + i)) = xs.getD i 0#64) ∧
    bs.take (8 * baseOff) = bsPre ∧
    bs.drop (8 * (baseOff + n)) = bsPost

public theorem getD_set_self {α : Type} (l : List α) (k : Nat) (v d : α) (hk : k < l.length) :
    (l.set k v).getD k d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]), Option.getD_some,
    List.getElem_set_self]

public theorem getD_set_ne {α : Type} (l : List α) (k j : Nat) (v d : α) (hne : j ≠ k) :
    (l.set k v).getD j d = l.getD j d := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]), Option.getD_some,
      List.getElem_set_ne (Ne.symm hne), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]

public theorem ofNat_eq_of_toNat {off : BitVec 64} {k : Nat} (h : off.toNat = k) :
    off = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp [h]; omega

public theorem bitVec_ofInt_nat (n : Nat) :
    BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  simp [BitVec.ofInt_natCast]

public theorem NetInv.init {ab0 vBase : BitVec 64} {totalLen baseOff n : Nat}
    {scr bs : List (BitVec 8)} (hscrLen : scr.length = 496) (hbsLen : bs.length = 8 * totalLen)
    (h8len : 8 * totalLen < 2 ^ 64) (hRange : baseOff + n ≤ totalLen) :
    NetInv ab0 vBase totalLen baseOff n (bs.take (8 * baseOff)) (bs.drop (8 * (baseOff + n)))
      (List.ofFn fun i : Fin n => Arm64.word64OfBytesLE bs (8 * (baseOff + i.val)))
      (List.replicate 64 none) [BufCell.init ab0 .full scr, BufCell.init vBase .full bs] := by
  refine ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, hRange, by simp, by simp, ?_, ?_, rfl, rfl⟩
  · intro k hk v hv
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_replicate] at hv; cases hv
  · intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_ofFn]

public theorem NetInv.cast_xs {ab0 vBase : BitVec 64} {totalLen baseOff n : Nat}
    {bsPre bsPost : List (BitVec 8)} {xs xs' : List (BitVec 64)}
    {sp : List (Option (BitVec 32))} {m : BufMem}
    (h : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m) (heq : xs = xs') :
    NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs' sp m := heq ▸ h

section NetOps
variable {α : Type} {raw : BufRawSem} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
  {tls ab0 vBase : BitVec 64} {totalLen baseOff n : Nat} {bsPre bsPost : List (BitVec 8)}
  {xs : List (BitVec 64)} {sp : List (Option (BitVec 32))} {m : BufMem}
  {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
  {kCont : List Val → RegEnv → FuncM α} {Q : α → BufMem → Prop}

public theorem NetInv.load_sp32 {addrVar : VarId} {k : Nat} {v : BitVec 32}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = ab0 + BitVec.ofNat 64 (4 * k))
    (hk : k < 64) (hv : sp.getD k none = some v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 v :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w32 addrVar) :: rest) env regs kCont) Q raw := by
  rcases hinv with ⟨scr, bs, rfl, hscrLen, _, _, _, _, _, hsp, _, _, _⟩
  refine buf_step_load_at 0 hAddr rfl ?_ hCont
  rw [BufCell.read_init_w32 _ _ _ _ (by omega) (by omega)]
  exact congrArg (fun w => some (Val.int .w32 w)) (hsp k hk v hv)

public theorem NetInv.load_sp64 {addrVar : VarId} {k : Nat} {lo hi : BitVec 32}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = ab0 + BitVec.ofNat 64 (4 * k))
    (hk : k + 1 < 64) (hlo : sp.getD k none = some lo) (hhi : sp.getD (k + 1) none = some hi)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 (pack64 lo hi) :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w64 addrVar) :: rest) env regs kCont) Q raw := by
  rcases hinv with ⟨scr, bs, rfl, hscrLen, _, _, _, _, _, hsp, _, _, _⟩
  refine buf_step_load_at 0 hAddr rfl ?_ hCont
  rw [BufCell.read_init_w64 _ _ _ _ (by omega) (by omega)]
  refine congrArg (fun w => some (Val.int .w64 w)) ?_
  change Arm64.word64OfBytesLE scr (4 * k) = pack64 lo hi
  rw [word64OfBytesLE_eq_pack64, hsp k (by omega) lo hlo,
    show 4 * k + 4 = 4 * (k + 1) by omega, hsp (k + 1) hk hi hhi]

public theorem NetInv.store_sp32 {addrVar valVar : VarId} {k : Nat} {v : BitVec 32}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = ab0 + BitVec.ofNat 64 (4 * k))
    (hVal : envGet env valVar = .int .w32 v) (hk : k < 64)
    (hCont : ∀ m', NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs (sp.set k (some v)) m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store .w32 addrVar valVar) :: rest) env regs kCont) Q raw := by
  rcases hinv with ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, hRange, hxsLen, hspLen, hsp, hxs, hpre, hpost⟩
  refine buf_step_store_at 0 hAddr hVal rfl (BufCell.write_init_at _ _ _ _ _ (by omega) (by simp [MemW.bytes]; omega)) ?_
  apply hCont
  let scr' := updateBytes scr (4 * k) (Val.encodeLE .w32 (.int .w32 v))
  have hscr'Eq : scr' = writeBytesAt scr (4 * k) (Arm64.leBytes32 v) := rfl
  refine ⟨scr', bs, rfl, by rw [hscr'Eq, writeBytesAt_length (by simp [leBytes32_length]; omega), hscrLen],
    hbsLen, h8len, hRange, hxsLen, by simp [hspLen], ?_, hxs, hpre, hpost⟩
  intro j hj w hw
  rw [hscr'Eq]
  by_cases hjk : j = k
  · subst hjk
    rw [getD_set_self _ _ _ _ (by omega)] at hw; injection hw with hw; subst hw
    exact word32OfBytesLE_writeBytesAt_same v (by omega)
  · rw [getD_set_ne _ _ _ _ _ hjk] at hw
    rw [word32OfBytesLE_writeBytesAt_disjoint (by simp [leBytes32_length]; omega) (by simp [leBytes32_length]; omega)]
    exact hsp j hj w hw

public theorem NetInv.store_sp64 {addrVar valVar : VarId} {k : Nat} {v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = ab0 + BitVec.ofNat 64 (4 * k))
    (hVal : envGet env valVar = .int .w64 v) (hk : k + 1 < 64)
    (hCont : ∀ m', NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs
        ((sp.set k (some (v.truncate 32))).set (k + 1) (some ((v >>> 32).truncate 32))) m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store .w64 addrVar valVar) :: rest) env regs kCont) Q raw := by
  rcases hinv with ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, hRange, hxsLen, hspLen, hsp, hxs, hpre, hpost⟩
  refine buf_step_store_at 0 hAddr hVal rfl (BufCell.write_init_at _ _ _ _ _ (by omega) (by simp [MemW.bytes]; omega)) ?_
  apply hCont
  let scr' := updateBytes scr (4 * k) (Val.encodeLE .w64 (.int .w64 v))
  have hscr'Eq : scr' = writeBytesAt scr (4 * k) (Arm64.leBytes64 v) := rfl
  refine ⟨scr', bs, rfl, by rw [hscr'Eq, writeBytesAt_length (by simp [leBytes64_length]; omega), hscrLen],
    hbsLen, h8len, hRange, hxsLen, by simp [hspLen], ?_, hxs, hpre, hpost⟩
  intro j hj w hw
  rw [hscr'Eq]
  by_cases hjk : j = k
  · subst hjk
    rw [getD_set_ne _ _ _ _ _ (by omega), getD_set_self _ _ _ _ (by omega)] at hw
    injection hw with hw; subst hw
    rw [word32OfBytesLE_eq_truncate_word64, word64OfBytesLE_writeBytesAt_same v (by omega)]
  · by_cases hjk1 : j = k + 1
    · subst hjk1
      rw [getD_set_self _ _ _ _ (by simp; omega)] at hw
      injection hw with hw; subst hw
      rw [show 4 * (k + 1) = 4 * k + 4 by omega, word32OfBytesLE_hi_eq_shr_word64,
        word64OfBytesLE_writeBytesAt_same v (by omega)]
    · rw [getD_set_ne _ _ _ _ _ hjk1, getD_set_ne _ _ _ _ _ hjk] at hw
      rw [word32OfBytesLE_writeBytesAt_disjoint (by simp [leBytes64_length]; omega) (by simp [leBytes64_length]; omega)]
      exact hsp j hj w hw

public theorem NetInv.load_arr64 {addrVar : VarId} {i : Nat} {v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + BitVec.ofNat 64 (8 * i))
    (hi : i < n) (hv : xs.getD i 0#64 = v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 v :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w64 addrVar) :: rest) env regs kCont) Q raw := by
  rcases hinv with ⟨scr, bs, rfl, _, hbsLen, h8len, hRange, _, _, _, hxs, _, _⟩
  have hAddr' : (envGet env addrVar).as64 = vBase + BitVec.ofNat 64 (8 * (baseOff + i)) := by
    rw [hAddr, sliceBase, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  refine buf_step_load_at 1 hAddr' rfl ?_ hCont
  rw [BufCell.read_init_w64 _ _ _ _ (by omega) (by omega)]
  exact congrArg (fun w => some (Val.int .w64 w)) ((hxs i hi).trans hv)

public theorem NetInv.load_arr32_lo {addrVar : VarId} {i : Nat} {v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + BitVec.ofNat 64 (8 * i))
    (hi : i < n) (hv : xs.getD i 0#64 = v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 (v.truncate 32) :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w32 addrVar) :: rest) env regs kCont) Q raw := by
  rcases hinv with ⟨scr, bs, rfl, _, hbsLen, h8len, hRange, _, _, _, hxs, _, _⟩
  have hAddr' : (envGet env addrVar).as64 = vBase + BitVec.ofNat 64 (8 * (baseOff + i)) := by
    rw [hAddr, sliceBase, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  refine buf_step_load_at 1 hAddr' rfl ?_ hCont
  rw [BufCell.read_init_w32 _ _ _ _ (by omega) (by omega)]
  refine congrArg (fun w => some (Val.int .w32 w)) ?_
  change Arm64.word32OfBytesLE bs (8 * (baseOff + i)) = v.truncate 32
  rw [word32OfBytesLE_eq_truncate_word64, hxs i hi, hv]

public theorem NetInv.load_arr32_hi {addrVar : VarId} {i : Nat} {v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + BitVec.ofNat 64 (8 * i + 4))
    (hi : i < n) (hv : xs.getD i 0#64 = v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 ((v >>> 32).truncate 32) :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w32 addrVar) :: rest) env regs kCont) Q raw := by
  rcases hinv with ⟨scr, bs, rfl, _, hbsLen, h8len, hRange, _, _, _, hxs, _, _⟩
  have hAddr' : (envGet env addrVar).as64 = vBase + BitVec.ofNat 64 (8 * (baseOff + i) + 4) := by
    rw [hAddr, sliceBase, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  refine buf_step_load_at 1 hAddr' rfl ?_ hCont
  rw [BufCell.read_init_w32 _ _ _ _ (by omega) (by omega)]
  refine congrArg (fun w => some (Val.int .w32 w)) ?_
  change Arm64.word32OfBytesLE bs (8 * (baseOff + i) + 4) = (v >>> 32).truncate 32
  rw [word32OfBytesLE_hi_eq_shr_word64, hxs i hi, hv]

public theorem NetInv.load_arr64_ite {addrVar : VarId} {c : Bool} {i j : Nat} {v1 v2 : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 =
      sliceBase vBase baseOff + if c then BitVec.ofNat 64 (8 * i) else BitVec.ofNat 64 (8 * j))
    (hi : i < n) (hj : j < n) (hv1 : xs.getD i 0#64 = v1) (hv2 : xs.getD j 0#64 = v2)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 (if c then v1 else v2) :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w64 addrVar) :: rest) env regs kCont) Q raw := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte] at hAddr hCont; exact hinv.load_arr64 hAddr hj hv2 hCont
  · simp only [↓reduceIte] at hAddr hCont; exact hinv.load_arr64 hAddr hi hv1 hCont

public theorem NetInv.load_arr32_lo_ite {addrVar : VarId} {c : Bool} {i j : Nat} {v1 v2 : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 =
      sliceBase vBase baseOff + if c then BitVec.ofNat 64 (8 * i) else BitVec.ofNat 64 (8 * j))
    (hi : i < n) (hj : j < n) (hv1 : xs.getD i 0#64 = v1) (hv2 : xs.getD j 0#64 = v2)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 ((if c then v1 else v2).truncate 32) :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w32 addrVar) :: rest) env regs kCont) Q raw := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte] at hAddr hCont; exact hinv.load_arr32_lo hAddr hj hv2 hCont
  · simp only [↓reduceIte] at hAddr hCont; exact hinv.load_arr32_lo hAddr hi hv1 hCont

public theorem NetInv.load_arr32_hi_ite {addrVar : VarId} {c : Bool} {i j : Nat} {v1 v2 : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 =
      sliceBase vBase baseOff + if c then BitVec.ofNat 64 (8 * i + 4) else BitVec.ofNat 64 (8 * j + 4))
    (hi : i < n) (hj : j < n) (hv1 : xs.getD i 0#64 = v1) (hv2 : xs.getD j 0#64 = v2)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 (((if c then v1 else v2) >>> 32).truncate 32) :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w32 addrVar) :: rest) env regs kCont) Q raw := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte] at hAddr hCont; exact hinv.load_arr32_hi hAddr hj hv2 hCont
  · simp only [↓reduceIte] at hAddr hCont; exact hinv.load_arr32_hi hAddr hi hv1 hCont

public theorem NetInv.store_arr64 {addrVar valVar : VarId} {i : Nat} {v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + BitVec.ofNat 64 (8 * i))
    (hVal : envGet env valVar = .int .w64 v) (hi : i < n)
    (hCont : ∀ m', NetInv ab0 vBase totalLen baseOff n bsPre bsPost (xs.set i v) sp m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store .w64 addrVar valVar) :: rest) env regs kCont) Q raw := by
  rcases hinv with ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, hRange, hxsLen, hspLen, hsp, hxs, hpre, hpost⟩
  have hAddr' : (envGet env addrVar).as64 = vBase + BitVec.ofNat 64 (8 * (baseOff + i)) := by
    rw [hAddr, sliceBase, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  refine buf_step_store_at 1 hAddr' hVal rfl (BufCell.write_init_at _ _ _ _ _ (by omega) (by simp [MemW.bytes]; omega)) ?_
  apply hCont
  let bs' := updateBytes bs (8 * (baseOff + i)) (Val.encodeLE .w64 (.int .w64 v))
  have hbs'Eq : bs' = writeBytesAt bs (8 * (baseOff + i)) (Arm64.leBytes64 v) := rfl
  refine ⟨scr, bs', rfl, hscrLen, by rw [hbs'Eq, writeBytesAt_length (by simp [leBytes64_length]; omega), hbsLen],
    h8len, hRange, by simp [hxsLen], hspLen, hsp, ?_, ?_, ?_⟩
  · intro j hj; rw [hbs'Eq]
    by_cases hji : j = i
    · subst hji; rw [getD_set_self _ _ _ _ (by omega)]; exact word64OfBytesLE_writeBytesAt_same v (by omega)
    · rw [getD_set_ne _ _ _ _ _ hji, ← hxs j hj]
      exact word64OfBytesLE_writeBytesAt_disjoint (by simp [leBytes64_length]; omega) (by simp [leBytes64_length]; omega)
  · rw [hbs'Eq, take_writeBytesAt_le (by omega) (by simp [leBytes64_length]; omega), hpre]
  · rw [hbs'Eq, drop_writeBytesAt_ge (by simp [leBytes64_length]; omega) (by simp [leBytes64_length]; omega), hpost]

public theorem NetInv.store_arr32_lo {addrVar valVar : VarId} {i : Nat} {v : BitVec 32}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + BitVec.ofNat 64 (8 * i))
    (hVal : envGet env valVar = .int .w32 v) (hi : i < n)
    (hCont : ∀ m', NetInv ab0 vBase totalLen baseOff n bsPre bsPost
        (xs.set i (pack64 v (((xs.getD i 0#64) >>> 32).truncate 32))) sp m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store .w32 addrVar valVar) :: rest) env regs kCont) Q raw := by
  rcases hinv with ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, hRange, hxsLen, hspLen, hsp, hxs, hpre, hpost⟩
  have hAddr' : (envGet env addrVar).as64 = vBase + BitVec.ofNat 64 (8 * (baseOff + i)) := by
    rw [hAddr, sliceBase, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  refine buf_step_store_at 1 hAddr' hVal rfl (BufCell.write_init_at _ _ _ _ _ (by omega) (by simp [MemW.bytes]; omega)) ?_
  apply hCont
  let bs' := updateBytes bs (8 * (baseOff + i)) (Val.encodeLE .w32 (.int .w32 v))
  have hbs'Eq : bs' = writeBytesAt bs (8 * (baseOff + i)) (Arm64.leBytes32 v) := rfl
  refine ⟨scr, bs', rfl, hscrLen, by rw [hbs'Eq, writeBytesAt_length (by simp [leBytes32_length]; omega), hbsLen],
    h8len, hRange, by simp [hxsLen], hspLen, hsp, ?_, ?_, ?_⟩
  · intro j hj; rw [hbs'Eq]
    by_cases hji : j = i
    · subst hji; rw [getD_set_self _ _ _ _ (by omega), word64OfBytesLE_eq_pack64]
      congr 1
      · exact word32OfBytesLE_writeBytesAt_same v (by omega)
      · rw [word32OfBytesLE_writeBytesAt_disjoint (by simp [leBytes32_length]; omega) (Or.inr (by simp [leBytes32_length])),
          word32OfBytesLE_hi_eq_shr_word64, hxs j hj]
    · rw [getD_set_ne _ _ _ _ _ hji, ← hxs j hj]
      exact word64OfBytesLE_writeBytesAt_disjoint (by simp [leBytes32_length]; omega) (by simp [leBytes32_length]; omega)
  · rw [hbs'Eq, take_writeBytesAt_le (by omega) (by simp [leBytes32_length]; omega), hpre]
  · rw [hbs'Eq, drop_writeBytesAt_ge (by simp [leBytes32_length]; omega) (by simp [leBytes32_length]; omega), hpost]

public theorem NetInv.store_arr32_hi {addrVar valVar : VarId} {i : Nat} {v : BitVec 32}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + BitVec.ofNat 64 (8 * i + 4))
    (hVal : envGet env valVar = .int .w32 v) (hi : i < n)
    (hCont : ∀ m', NetInv ab0 vBase totalLen baseOff n bsPre bsPost
        (xs.set i (pack64 ((xs.getD i 0#64).truncate 32) v)) sp m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store .w32 addrVar valVar) :: rest) env regs kCont) Q raw := by
  rcases hinv with ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, hRange, hxsLen, hspLen, hsp, hxs, hpre, hpost⟩
  have hAddr' : (envGet env addrVar).as64 = vBase + BitVec.ofNat 64 (8 * (baseOff + i) + 4) := by
    rw [hAddr, sliceBase, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  refine buf_step_store_at 1 hAddr' hVal rfl (BufCell.write_init_at _ _ _ _ _ (by omega) (by simp [MemW.bytes]; omega)) ?_
  apply hCont
  let bs' := updateBytes bs (8 * (baseOff + i) + 4) (Val.encodeLE .w32 (.int .w32 v))
  have hbs'Eq : bs' = writeBytesAt bs (8 * (baseOff + i) + 4) (Arm64.leBytes32 v) := rfl
  refine ⟨scr, bs', rfl, hscrLen, by rw [hbs'Eq, writeBytesAt_length (by simp [leBytes32_length]; omega), hbsLen],
    h8len, hRange, by simp [hxsLen], hspLen, hsp, ?_, ?_, ?_⟩
  · intro j hj; rw [hbs'Eq]
    by_cases hji : j = i
    · subst hji; rw [getD_set_self _ _ _ _ (by omega), word64OfBytesLE_eq_pack64]
      congr 1
      · rw [word32OfBytesLE_writeBytesAt_disjoint (by simp [leBytes32_length]; omega) (Or.inl (by omega)),
          word32OfBytesLE_eq_truncate_word64, hxs j hj]
      · exact word32OfBytesLE_writeBytesAt_same v (by omega)
    · rw [getD_set_ne _ _ _ _ _ hji, ← hxs j hj]
      exact word64OfBytesLE_writeBytesAt_disjoint (by simp [leBytes32_length]; omega) (by simp [leBytes32_length]; omega)
  · rw [hbs'Eq, take_writeBytesAt_le (by omega) (by simp [leBytes32_length]; omega), hpre]
  · rw [hbs'Eq, drop_writeBytesAt_ge (by simp [leBytes32_length]; omega) (by simp [leBytes32_length]; omega), hpost]

-- Convenience wrappers accepting arbitrary literal BitVec 64 offsets.
public theorem NetInv.load_sp32' {addrVar : VarId} {off : BitVec 64} {v : BitVec 32}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = ab0 + off)
    (hmod : off.toNat % 4 = 0) (hk : off.toNat / 4 < 64) (hv : sp.getD (off.toNat / 4) none = some v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 v :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w32 addrVar) :: rest) env regs kCont) Q raw :=
  hinv.load_sp32 (by rw [hAddr]; congr 1; exact ofNat_eq_of_toNat (by omega)) hk hv hCont

public theorem NetInv.load_sp64' {addrVar : VarId} {off : BitVec 64} {lo hi : BitVec 32}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = ab0 + off)
    (hmod : off.toNat % 4 = 0) (hk : off.toNat / 4 + 1 < 64)
    (hlo : sp.getD (off.toNat / 4) none = some lo) (hhi : sp.getD (off.toNat / 4 + 1) none = some hi)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 (pack64 lo hi) :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w64 addrVar) :: rest) env regs kCont) Q raw :=
  hinv.load_sp64 (by rw [hAddr]; congr 1; exact ofNat_eq_of_toNat (by omega)) hk hlo hhi hCont

public theorem NetInv.load_sp64_val' {addrVar : VarId} {off v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = ab0 + off)
    (hmod : off.toNat % 4 = 0) (hk : off.toNat / 4 + 1 < 64)
    (hlo : sp.getD (off.toNat / 4) none = some (v.truncate 32))
    (hhi : sp.getD (off.toNat / 4 + 1) none = some ((v >>> 32).truncate 32))
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 v :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w64 addrVar) :: rest) env regs kCont) Q raw :=
  hinv.load_sp64' hAddr hmod hk hlo hhi (by rw [pack64_unpack64]; exact hCont)

public theorem NetInv.store_sp32' {addrVar valVar : VarId} {off : BitVec 64} {v : BitVec 32}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = ab0 + off) (hVal : envGet env valVar = .int .w32 v)
    (hmod : off.toNat % 4 = 0) (hk : off.toNat / 4 < 64)
    (hCont : ∀ m', NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs (sp.set (off.toNat / 4) (some v)) m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store .w32 addrVar valVar) :: rest) env regs kCont) Q raw :=
  hinv.store_sp32 (by rw [hAddr]; congr 1; exact ofNat_eq_of_toNat (by omega)) hVal hk hCont

public theorem NetInv.store_sp64' {addrVar valVar : VarId} {off : BitVec 64} {v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = ab0 + off) (hVal : envGet env valVar = .int .w64 v)
    (hmod : off.toNat % 4 = 0) (hk : off.toNat / 4 + 1 < 64)
    (hCont : ∀ m', NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs
        ((sp.set (off.toNat / 4) (some (v.truncate 32))).set (off.toNat / 4 + 1) (some ((v >>> 32).truncate 32))) m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store .w64 addrVar valVar) :: rest) env regs kCont) Q raw :=
  hinv.store_sp64 (by rw [hAddr]; congr 1; exact ofNat_eq_of_toNat (by omega)) hVal hk hCont

public theorem NetInv.load_arr64' {addrVar : VarId} {off v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + off)
    (hmod : off.toNat % 8 = 0) (hi : off.toNat / 8 < n) (hv : xs.getD (off.toNat / 8) 0#64 = v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 v :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w64 addrVar) :: rest) env regs kCont) Q raw :=
  hinv.load_arr64 (by rw [hAddr]; congr 1; exact ofNat_eq_of_toNat (by omega)) hi hv hCont

public theorem NetInv.load_arr64_0 {addrVar : VarId} {v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff)
    (hi : 0 < n) (hv : xs.getD 0 0#64 = v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 v :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w64 addrVar) :: rest) env regs kCont) Q raw :=
  hinv.load_arr64 (by rw [hAddr]; simp) hi hv hCont

public theorem NetInv.load_arr32_lo' {addrVar : VarId} {off v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + off)
    (hmod : off.toNat % 8 = 0) (hi : off.toNat / 8 < n) (hv : xs.getD (off.toNat / 8) 0#64 = v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 (v.truncate 32) :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w32 addrVar) :: rest) env regs kCont) Q raw :=
  hinv.load_arr32_lo (by rw [hAddr]; congr 1; exact ofNat_eq_of_toNat (by omega)) hi hv hCont

public theorem NetInv.load_arr32_lo_0 {addrVar : VarId} {v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff)
    (hi : 0 < n) (hv : xs.getD 0 0#64 = v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 (v.truncate 32) :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w32 addrVar) :: rest) env regs kCont) Q raw :=
  hinv.load_arr32_lo (by rw [hAddr]; simp) hi hv hCont

public theorem NetInv.load_arr32_hi' {addrVar : VarId} {off v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + off)
    (hmod : off.toNat % 8 = 4) (hi : off.toNat / 8 < n) (hv : xs.getD (off.toNat / 8) 0#64 = v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 ((v >>> 32).truncate 32) :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w32 addrVar) :: rest) env regs kCont) Q raw :=
  hinv.load_arr32_hi (by rw [hAddr]; congr 1; exact ofNat_eq_of_toNat (by omega)) hi hv hCont

public theorem NetInv.load_arr64_ite' {addrVar : VarId} {off1 off2 v1 v2 : BitVec 64} {c : Bool}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + if c then off1 else off2)
    (hm1 : off1.toNat % 8 = 0) (hm2 : off2.toNat % 8 = 0) (hi : off1.toNat / 8 < n) (hj : off2.toNat / 8 < n)
    (hv1 : xs.getD (off1.toNat / 8) 0#64 = v1) (hv2 : xs.getD (off2.toNat / 8) 0#64 = v2)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 (if c then v1 else v2) :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w64 addrVar) :: rest) env regs kCont) Q raw :=
  hinv.load_arr64_ite (by
    rw [hAddr]; congr 1
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ofNat_eq_of_toNat (by omega)
    · simp only [↓reduceIte]; exact ofNat_eq_of_toNat (by omega)) hi hj hv1 hv2 hCont

public theorem NetInv.load_arr32_lo_ite' {addrVar : VarId} {off1 off2 v1 v2 : BitVec 64} {c : Bool}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + if c then off1 else off2)
    (hm1 : off1.toNat % 8 = 0) (hm2 : off2.toNat % 8 = 0) (hi : off1.toNat / 8 < n) (hj : off2.toNat / 8 < n)
    (hv1 : xs.getD (off1.toNat / 8) 0#64 = v1) (hv2 : xs.getD (off2.toNat / 8) 0#64 = v2)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 ((if c then v1 else v2).truncate 32) :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w32 addrVar) :: rest) env regs kCont) Q raw :=
  hinv.load_arr32_lo_ite (by
    rw [hAddr]; congr 1
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ofNat_eq_of_toNat (by omega)
    · simp only [↓reduceIte]; exact ofNat_eq_of_toNat (by omega)) hi hj hv1 hv2 hCont

public theorem NetInv.load_arr32_hi_ite' {addrVar : VarId} {off1 off2 v1 v2 : BitVec 64} {c : Bool}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + if c then off1 else off2)
    (hm1 : off1.toNat % 8 = 4) (hm2 : off2.toNat % 8 = 4) (hi : off1.toNat / 8 < n) (hj : off2.toNat / 8 < n)
    (hv1 : xs.getD (off1.toNat / 8) 0#64 = v1) (hv2 : xs.getD (off2.toNat / 8) 0#64 = v2)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w32 (((if c then v1 else v2) >>> 32).truncate 32) :: env) regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load .w32 addrVar) :: rest) env regs kCont) Q raw :=
  hinv.load_arr32_hi_ite (by
    rw [hAddr]; congr 1
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ofNat_eq_of_toNat (by omega)
    · simp only [↓reduceIte]; exact ofNat_eq_of_toNat (by omega)) hi hj hv1 hv2 hCont

public theorem NetInv.store_arr64' {addrVar valVar : VarId} {off v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + off)
    (hVal : envGet env valVar = .int .w64 v)
    (hmod : off.toNat % 8 = 0) (hi : off.toNat / 8 < n)
    (hCont : ∀ m', NetInv ab0 vBase totalLen baseOff n bsPre bsPost (xs.set (off.toNat / 8) v) sp m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store .w64 addrVar valVar) :: rest) env regs kCont) Q raw :=
  hinv.store_arr64 (by rw [hAddr]; congr 1; exact ofNat_eq_of_toNat (by omega)) hVal hi hCont

public theorem NetInv.store_arr64_0 {addrVar valVar : VarId} {v : BitVec 64}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff)
    (hVal : envGet env valVar = .int .w64 v) (hi : 0 < n)
    (hCont : ∀ m', NetInv ab0 vBase totalLen baseOff n bsPre bsPost (xs.set 0 v) sp m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store .w64 addrVar valVar) :: rest) env regs kCont) Q raw :=
  hinv.store_arr64 (by rw [hAddr]; simp) hVal hi hCont

public theorem NetInv.store_arr32_lo' {addrVar valVar : VarId} {off : BitVec 64} {v : BitVec 32}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + off)
    (hVal : envGet env valVar = .int .w32 v)
    (hmod : off.toNat % 8 = 0) (hi : off.toNat / 8 < n)
    (hCont : ∀ m', NetInv ab0 vBase totalLen baseOff n bsPre bsPost
        (xs.set (off.toNat / 8) (pack64 v (((xs.getD (off.toNat / 8) 0#64) >>> 32).truncate 32))) sp m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store .w32 addrVar valVar) :: rest) env regs kCont) Q raw :=
  hinv.store_arr32_lo (by rw [hAddr]; congr 1; exact ofNat_eq_of_toNat (by omega)) hVal hi hCont

public theorem NetInv.store_arr32_lo_0 {addrVar valVar : VarId} {v : BitVec 32}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff)
    (hVal : envGet env valVar = .int .w32 v) (hi : 0 < n)
    (hCont : ∀ m', NetInv ab0 vBase totalLen baseOff n bsPre bsPost
        (xs.set 0 (pack64 v (((xs.getD 0 0#64) >>> 32).truncate 32))) sp m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store .w32 addrVar valVar) :: rest) env regs kCont) Q raw :=
  hinv.store_arr32_lo (by rw [hAddr]; simp) hVal hi hCont

public theorem NetInv.store_arr32_hi' {addrVar valVar : VarId} {off : BitVec 64} {v : BitVec 32}
    (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hAddr : (envGet env addrVar).as64 = sliceBase vBase baseOff + off)
    (hVal : envGet env valVar = .int .w32 v)
    (hmod : off.toNat % 8 = 4) (hi : off.toNat / 8 < n)
    (hCont : ∀ m', NetInv ab0 vBase totalLen baseOff n bsPre bsPost
        (xs.set (off.toNat / 8) (pack64 ((xs.getD (off.toNat / 8) 0#64).truncate 32) v)) sp m' →
      BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs kCont) Q raw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store .w32 addrVar valVar) :: rest) env regs kCont) Q raw :=
  hinv.store_arr32_hi (by rw [hAddr]; congr 1; exact ofNat_eq_of_toNat (by omega)) hVal hi hCont

end NetOps

/-! ### BitVec & Branchless-Comparator Normalization for V5 `CorePureEval` -/

public theorem cmin64_comm (a b : BitVec 64) : cmin64 a b = cmin64 b a := by
  unfold cmin64
  by_cases h1 : pairLt64 b a = true
  · have h2 : pairLt64 a b = false := by
      rw [pairLt64_eq_false_iff]; exact u32PairLe_of_lt ((pairLt64_eq_true_iff b a).mp h1)
    simp [h1, h2]
  · have h1f : pairLt64 b a = false := Bool.eq_false_iff.mpr h1
    by_cases h2 : pairLt64 a b = true
    · simp [h1f, h2]
    · have h2f : pairLt64 a b = false := Bool.eq_false_iff.mpr h2
      have hba := (pairLt64_eq_false_iff a b).mp h2f
      have hab := (pairLt64_eq_false_iff b a).mp h1f
      have heq : unpack64 a = unpack64 b := u32PairLe_antisymm hab hba
      have h64 : a = b := by
        rw [← pack64_unpack64 a, ← pack64_unpack64 b]
        unfold unpack64 at heq; injection heq with hlo hhi; rw [hlo, hhi]
      simp [h64]

public theorem cmax64_comm (a b : BitVec 64) : cmax64 a b = cmax64 b a := by
  unfold cmax64
  by_cases h1 : pairLt64 b a = true
  · have h2 : pairLt64 a b = false := by
      rw [pairLt64_eq_false_iff]; exact u32PairLe_of_lt ((pairLt64_eq_true_iff b a).mp h1)
    simp [h1, h2]
  · have h1f : pairLt64 b a = false := Bool.eq_false_iff.mpr h1
    by_cases h2 : pairLt64 a b = true
    · simp [h1f, h2]
    · have h2f : pairLt64 a b = false := Bool.eq_false_iff.mpr h2
      have hba := (pairLt64_eq_false_iff a b).mp h2f
      have hab := (pairLt64_eq_false_iff b a).mp h1f
      have heq : unpack64 a = unpack64 b := u32PairLe_antisymm hab hba
      have h64 : a = b := by
        rw [← pack64_unpack64 a, ← pack64_unpack64 b]
        unfold unpack64 at heq; injection heq with hlo hhi; rw [hlo, hhi]
      simp [h64]

public theorem ule_eq_decide_32 (a b : BitVec 32) : a.ule b = decide (a.toNat ≤ b.toNat) := by
  rw [BitVec.ule_eq_decide]
public theorem ule_eq_decide_64 (a b : BitVec 64) : a.ule b = decide (a.toNat ≤ b.toNat) := by
  rw [BitVec.ule_eq_decide]

public theorem diamond_ule_ne {a b : BitVec 64} (hne : (!(a.truncate 32 == b.truncate 32)) = true) :
    (b.truncate 32).ule (a.truncate 32) = !pairLt64 a b := by
  simp only [Bool.not_eq_true'] at hne
  rw [ule_eq_decide_32]; unfold pairLt64; simp only [hne, Bool.false_eq_true, ↓reduceIte]
  by_cases h : (a.truncate 32).toNat < (b.truncate 32).toNat
  · have hge : ¬ (b.truncate 32).toNat ≤ (a.truncate 32).toNat := by omega
    simp only [h, hge, decide_true, decide_false]; rfl
  · have hge : (b.truncate 32).toNat ≤ (a.truncate 32).toNat := by omega
    simp only [h, hge, decide_true, decide_false]; rfl

public theorem diamond_ule_eq {a b : BitVec 64} (heq : (a.truncate 32 == b.truncate 32) = true) :
    ((b >>> 32).truncate 32).ule ((a >>> 32).truncate 32) = !pairLt64 a b := by
  rw [ule_eq_decide_32]; unfold pairLt64; simp only [heq, ↓reduceIte]
  by_cases h : ((a >>> 32).truncate 32).toNat < ((b >>> 32).truncate 32).toNat
  · have hge : ¬ ((b >>> 32).truncate 32).toNat ≤ ((a >>> 32).truncate 32).toNat := by omega
    simp only [h, hge, decide_true, decide_false]; rfl
  · have hge : ((b >>> 32).truncate 32).toNat ≤ ((a >>> 32).truncate 32).toNat := by omega
    simp only [h, hge, decide_true, decide_false]; rfl

public theorem diamond_ule_eq_of_not_ne {a b : BitVec 64}
    (h : ¬ ((!(a.truncate 32 == b.truncate 32)) = true)) :
    ((b >>> 32).truncate 32).ule ((a >>> 32).truncate 32) = !pairLt64 a b :=
  diamond_ule_eq (by cases hc : (a.truncate 32 == b.truncate 32) <;> simp [hc] at h ⊢)

public theorem sub_eq_zero_32 (a b : BitVec 32) : ((a - b) == 0#32) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have h1 : a - b ≠ 0#32 := by intro heq; apply h; bv_solve
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h1]

public theorem sub_eq_zero_64 (a b : BitVec 64) : ((a - b) == 0#64) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have h1 : a - b ≠ 0#64 := by intro heq; apply h; bv_solve
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h1]

public theorem ite_not_01_eq_0 (c : Bool) :
    (!(((if (!c) = true then (0#32 : BitVec 32) else 1#32) - 0#32) == 0#32)) = c := by
  cases c <;> decide

public theorem ite_01_eq_0 (c : Bool) :
    (!(((if c = true then (1#32 : BitVec 32) else 0#32) - 0#32) == 0#32)) = c := by
  cases c <;> decide

public theorem ite_not_01_beq_0 (c : Bool) :
    (!((if (!c) = true then (0#32 : BitVec 32) else 1#32) == 0#32)) = c := by
  cases c <;> decide

public theorem ite_01_beq_0 (c : Bool) :
    (!((if c = true then (1#32 : BitVec 32) else 0#32) == 0#32)) = c := by
  cases c <;> decide

public theorem branchless_pairLt64_ule (a b : BitVec 64) :
    (if (a.truncate 32 == b.truncate 32) = true then
      (if ((b >>> 32).truncate 32).ule ((a >>> 32).truncate 32) = true then (0#32 : BitVec 32) else 1#32)
    else
      (if (b.truncate 32).ule (a.truncate 32) = true then (0#32 : BitVec 32) else 1#32))
    = if pairLt64 a b then 1#32 else 0#32 := by
  rw [ule_eq_decide_32, ule_eq_decide_32]; unfold pairLt64
  by_cases heq : (a.truncate 32 == b.truncate 32) = true
  · simp only [heq, ↓reduceIte]
    by_cases hlt : ((a >>> 32).truncate 32).toNat < ((b >>> 32).truncate 32).toNat
    · have hle : ¬ ((b >>> 32).truncate 32).toNat ≤ ((a >>> 32).truncate 32).toNat := by omega
      simp only [hlt, hle, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    · have hle : ((b >>> 32).truncate 32).toNat ≤ ((a >>> 32).truncate 32).toNat := by omega
      simp only [hlt, hle, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [heq]
    by_cases hlt : (a.truncate 32).toNat < (b.truncate 32).toNat
    · have hle : ¬ (b.truncate 32).toNat ≤ (a.truncate 32).toNat := by omega
      simp only [hlt, hle, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    · have hle : (b.truncate 32).toNat ≤ (a.truncate 32).toNat := by omega
      simp only [hlt, hle, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]

public theorem branchless_pairLt64_ule64 (a b : BitVec 64) :
    (if (a.truncate 32 == b.truncate 32) = true then
      (if (b >>> 32).ule (a >>> 32) = true then (0#32 : BitVec 32) else 1#32)
    else
      (if (b.truncate 32).ule (a.truncate 32) = true then (0#32 : BitVec 32) else 1#32))
    = if pairLt64 a b then 1#32 else 0#32 := by
  have h1 : (a >>> 32).toNat = ((a >>> 32).truncate 32).toNat := by bv_solve
  have h2 : (b >>> 32).toNat = ((b >>> 32).truncate 32).toNat := by bv_solve
  have hu : (b >>> 32).ule (a >>> 32) = ((b >>> 32).truncate 32).ule ((a >>> 32).truncate 32) := by
    rw [ule_eq_decide_64, ule_eq_decide_32, h1, h2]
  rw [hu]; exact branchless_pairLt64_ule a b

public theorem branchless_pairLt64_ls32 (a b : BitVec 64) :
    (if (a.truncate 32 == b.truncate 32) = true then
      (if (!(((b >>> 32).truncate 32).ule ((a >>> 32).truncate 32) && !((a >>> 32).truncate 32 == (b >>> 32).truncate 32))) = true then (0#32 : BitVec 32) else 1#32)
    else
      (if (!((b.truncate 32).ule (a.truncate 32) && !(a.truncate 32 == b.truncate 32))) = true then (0#32 : BitVec 32) else 1#32))
    = if pairLt64 b a then 1#32 else 0#32 := by
  rw [ule_eq_decide_32, ule_eq_decide_32]; unfold pairLt64
  by_cases heq : a.truncate 32 = b.truncate 32
  · have hb1 : (a.truncate 32 == b.truncate 32) = true := beq_iff_eq.mpr heq
    have hb2 : (b.truncate 32 == a.truncate 32) = true := beq_iff_eq.mpr heq.symm
    simp only [hb1, hb2, ↓reduceIte]
    by_cases hlt : ((b >>> 32).truncate 32).toNat < ((a >>> 32).truncate 32).toNat
    · have hle : ((b >>> 32).truncate 32).toNat ≤ ((a >>> 32).truncate 32).toNat := by omega
      have hne : ((a >>> 32).truncate 32 == (b >>> 32).truncate 32) = false :=
        beq_false_of_ne (fun h => by have := congrArg BitVec.toNat h; omega)
      simp only [hlt, hle, hne, decide_true, Bool.not_false, Bool.and_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
    · by_cases heq2 : (a >>> 32).truncate 32 = (b >>> 32).truncate 32
      · have hbe : ((a >>> 32).truncate 32 == (b >>> 32).truncate 32) = true := beq_iff_eq.mpr heq2
        simp only [hlt, hbe, decide_false, Bool.not_true, Bool.and_false, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte]
      · have hgt : ¬ ((b >>> 32).truncate 32).toNat ≤ ((a >>> 32).truncate 32).toNat := by
          have hne : ((a >>> 32).truncate 32).toNat ≠ ((b >>> 32).truncate 32).toNat :=
            fun h => heq2 (BitVec.eq_of_toNat_eq h)
          omega
        simp only [hlt, hgt, decide_false, Bool.false_and, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte]
  · have hb1 : (a.truncate 32 == b.truncate 32) = false := beq_false_of_ne heq
    have hb2 : (b.truncate 32 == a.truncate 32) = false := beq_false_of_ne (Ne.symm heq)
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : (b.truncate 32).toNat < (a.truncate 32).toNat
    · have hle : (b.truncate 32).toNat ≤ (a.truncate 32).toNat := by omega
      simp only [hlt, hle, decide_true, Bool.not_false, Bool.and_self, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
    · have hgt : ¬ (b.truncate 32).toNat ≤ (a.truncate 32).toNat := by
        have hne : (a.truncate 32).toNat ≠ (b.truncate 32).toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      simp only [hlt, hgt, decide_false, Bool.false_and, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte]

public theorem ite_pairLt64_cmin (a b : BitVec 64) : (if pairLt64 b a = true then b else a) = cmin64 a b := by
  unfold cmin64; cases pairLt64 b a <;> rfl
public theorem ite_pairLt64_cmax (a b : BitVec 64) : (if pairLt64 b a = true then a else b) = cmax64 a b := by
  unfold cmax64; cases pairLt64 b a <;> rfl
public theorem ite_pairLt64_cmin' (a b : BitVec 64) : (if pairLt64 a b = true then a else b) = cmin64 a b := cmin64_comm b a
public theorem ite_pairLt64_cmax' (a b : BitVec 64) : (if pairLt64 a b = true then b else a) = cmax64 a b := cmax64_comm b a
public theorem ite_add_64 (c : Bool) (a b d : BitVec 64) : (if c then a else b) + d = if c then a + d else b + d := by cases c <;> rfl
public theorem ite_add_left_64 (c : Bool) (d a b : BitVec 64) : (if c then d + a else d + b) = d + (if c then a else b) := by cases c <;> rfl
public theorem ite_add_0_l (c : Bool) (d b : BitVec 64) : (if c then d else d + b) = d + (if c then 0#64 else b) := by cases c <;> simp
public theorem ite_add_0_r (c : Bool) (d a : BitVec 64) : (if c then d + a else d) = d + (if c then a else 0#64) := by cases c <;> simp
public theorem or_zero_left_64 (x : BitVec 64) : (0#64 : BitVec 64) ||| x = x := by bv_solve
public theorem truncate_zeroExtend_32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by bv_solve
public theorem pack64_lo_hi_inv (x : BitVec 64) :
    (x.truncate 32).zeroExtend 64 ||| (((x >>> 32).truncate 32).zeroExtend 64 <<< 32) = x := pack64_unpack64 x
public theorem pack64_eq_or_shl (lo hi : BitVec 32) : lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 32) = pack64 lo hi := rfl
public theorem pack64_ite_lo_hi (c : Bool) (a b : BitVec 64) :
    pack64 ((if c then a else b).truncate 32) (((if c then a else b) >>> 32).truncate 32) = if c then a else b := pack64_unpack64 _
public theorem pack64_ite_split (c : Bool) (a b : BitVec 64) :
    pack64 (if c then a.truncate 32 else b.truncate 32)
      (if c then (a >>> 32).truncate 32 else (b >>> 32).truncate 32) = if c then a else b := by
  cases c <;> exact pack64_unpack64 _
public theorem truncate_ite_pack64_r (c : Bool) (a b : BitVec 64) (hi : BitVec 32) :
    (if c then a else pack64 (b.truncate 32) hi).truncate 32 = (if c then a else b).truncate 32 := by
  cases c <;> simp [pack64_truncate]
public theorem truncate_ite_pack64_l (c : Bool) (a b : BitVec 64) (hi : BitVec 32) :
    (if c then pack64 (a.truncate 32) hi else b).truncate 32 = (if c then a else b).truncate 32 := by
  cases c <;> simp [pack64_truncate]
public theorem ule_shr32_64 (a b : BitVec 64) :
    (b >>> 32).ule (a >>> 32) = ((b >>> 32).truncate 32).ule ((a >>> 32).truncate 32) := by
  have h1 : (a >>> 32).toNat = ((a >>> 32).truncate 32).toNat := by bv_solve
  have h2 : (b >>> 32).toNat = ((b >>> 32).truncate 32).toNat := by bv_solve
  rw [ule_eq_decide_64, ule_eq_decide_32, h1, h2]
public theorem beq_shr32_64 (a b : BitVec 64) :
    ((a >>> 32) == (b >>> 32)) = ((a >>> 32).truncate 32 == (b >>> 32).truncate 32) := by
  have h1 : (a >>> 32).toNat = ((a >>> 32).truncate 32).toNat := by bv_solve
  have h2 : (b >>> 32).toNat = ((b >>> 32).truncate 32).toNat := by bv_solve
  by_cases h : a >>> 32 = b >>> 32
  · rw [h]; simp
  · have hne : (a >>> 32).truncate 32 ≠ (b >>> 32).truncate 32 := by
      intro heq; apply h; apply BitVec.eq_of_toNat_eq; rw [h1, h2, heq]
    simp [beq_false_of_ne h, beq_false_of_ne hne]
public theorem beq_zext32_64 (a b : BitVec 32) : (a.zeroExtend 64 == b.zeroExtend 64) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.zeroExtend 64 ≠ b.zeroExtend 64 := by
      intro heq; apply h; have := congrArg (fun x => x.truncate 32) heq; simpa [truncate_zeroExtend_32] using this
    simp [beq_false_of_ne h, beq_false_of_ne hne]
public theorem ule_zext32_64 (a b : BitVec 32) : (a.zeroExtend 64).ule (b.zeroExtend 64) = a.ule b := by
  rw [ule_eq_decide_64, ule_eq_decide_32]
  have h1 : (a.zeroExtend 64).toNat = a.toNat := by bv_solve
  have h2 : (b.zeroExtend 64).toNat = b.toNat := by bv_solve
  rw [h1, h2]

/-! ### V5 Network Stepping Tactics & `sort9_ok` / `sort13_ok` -/

public theorem replicate_64_eq : List.replicate 64 (none : Option (BitVec 32)) =
    [none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
     none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
     none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
     none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none] := rfl

public theorem diamond_ule_ne_bne {a b : BitVec 64} (hne : (a.truncate 32 != b.truncate 32) = true) :
    (b.truncate 32).ule (a.truncate 32) = !pairLt64 a b := by
  have h : (!(a.truncate 32 == b.truncate 32)) = true := by simpa [bne] using hne
  exact diamond_ule_ne h

public theorem diamond_ule_eq_of_not_bne {a b : BitVec 64}
    (h : ¬ ((a.truncate 32 != b.truncate 32) = true)) :
    ((b >>> 32).truncate 32).ule ((a >>> 32).truncate 32) = !pairLt64 a b := by
  apply diamond_ule_eq_of_not_ne
  intro h1; exact h (by simpa [bne] using h1)

public theorem bne_01_not (c : Bool) :
    ((if (!c) = true then (0#32 : BitVec 32) else 1#32) != 0#32) = c := by
  cases c <;> decide

public theorem bne_01 (c : Bool) :
    ((if c = true then (1#32 : BitVec 32) else 0#32) != 0#32) = c := by
  cases c <;> decide

public theorem bne_01_zext (c : Bool) :
    ((((if (!c) = true then (0#32 : BitVec 32) else 1#32).zeroExtend 64).truncate 32) != 0#32) = c := by
  cases c <;> decide

public theorem bne_01_zext' (c : Bool) :
    ((((if c = true then (1#32 : BitVec 32) else 0#32).zeroExtend 64).truncate 32) != 0#32) = c := by
  cases c <;> decide

public theorem branchless_pairLt64_ule_bne (a b : BitVec 64) :
    (if (a.truncate 32 != b.truncate 32) = true then
      (if (b.truncate 32).ule (a.truncate 32) = true then (0#32 : BitVec 32) else 1#32)
    else
      (if ((b >>> 32).truncate 32).ule ((a >>> 32).truncate 32) = true then (0#32 : BitVec 32) else 1#32))
    = if pairLt64 a b then 1#32 else 0#32 := by
  have h := branchless_pairLt64_ule a b
  by_cases heq : (a.truncate 32 == b.truncate 32) = true
  · have hne : (a.truncate 32 != b.truncate 32) = false := by simp [bne, heq]
    simp only [heq, ↓reduceIte] at h; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact h
  · have hne : (a.truncate 32 != b.truncate 32) = true := by simp [bne, Bool.eq_false_iff.mpr heq]
    simp only [heq] at h; simp only [hne, ↓reduceIte]; exact h

public theorem branchless_pairLt64_ls_ult (a b : BitVec 64) :
    (if (a.truncate 32 == b.truncate 32) = true then
      (if ((a >>> 32).truncate 32).ule ((b >>> 32).truncate 32) = true then (0#32 : BitVec 32) else 1#32)
    else
      (if (a.truncate 32).ule (b.truncate 32) = true then (0#32 : BitVec 32) else 1#32))
    = if pairLt64 b a then 1#32 else 0#32 := by
  have h := branchless_pairLt64_ule b a
  by_cases heq : a.truncate 32 = b.truncate 32
  · have h1 : (a.truncate 32 == b.truncate 32) = true := beq_iff_eq.mpr heq
    have h2 : (b.truncate 32 == a.truncate 32) = true := beq_iff_eq.mpr heq.symm
    simp only [h2, ↓reduceIte] at h; simp only [h1, ↓reduceIte]; exact h
  · have h1 : (a.truncate 32 == b.truncate 32) = false := beq_false_of_ne heq
    have h2 : (b.truncate 32 == a.truncate 32) = false := beq_false_of_ne (Ne.symm heq)
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; simp only [h1, Bool.false_eq_true, ↓reduceIte]; exact h

public theorem not_not_bool (b : Bool) : (!(!b)) = b := Bool.not_not b

public theorem ite_not_cond {α : Type} (c : Bool) (a b : α) :
    (if (!c) = true then a else b) = if c = true then b else a := by
  cases c <;> rfl

public theorem ule_eq_not_ult_32 (a b : BitVec 32) : (!a.ult b) = b.ule a := by
  rw [BitVec.ult_eq_decide, BitVec.ule_eq_decide]
  by_cases h : a.toNat < b.toNat
  · have : ¬ b.toNat ≤ a.toNat := by omega
    simp [h, this]
  · have : b.toNat ≤ a.toNat := by omega
    simp [h, this]

public theorem add_0_1_32 : (0#32 : BitVec 32) + 1#32 = 1#32 := rfl

public theorem beq_01_0 (c : Bool) : ((if c = true then (1#32 : BitVec 32) else 0#32) == 0#32) = !c := by
  cases c <;> decide

public theorem beq_01_not_0 (c : Bool) : ((if (!c) = true then (0#32 : BitVec 32) else 1#32) == 0#32) = !c := by
  cases c <;> decide

public theorem bvInsertBits_32_32_zext (lo hi : BitVec 32) :
    bvInsertBits 32 32 (lo.zeroExtend 64) (hi.zeroExtend 64) = pack64 lo hi := by
  unfold bvInsertBits pack64; bv_solve

public theorem bvInsertBits_32_32_zext_x (x : BitVec 64) :
    bvInsertBits 32 32 ((x.truncate 32).zeroExtend 64) (((x >>> 32).truncate 32).zeroExtend 64) = x := by
  rw [bvInsertBits_32_32_zext, pack64_unpack64]

public section

scoped macro "net_simp_core" : tactic =>
  `(tactic| simp +zetaDelta only [
      or_zero_left_64, BitVec.add_zero, BitVec.zero_add, add_0_1_32,
      ite_add_64, ite_add_left_64, ite_add_0_l, ite_add_0_r,
      BitVec.add_assoc,
      bvInsertBits_32_32_zext, bvInsertBits_32_32_zext_x,
      pack64_lo_hi_inv, pack64_eq_or_shl, pack64_unpack64, pack64_truncate, pack64_hi32,
      pack64_ite_lo_hi, pack64_ite_split, truncate_zeroExtend_32,
      truncate_ite_pack64_r, truncate_ite_pack64_l,
      not_not_bool, sub_eq_zero_32, sub_eq_zero_64,
      ite_not_01_eq_0, ite_01_eq_0, ite_not_01_beq_0, ite_01_beq_0,
      bne_01_not, bne_01, bne_01_zext, bne_01_zext', beq_01_0, beq_01_not_0,
      ule_shr32_64, beq_shr32_64, beq_zext32_64, ule_zext32_64, ule_eq_not_ult_32,
      branchless_pairLt64_ule, branchless_pairLt64_ule64, branchless_pairLt64_ule_bne,
      branchless_pairLt64_ls32, branchless_pairLt64_ls_ult,
      ite_pairLt64_cmin, ite_pairLt64_cmax, ite_pairLt64_cmin', ite_pairLt64_cmax',
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      BitVec.reduceAdd, BitVec.reduceZeroExtend, BitVec.reduceOfInt, bitVec_ofInt_nat,
      BitVec.reduceToNat, Nat.reduceDiv, Nat.reduceMod])

scoped macro "net_simp_at" h:ident : tactic =>
  `(tactic| simp +zetaDelta only [
      or_zero_left_64, BitVec.add_zero, BitVec.zero_add, add_0_1_32,
      ite_add_64, ite_add_left_64, ite_add_0_l, ite_add_0_r,
      BitVec.add_assoc,
      bvInsertBits_32_32_zext, bvInsertBits_32_32_zext_x,
      pack64_lo_hi_inv, pack64_eq_or_shl, pack64_unpack64, pack64_truncate, pack64_hi32,
      pack64_ite_lo_hi, pack64_ite_split, truncate_zeroExtend_32,
      truncate_ite_pack64_r, truncate_ite_pack64_l,
      not_not_bool, sub_eq_zero_32, sub_eq_zero_64,
      ite_not_01_eq_0, ite_01_eq_0, ite_not_01_beq_0, ite_01_beq_0,
      bne_01_not, bne_01, bne_01_zext, bne_01_zext', beq_01_0, beq_01_not_0,
      ule_shr32_64, beq_shr32_64, beq_zext32_64, ule_zext32_64, ule_eq_not_ult_32,
      branchless_pairLt64_ule, branchless_pairLt64_ule64, branchless_pairLt64_ule_bne,
      branchless_pairLt64_ls32, branchless_pairLt64_ls_ult,
      ite_pairLt64_cmin, ite_pairLt64_cmax, ite_pairLt64_cmin', ite_pairLt64_cmax',
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      BitVec.reduceAdd, BitVec.reduceZeroExtend, BitVec.reduceOfInt, bitVec_ofInt_nat,
      BitVec.reduceToNat, Nat.reduceDiv, Nat.reduceMod] at $h:ident)

scoped macro "net_simp_conv" : conv =>
  `(conv| try simp +zetaDelta only [
      or_zero_left_64, BitVec.add_zero, BitVec.zero_add, add_0_1_32,
      ite_add_64, ite_add_left_64, ite_add_0_l, ite_add_0_r,
      BitVec.add_assoc,
      bvInsertBits_32_32_zext, bvInsertBits_32_32_zext_x,
      pack64_lo_hi_inv, pack64_eq_or_shl, pack64_unpack64, pack64_truncate, pack64_hi32,
      pack64_ite_lo_hi, pack64_ite_split, truncate_zeroExtend_32,
      truncate_ite_pack64_r, truncate_ite_pack64_l,
      not_not_bool, sub_eq_zero_32, sub_eq_zero_64,
      ite_not_01_eq_0, ite_01_eq_0, ite_not_01_beq_0, ite_01_beq_0,
      bne_01_not, bne_01, bne_01_zext, bne_01_zext', beq_01_0, beq_01_not_0,
      ule_shr32_64, beq_shr32_64, beq_zext32_64, ule_zext32_64, ule_eq_not_ult_32,
      branchless_pairLt64_ule, branchless_pairLt64_ule64, branchless_pairLt64_ule_bne,
      branchless_pairLt64_ls32, branchless_pairLt64_ls_ult,
      ite_pairLt64_cmin, ite_pairLt64_cmax, ite_pairLt64_cmin', ite_pairLt64_cmax',
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      BitVec.reduceAdd, BitVec.reduceZeroExtend, BitVec.reduceOfInt, bitVec_ofInt_nat,
      BitVec.reduceToNat, Nat.reduceDiv, Nat.reduceMod])

scoped macro "net_eval_getD" : tactic =>
  `(tactic| (simp only [BitVec.reduceToNat, Nat.reduceDiv, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]; all_goals rfl))

scoped macro "net_eval_sp" : tactic =>
  `(tactic| (simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, getD_set_self, getD_set_ne, List.length_set, List.length_replicate,
    Nat.reduceLT, Nat.reduceEqDiff, ne_eq, not_false_eq_true, bitVec_ofInt_nat,
    BitVec.reduceToNat, Nat.reduceDiv, Nat.reduceAdd]; all_goals rfl))

meta def isHiOff (e : Lean.Expr) : Lean.MetaM Bool := do
  match ← Lean.Meta.getBitVecValue? e with
  | some ⟨_, v⟩ => return v.toNat % 8 == 4
  | none => return false

/-- Inspect `envGet env idx` from a concrete `List Val` expression `env`. -/
meta def getEnvExpr? (envExpr : Lean.Expr) (idx : Nat) : Option Lean.Expr := Id.run do
  let mut cur := envExpr.consumeMData
  let mut k := idx
  while k > 0 do
    if cur.getAppFn.constName? == some ``List.cons && cur.getAppArgs.size == 3 then
      cur := cur.getAppArgs[2]!.consumeMData
      k := k - 1
    else
      return none
  if cur.getAppFn.constName? == some ``List.cons && cur.getAppArgs.size == 3 then
    return some cur.getAppArgs[1]!.consumeMData
  else
    return none

meta def evalNatLit? (e : Lean.Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.getAppArgs[1]!.consumeMData with
      | .lit (.natVal n) => some n
      | _ => none
    else none

/-- Helper: inspect head load/store of `BufFuncMReaches` goal and classify its address. -/
meta def inspectNetMemOp (g : Lean.MVarId) : Lean.MetaM (Option (Bool × Bool × Lean.Expr × Bool × Bool × Bool × Bool)) :=
  g.withContext do
    let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
    let ty' ← Lean.Meta.whnfR ty
    let args := ty'.getAppArgs
    if ty'.getAppFn.constName? != some ``ProofLib.Core.V5.BufFuncMReachesAux || args.size < 5 then
      return none
    let prog := args[3]!.consumeMData
    if prog.getAppFn.constName? != some ``ProofLib.Core.V5.evalPromotedOps || prog.getAppArgs.size < 8 then
      return none
    let ops := prog.getAppArgs[4]!.consumeMData
    let env := prog.getAppArgs[5]!.consumeMData
    if ops.getAppFn.constName? != some ``List.cons || ops.getAppArgs.size != 3 then
      return none
    let hd := ops.getAppArgs[1]!.consumeMData
    if hd.getAppFn.constName? != some ``ProofLib.Core.V5.PromotedOp.orig || hd.getAppArgs.size != 1 then
      return none
    let op := hd.getAppArgs[0]!.consumeMData
    let info? ← match op.getAppFn.constName? with
      | some ``ProofLib.V4.Op.load =>
        let w := op.getAppArgs[0]!.consumeMData
        let some idx := evalNatLit? op.getAppArgs[1]! | pure none
        let some valE := getEnvExpr? env idx | pure none
        pure (some (true, w.constName? == some ``ProofLib.V4.MemW.w64, valE))
      | some ``ProofLib.V4.Op.store =>
        let w := op.getAppArgs[0]!.consumeMData
        let some idx := evalNatLit? op.getAppArgs[1]! | pure none
        let some valE := getEnvExpr? env idx | pure none
        pure (some (false, w.constName? == some ``ProofLib.V4.MemW.w64, valE))
      | _ => pure none
    let some (isLoad, is64, rawAddrVal) := info? | return none
    let rawAddr :=
      if rawAddrVal.getAppFn.constName? == some ``ProofLib.V4.Val.int && rawAddrVal.getAppArgs.size == 2 then
        rawAddrVal.getAppArgs[1]!.consumeMData
      else rawAddrVal
    let mut addr := rawAddr
    for _ in [:4] do
      if addr.getAppFn.constName? == some ``HOr.hOr && addr.getAppArgs.size == 6 then
        if (← Lean.Meta.getBitVecValue? addr.getAppArgs[4]!).isSome then
          addr := addr.getAppArgs[5]!.consumeMData
      else if addr.getAppFn.constName? == some ``HAdd.hAdd && addr.getAppArgs.size == 6 then
        let a := addr.getAppArgs[4]!.consumeMData
        let b := addr.getAppArgs[5]!.consumeMData
        if let some ⟨_, v⟩ ← Lean.Meta.getBitVecValue? b then
          if v.toNat == 0 then addr := a
    let (isArr, hasOff, isIte, isHi) ←
      if addr.getAppFn.constName? == some ``sliceBase then
        pure (true, false, false, false)
      else if addr.getAppFn.constName? == some ``HAdd.hAdd && addr.getAppArgs.size == 6 then
        let base := addr.getAppArgs[4]!.consumeMData
        let off := addr.getAppArgs[5]!.consumeMData
        if base.getAppFn.constName? == some ``sliceBase then
          if off.getAppFn.constName? == some ``ite && off.getAppArgs.size == 5 then
            let o1 := off.getAppArgs[3]!.consumeMData
            pure (true, true, true, ← isHiOff o1)
          else
            pure (true, true, false, ← isHiOff off)
        else if base.getAppFn.constName? == some ``HAdd.hAdd && base.getAppArgs.size == 6 &&
            base.getAppArgs[4]!.consumeMData.getAppFn.constName? == some ``sliceBase then
          let o1 := base.getAppArgs[5]!.consumeMData
          let o2 := off
          let isHi ←
            match ← Lean.Meta.getBitVecValue? o1, ← Lean.Meta.getBitVecValue? o2 with
            | some ⟨_, v1⟩, some ⟨_, v2⟩ => pure ((v1.toNat + v2.toNat) % 8 == 4)
            | _, _ => isHiOff o2
          pure (true, true, o1.getAppFn.constName? == some ``ite, isHi)
        else if base.getAppFn.constName? == some ``ite && base.getAppArgs.size == 5 then
          let tBr := base.getAppArgs[3]!.consumeMData
          let isHi ←
            if tBr.getAppFn.constName? == some ``HAdd.hAdd && tBr.getAppArgs.size == 6 then
              match ← Lean.Meta.getBitVecValue? tBr.getAppArgs[5]!.consumeMData, ← Lean.Meta.getBitVecValue? off with
              | some ⟨_, v1⟩, some ⟨_, v2⟩ => pure ((v1.toNat + v2.toNat) % 8 == 4)
              | _, _ => isHiOff off
            else isHiOff off
          pure (true, true, true, isHi)
        else
          pure (false, true, false, false)
      else if addr.getAppFn.constName? == some ``ite && addr.getAppArgs.size == 5 then
        let tBr := addr.getAppArgs[3]!.consumeMData
        let isHi ←
          if tBr.getAppFn.constName? == some ``HAdd.hAdd && tBr.getAppArgs.size == 6 then
            isHiOff tBr.getAppArgs[5]!.consumeMData
          else pure false
        pure (true, true, true, isHi)
      else
        pure (false, false, false, false)
    return some (isLoad, is64, rawAddrVal, isArr, hasOff, isIte, isHi)

scoped macro "net_addr_rfl" : tactic =>
  `(tactic| (dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.as64]; try net_simp_core; all_goals rfl))

scoped macro "net_val_rfl" : tactic =>
  `(tactic| (dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try net_simp_core; all_goals rfl))

meta def dispatchNetMemOp (hinv : Lean.TSyntax `ident)
    (isLoad is64 isArr hasOff isIte isHi : Bool) : Lean.Elab.Tactic.TacticM Unit := do
  if isLoad then
    if !isArr then
      if is64 then
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          first
          | refine ($hinv).load_sp64_val' (by net_addr_rfl) (by decide) (by decide) (by net_eval_sp) (by net_eval_sp) ?_
          | refine ($hinv).load_sp64' (by net_addr_rfl) (by decide) (by decide) (by net_eval_sp) (by net_eval_sp) ?_))
      else
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          refine ($hinv).load_sp32' (by net_addr_rfl) (by decide) (by decide) (by net_eval_sp) ?_))
    else if !hasOff then
      if is64 then
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          refine ($hinv).load_arr64_0 (by net_addr_rfl) (by decide) (by net_eval_getD) ?_))
      else
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          refine ($hinv).load_arr32_lo_0 (by net_addr_rfl) (by decide) (by net_eval_getD) ?_))
    else if isIte then
      if is64 then
        Lean.Elab.Tactic.evalTactic (← `(tactic| apply ($hinv).load_arr64_ite'))
      else if isHi then
        Lean.Elab.Tactic.evalTactic (← `(tactic| apply ($hinv).load_arr32_hi_ite'))
      else
        Lean.Elab.Tactic.evalTactic (← `(tactic| apply ($hinv).load_arr32_lo_ite'))
      let gs ← Lean.Elab.Tactic.getGoals
      match gs with
      | g1 :: g2 :: g3 :: g4 :: g5 :: g6 :: g7 :: g8 :: rest =>
        let runOn (g : Lean.MVarId) (t : Lean.Elab.Tactic.TacticM Unit) : Lean.Elab.Tactic.TacticM Unit := do
          Lean.Elab.Tactic.setGoals [g]
          t
          let rem ← Lean.Elab.Tactic.getGoals
          unless rem.isEmpty do
            let tys ← rem.mapM fun m => m.withContext do
              let ty ← Lean.instantiateMVars (← m.getType)
              return toString (← Lean.Meta.ppExpr ty)
            throwError "dispatchNetMemOp(isIte): subgoal not closed: {tys}"
        runOn g1 (Lean.Elab.Tactic.withoutRecover <| Lean.Elab.Tactic.evalTactic (← `(tactic| net_addr_rfl)))
        for g in [g2, g3, g4, g5] do
          runOn g (Lean.Elab.Tactic.withoutRecover <| Lean.Elab.Tactic.evalTactic (← `(tactic| decide)))
        for g in [g6, g7] do
          runOn g (Lean.Elab.Tactic.withoutRecover <| Lean.Elab.Tactic.evalTactic (← `(tactic| net_eval_getD)))
        let remRest ← rest.filterM fun g => return !(← g.isAssigned)
        Lean.Elab.Tactic.setGoals (g8 :: remRest)
      | _ => throwError "dispatchNetMemOp(isIte): unexpected subgoal count {gs.length}"
    else
      if is64 then
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          refine ($hinv).load_arr64' (by net_addr_rfl) (by decide) (by decide) (by net_eval_getD) ?_))
      else if isHi then
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          refine ($hinv).load_arr32_hi' (by net_addr_rfl) (by decide) (by decide) (by net_eval_getD) ?_))
      else
        Lean.Elab.Tactic.evalTactic (← `(tactic|
          refine ($hinv).load_arr32_lo' (by net_addr_rfl) (by decide) (by decide) (by net_eval_getD) ?_))
  else
    -- store
    if !isArr then
      if is64 then
        Lean.Elab.Tactic.evalTactic (← `(tactic| (
          refine ($hinv).store_sp64' (by net_addr_rfl) (by net_val_rfl) (by decide) (by decide) ?_
          clear $hinv; intro _m' $hinv)))
      else
        Lean.Elab.Tactic.evalTactic (← `(tactic| (
          refine ($hinv).store_sp32' (by net_addr_rfl) (by net_val_rfl) (by decide) (by decide) ?_
          clear $hinv; intro _m' $hinv)))
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        try simp only [List.set, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          bitVec_ofInt_nat, BitVec.reduceToNat, Nat.reduceDiv, Nat.reduceAdd,
          bvInsertBits_32_32_zext, bvInsertBits_32_32_zext_x,
          pack64_lo_hi_inv, pack64_eq_or_shl,
          pack64_unpack64, pack64_truncate, pack64_hi32, pack64_ite_lo_hi, pack64_ite_split,
          sub_eq_zero_32, sub_eq_zero_64,
          ite_not_01_eq_0, ite_01_eq_0, ite_not_01_beq_0, ite_01_beq_0,
          bne_01_not, bne_01, bne_01_zext, bne_01_zext', beq_01_0, beq_01_not_0,
          branchless_pairLt64_ule, branchless_pairLt64_ule64, branchless_pairLt64_ule_bne,
          branchless_pairLt64_ls32, branchless_pairLt64_ls_ult,
          ite_pairLt64_cmin, ite_pairLt64_cmax, ite_pairLt64_cmin', ite_pairLt64_cmax'] at $hinv:ident))
    else
      if !hasOff then
        if is64 then
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine ($hinv).store_arr64_0 (by net_addr_rfl) (by net_val_rfl) (by decide) ?_
            clear $hinv; intro _m' $hinv)))
        else
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine ($hinv).store_arr32_lo_0 (by net_addr_rfl) (by net_val_rfl) (by decide) ?_
            clear $hinv; intro _m' $hinv)))
      else
        if is64 then
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine ($hinv).store_arr64' (by net_addr_rfl) (by net_val_rfl) (by decide) (by decide) ?_
            clear $hinv; intro _m' $hinv)))
        else if isHi then
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine ($hinv).store_arr32_hi' (by net_addr_rfl) (by net_val_rfl) (by decide) (by decide) ?_
            clear $hinv; intro _m' $hinv)))
        else
          Lean.Elab.Tactic.evalTactic (← `(tactic| (
            refine ($hinv).store_arr32_lo' (by net_addr_rfl) (by net_val_rfl) (by decide) (by decide) ?_
            clear $hinv; intro _m' $hinv)))
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        try simp only [List.set, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          bitVec_ofInt_nat, BitVec.reduceToNat, Nat.reduceDiv, Nat.reduceAdd,
          bvInsertBits_32_32_zext, bvInsertBits_32_32_zext_x,
          pack64_lo_hi_inv, pack64_eq_or_shl,
          pack64_unpack64, pack64_truncate, pack64_hi32, pack64_ite_lo_hi, pack64_ite_split,
          sub_eq_zero_32, sub_eq_zero_64,
          ite_not_01_eq_0, ite_01_eq_0, ite_not_01_beq_0, ite_01_beq_0,
          bne_01_not, bne_01, bne_01_zext, bne_01_zext', beq_01_0, beq_01_not_0,
          branchless_pairLt64_ule, branchless_pairLt64_ule64, branchless_pairLt64_ule_bne,
          branchless_pairLt64_ls32, branchless_pairLt64_ls_ult,
          ite_pairLt64_cmin, ite_pairLt64_cmax, ite_pairLt64_cmin', ite_pairLt64_cmax'] at $hinv:ident))

public theorem applyNet64_nil (xs : List (BitVec 64)) : applyNet64 [] xs = xs := rfl
public theorem applyNet64_cons (i j : Nat) (gs : List (Nat × Nat)) (xs : List (BitVec 64)) :
    applyNet64 ((i, j) :: gs) xs = applyNet64 gs (cswapList64 xs i j) := rfl

private meta partial def collectLeafGatesAux (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr × Bool :=
  let e := e.consumeMData
  match e with
  | .app (.app (.const nm _) a) b =>
    if nm == ``cmin64 || nm == ``cmax64 then
      let (acc1, h1) := collectLeafGatesAux a acc
      let (acc2, h2) := collectLeafGatesAux b acc1
      if !h1 && !h2 && !e.hasLooseBVars then
        (if acc2.contains e then acc2 else acc2.push e, true)
      else (acc2, true)
    else
      let (acc1, h1) := collectLeafGatesAux a acc
      let (acc2, h2) := collectLeafGatesAux b acc1
      (acc2, h1 || h2)
  | .app f a =>
    let (acc1, h1) := collectLeafGatesAux f acc
    let (acc2, h2) := collectLeafGatesAux a acc1
    (acc2, h1 || h2)
  | .lam _ t b _ =>
    let (acc1, h1) := collectLeafGatesAux t acc
    let (acc2, h2) := collectLeafGatesAux b acc1
    (acc2, h1 || h2)
  | .forallE _ t b _ =>
    let (acc1, h1) := collectLeafGatesAux t acc
    let (acc2, h2) := collectLeafGatesAux b acc1
    (acc2, h1 || h2)
  | .letE _ t v b _ =>
    let (acc1, h1) := collectLeafGatesAux t acc
    let (acc2, h2) := collectLeafGatesAux v acc1
    let (acc3, h3) := collectLeafGatesAux b acc2
    (acc3, h1 || h2 || h3)
  | .proj _ _ s => collectLeafGatesAux s acc
  | _ => (acc, false)

meta def collectLeafGates (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
  (collectLeafGatesAux e acc).1

scoped elab "net_abstract_gates " hinv:ident hcs?:(ident)? : tactic => do
  let mut g ← Lean.Elab.Tactic.getMainGoal
  let hinvNm := hinv.getId
  let hcsNm? := hcs?.map (·.getId)
  for _ in [:20] do
    let info ← g.withContext do
      let lctx ← Lean.getLCtx
      let some dInv := lctx.findFromUserName? hinvNm | return (#[], #[])
      let mut acc := collectLeafGates (← Lean.instantiateMVars dInv.type) #[]
      if let some nm := hcsNm? then
        if let some dCs := lctx.findFromUserName? nm then
          acc := collectLeafGates (← Lean.instantiateMVars dCs.type) acc
      acc := collectLeafGates (← Lean.instantiateMVars (← g.getType)) acc
      let mut existing : Array (Bool × Lean.Expr × Lean.Expr × Lean.FVarId) := #[]
      for decl in lctx do
        if decl.isImplementationDetail then continue
        let ty := (← Lean.instantiateMVars decl.type).consumeMData
        if ty.getAppFn.constName? == some ``Eq && ty.getAppArgs.size == 3 then
          let lhs := ty.getAppArgs[1]!.consumeMData
          if lhs.getAppArgs.size == 2 then
            if lhs.getAppFn.constName? == some ``cmin64 then
              existing := existing.push (true, lhs.getAppArgs[0]!.consumeMData, lhs.getAppArgs[1]!.consumeMData, decl.fvarId)
            else if lhs.getAppFn.constName? == some ``cmax64 then
              existing := existing.push (false, lhs.getAppArgs[0]!.consumeMData, lhs.getAppArgs[1]!.consumeMData, decl.fvarId)
      return (acc, existing)
    let (elems, existing) := info
    if elems.isEmpty then break
    let mut rewroteAny := false
    for elem in elems do
      let isMin := elem.getAppFn.constName? == some ``cmin64
      let a := elem.getAppArgs[0]!.consumeMData
      let b := elem.getAppArgs[1]!.consumeMData
      let mut found? : Option (Bool × Lean.FVarId) := none
      for (m, u, v, fv) in existing do
        if m == isMin then
          if a == u && b == v then found? := some (false, fv); break
          else if a == v && b == u then found? := some (true, fv); break
      let (g', pf) ← match found? with
        | some (swap, fv) =>
          let pf ← g.withContext do
            if !swap then pure (Lean.mkFVar fv)
            else
              let commName := if isMin then ``cmin64_comm else ``cmax64_comm
              Lean.Meta.mkEqTrans (← Lean.Meta.mkAppM commName #[a, b]) (Lean.mkFVar fv)
          pure (g, pf)
        | none =>
          -- Introduce fresh `(x : BitVec 64)` and `(hx : elem = x)` without `generalizeHyp`
          -- (avoids `Decidable` instance ill-typed errors inside `ite`).
          let (g1, fv) ← g.withContext do
            let bv64 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64)
            let xNm ← Lean.mkFreshUserName `g
            let hNm ← Lean.mkFreshUserName `hg
            let exTy ← Lean.Meta.withLocalDeclD xNm bv64 fun x => do
              let eqTy ← Lean.Meta.mkEq elem x
              Lean.Meta.mkAppM ``Exists #[← Lean.Meta.mkLambdaFVars #[x] eqTy]
            let rflPf ← Lean.Meta.mkEqRefl elem
            let exPf ← Lean.Meta.mkAppOptM ``Exists.intro #[some bv64, none, some elem, some rflPf]
            let gAssert ← g.assert `_ex exTy exPf
            let (exFv, g2) ← gAssert.intro1P
            let subgoals ← g2.cases exFv #[{ varNames := [xNm, hNm] }]
            let some sg := subgoals[0]? | Lean.throwError "net_abstract_gates: cases failed"
            let hFv := sg.fields[1]!.fvarId!
            return (sg.mvarId, hFv)
          pure (g1, Lean.mkFVar fv)
      let g'' ← g'.withContext do
        let mut curG := g'
        let gTy ← Lean.instantiateMVars (← curG.getType)
        let headNm := gTy.getAppFn.constName?
        let gArgs := gTy.getAppArgs
        if headNm == some ``ProofLib.Core.V5.BufReaches && gArgs.size >= 9 then
          let vs := gArgs[6]!
          if (vs.find? (· == elem)).isSome then
            let thms ← ({} : Lean.Meta.SimpTheorems).add (.other `netRw) #[] pf
            let ctx ← Lean.Meta.Simp.mkContext (simpTheorems := #[thms])
            let (res, _) ← Lean.Meta.simp vs ctx
            if let some eqPf := res.proof? then
              let fnPrefix := Lean.mkAppN gTy.getAppFn (gArgs.extract 0 6)
              let mut eqTy ← Lean.Meta.mkCongrArg fnPrefix eqPf
              for j in [7 : gArgs.size] do
                eqTy ← Lean.Meta.mkCongrFun eqTy gArgs[j]!
              curG ← curG.replaceTargetEq (Lean.mkAppN gTy.getAppFn (gArgs.set! 6 res.expr)) eqTy
        else if headNm == some ``ProofLib.Core.V5.BufReachesAux && gArgs.size >= 10 then
          let vs := gArgs[7]!
          if (vs.find? (· == elem)).isSome then
            let thms ← ({} : Lean.Meta.SimpTheorems).add (.other `netRw) #[] pf
            let ctx ← Lean.Meta.Simp.mkContext (simpTheorems := #[thms])
            let (res, _) ← Lean.Meta.simp vs ctx
            if let some eqPf := res.proof? then
              let fnPrefix := Lean.mkAppN gTy.getAppFn (gArgs.extract 0 7)
              let mut eqTy ← Lean.Meta.mkCongrArg fnPrefix eqPf
              for j in [8 : gArgs.size] do
                eqTy ← Lean.Meta.mkCongrFun eqTy gArgs[j]!
              curG ← curG.replaceTargetEq (Lean.mkAppN gTy.getAppFn (gArgs.set! 7 res.expr)) eqTy
        else if (headNm == some ``ProofLib.Core.V5.BufFuncMReaches && gArgs.size >= 3) ||
                (headNm == some ``ProofLib.Core.V5.BufFuncMReachesAux && gArgs.size >= 5) then
          let progIdx := if headNm == some ``ProofLib.Core.V5.BufFuncMReaches then 1 else 3
          let prog := gArgs[progIdx]!.consumeMData
          if prog.getAppFn.constName? == some ``ProofLib.Core.V5.evalPromotedOps && prog.getAppArgs.size >= 8 then
            let pArgs := prog.getAppArgs
            let envE := pArgs[5]!
            if (envE.find? (· == elem)).isSome then
              let thms ← ({} : Lean.Meta.SimpTheorems).add (.other `netRw) #[] pf
              let ctx ← Lean.Meta.Simp.mkContext (simpTheorems := #[thms])
              let (res, _) ← Lean.Meta.simp envE ctx
              if let some eqEnv := res.proof? then
                let pPrefix := Lean.mkAppN prog.getAppFn (pArgs.extract 0 5)
                let mut eqProg ← Lean.Meta.mkCongrArg pPrefix eqEnv
                for j in [6 : pArgs.size] do
                  eqProg ← Lean.Meta.mkCongrFun eqProg pArgs[j]!
                let gPrefix := Lean.mkAppN gTy.getAppFn (gArgs.extract 0 progIdx)
                let mut eqTy ← Lean.Meta.mkCongrArg gPrefix eqProg
                for j in [progIdx + 1 : gArgs.size] do
                  eqTy ← Lean.Meta.mkCongrFun eqTy gArgs[j]!
                let progNew := Lean.mkAppN prog.getAppFn (pArgs.set! 5 res.expr)
                curG ← curG.replaceTargetEq (Lean.mkAppN gTy.getAppFn (gArgs.set! progIdx progNew)) eqTy
        else if (gTy.find? (· == elem)).isSome then
          curG ←
            try
              Lean.Meta.withReducible do
                let res ← curG.rewrite gTy pf
                curG.replaceTargetEq res.eNew res.eqProof
            catch _ => pure curG
        for nm in ([hinvNm] ++ hcsNm?.toList) do
          curG ← curG.withContext do
            let lctx ← Lean.getLCtx
            let some d := lctx.findFromUserName? nm | return curG
            let dTy ← Lean.instantiateMVars d.type
            if (dTy.find? (· == elem)).isSome then
              try
                Lean.Meta.withReducible do
                  let res ← curG.rewrite dTy pf
                  pure (← curG.replaceLocalDecl d.fvarId res.eNew res.eqProof).mvarId
              catch _ =>
                let thms ← ({} : Lean.Meta.SimpTheorems).add (.other `netRw) #[] pf
                let ctx ← Lean.Meta.Simp.mkContext (simpTheorems := #[thms])
                let (some (_, gNew), _) ← Lean.Meta.simpLocalDecl curG d.fvarId ctx | pure curG
                pure gNew
            else
              pure curG
        return curG
      if g'' != g' then
        rewroteAny := true
      g := g''
    if !rewroteAny then
      break
    Lean.Elab.Tactic.replaceMainGoal [g]
    Lean.Elab.Tactic.evalTactic (← `(tactic| (
      try simp only [pack64_unpack64, pack64_lo_hi_inv, bvInsertBits_32_32_zext, bvInsertBits_32_32_zext_x,
        branchless_pairLt64_ule, branchless_pairLt64_ule64, branchless_pairLt64_ule_bne,
        branchless_pairLt64_ls32, branchless_pairLt64_ls_ult,
        bne_01_not, bne_01, bne_01_zext, bne_01_zext', beq_01_0, beq_01_not_0,
        ite_pairLt64_cmin, ite_pairLt64_cmax, ite_pairLt64_cmin', ite_pairLt64_cmax'] at $hinv:ident
      try (conv => arg 7; simp only [pack64_unpack64, pack64_lo_hi_inv, bvInsertBits_32_32_zext, bvInsertBits_32_32_zext_x,
        branchless_pairLt64_ule, branchless_pairLt64_ule64, branchless_pairLt64_ule_bne,
        branchless_pairLt64_ls32, branchless_pairLt64_ls_ult,
        bne_01_not, bne_01, bne_01_zext, bne_01_zext', beq_01_0, beq_01_not_0,
        ite_pairLt64_cmin, ite_pairLt64_cmax, ite_pairLt64_cmin', ite_pairLt64_cmax'])
      try (conv => arg 8; simp only [pack64_unpack64, pack64_lo_hi_inv, bvInsertBits_32_32_zext, bvInsertBits_32_32_zext_x,
        branchless_pairLt64_ule, branchless_pairLt64_ule64, branchless_pairLt64_ule_bne,
        branchless_pairLt64_ls32, branchless_pairLt64_ls_ult,
        bne_01_not, bne_01, bne_01_zext, bne_01_zext', beq_01_0, beq_01_not_0,
        ite_pairLt64_cmin, ite_pairLt64_cmax, ite_pairLt64_cmin', ite_pairLt64_cmax']))))
    g ← Lean.Elab.Tactic.getMainGoal
  Lean.Elab.Tactic.replaceMainGoal [g]

/-- Step one `.load` / `.store` in `BufFuncMReaches` against `hinv : NetInv ...` with direct head dispatch.
    If the initial dispatch fails on a raw/un-normalized address expression, normalize `env` once and retry. -/
scoped elab "net_step1 " hinv:ident : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (isLoad, is64, _rawAddrVal, isArr, hasOff, isIte, isHi) ← inspectNetMemOp g
    | Lean.throwError "net_step1: not a load/store op"
  try
    dispatchNetMemOp hinv isLoad is64 isArr hasOff isIte isHi
  catch _ =>
    Lean.Elab.Tactic.evalTactic (← `(tactic| (
      try (conv => arg 2; arg 5; net_simp_conv)
      try (conv => arg 3; arg 5; net_simp_conv)
      try net_simp_at $hinv)))
    let g2 ← Lean.Elab.Tactic.getMainGoal
    let some (isLoad2, is642, rawAddr2, isArr2, hasOff2, isIte2, isHi2) ← inspectNetMemOp g2
      | Lean.throwError "net_step1: not a load/store op after simp"
    try
      dispatchNetMemOp hinv isLoad2 is642 isArr2 hasOff2 isIte2 isHi2
    catch e =>
      Lean.throwError m!"net_step1 failed (isLoad={isLoad2}, is64={is642}, isArr={isArr2}, hasOff={hasOff2}, isIte={isIte2}, isHi={isHi2}) addr={rawAddr2}: {e.toMessageData}"

/-- Step pure ops with `buf_pure`, normalizing ONLY the newly pushed `env[0]`
    after `select` / `insertBits` / `bin .or .w64` and immediately abstracting any leaf `cmin64`/`cmax64`. -/
scoped elab "net_pure_step " hinv:ident : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let shouldSimp ← g.withContext do
    let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
    let ty' ← Lean.Meta.whnfR ty
    let args := ty'.getAppArgs
    if ty'.getAppFn.constName? != some ``ProofLib.Core.V5.BufFuncMReachesAux || args.size < 5 then
      return false
    let prog := args[3]!.consumeMData
    if prog.getAppFn.constName? != some ``ProofLib.Core.V5.evalPromotedOps || prog.getAppArgs.size < 8 then
      return false
    let ops := prog.getAppArgs[4]!.consumeMData
    if ops.getAppFn.constName? != some ``List.cons || ops.getAppArgs.size != 3 then
      return false
    let hd := ops.getAppArgs[1]!.consumeMData
    if hd.getAppFn.constName? != some ``ProofLib.Core.V5.PromotedOp.orig || hd.getAppArgs.size != 1 then
      return false
    let op := hd.getAppArgs[0]!.consumeMData
    if op.getAppFn.constName? != some ``ProofLib.V4.Op.pure || op.getAppArgs.size < 1 then
      return false
    let pop := op.getAppArgs[0]!.consumeMData
    let pnm := pop.getAppFn.constName?
    if pnm == some ``ProofLib.V4.CorePureOp.select || pnm == some ``ProofLib.V4.CorePureOp.insertBits then
      return true
    if pnm == some ``ProofLib.V4.CorePureOp.bin && pop.getAppArgs.size >= 2 then
      return pop.getAppArgs[0]!.consumeMData.constName? == some ``ProofLib.V4.BinOp.or
    return false
  Lean.Elab.Tactic.evalTactic (← `(tactic| buf_pure))
  if shouldSimp then
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let isAux ← g0.withContext do
      let ty := (← Lean.instantiateMVars (← g0.getType)).consumeMData
      return ty.getAppFn.constName? == some ``ProofLib.Core.V5.BufFuncMReachesAux
    if isAux then
      Lean.Elab.Tactic.evalTactic (← `(tactic| try (conv => arg 3; arg 5; arg 1; net_simp_conv)))
    else
      Lean.Elab.Tactic.evalTactic (← `(tactic| try (conv => arg 2; arg 5; arg 1; net_simp_conv)))
    let g1 ← Lean.Elab.Tactic.getMainGoal
    let hasGate ← g1.withContext do
      let ty := (← Lean.instantiateMVars (← g1.getType)).consumeMData
      let ty' ← Lean.Meta.whnfR ty
      let args := ty'.getAppArgs
      if ty'.getAppFn.constName? != some ``ProofLib.Core.V5.BufFuncMReachesAux || args.size < 5 then
        return false
      let prog := args[3]!.consumeMData
      if prog.getAppFn.constName? != some ``ProofLib.Core.V5.evalPromotedOps || prog.getAppArgs.size < 8 then
        return false
      let env := prog.getAppArgs[5]!.consumeMData
      if env.getAppFn.constName? == some ``List.cons && env.getAppArgs.size == 3 then
        return !(collectLeafGates env.getAppArgs[1]! #[]).isEmpty
      return false
    if hasGate then
      Lean.Elab.Tactic.evalTactic (← `(tactic| net_abstract_gates $hinv))

private meta partial def replaceBoolVal (e : Lean.Expr) (flFv : Lean.Expr) : Option Lean.Expr :=
  let e := e.consumeMData
  if e.getAppFn.constName? == some ``List.cons && e.getAppArgs.size == 3 then
    let hd := e.getAppArgs[1]!.consumeMData
    let tl := e.getAppArgs[2]!.consumeMData
    if hd.getAppFn.constName? == some ``ProofLib.V4.Val.bool then
      some (Lean.mkAppN e.getAppFn #[e.getAppArgs[0]!, Lean.mkApp (Lean.mkConst ``ProofLib.V4.Val.bool) flFv, tl])
    else
      match replaceBoolVal tl flFv with
      | some tl' => some (Lean.mkAppN e.getAppFn #[e.getAppArgs[0]!, hd, tl'])
      | none => none
  else none

/-- Merge a `condBr` diamond on `(!(a.truncate 32 == b.truncate 32))` or `(a.truncate 32 != b.truncate 32)`
    into a single `BufReaches` continuation parameterized by `fl' : Bool` with `hcs : fl' = !pairLt64 a b`. -/
scoped elab "net_suffices_diamond " hname:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
  if ty.getAppFn.constName? != some ``ite || ty.getAppArgs.size != 5 then
    Lean.throwError m!"net_suffices_diamond: expected ite, got:\n{ty}"
  let cond := ty.getAppArgs[1]!.consumeMData
  let condArgs := cond.getAppArgs
  if cond.getAppFn.constName? != some ``Eq || condArgs.size != 3 then
    Lean.throwError m!"net_suffices_diamond: expected Eq cond, got:\n{cond}"
  let lhsE := condArgs[1]!.consumeMData
  let (aTrunc, bTrunc) ←
    if lhsE.getAppFn.constName? == some ``bne && lhsE.getAppArgs.size >= 4 then
      pure (lhsE.getAppArgs[lhsE.getAppArgs.size - 2]!.consumeMData,
            lhsE.getAppArgs[lhsE.getAppArgs.size - 1]!.consumeMData)
    else if lhsE.getAppFn.constName? == some ``not && lhsE.getAppArgs.size == 1 then
      let inner := lhsE.getAppArgs[0]!.consumeMData
      if inner.getAppFn.constName? == some ``BEq.beq && inner.getAppArgs.size >= 4 then
        pure (inner.getAppArgs[inner.getAppArgs.size - 2]!.consumeMData,
              inner.getAppArgs[inner.getAppArgs.size - 1]!.consumeMData)
      else
        Lean.throwError m!"net_suffices_diamond: expected !(a == b), got:\n{lhsE}"
    else
      Lean.throwError m!"net_suffices_diamond: expected bne or !(a == b), got:\n{lhsE}"
  let aExpr := aTrunc.getAppArgs.back!
  let bExpr := bTrunc.getAppArgs.back!
  let kt := ty.getAppArgs[3]!.consumeMData
  let kt' ← Lean.Meta.whnfR kt
  let ktArgs := kt'.getAppArgs
  -- BufReachesAux raw pfn symAddr ab tls Stop b vs rs m
  if kt'.getAppFn.constName? != some ``ProofLib.Core.V5.BufReachesAux || ktArgs.size < 10 then
    Lean.throwError m!"net_suffices_diamond: expected BufReaches in true branch, got:\n{kt}"
  let vsExpr := ktArgs[7]!.consumeMData
  let rhsFlag ← Lean.Meta.mkAppM ``not #[← Lean.Meta.mkAppM ``pairLt64 #[aExpr, bExpr]]
  let boolTy := Lean.mkConst ``Bool
  let mergeTy ← Lean.Meta.withLocalDeclD `fl' boolTy fun flFv => do
    let some vsNew := replaceBoolVal vsExpr flFv
      | Lean.throwError m!"net_suffices_diamond: no Val.bool in target args:\n{vsExpr}"
    let hcsTy ← Lean.Meta.mkEq flFv rhsFlag
    let bodyTy := Lean.mkAppN kt'.getAppFn (ktArgs.set! 7 vsNew)
    Lean.Meta.mkForallFVars #[flFv] (Lean.mkForall `_ Lean.BinderInfo.default hcsTy bodyTy)
  let mvarMerge ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar mergeTy
  let g1 ← g.assert hname.getId mergeTy mvarMerge
  let (_, g1') ← g1.intro1P
  Lean.Elab.Tactic.replaceMainGoal [g1', mvarMerge.mvarId!]

scoped elab "net_close_applyNet " netName:ident : tactic => do
  let mut g ← Lean.Elab.Tactic.getMainGoal
  let gateMap : Array (Bool × Lean.Expr × Lean.Expr × Lean.FVarId) ← g.withContext do
    let lctx ← Lean.getLCtx
    let mut arr := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty := (← Lean.instantiateMVars decl.type).consumeMData
      if ty.getAppFn.constName? == some ``Eq && ty.getAppArgs.size == 3 then
        let lhs := ty.getAppArgs[1]!.consumeMData
        if lhs.getAppArgs.size == 2 then
          if lhs.getAppFn.constName? == some ``cmin64 then
            arr := arr.push (true, lhs.getAppArgs[0]!.consumeMData, lhs.getAppArgs[1]!.consumeMData, decl.fvarId)
          else if lhs.getAppFn.constName? == some ``cmax64 then
            arr := arr.push (false, lhs.getAppArgs[0]!.consumeMData, lhs.getAppArgs[1]!.consumeMData, decl.fvarId)
    return arr
  Lean.Elab.Tactic.evalTactic (← `(tactic| (unfold $netName; try dsimp (config := { zeta := true }) only)))
  for _ in [:60] do
    g ← Lean.Elab.Tactic.getMainGoal
    let step? ← g.withContext do
      let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
      if ty.getAppFn.constName? != some ``Eq || ty.getAppArgs.size != 3 then return none
      let rhs := ty.getAppArgs[2]!.consumeMData
      if rhs.getAppFn.constName? != some ``applyNet64 || rhs.getAppArgs.size != 2 then return none
      let gs := rhs.getAppArgs[0]!.consumeMData
      if gs.getAppFn.constName? == some ``List.cons then return some true
      return some false
    match step? with
    | none => break
    | some false =>
      Lean.Elab.Tactic.evalTactic (← `(tactic| rw [applyNet64_nil]))
      break
    | some true =>
      Lean.Elab.Tactic.evalTactic (← `(tactic| (
        rw [applyNet64_cons]
        simp only [cswapList64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.set])))
      for _ in [:4] do
        g ← Lean.Elab.Tactic.getMainGoal
        let rwAction? ← g.withContext do
          let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
          let rhs := ty.getAppArgs[2]!.consumeMData
          let leaves := collectLeafGates rhs #[]
          for leaf in leaves do
            let isMin := leaf.getAppFn.constName? == some ``cmin64
            let a := leaf.getAppArgs[0]!.consumeMData
            let b := leaf.getAppArgs[1]!.consumeMData
            for (m, u, v, fv) in gateMap do
              if m == isMin then
                if a == u && b == v then
                  return some (false, isMin, a, b, fv)
                else if a == v && b == u then
                  return some (true, isMin, a, b, fv)
          return none
        match rwAction? with
        | none => break
        | some (swap, isMin, a, b, fv) =>
          g ← Lean.Elab.Tactic.getMainGoal
          let g' ← g.withContext do
            Lean.Meta.withReducible do
              let pf ←
                if !swap then pure (Lean.mkFVar fv)
                else
                  let commName := if isMin then ``cmin64_comm else ``cmax64_comm
                  Lean.Meta.mkEqTrans (← Lean.Meta.mkAppM commName #[a, b]) (Lean.mkFVar fv)
              let res ← g.rewrite (← g.getType) pf
              g.replaceTargetEq res.eNew res.eqProof
          Lean.Elab.Tactic.replaceMainGoal [g']
  Lean.Elab.Tactic.evalTactic (← `(tactic| try rfl))

scoped macro "net_step_diamond" hinv:ident hcs:ident : tactic =>
  `(tactic| (
    try rw [$hcs:ident]
    buf_enter
    repeat (first | net_pure_step $hinv | net_step1 $hinv)
    try net_simp_core
    try net_simp_at $hinv
    net_suffices_diamond hmerge_
    · split
      · rename_i hne_; first | refine hmerge_ _ (diamond_ule_ne hne_) | refine hmerge_ _ (diamond_ule_ne_bne hne_)
      · rename_i heq_
        buf_enter
        repeat (first | net_pure_step $hinv | net_step1 $hinv)
        try net_simp_core
        first | refine hmerge_ _ (diamond_ule_eq_of_not_ne heq_) | refine hmerge_ _ (diamond_ule_eq_of_not_bne heq_)
    try clear $hcs:ident
    intro _fl_ $hcs
    net_abstract_gates $hinv $hcs))

scoped macro "net_step_straight_hcs" hinv:ident hcs:ident : tactic =>
  `(tactic| (
    try rw [$hcs:ident]
    buf_enter
    repeat (first | net_pure_step $hinv | net_step1 $hinv)
    try (conv => arg 7; net_simp_conv)
    try (conv => arg 8; net_simp_conv)
    try net_simp_at $hinv
    net_abstract_gates $hinv))

scoped macro "net_step_straight" hinv:ident : tactic =>
  `(tactic| (
    buf_enter
    repeat (first | net_pure_step $hinv | net_step1 $hinv)
    try (conv => arg 7; net_simp_conv)
    try (conv => arg 8; net_simp_conv)
    try net_simp_at $hinv
    net_abstract_gates $hinv))

end

@[expose] public def spB2 (midPtr vBase mid totalLen : BitVec 64) : List (Option (BitVec 32)) :=
  [none, none,
   some (midPtr.truncate 32), some ((midPtr >>> 32).truncate 32),
   some (vBase.truncate 32), some ((vBase >>> 32).truncate 32),
   some (mid.truncate 32), some ((mid >>> 32).truncate 32),
   some (totalLen.truncate 32), some ((totalLen >>> 32).truncate 32),
   none, none, none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none, none, none,
   none, none, none, none]

@[expose] public def SpB2Ok (sp : List (Option (BitVec 32))) (midPtr vBase mid totBv : BitVec 64) : Prop :=
  sp.getD 2 none = some (midPtr.truncate 32) ∧ sp.getD 3 none = some ((midPtr >>> 32).truncate 32) ∧
  sp.getD 4 none = some (vBase.truncate 32) ∧ sp.getD 5 none = some ((vBase >>> 32).truncate 32) ∧
  sp.getD 6 none = some (mid.truncate 32) ∧ sp.getD 7 none = some ((mid >>> 32).truncate 32) ∧
  sp.getD 8 none = some (totBv.truncate 32) ∧ sp.getD 9 none = some ((totBv >>> 32).truncate 32)

public theorem NetInv.reset_spB2 {ab0 vBase : BitVec 64} {totalLen baseOff n : Nat}
    {bsPre bsPost : List (BitVec 8)} {xs : List (BitVec 64)} {sp : List (Option (BitVec 32))}
    {midPtr mid totBv : BitVec 64} {m : BufMem}
    (h : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m)
    (hok : SpB2Ok sp midPtr vBase mid totBv) :
    NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs (spB2 midPtr vBase mid totBv) m := by
  rcases h with ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, hRange, hxsLen, hspLen, hsp, hxs, hpre, hpost⟩
  rcases hok with ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨scr, bs, rfl, hscrLen, hbsLen, h8len, hRange, hxsLen, rfl, ?_, hxs, hpre, hpost⟩
  intro k hk v hv
  match k with
  | 2 => simp only [spB2, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.some.injEq] at hv; subst hv; exact hsp 2 (by omega) _ h2
  | 3 => simp only [spB2, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.some.injEq] at hv; subst hv; exact hsp 3 (by omega) _ h3
  | 4 => simp only [spB2, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.some.injEq] at hv; subst hv; exact hsp 4 (by omega) _ h4
  | 5 => simp only [spB2, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.some.injEq] at hv; subst hv; exact hsp 5 (by omega) _ h5
  | 6 => simp only [spB2, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.some.injEq] at hv; subst hv; exact hsp 6 (by omega) _ h6
  | 7 => simp only [spB2, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.some.injEq] at hv; subst hv; exact hsp 7 (by omega) _ h7
  | 8 => simp only [spB2, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.some.injEq] at hv; subst hv; exact hsp 8 (by omega) _ h8
  | 9 => simp only [spB2, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Option.some.injEq] at hv; subst hv; exact hsp 9 (by omega) _ h9
  | 0 | 1 => simp [spB2] at hv
  | k' + 10 =>
    have hnone : (spB2 midPtr vBase mid totBv).getD (k' + 10) none = none := by
      have : k' < 54 := by omega
      have hdrop : (spB2 midPtr vBase mid totBv).drop 10 = List.replicate 54 none := by rfl
      rw [List.getD_eq_getElem?_getD]
      have hge : (spB2 midPtr vBase mid totBv)[k' + 10]? = ((spB2 midPtr vBase mid totBv).drop 10)[k']? := by
        rw [List.getElem?_drop]; congr 1; omega
      rw [hge, hdrop, List.getElem?_replicate]; simp [this]
    rw [hnone] at hv; cases hv

/-! ## Section 5: `insertion_sort_shift_left` (`blk 49, 53..68` → `blk 50`) -/

@[expose] public def InsSiftInv (orig xs : List (BitVec 64)) (i j : Nat) (key : BitVec 64) : Prop :=
  xs.length = orig.length ∧ j ≤ i ∧ i < xs.length ∧
  List.Perm (xs.set j key) orig ∧
  (∀ a b, a < b → b ≤ i → a ≠ j → b ≠ j →
    u32PairLe (unpack64 (xs.getD a 0#64)) (unpack64 (xs.getD b 0#64))) ∧
  (∀ b, j < b → b ≤ i → u32PairLe (unpack64 key) (unpack64 (xs.getD b 0#64)))

public theorem u32PairLt_of_lo_lt {a b : BitVec 64} (h : (a.truncate 32).toNat < (b.truncate 32).toNat) :
    u32PairLt (unpack64 a) (unpack64 b) := Or.inl h

public theorem u32PairLt_of_lo_eq_hi_lt {a b : BitVec 64} (heq : a.truncate 32 = b.truncate 32)
    (h : ((a >>> 32).truncate 32).toNat < ((b >>> 32).truncate 32).toNat) :
    u32PairLt (unpack64 a) (unpack64 b) := Or.inr ⟨by simp [unpack64, heq], h⟩

public theorem u32PairLe_of_lo_lt {a b : BitVec 64} (h : (a.truncate 32).toNat < (b.truncate 32).toNat) :
    u32PairLe (unpack64 a) (unpack64 b) := Or.inl h

public theorem u32PairLe_of_lo_eq_hi_le {a b : BitVec 64} (heq : a.truncate 32 = b.truncate 32)
    (h : ((a >>> 32).truncate 32).toNat ≤ ((b >>> 32).truncate 32).toNat) :
    u32PairLe (unpack64 a) (unpack64 b) := Or.inr ⟨by simp [unpack64, heq], h⟩

public theorem getD_eq_getElem_of_lt {xs : List (BitVec 64)} {k : Nat} (hk : k < xs.length) :
    xs.getD k 0#64 = xs[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

public theorem pairwise_take_iff {xs : List (BitVec 64)} {m : Nat} (hm : m ≤ xs.length) :
    List.Pairwise u32PairLe ((xs.take m).map unpack64) ↔
      ∀ a b, a < b → b < m → u32PairLe (unpack64 (xs.getD a 0#64)) (unpack64 (xs.getD b 0#64)) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h a b hab hb
    have h1 : a < ((xs.take m).map unpack64).length := by simp; omega
    have h2 : b < ((xs.take m).map unpack64).length := by simp; omega
    have := h a b h1 h2 hab
    rw [getD_eq_getElem_of_lt (by omega), getD_eq_getElem_of_lt (by omega)]
    simpa [List.getElem_map, List.getElem_take] using this
  · intro h a b ha hb hab
    simp only [List.length_map, List.length_take, Nat.min_eq_left hm] at ha hb
    have := h a b hab hb
    rw [getD_eq_getElem_of_lt (by omega), getD_eq_getElem_of_lt (by omega)] at this
    simpa [List.getElem_map, List.getElem_take] using this

public theorem pairwise_take_succ_of_le {xs : List (BitVec 64)} {i : Nat}
    (hpos : 1 ≤ i) (hi : i < xs.length)
    (hsort : List.Pairwise u32PairLe ((xs.take i).map unpack64))
    (hle : u32PairLe (unpack64 (xs.getD (i - 1) 0#64)) (unpack64 (xs.getD i 0#64))) :
    List.Pairwise u32PairLe ((xs.take (i + 1)).map unpack64) := by
  rw [pairwise_take_iff (by omega)] at hsort ⊢
  intro a b hab hb
  by_cases hbi : b < i
  · exact hsort a b hab hbi
  · have hbeq : b = i := by omega
    subst b
    by_cases ha : a = i - 1
    · subst a; exact hle
    · exact u32PairLe_trans (hsort a (i - 1) (by omega) (by omega)) hle

public theorem insSiftInv_init {orig xs : List (BitVec 64)} {i : Nat}
    (hlen : xs.length = orig.length) (hperm : List.Perm xs orig) (hpos : 1 ≤ i) (hi : i < xs.length)
    (hsort : List.Pairwise u32PairLe ((xs.take i).map unpack64))
    (hlt : u32PairLt (unpack64 (xs.getD i 0#64)) (unpack64 (xs.getD (i - 1) 0#64))) :
    InsSiftInv orig (xs.set i (xs.getD (i - 1) 0#64)) i (i - 1) (xs.getD i 0#64) := by
  rw [pairwise_take_iff (by omega)] at hsort
  refine ⟨by simp [hlen], by omega, by simp; omega, ?_, ?_, ?_⟩
  · rw [getD_eq_getElem_of_lt (by omega), getD_eq_getElem_of_lt hi]
    exact (list_perm_swap xs i (i - 1) hi (by omega)).trans hperm
  · intro a b hab hb ha hb'
    rw [getD_set_ne xs i a _ _ (by omega)]
    by_cases hbi : b = i
    · subst b
      rw [getD_set_self xs i _ _ hi]
      exact hsort a (i - 1) (by omega) (by omega)
    · rw [getD_set_ne xs i b _ _ hbi]
      exact hsort a b hab (by omega)
  · intro b hjb hb
    have hbeq : b = i := by omega
    subst b
    rw [getD_set_self xs i _ _ hi]
    exact u32PairLe_of_lt hlt

public theorem insSiftInv_step {orig xs : List (BitVec 64)} {i j : Nat} {key : BitVec 64}
    (hs : InsSiftInv orig xs i j key) (hj : 1 ≤ j)
    (hlt : u32PairLt (unpack64 key) (unpack64 (xs.getD (j - 1) 0#64))) :
    InsSiftInv orig (xs.set j (xs.getD (j - 1) 0#64)) i (j - 1) key := by
  rcases hs with ⟨hlen, hji, hi, hperm, hord, hkey⟩
  refine ⟨by simp [hlen], by omega, by simp; omega, ?_, ?_, ?_⟩
  · have hsw : ((xs.set j key).set j (xs.getD (j - 1) 0#64)).set (j - 1) key =
        (xs.set j (xs.getD (j - 1) 0#64)).set (j - 1) key := by
      simp [List.set_set]
    rw [← hsw]
    have hjlt : j < (xs.set j key).length := by simp; omega
    have hjm1 : j - 1 < (xs.set j key).length := by simp; omega
    have h1 : (xs.set j key)[j - 1] = xs.getD (j - 1) 0#64 := by
      rw [List.getElem_set_ne (by omega), getD_eq_getElem_of_lt (by omega)]
    have h2 : (xs.set j key)[j] = key := by simp [List.getElem_set_self]
    have hswap := list_perm_swap (xs.set j key) j (j - 1) hjlt hjm1
    rw [h1, h2] at hswap
    exact hswap.trans hperm
  · intro a b hab hb ha hb'
    by_cases haj : a = j
    · subst a
      rw [getD_set_self xs j _ _ (by omega), getD_set_ne xs j b _ _ (by omega)]
      exact hord (j - 1) b (by omega) hb (by omega) (by omega)
    · rw [getD_set_ne xs j a _ _ haj]
      by_cases hbj : b = j
      · subst b
        rw [getD_set_self xs j _ _ (by omega)]
        exact hord a (j - 1) (by omega) (by omega) (by omega) (by omega)
      · rw [getD_set_ne xs j b _ _ hbj]
        exact hord a b hab hb (by omega) (by omega)
  · intro b hjb hb
    by_cases hbj : b = j
    · subst b; rw [getD_set_self xs j _ _ (by omega)]; exact u32PairLe_of_lt hlt
    · rw [getD_set_ne xs j b _ _ hbj]; exact hkey b (by omega) hb

public theorem insSiftInv_finish {orig xs : List (BitVec 64)} {i j : Nat} {key : BitVec 64}
    (hs : InsSiftInv orig xs i j key)
    (hle : j = 0 ∨ u32PairLe (unpack64 (xs.getD (j - 1) 0#64)) (unpack64 key)) :
    (xs.set j key).length = orig.length ∧ List.Perm (xs.set j key) orig ∧
      List.Pairwise u32PairLe (((xs.set j key).take (i + 1)).map unpack64) := by
  rcases hs with ⟨hlen, hji, hi, hperm, hord, hkey⟩
  refine ⟨by simp [hlen], hperm, ?_⟩
  rw [pairwise_take_iff (by simp; omega)]
  intro a b hab hb
  by_cases haj : a = j
  · subst a; rw [getD_set_self xs j _ _ (by omega), getD_set_ne xs j b _ _ (by omega)]; exact hkey b (by omega) (by omega)
  · rw [getD_set_ne xs j a _ _ haj]
    by_cases hbj : b = j
    · subst b; rw [getD_set_self xs j _ _ (by omega)]
      rcases hle with rfl | hle'
      · omega
      · by_cases ha : a = j - 1
        · subst a; exact hle'
        · exact u32PairLe_trans (hord a (j - 1) (by omega) (by omega) (by omega) (by omega)) hle'
    · rw [getD_set_ne xs j b _ _ hbj]; exact hord a b hab (by omega) (by omega) (by omega)

public theorem bv_addr_off_add (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add a b).symm

public theorem bv_addr_sub8 (base : BitVec 64) {k : Nat} (hk : 1 ≤ k) :
    (base + BitVec.ofNat 64 (8 * k)) + 18446744073709551608#64 = base + BitVec.ofNat 64 (8 * (k - 1)) := by
  have h1 : BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (8 * (k - 1)) + 8#64 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  rw [BitVec.add_assoc, h1, BitVec.add_assoc]; simp

public theorem bv_addr_sub4 (base : BitVec 64) {k : Nat} (hk : 1 ≤ k) :
    (base + BitVec.ofNat 64 (8 * k)) + 18446744073709551612#64 = base + BitVec.ofNat 64 (8 * (k - 1) + 4) := by
  have h1 : BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (8 * (k - 1) + 4) + 4#64 := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  rw [BitVec.add_assoc, h1, BitVec.add_assoc]; simp

public theorem bv_addr_sub16 (base : BitVec 64) {k : Nat} (hk : 2 ≤ k) :
    (base + BitVec.ofNat 64 (8 * k)) + 18446744073709551600#64 = base + BitVec.ofNat 64 (8 * (k - 2)) := by
  have h1 : BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (8 * (k - 2)) + 16#64 := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  rw [BitVec.add_assoc, h1, BitVec.add_assoc]; simp

public theorem bv_addr_sub12 (base : BitVec 64) {k : Nat} (hk : 2 ≤ k) :
    (base + BitVec.ofNat 64 (8 * k)) + 18446744073709551604#64 = base + BitVec.ofNat 64 (8 * (k - 2) + 4) := by
  have h1 : BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (8 * (k - 2) + 4) + 12#64 := by
    rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  rw [BitVec.add_assoc, h1, BitVec.add_assoc]; simp

public theorem bv_addr_sub8_sub (base : BitVec 64) {k : Nat} (hk : 1 ≤ k) :
    (base + BitVec.ofNat 64 (8 * k)) - 8#64 = base + BitVec.ofNat 64 (8 * (k - 1)) := by
  have h1 : BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (8 * (k - 1)) + 8#64 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
  rw [h1, ← BitVec.add_assoc]; bv_solve

public theorem toNat_zeroExtend_32_64 (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  bv_solve

public theorem bv_ofNat_8_sub8 {k : Nat} (hk : 1 ≤ k) :
    BitVec.ofNat 64 (8 * k) - 8#64 = BitVec.ofNat 64 (8 * (k - 1)) := by
  have := bv_addr_sub8_sub 0#64 hk; simpa using this

public theorem bv_ofNat_shl3 {k : Nat} (hk : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k * 2 ^ 3 < 2 ^ 64),
    Nat.mod_eq_of_lt hk]
  omega

public theorem bv_eq_of_add_ofNat_eq {base : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a == base + BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by
      have := congrArg (fun x => x - base) heq; simpa using this
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact h this

public theorem list_eq_9 {α : Type} {l : List α} (h : l.length = 9) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8, l = [x0, x1, x2, x3, x4, x5, x6, x7, x8] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩

public theorem list_eq_13 {α : Type} {l : List α} (h : l.length = 13) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12,
      l = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12] := by
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ |
      ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, rfl⟩

public theorem NetInv.decode_sub {ab0 vBase : BitVec 64} {totalLen baseOff n : Nat}
    {bsPre bsPost : List (BitVec 8)} {xs : List (BitVec 64)} {sp : List (Option (BitVec 32))}
    {m : BufMem} (hinv : NetInv ab0 vBase totalLen baseOff n bsPre bsPost xs sp m) :
    ∃ (scr' bs' : List (BitVec 8)),
      m = [BufCell.init ab0 .full scr', BufCell.init vBase .full bs'] ∧ scr'.length = 496 ∧
      bs'.length = 8 * totalLen ∧ bs'.take (8 * baseOff) = bsPre ∧
      bs'.drop (8 * (baseOff + n)) = bsPost ∧
      decodeU32PairSlice ((bs'.drop (8 * baseOff)).take (8 * n)) = xs.map unpack64 := by
  rcases hinv with ⟨scr, bs, rfl, hscrLen, hbsLen, _, hRange, hxsLen, _, _, hxs, hpre, hpost⟩
  refine ⟨scr, bs, rfl, hscrLen, hbsLen, hpre, hpost, ?_⟩
  have hslLen : ((bs.drop (8 * baseOff)).take (8 * n)).length = 8 * n := by simp [hbsLen]; omega
  apply List.ext_getElem (by simp [decodeU32PairSlice_length_div, hslLen, hxsLen])
  intro i hi1 hi2
  have hi : i < n := by simp [decodeU32PairSlice_length_div, hslLen] at hi1; omega
  rw [decodeU32PairSlice_getElem_at, List.getElem_map, ← getD_eq_getElem_of_lt (by omega), ← hxs i hi]
  unfold decodeU32PairAt unpack64
  rw [← word32OfBytesLE_eq_truncate_word64, ← word32OfBytesLE_hi_eq_shr_word64]
  have hgd : ∀ d < 8, ((bs.drop (8 * baseOff)).take (8 * n)).getD (8 * i + d) 0#8 =
      bs.getD (8 * (baseOff + i) + d) 0#8 := fun d hd => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1; omega
  have h0 := hgd 0 (by omega); simp only [Nat.add_zero] at h0
  have h1 := hgd 1 (by omega); have h2 := hgd 2 (by omega); have h3 := hgd 3 (by omega)
  have h4 := hgd 4 (by omega); have h5 := hgd 5 (by omega); have h6 := hgd 6 (by omega); have h7 := hgd 7 (by omega)
  unfold Arm64.word32OfBytesLE; simp only [Nat.add_assoc]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

public theorem NetInv.unshrink_spB2 {ab0 vBase : BitVec 64} {totalLen baseOff curLen k : Nat}
    {bs0 bsPre bsPost : List (BitVec 8)} {xs xsK : List (BitVec 64)}
    {sp : List (Option (BitVec 32))} {midPtr mid totBv : BitVec 64} {m' : BufMem} (hk : k ≤ curLen)
    (hbs0Len : bs0.length = 8 * totalLen) (hRange : baseOff + curLen ≤ totalLen)
    (hxsLen : xs.length = curLen) (hpost0 : bs0.drop (8 * (baseOff + curLen)) = bsPost)
    (hxs0 : ∀ i < curLen, Arm64.word64OfBytesLE bs0 (8 * (baseOff + i)) = xs.getD i 0#64)
    (hinvK : NetInv ab0 vBase totalLen baseOff k bsPre (bs0.drop (8 * (baseOff + k))) xsK sp m')
    (hspOk : SpB2Ok sp midPtr vBase mid totBv) :
    NetInv ab0 vBase totalLen baseOff curLen bsPre bsPost (xsK ++ xs.drop k) (spB2 midPtr vBase mid totBv) m' := by
  have hinvR := hinvK.reset_spB2 hspOk
  rcases hinvR with ⟨scr', bs', rfl, hscrLen, hbsLen, h8len, _, hxsKLen, hspLen, hsp, hxsK, hpre', hdropK⟩
  refine ⟨scr', bs', rfl, hscrLen, hbsLen, h8len, hRange, by simp [hxsKLen, hxsLen]; omega,
    hspLen, hsp, ?_, hpre', ?_⟩
  · intro i hi
    by_cases hik : i < k
    · rw [hxsK i hik, getD_eq_getElem_of_lt (by omega), getD_eq_getElem_of_lt (by simp [hxsKLen, hxsLen]; omega),
        List.getElem_append_left (by omega)]
    · have hgd : ∀ d < 8, bs'.getD (8 * (baseOff + i) + d) 0#8 = bs0.getD (8 * (baseOff + i) + d) 0#8 := fun d hd => by
        have h1 : (bs'.drop (8 * (baseOff + k)))[8 * (i - k) + d]'(by simp [hbsLen]; omega) =
            (bs0.drop (8 * (baseOff + k)))[8 * (i - k) + d]'(by simp [hbs0Len]; omega) := by simp [hdropK]
        simp only [List.getElem_drop] at h1
        have hidx : 8 * (baseOff + k) + (8 * (i - k) + d) = 8 * (baseOff + i) + d := by omega
        simp only [hidx] at h1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact h1
      have h0 := hgd 0 (by omega); simp only [Nat.add_zero] at h0
      have hw : Arm64.word64OfBytesLE bs' (8 * (baseOff + i)) = Arm64.word64OfBytesLE bs0 (8 * (baseOff + i)) := by
        unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE; simp only [Nat.add_assoc]
        rw [h0, hgd 1 (by omega), hgd 2 (by omega), hgd 3 (by omega),
          hgd 4 (by omega), hgd 5 (by omega), hgd 6 (by omega), hgd 7 (by omega)]
      rw [hw, hxs0 i hi, getD_eq_getElem_of_lt (by omega),
        getD_eq_getElem_of_lt (by simp [hxsKLen, hxsLen]; omega),
        List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega
  · have hd : 8 * (baseOff + curLen) = 8 * (baseOff + k) + 8 * (curLen - k) := by omega
    rw [hd, ← List.drop_drop, hdropK, List.drop_drop, ← hd, hpost0]



public theorem applyNet64_append (g1 g2 : List (Nat × Nat)) (xs : List (BitVec 64)) :
    applyNet64 (g1 ++ g2) xs = applyNet64 g2 (applyNet64 g1 xs) :=
  List.foldl_append

@[expose] public def sort13NetA : List (Nat × Nat) :=
  [(0, 12), (1, 10), (2, 9), (3, 7), (5, 11), (6, 8), (1, 6), (2, 3)]

@[expose] public def sort13NetB : List (Nat × Nat) :=
  [(4, 11), (7, 9), (8, 10), (0, 4), (1, 2), (3, 6)]

@[expose] public def sort13NetC : List (Nat × Nat) :=
  [(7, 8), (9, 10), (11, 12), (4, 6), (5, 9), (8, 11), (10, 12),
   (0, 5), (3, 8), (4, 7), (6, 11), (9, 10), (0, 1), (2, 5)]

@[expose] public def sort13NetD : List (Nat × Nat) :=
  [(6, 9), (7, 8), (10, 11), (1, 3), (2, 4), (5, 6), (9, 10),
   (1, 2), (3, 4), (5, 7), (6, 8), (2, 3), (4, 5), (6, 7), (8, 9), (3, 4), (5, 6)]

public theorem sort13Net_eq_append :
    sort13Net = sort13NetA ++ sort13NetB ++ sort13NetC ++ sort13NetD := rfl
@[expose] public def spB2_21 (midPtr vBase mid totalLen curLen curPtr z1 z2 z5 : BitVec 64) :
    List (Option (BitVec 32)) :=
  [none, none,
   some (midPtr.truncate 32), some ((midPtr >>> 32).truncate 32),
   some (vBase.truncate 32), some ((vBase >>> 32).truncate 32),
   some (mid.truncate 32), some ((mid >>> 32).truncate 32),
   some (totalLen.truncate 32), some ((totalLen >>> 32).truncate 32),
   none, none,
   some (z1.truncate 32), some ((z1 >>> 32).truncate 32),
   none, some ((z2 >>> 32).truncate 32),
   some ((curPtr + 8#64).truncate 32), some (((curPtr + 8#64) >>> 32).truncate 32),
   some (z5.truncate 32), some ((z5 >>> 32).truncate 32),
   some ((curPtr + 16#64).truncate 32), some (((curPtr + 16#64) >>> 32).truncate 32),
   some (z2.truncate 32), none,
   some ((curPtr + 96#64).truncate 32), some (((curPtr + 96#64) >>> 32).truncate 32),
   some ((curPtr + 88#64).truncate 32), some (((curPtr + 88#64) >>> 32).truncate 32),
   none, none,
   some ((curPtr + 88#64).truncate 32), some (((curPtr + 88#64) >>> 32).truncate 32),
   some ((curPtr + 56#64).truncate 32), some (((curPtr + 56#64) >>> 32).truncate 32),
   some ((curPtr + 32#64).truncate 32), some (((curPtr + 32#64) >>> 32).truncate 32),
   some ((curPtr + 64#64).truncate 32), some (((curPtr + 64#64) >>> 32).truncate 32),
   some ((curPtr + 24#64).truncate 32), some (((curPtr + 24#64) >>> 32).truncate 32),
   some ((curPtr + 24#64).truncate 32), some (((curPtr + 24#64) >>> 32).truncate 32),
   some ((curPtr + 40#64).truncate 32), some (((curPtr + 40#64) >>> 32).truncate 32),
   some (curLen.truncate 32), some ((curLen >>> 32).truncate 32),
   some ((curPtr + 64#64).truncate 32), some (((curPtr + 64#64) >>> 32).truncate 32),
   some ((curPtr + 32#64).truncate 32), some (((curPtr + 32#64) >>> 32).truncate 32),
   some ((curPtr + 72#64).truncate 32), some (((curPtr + 72#64) >>> 32).truncate 32),
   some ((curPtr + 80#64).truncate 32), some (((curPtr + 80#64) >>> 32).truncate 32),
   some ((curPtr + 48#64).truncate 32), some (((curPtr + 48#64) >>> 32).truncate 32),
   some ((curPtr + 56#64).truncate 32), some (((curPtr + 56#64) >>> 32).truncate 32),
   none, none, none, none, none, none]

@[expose] public def spB2_25 (midPtr vBase mid totalLen curLen curPtr s12 s18 s22 s24 w10 w11 : BitVec 64)
    (s15 : BitVec 32) : List (Option (BitVec 32)) :=
  [none, none,
   some (midPtr.truncate 32), some ((midPtr >>> 32).truncate 32),
   some (vBase.truncate 32), some ((vBase >>> 32).truncate 32),
   some (mid.truncate 32), some ((mid >>> 32).truncate 32),
   some (totalLen.truncate 32), some ((totalLen >>> 32).truncate 32),
   some ((curPtr + 48#64).truncate 32), some (((curPtr + 48#64) >>> 32).truncate 32),
   some (s12.truncate 32), some ((s12 >>> 32).truncate 32),
   none, some s15,
   some ((curPtr + 8#64).truncate 32), some (((curPtr + 8#64) >>> 32).truncate 32),
   some (s18.truncate 32), some ((s18 >>> 32).truncate 32),
   some ((curPtr + 16#64).truncate 32), some (((curPtr + 16#64) >>> 32).truncate 32),
   some (s22.truncate 32), some ((s22 >>> 32).truncate 32),
   some (s24.truncate 32), some ((s24 >>> 32).truncate 32),
   some ((curPtr + if pairLt64 w11 w10 = true then 80#64 else 88#64).truncate 32),
   some (((curPtr + if pairLt64 w11 w10 = true then 80#64 else 88#64) >>> 32).truncate 32),
   some ((curPtr + 80#64).truncate 32), some (((curPtr + 80#64) >>> 32).truncate 32),
   some ((curPtr + 88#64).truncate 32), some (((curPtr + 88#64) >>> 32).truncate 32),
   some ((curPtr + 56#64).truncate 32), some (((curPtr + 56#64) >>> 32).truncate 32),
   some ((curPtr + 32#64).truncate 32), some (((curPtr + 32#64) >>> 32).truncate 32),
   some ((curPtr + 64#64).truncate 32), some (((curPtr + 64#64) >>> 32).truncate 32),
   some ((curPtr + 24#64).truncate 32), some (((curPtr + 24#64) >>> 32).truncate 32),
   some ((curPtr + 24#64).truncate 32), some (((curPtr + 24#64) >>> 32).truncate 32),
   some ((curPtr + 40#64).truncate 32), some (((curPtr + 40#64) >>> 32).truncate 32),
   some (curLen.truncate 32), some ((curLen >>> 32).truncate 32),
   some ((curPtr + 64#64).truncate 32), some (((curPtr + 64#64) >>> 32).truncate 32),
   some ((curPtr + 32#64).truncate 32), some (((curPtr + 32#64) >>> 32).truncate 32),
   some ((curPtr + 72#64).truncate 32), some (((curPtr + 72#64) >>> 32).truncate 32),
   some ((curPtr + 80#64).truncate 32), some (((curPtr + 80#64) >>> 32).truncate 32),
   some ((curPtr + 48#64).truncate 32), some (((curPtr + 48#64) >>> 32).truncate 32),
   some ((curPtr + 56#64).truncate 32), some (((curPtr + 56#64) >>> 32).truncate 32),
   none, none, none, none, none, none]


end VerifiedLibraries.RustStd.Sort.QuicksortU32U32
