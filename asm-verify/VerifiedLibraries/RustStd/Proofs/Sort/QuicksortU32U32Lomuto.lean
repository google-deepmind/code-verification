/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairDefs
public import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32U32Decomp
public import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32Net
public import VerifiedLibraries.RustStd.Proofs.Sort.QuicksortU32U32Merge

/-! # Cyclic Lomuto Partitions for `quicksort<(u32, u32)>` (ProofLib V5)

Proves the shared cyclic Lomuto partition invariant and both equal-elements
(`blk 85..91, 106..111` → `blk 70`) and normal (`blk 93..104` → `blk 105`) partitions
for `quicksortU32U32_l2` in Tier-1 `BufReaches`. -/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort.QuicksortU32U32

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Sort
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32U32Decomp

/-! ## Section 4: Shared Cyclic Lomuto Core & Both Partitions (`blk 85..111`, `blk 93..105`) -/

@[expose] public def sliceWords64 (len : Nat) (bs : List (BitVec 8)) : List (BitVec 64) :=
  List.ofFn fun i : Fin len => Arm64.word64OfBytesLE bs (8 * i.val)

private def logicalElems (len hole : Nat) (gap : BitVec 64) (bs : List (BitVec 8)) : List (BitVec 64) :=
  List.ofFn fun i : Fin len => if i.val = hole then gap else Arm64.word64OfBytesLE bs (8 * i.val)

@[expose] public def swapElems64 (bs : List (BitVec 8)) (i j : Nat) : List (BitVec 8) :=
  writeBytesAt (writeBytesAt bs (8 * i) (Arm64.leBytes64 (Arm64.word64OfBytesLE bs (8 * j))))
    (8 * j) (Arm64.leBytes64 (Arm64.word64OfBytesLE bs (8 * i)))

private def lomutoWrite (bs : List (BitVec 8)) (numLt cur : Nat) (val : BitVec 64) : List (BitVec 8) :=
  writeBytesAt (writeBytesAt bs (8 * (cur - 1)) (Arm64.leBytes64 (Arm64.word64OfBytesLE bs (8 * (1 + numLt)))))
    (8 * (1 + numLt)) (Arm64.leBytes64 val)

public theorem sliceWords64_map_unpack64 {len : Nat} {bs : List (BitVec 8)} (hbs : bs.length = 8 * len) :
    (sliceWords64 len bs).map unpack64 = decodeU32PairSlice bs := by
  apply List.ext_getElem
  · simp [sliceWords64, decodeU32PairSlice_length_div, hbs]
  · intro i hi1 hi2
    have hi : i < len := by simpa [sliceWords64] using hi1
    simp only [List.getElem_map, sliceWords64, List.getElem_ofFn, unpack64_word64OfBytesLE]
    exact (decodeU32PairSlice_getElem_at bs i (by omega)).symm

private theorem swapElems64_length {len i j : Nat} {bs : List (BitVec 8)}
    (hbs : bs.length = 8 * len) (hi : i < len) (hj : j < len) :
    (swapElems64 bs i j).length = 8 * len := by
  unfold swapElems64
  rw [writeBytesAt_length (by rw [writeBytesAt_length (by rw [leBytes64_len']; omega), leBytes64_len']; omega),
      writeBytesAt_length (by rw [leBytes64_len']; omega), hbs]

private theorem word64OfBytesLE_swapElems64 {len i j k : Nat} {bs : List (BitVec 8)}
    (hbs : bs.length = 8 * len) (hi : i < len) (hj : j < len) (hk : k < len) :
    Arm64.word64OfBytesLE (swapElems64 bs i j) (8 * k) =
      if k = j then Arm64.word64OfBytesLE bs (8 * i)
      else if k = i then Arm64.word64OfBytesLE bs (8 * j)
      else Arm64.word64OfBytesLE bs (8 * k) := by
  unfold swapElems64
  have hlen1 : (writeBytesAt bs (8 * i) (Arm64.leBytes64 (Arm64.word64OfBytesLE bs (8 * j)))).length = 8 * len := by
    rw [writeBytesAt_length (by rw [leBytes64_len']; omega), hbs]
  by_cases hkj : k = j
  · subst hkj; simp only [↓reduceIte]; exact word64OfBytesLE_writeBytesAt_same _ (by omega)
  · simp only [hkj, ↓reduceIte]
    rw [word64OfBytesLE_writeBytesAt_disjoint (by rw [leBytes64_len']; omega) (by rw [leBytes64_len']; omega)]
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte]; exact word64OfBytesLE_writeBytesAt_same _ (by omega)
    · simp only [hki, ↓reduceIte]
      rw [word64OfBytesLE_writeBytesAt_disjoint (by rw [leBytes64_len']; omega) (by rw [leBytes64_len']; omega)]

private theorem list_perm_of_swap_lt {α : Type _} {xs ys : List α} {i j : Nat}
    (hlen : ys.length = xs.length) (hij : i < j) (hj : j < xs.length)
    (h1 : ys[i]'(by omega) = xs[j]) (h2 : ys[j]'(by omega) = xs[i])
    (hrest : ∀ k (hk : k < xs.length), k ≠ i → k ≠ j → ys[k]'(by omega) = xs[k]) :
    List.Perm ys xs := by
  let A := xs.take i
  let B := (xs.drop (i + 1)).take (j - i - 1)
  let C := xs.drop (j + 1)
  have hA : A.length = i := by simp [A]; omega
  have hB : B.length = j - i - 1 := by simp [B]; omega
  have hC : C.length = xs.length - (j + 1) := by simp [C]
  have hxs : xs = A ++ (xs[i] :: (B ++ (xs[j] :: C))) := by
    apply List.ext_getElem
    · simp [hA, hB, hC]; omega
    · intro k hk1 _
      by_cases hki : k < i
      · rw [List.getElem_append_left (by omega)]; simp [A]
      · simp only [List.getElem_append_right (by omega : A.length ≤ k), hA]
        by_cases hki0 : k = i
        · subst hki0; simp
        · obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
          simp only [hm, List.getElem_cons_succ]
          by_cases hkj : k < j
          · rw [List.getElem_append_left (by omega)]; simp only [B, List.getElem_take, List.getElem_drop]; congr 1; omega
          · simp only [List.getElem_append_right (by omega : B.length ≤ m), hB]
            by_cases hkj0 : k = j
            · subst hkj0; simp [show m - (k - i - 1) = 0 by omega]
            · obtain ⟨r, hr⟩ : ∃ r, m - (j - i - 1) = r + 1 := ⟨m - (j - i - 1) - 1, by omega⟩
              simp only [hr, List.getElem_cons_succ, C, List.getElem_drop]; congr 1; omega
  have hys : ys = A ++ (xs[j] :: (B ++ (xs[i] :: C))) := by
    apply List.ext_getElem
    · simp [hA, hB, hC, hlen]; omega
    · intro k hk1 _
      have hk : k < xs.length := by omega
      by_cases hki : k < i
      · rw [List.getElem_append_left (by omega)]; simp only [A, List.getElem_take]; exact hrest k hk (by omega) (by omega)
      · simp only [List.getElem_append_right (by omega : A.length ≤ k), hA]
        by_cases hki0 : k = i
        · subst hki0; simpa using h1
        · obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
          simp only [hm, List.getElem_cons_succ]
          by_cases hkj : k < j
          · rw [List.getElem_append_left (by omega)]; simp only [B, List.getElem_take, List.getElem_drop, show i + 1 + m = k by omega]
            exact hrest k hk (by omega) (by omega)
          · simp only [List.getElem_append_right (by omega : B.length ≤ m), hB]
            by_cases hkj0 : k = j
            · subst hkj0; simp only [show m - (k - i - 1) = 0 by omega, List.getElem_cons_zero]; exact h2
            · obtain ⟨r, hr⟩ : ∃ r, m - (j - i - 1) = r + 1 := ⟨m - (j - i - 1) - 1, by omega⟩
              simp only [hr, List.getElem_cons_succ, C, List.getElem_drop, show j + 1 + r = k by omega]
              exact hrest k hk (by omega) (by omega)
  rw [hxs, hys]
  refine List.Perm.append_left A ?_
  exact ((List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _)).trans (List.Perm.cons _ List.perm_middle.symm)

private theorem list_perm_of_swap {α : Type _} {xs ys : List α} {i j : Nat}
    (hlen : ys.length = xs.length) (hi : i < xs.length) (hj : j < xs.length)
    (h1 : ys[i]'(by omega) = xs[j]) (h2 : ys[j]'(by omega) = xs[i])
    (hrest : ∀ k (hk : k < xs.length), k ≠ i → k ≠ j → ys[k]'(by omega) = xs[k]) :
    List.Perm ys xs := by
  by_cases hij : i < j
  · exact list_perm_of_swap_lt hlen hij hj h1 h2 hrest
  · by_cases hji : j < i
    · exact list_perm_of_swap_lt hlen hji hi h2 h1 (fun k hk hkj hki => hrest k hk hki hkj)
    · have heq : i = j := by omega
      subst heq
      have : ys = xs := List.ext_getElem hlen fun k hk1 hk2 => by
        by_cases hki : k = i
        · subst hki; exact h1
        · exact hrest k hk2 hki hki
      rw [this]

private theorem swapElems64_perm {len i j : Nat} {bs : List (BitVec 8)}
    (hbs : bs.length = 8 * len) (hi : i < len) (hj : j < len) :
    List.Perm (sliceWords64 len (swapElems64 bs i j)) (sliceWords64 len bs) := by
  refine list_perm_of_swap (i := i) (j := j) (by simp [sliceWords64]) (by simp [sliceWords64]; exact hi)
    (by simp [sliceWords64]; exact hj) ?_ ?_ ?_
  · simp only [sliceWords64, List.getElem_ofFn]; rw [word64OfBytesLE_swapElems64 hbs hi hj hi]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · simp only [sliceWords64, List.getElem_ofFn]; rw [word64OfBytesLE_swapElems64 hbs hi hj hj]; simp
  · intro k hk hki hkj
    have hk' : k < len := by simpa [sliceWords64] using hk
    simp only [sliceWords64, List.getElem_ofFn]
    rw [word64OfBytesLE_swapElems64 hbs hi hj hk']; simp only [hkj, hki, ↓reduceIte]

private theorem lomutoWrite_length {len numLt cur : Nat} {bs : List (BitVec 8)} {val : BitVec 64}
    (hbs : bs.length = 8 * len) (hcur : 2 ≤ cur) (hcurHi : cur ≤ len) (hnum : 1 + numLt ≤ cur - 1) :
    (lomutoWrite bs numLt cur val).length = 8 * len := by
  unfold lomutoWrite
  rw [writeBytesAt_length (by rw [writeBytesAt_length (by rw [leBytes64_len']; omega), leBytes64_len']; omega),
      writeBytesAt_length (by rw [leBytes64_len']; omega), hbs]

private theorem word64OfBytesLE_lomutoWrite {len numLt cur k : Nat} {bs : List (BitVec 8)} {val : BitVec 64}
    (hbs : bs.length = 8 * len) (hcur : 2 ≤ cur) (hcurHi : cur ≤ len) (hnum : 1 + numLt ≤ cur - 1) (hk : k < len) :
    Arm64.word64OfBytesLE (lomutoWrite bs numLt cur val) (8 * k) =
      if k = 1 + numLt then val
      else if k = cur - 1 then Arm64.word64OfBytesLE bs (8 * (1 + numLt))
      else Arm64.word64OfBytesLE bs (8 * k) := by
  unfold lomutoWrite
  have hlen1 : (writeBytesAt bs (8 * (cur - 1)) (Arm64.leBytes64 (Arm64.word64OfBytesLE bs (8 * (1 + numLt))))).length = 8 * len := by
    rw [writeBytesAt_length (by rw [leBytes64_len']; omega), hbs]
  by_cases hk1 : k = 1 + numLt
  · subst hk1; simp only [↓reduceIte]; exact word64OfBytesLE_writeBytesAt_same _ (by omega)
  · simp only [hk1, ↓reduceIte]
    rw [word64OfBytesLE_writeBytesAt_disjoint (by rw [leBytes64_len']; omega) (by rw [leBytes64_len']; omega)]
    by_cases hk2 : k = cur - 1
    · subst hk2; simp only [↓reduceIte]; exact word64OfBytesLE_writeBytesAt_same _ (by omega)
    · simp only [hk2, ↓reduceIte]
      rw [word64OfBytesLE_writeBytesAt_disjoint (by rw [leBytes64_len']; omega) (by rw [leBytes64_len']; omega)]

private structure LomutoInv (pred : BitVec 64 → Bool) (len : Nat) (piv : BitVec 64)
    (orig : List (BitVec 64)) (cur numLt : Nat) (gap : BitVec 64) (bs : List (BitVec 8)) : Prop where
  hbsLen : bs.length = 8 * len
  hcurLo : 2 ≤ cur
  hcurHi : cur ≤ len
  hnumLe : numLt + 2 ≤ cur
  hpiv0 : Arm64.word64OfBytesLE bs 0 = piv
  hperm : List.Perm (logicalElems len (cur - 1) gap bs) orig
  hlt : ∀ i, 1 ≤ i → i < 1 + numLt → pred (Arm64.word64OfBytesLE bs (8 * i)) = true
  hge : ∀ i, 1 + numLt ≤ i → i < cur - 1 → pred (Arm64.word64OfBytesLE bs (8 * i)) = false

/-- @[inv_witness LomutoInv reachable] -/
private theorem lomuto_init {pred : BitVec 64 → Bool} {len pivIdx : Nat} {bs0 : List (BitVec 8)}
    (hlen : 2 ≤ len) (hbs0 : bs0.length = 8 * len) (hpiv : pivIdx < len) :
    let bs1 := swapElems64 bs0 0 pivIdx
    let piv := Arm64.word64OfBytesLE bs0 (8 * pivIdx)
    let gap := Arm64.word64OfBytesLE bs1 8
    LomutoInv pred len piv (sliceWords64 len bs0) 2 0 gap bs1 := by
  intro bs1 piv gap
  have hbs1 : bs1.length = 8 * len := swapElems64_length hbs0 (by omega) hpiv
  have hp0 : Arm64.word64OfBytesLE bs1 0 = piv := by
    have h := word64OfBytesLE_swapElems64 hbs0 (i := 0) (j := pivIdx) (k := 0) (by omega) hpiv (by omega)
    simp only [Nat.mul_zero] at h
    dsimp only [bs1, piv]; rw [h]
    by_cases h0 : pivIdx = 0
    · subst h0; simp
    · simp [Ne.symm h0]
  have hlog : logicalElems len 1 gap bs1 = sliceWords64 len bs1 := by
    apply List.ext_getElem
    · simp [logicalElems, sliceWords64]
    · intro k hk1 _
      simp only [logicalElems, sliceWords64, List.getElem_ofFn]
      by_cases h1 : k = 1
      · subst h1; simp [gap]
      · simp [h1]
  exact ⟨hbs1, Nat.le_refl _, hlen, Nat.le_refl _, hp0,
    by rw [show 2 - 1 = 1 from rfl, hlog]; exact swapElems64_perm hbs0 (by omega) hpiv,
    fun _ h1 h2 => by omega, fun _ h1 h2 => by omega⟩

private theorem lomuto_step {pred : BitVec 64 → Bool} {len cur numLt : Nat} {piv gap : BitVec 64}
    {orig : List (BitVec 64)} {bs : List (BitVec 8)}
    (hinv : LomutoInv pred len piv orig cur numLt gap bs) (hcurLt : cur < len) :
    let w := Arm64.word64OfBytesLE bs (8 * cur)
    let bs' := lomutoWrite bs numLt cur w
    let numLt' := numLt + if pred w then 1 else 0
    LomutoInv pred len piv orig (cur + 1) numLt' gap bs' := by
  intro w bs' numLt'
  have hcur := hinv.hcurLo; have hcurHi := hinv.hcurHi; have hnum := hinv.hnumLe
  have hlw : ∀ k, k < len → Arm64.word64OfBytesLE bs' (8 * k) =
      if k = 1 + numLt then w else if k = cur - 1 then Arm64.word64OfBytesLE bs (8 * (1 + numLt))
      else Arm64.word64OfBytesLE bs (8 * k) :=
    fun k hk => word64OfBytesLE_lomutoWrite hinv.hbsLen hcur hcurHi (by omega) hk
  have hbs' : bs'.length = 8 * len := lomutoWrite_length hinv.hbsLen hcur hcurHi (by omega)
  have hp0 : Arm64.word64OfBytesLE bs' 0 = piv := by
    rw [show (0 : Nat) = 8 * 0 from rfl, hlw 0 (by omega)]
    simp only [show (0 : Nat) ≠ 1 + numLt by omega, show (0 : Nat) ≠ cur - 1 by omega, ↓reduceIte, Nat.mul_zero, hinv.hpiv0]
  have hpermStep : List.Perm (logicalElems len cur gap bs') (logicalElems len (cur - 1) gap bs) := by
    by_cases hEq : 1 + numLt = cur - 1
    · refine list_perm_of_swap (i := cur - 1) (j := cur) (by simp [logicalElems])
        (by simp [logicalElems]; omega) (by simp [logicalElems]; omega) ?_ ?_ ?_
      · simp only [logicalElems, List.getElem_ofFn, show cur - 1 ≠ cur by omega, show cur ≠ cur - 1 by omega, ↓reduceIte]
        rw [hlw (cur - 1) (by omega), show cur - 1 = 1 + numLt by omega]; simp [w]
      · simp only [logicalElems, List.getElem_ofFn, ↓reduceIte]
      · intro k hk hkm hkc
        have hk' : k < len := by simpa [logicalElems] using hk
        simp only [logicalElems, List.getElem_ofFn, hkc, hkm, ↓reduceIte]
        rw [hlw k hk']; simp only [show k ≠ 1 + numLt by omega, hkm, ↓reduceIte]
    · let mid : List (BitVec 64) := List.ofFn fun k : Fin len =>
        if k.val = 1 + numLt then gap
        else if k.val = cur - 1 then Arm64.word64OfBytesLE bs (8 * (1 + numLt))
        else Arm64.word64OfBytesLE bs (8 * k.val)
      have hp1 : List.Perm (logicalElems len cur gap bs') mid := by
        refine list_perm_of_swap (i := 1 + numLt) (j := cur) (by simp [logicalElems, mid])
          (by simp [mid]; omega) (by simp [mid]; omega) ?_ ?_ ?_
        · simp only [logicalElems, mid, List.getElem_ofFn, show 1 + numLt ≠ cur by omega,
            show cur ≠ 1 + numLt by omega, show cur ≠ cur - 1 by omega, ↓reduceIte]
          rw [hlw (1 + numLt) (by omega)]; simp [w]
        · simp only [logicalElems, mid, List.getElem_ofFn, ↓reduceIte]
        · intro k hk hkn hkc
          have hk' : k < len := by simpa [mid] using hk
          simp only [logicalElems, mid, List.getElem_ofFn, hkc, hkn, ↓reduceIte]
          rw [hlw k hk']; simp only [hkn, ↓reduceIte]
      have hp2 : List.Perm mid (logicalElems len (cur - 1) gap bs) := by
        refine list_perm_of_swap (i := 1 + numLt) (j := cur - 1) (by simp [logicalElems, mid])
          (by simp [logicalElems]; omega) (by simp [logicalElems]; omega) ?_ ?_ ?_
        · simp only [logicalElems, mid, List.getElem_ofFn, ↓reduceIte]
        · simp only [logicalElems, mid, List.getElem_ofFn, show cur - 1 ≠ 1 + numLt by omega,
            show 1 + numLt ≠ cur - 1 by omega, ↓reduceIte]
        · intro k hk hkn hkm
          simp only [logicalElems, mid, List.getElem_ofFn, hkn, hkm, ↓reduceIte]
      exact hp1.trans hp2
  refine ⟨hbs', by omega, by omega, by dsimp only [numLt']; cases pred w <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega), hp0,
    by rw [show cur + 1 - 1 = cur by omega]; exact hpermStep.trans hinv.hperm, ?_, ?_⟩
  · intro i hi1 hi2
    have hnumBnd : numLt' ≤ numLt + 1 := by dsimp only [numLt']; split <;> omega
    rw [hlw i (by omega)]
    cases hp : pred w
    · simp only [numLt', hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi2
      simp only [show i ≠ 1 + numLt by omega, show i ≠ cur - 1 by omega, ↓reduceIte]; exact hinv.hlt i hi1 hi2
    · simp only [numLt', hp, ↓reduceIte] at hi2
      by_cases hiEq : i = 1 + numLt
      · simp only [hiEq, ↓reduceIte]; exact hp
      · simp only [hiEq, show i ≠ cur - 1 by omega, ↓reduceIte]; exact hinv.hlt i hi1 (by omega)
  · intro i hi1 hi2
    have hnumBnd : numLt' ≤ numLt + 1 := by dsimp only [numLt']; split <;> omega
    rw [hlw i (by omega)]
    cases hp : pred w
    · simp only [numLt', hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi1
      by_cases hiEq : i = 1 + numLt
      · simp only [hiEq, ↓reduceIte]; exact hp
      · simp only [hiEq, ↓reduceIte]
        by_cases hiM : i = cur - 1
        · simp only [hiM, ↓reduceIte]; exact hinv.hge (1 + numLt) (Nat.le_refl _) (by omega)
        · simp only [hiM, ↓reduceIte]; exact hinv.hge i hi1 (by omega)
    · simp only [numLt', hp, ↓reduceIte] at hi1
      simp only [show i ≠ 1 + numLt by omega, ↓reduceIte]
      by_cases hiM : i = cur - 1
      · simp only [hiM, ↓reduceIte]; exact hinv.hge (1 + numLt) (Nat.le_refl _) (by omega)
      · simp only [hiM, ↓reduceIte]; exact hinv.hge i (by omega) (by omega)

private theorem lomuto_finish {pred : BitVec 64 → Bool} {len numLt : Nat} {piv gap : BitVec 64}
    {orig : List (BitVec 64)} {bs : List (BitVec 8)}
    (hinv : LomutoInv pred len piv orig len numLt gap bs) :
    let bs' := lomutoWrite bs numLt len gap
    let numLt' := numLt + if pred gap then 1 else 0
    bs'.length = 8 * len ∧ numLt' < len ∧ Arm64.word64OfBytesLE bs' 0 = piv ∧
    List.Perm (sliceWords64 len bs') orig ∧
    (∀ i, 1 ≤ i → i < 1 + numLt' → pred (Arm64.word64OfBytesLE bs' (8 * i)) = true) ∧
    (∀ i, 1 + numLt' ≤ i → i < len → pred (Arm64.word64OfBytesLE bs' (8 * i)) = false) := by
  intro bs' numLt'
  have hcur := hinv.hcurLo; have hnum := hinv.hnumLe
  have hlw : ∀ k, k < len → Arm64.word64OfBytesLE bs' (8 * k) =
      if k = 1 + numLt then gap else if k = len - 1 then Arm64.word64OfBytesLE bs (8 * (1 + numLt))
      else Arm64.word64OfBytesLE bs (8 * k) :=
    fun k hk => word64OfBytesLE_lomutoWrite hinv.hbsLen hcur (Nat.le_refl _) (by omega) hk
  have hbs' : bs'.length = 8 * len := lomutoWrite_length hinv.hbsLen hcur (Nat.le_refl _) (by omega)
  have hnumLt : numLt' < len := by dsimp only [numLt']; cases pred gap <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  have hp0 : Arm64.word64OfBytesLE bs' 0 = piv := by
    rw [show (0 : Nat) = 8 * 0 from rfl, hlw 0 (by omega)]
    simp only [show (0 : Nat) ≠ 1 + numLt by omega, show (0 : Nat) ≠ len - 1 by omega, ↓reduceIte, Nat.mul_zero, hinv.hpiv0]
  have hpermFin : List.Perm (sliceWords64 len bs') (logicalElems len (len - 1) gap bs) := by
    refine list_perm_of_swap (i := 1 + numLt) (j := len - 1) (by simp [sliceWords64, logicalElems])
      (by simp [logicalElems]; omega) (by simp [logicalElems]; omega) ?_ ?_ ?_
    · simp only [sliceWords64, logicalElems, List.getElem_ofFn, ↓reduceIte]
      rw [hlw (1 + numLt) (by omega)]; simp
    · simp only [sliceWords64, logicalElems, List.getElem_ofFn]
      rw [hlw (len - 1) (by omega)]
      by_cases hEq : 1 + numLt = len - 1
      · simp [hEq]
      · simp [hEq, Ne.symm hEq]
    · intro k hk hkn hkm
      have hk' : k < len := by simpa [logicalElems] using hk
      simp only [sliceWords64, logicalElems, List.getElem_ofFn, hkm, ↓reduceIte]
      rw [hlw k hk']; simp only [hkn, hkm, ↓reduceIte]
  refine ⟨hbs', hnumLt, hp0, hpermFin.trans hinv.hperm, ?_, ?_⟩
  · intro i hi1 hi2
    have hnumBnd : numLt' ≤ numLt + 1 := by dsimp only [numLt']; split <;> omega
    rw [hlw i (by omega)]
    cases hp : pred gap
    · simp only [numLt', hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi2
      simp only [show i ≠ 1 + numLt by omega, show i ≠ len - 1 by omega, ↓reduceIte]; exact hinv.hlt i hi1 hi2
    · simp only [numLt', hp, ↓reduceIte] at hi2
      by_cases hiEq : i = 1 + numLt
      · simp only [hiEq, ↓reduceIte]; exact hp
      · simp only [hiEq, show i ≠ len - 1 by omega, ↓reduceIte]; exact hinv.hlt i hi1 (by omega)
  · intro i hi1 hi2
    rw [hlw i hi2]
    cases hp : pred gap
    · simp only [numLt', hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi1
      by_cases hiEq : i = 1 + numLt
      · simp only [hiEq, ↓reduceIte]; exact hp
      · simp only [hiEq, ↓reduceIte]
        by_cases hiM : i = len - 1
        · simp only [hiM, ↓reduceIte]; exact hinv.hge (1 + numLt) (Nat.le_refl _) (by omega)
        · simp only [hiM, ↓reduceIte]; exact hinv.hge i hi1 (by omega)
    · simp only [numLt', hp, ↓reduceIte] at hi1
      simp only [show i ≠ 1 + numLt by omega, ↓reduceIte]
      by_cases hiM : i = len - 1
      · simp only [hiM, ↓reduceIte]; exact hinv.hge (1 + numLt) (Nat.le_refl _) (by omega)
      · simp only [hiM, ↓reduceIte]; exact hinv.hge i (by omega) (by omega)

public theorem lomuto_swap_pivot {pred : BitVec 64 → Bool} {len numLt : Nat} {piv : BitVec 64}
    {orig : List (BitVec 64)} {bs : List (BitVec 8)}
    (hbs : bs.length = 8 * len) (hnumLt : numLt < len) (hp0 : Arm64.word64OfBytesLE bs 0 = piv)
    (hperm : List.Perm (sliceWords64 len bs) orig)
    (hlt : ∀ i, 1 ≤ i → i < 1 + numLt → pred (Arm64.word64OfBytesLE bs (8 * i)) = true)
    (hge : ∀ i, 1 + numLt ≤ i → i < len → pred (Arm64.word64OfBytesLE bs (8 * i)) = false) :
    let bs' := swapElems64 bs 0 numLt
    bs'.length = 8 * len ∧ Arm64.word64OfBytesLE bs' (8 * numLt) = piv ∧
    List.Perm (sliceWords64 len bs') orig ∧
    (∀ i, i < numLt → pred (Arm64.word64OfBytesLE bs' (8 * i)) = true) ∧
    (∀ i, numLt < i → i < len → pred (Arm64.word64OfBytesLE bs' (8 * i)) = false) := by
  intro bs'
  refine ⟨swapElems64_length hbs (by omega) hnumLt, ?_, (swapElems64_perm hbs (by omega) hnumLt).trans hperm, ?_, ?_⟩
  · rw [word64OfBytesLE_swapElems64 hbs (by omega) hnumLt hnumLt]; simp [hp0]
  · intro i hi
    rw [word64OfBytesLE_swapElems64 hbs (by omega) hnumLt (by omega)]
    simp only [show i ≠ numLt by omega, ↓reduceIte]
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]; exact hlt numLt (by omega) (by omega)
    · simp only [hi0, ↓reduceIte]; exact hlt i (by omega) (by omega)
  · intro i hi1 hi2
    rw [word64OfBytesLE_swapElems64 hbs (by omega) hnumLt hi2]
    simp only [show i ≠ numLt by omega, show i ≠ 0 by omega, ↓reduceIte]
    exact hge i (by omega) hi2

/-- Equal-elements partition (`blk 85..91, 106..111` → `blk 70`) in Tier-1 `BufReaches`. -/
public theorem partitionEqBuf_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase isLess p1 lim' : BitVec 64} {len pivIdx : Nat} {scr0 bs0 : List (BitVec 8)}
    {Stop : StepOutcome → BufMem → Prop}
    (hlen33 : 33 ≤ len) (h8len : 8 * len < 2 ^ 64) (hpiv : pivIdx < len)
    (hscrLen : scr0.length = 496) (hbsLen : bs0.length = 8 * len)
    (hvb : vBase.toNat + 8 * len < 2 ^ 64)
    (hminPiv : ∀ x ∈ decodeU32PairSlice bs0, u32PairLe (decodeU32PairAt bs0 pivIdx) x)
    (h70 : ∀ numLe scr1 bs' p0' p1', numLe < len → scr1.length = 496 → bs'.length = 8 * len →
      List.Perm (decodeU32PairSlice bs') (decodeU32PairSlice bs0) →
      (∀ i, i ≤ numLe → decodeU32PairAt bs' i = decodeU32PairAt bs0 pivIdx) →
      (∀ i, numLe < i → i < len → u32PairLe (decodeU32PairAt bs0 pivIdx) (decodeU32PairAt bs' i)) →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 70
        [.int .w64 p0', .int .w64 p1',
         .int .w64 (BitVec.ofNat 64 (len - (numLe + 1))),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * (numLe + 1))),
         .int .w64 isLess, .int .w64 lim', .int .w64 0#64,
         .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232)] []
        [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bs']) :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 85
      [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
       .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim',
       .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
       .int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx))] []
      [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] := by
  let piv := Arm64.word64OfBytesLE bs0 (8 * pivIdx)
  let pred : BitVec 64 → Bool := fun w => !pairLt64 piv w
  let bs1 := swapElems64 bs0 0 pivIdx
  let gap := Arm64.word64OfBytesLE bs1 8
  have hinv0 : LomutoInv pred len piv (sliceWords64 len bs0) 2 0 gap bs1 := lomuto_init (by omega) hbsLen hpiv
  have hbs1Len : bs1.length = 8 * len := hinv0.hbsLen
  -- Step B85: swap 0 <-> pivIdx, stash gap at ab 0 + 232
  buf_enter; try buf_pure
  refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by omega) (by rw [hbsLen]; omega)) ?_
  try buf_pure
  refine buf_step_load_at 1 (by simp : vBase = vBase + BitVec.ofNat 64 0) rfl
    (BufCell.read_init_w64 _ _ _ _ (by omega) (by rw [hbsLen]; omega)) ?_
  try buf_pure
  refine buf_step_store_at 1 (by simp : vBase = vBase + BitVec.ofNat 64 0) (rfl : envGet _ _ = .int .w64 piv) rfl
    (BufCell.write_init_at _ _ _ _ _ (by omega) (by rw [hbsLen, MemW.bytes]; omega)) ?_
  dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
  try buf_pure
  refine buf_step_store_at 1 rfl (rfl : envGet _ _ = .int .w64 (Arm64.word64OfBytesLE bs0 0)) rfl
    (BufCell.write_init_at vBase (updateBytes bs0 0 (Val.encodeLE .w64 (.int .w64 piv))) (8 * pivIdx) .w64 _
      (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hbsLen]; simp [Val.encodeLE, Arm64.leBytes64]; omega), hbsLen]; omega)
      (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hbsLen]; simp [Val.encodeLE, Arm64.leBytes64]; omega), hbsLen, MemW.bytes]; omega)) ?_
  dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
  try buf_pure
  have hbs1Eq : updateBytes (updateBytes bs0 0 (Val.encodeLE .w64 (.int .w64 piv))) (8 * pivIdx)
      (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bs0 0))) = bs1 := rfl
  rw [hbs1Eq]
  refine buf_step_load_at 1 (by rfl : vBase + 8#64 = vBase + BitVec.ofNat 64 8) rfl
    (BufCell.read_init_w32 _ _ _ _ (by omega) (by rw [hbs1Len]; omega)) ?_
  try buf_pure
  refine buf_step_load_at 1 (by rfl : vBase + 12#64 = vBase + BitVec.ofNat 64 12) rfl
    (BufCell.read_init_w32 _ _ _ _ (by omega) (by rw [hbs1Len]; omega)) ?_
  try buf_pure
  refine buf_step_load_at 1 (by simp : vBase = vBase + BitVec.ofNat 64 0) rfl
    (BufCell.read_init_w32 _ _ _ _ (by omega) (by rw [hbs1Len]; omega)) ?_
  try buf_pure
  refine buf_step_load_at 1 (by rfl : vBase + 4#64 = vBase + BitVec.ofNat 64 4) rfl
    (BufCell.read_init_w32 _ _ _ _ (by omega) (by rw [hbs1Len]; omega)) ?_
  try buf_pure
  rw [bvInsertBits_32_eq_word64 bs1 8]
  refine buf_step_store_at 0 (by rfl : ab 0 + 232#64 = ab 0 + BitVec.ofNat 64 232) (rfl : envGet _ _ = .int .w64 gap) rfl
    (BufCell.write_init_at _ _ _ _ _ (by omega) (by rw [hscrLen, MemW.bytes]; omega)) ?_
  dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
  try buf_pure
  let scr1 := writeBytesAt scr0 232 (Arm64.leBytes64 gap)
  have hscr1Eq : updateBytes scr0 232 (Val.encodeLE .w64 (.int .w64 gap)) = scr1 := rfl
  rw [hscr1Eq]
  have hscr1Len : scr1.length = 496 := by
    dsimp only [scr1]; rw [writeBytesAt_length (by rw [hscrLen, leBytes64_len']; omega), hscrLen]
  have hgapBytes : (scr1.drop 232).take 8 = Arm64.leBytes64 gap := by
    dsimp only [scr1]
    simpa [leBytes64_len'] using drop_take_writeBytesAt_same (bs := scr0) (off := 232) (patch := Arm64.leBytes64 gap)
      (by rw [hscrLen, leBytes64_len']; omega)
  have hpivLo : Arm64.word32OfBytesLE bs1 0 = piv.truncate 32 := by rw [word32OfBytesLE_eq_truncate_word64, hinv0.hpiv0]
  have hpivHi : Arm64.word32OfBytesLE bs1 4 = (piv >>> 32).truncate 32 := by rw [word32OfBytesLE_hi_eq_shr_word64, hinv0.hpiv0]
  rw [hpivLo, hpivHi, bv_ofNat_shl3 h8len, bv_sub_ofNat _ (by omega : 8 ≤ 8 * len)]
  -- Since len >= 33, 8*2 < 8*len - 8, so B85 always jumps to B88!
  have hInitLt : (vBase + BitVec.ofNat 64 16).ult (vBase + BitVec.ofNat 64 (8 * len - 8)) = true := by
    rw [bv_add_ult_of_noWrap (by omega) (by omega)]; simp; omega
  -- Tail loop B108..B109 -> B107 -> B110 -> B111 -> B70
  have hTail : ∀ rem cur numLe bs,
      cur + rem = len + 1 → 1 ≤ rem → cur ≤ len + 1 →
      LomutoInv pred len piv (sliceWords64 len bs0) (if cur ≤ len then cur else len) numLe gap bs →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 108
        [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
         .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim',
         .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
         .int .w64 ((piv.truncate 32).zeroExtend 64),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * cur)),
         .int .w64 (vBase + BitVec.ofNat 64 8),
         .int .w64 (((piv >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 numLe),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * (cur - 1)))] []
        [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bs] := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ h1; omega
    | succ rem' ih =>
      intro cur numLe bs hsum _ hcurLe hinv
      by_cases hlast : cur = len
      · subst cur
        simp only [Nat.le_refl, ↓reduceIte] at hinv
        have hfin := lomuto_finish hinv
        let bsFin := lomutoWrite bs numLe len gap
        let numLe' := numLe + if pred gap then 1 else 0
        -- B108: cur == len -> select gap at ab 0 + 232, compare piv vs gap
        have h107 : ∀ (bGap : Bool),
            (if bGap = true then (0#32 : BitVec 32) else 1#32) = (if pairLt64 piv gap then 1#32 else 0#32) →
            BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 107
              [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
               .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim',
               .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
               .int .w64 ((piv.truncate 32).zeroExtend 64),
               .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
               .bool bGap,
               .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
               .int .w64 (vBase + BitVec.ofNat 64 8),
               .int .w64 (((piv >>> 32).truncate 32).zeroExtend 64),
               .int .w64 (BitVec.ofNat 64 numLe),
               .int .w64 (vBase + BitVec.ofNat 64 (8 * (len - 1))),
               .int .w64 (ab 0 + BitVec.ofNat 64 232)] []
              [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bs] := by
          intro bGap hbGap
          buf_enter; buf_pure
          rw [bv_ofNat_shl3 (by have := hinv.hnumLe; omega), bv_add_ofNat, show 8 + 8 * numLe = 8 * (1 + numLe) by omega]
          refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; have := hinv.hnumLe; omega)) ?_
          buf_pure
          rw [hbGap]
          refine buf_step_store_at 1 rfl (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen, MemW.bytes]; omega)) ?_
          dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
          buf_pure
          refine buf_step_load_at 0 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [hscr1Len]; omega) (by rw [hscr1Len]; omega)) ?_
          buf_pure
          rw [word64OfBytesLE_gap hgapBytes]
          refine buf_step_store_at 1 (addr := vBase + BitVec.ofNat 64 (8 * (1 + numLe)))
            (by change vBase + 8#64 + (BitVec.ofNat 64 numLe <<< 3) = _; rw [bv_ofNat_shl3 (by have := hinv.hnumLe; omega), bv_add_ofNat, show 8 + 8 * numLe = 8 * (1 + numLe) by omega])
            (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen]; omega) (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen, MemW.bytes]; have := hinv.hnumLe; omega)) ?_
          dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
          buf_pure
          have hbsFinEq : updateBytes (updateBytes bs (8 * (len - 1)) (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bs (8 * (1 + numLe))))))
              (8 * (1 + numLe)) (Val.encodeLE .w64 (.int .w64 gap)) = bsFin := rfl
          rw [hbsFinEq, bv_xor1_bool, bv_zext_bool_add]
          have hDone : (vBase + BitVec.ofNat 64 (8 * len) == vBase + BitVec.ofNat 64 (8 * len)) = true := by simp
          simp only [hDone, ↓reduceIte]
          -- B110: bounds check numLe' < len
          buf_enter; buf_pure
          have hNotGe : ((BitVec.ofNat 64 len).ule (BitVec.ofNat 64 numLe')) = false := by
            rw [BitVec.ule_eq_decide]; simp [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
              Nat.mod_eq_of_lt (by have := hfin.2.1; omega : numLe' < 2 ^ 64)]; omega
          simp only [show numLe + (if (!pairLt64 piv gap) = true then 1 else 0) = numLe' from rfl, hNotGe, Bool.false_eq_true, ↓reduceIte]
          -- B111: swap 0 <-> numLe' and jump to B70
          buf_enter; buf_pure
          rw [bv_ofNat_shl3 (by have := hfin.2.1; omega)]
          refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [hfin.1]; omega) (by rw [hfin.1]; have := hfin.2.1; omega)) ?_
          refine buf_step_load_at 1 (by simp : vBase = vBase + BitVec.ofNat 64 0) rfl
            (BufCell.read_init_w64 _ _ _ _ (by rw [hfin.1]; omega) (by rw [hfin.1]; omega)) ?_
          buf_pure
          refine buf_step_store_at 1 (by simp : vBase = vBase + BitVec.ofNat 64 0) (rfl : envGet _ _ = .int .w64 _) rfl
            (BufCell.write_init_at _ _ _ _ _ (by rw [hfin.1]; omega) (by rw [hfin.1, MemW.bytes]; omega)) ?_
          dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
          buf_pure
          refine buf_step_store_at 1 (addr := vBase + BitVec.ofNat 64 (8 * numLe'))
            (by change vBase + (BitVec.ofNat 64 numLe' <<< 3) = _; rw [bv_ofNat_shl3 (by have := hfin.2.1; omega)]) (rfl : envGet _ _ = .int .w64 _) rfl
            (BufCell.write_init_at _ _ _ _ _ (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hfin.1, encodeLE_w64_len]; omega), hfin.1]; omega) (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hfin.1, encodeLE_w64_len]; omega), hfin.1, MemW.bytes]; have := hfin.2.1; omega)) ?_
          dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
          buf_pure
          let bsOut := swapElems64 bsFin 0 numLe'
          have hbsOutEq : updateBytes (updateBytes bsFin 0 (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bsFin (8 * numLe')))))
              (8 * numLe') (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bsFin 0))) = bsOut := rfl
          rw [hbsOutEq, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
            bv_sub_ofNat_eq (by have := hfin.2.1; omega) (by omega), bv_ofNat_shl3 (by have := hfin.2.1; omega)]
          have hsw := lomuto_swap_pivot hfin.1 hfin.2.1 hfin.2.2.1 hfin.2.2.2.1 hfin.2.2.2.2.1 hfin.2.2.2.2.2
          have hpermOut : List.Perm (decodeU32PairSlice bsOut) (decodeU32PairSlice bs0) := by
            rw [← sliceWords64_map_unpack64 hsw.1, ← sliceWords64_map_unpack64 hbsLen]
            exact hsw.2.2.1.map unpack64
          refine h70 numLe' scr1 bsOut _ _ hfin.2.1 hscr1Len hsw.1 hpermOut ?_ ?_
          · intro i hi
            have hpivDec : unpack64 piv = decodeU32PairAt bs0 pivIdx := unpack64_word64OfBytesLE bs0 pivIdx
            rw [← unpack64_word64OfBytesLE, ← hpivDec]
            by_cases hieq : i = numLe'
            · subst hieq; rw [hsw.2.1]
            · have hle1 : u32PairLe (unpack64 (Arm64.word64OfBytesLE bsOut (8 * i))) (unpack64 piv) := by
                have h := hsw.2.2.2.1 i (by omega)
                dsimp only [pred] at h
                rw [Bool.not_eq_true'] at h
                exact (pairLt64_eq_false_iff piv _).mp h
              have hbsOutLen : bsOut.length = 8 * len := hsw.1
              have hmem : decodeU32PairAt bsOut i ∈ decodeU32PairSlice bs0 := by
                apply hpermOut.subset
                rw [← decodeU32PairSlice_getElem_at bsOut i (by rw [decodeU32PairSlice_length_div, hbsOutLen]; omega)]
                exact List.getElem_mem (by rw [decodeU32PairSlice_length_div, hbsOutLen]; omega)
              have hle2 : u32PairLe (unpack64 piv) (unpack64 (Arm64.word64OfBytesLE bsOut (8 * i))) := by
                rw [hpivDec, unpack64_word64OfBytesLE]; exact hminPiv _ hmem
              exact u32PairLe_antisymm hle1 hle2
          · intro i hi1 hi2
            have h := hsw.2.2.2.2 i hi1 hi2
            simp only [pred, Bool.not_eq_false'] at h
            rw [← unpack64_word64OfBytesLE, ← unpack64_word64OfBytesLE]
            exact u32PairLe_of_lt ((pairLt64_eq_true_iff piv _).mp h)
        -- B108: select gap (ab 0 + 232) since cur == len
        buf_enter; buf_pure
        have hEqEnd : (vBase + BitVec.ofNat 64 (8 * len) == vBase + BitVec.ofNat 64 (8 * len)) = true := by simp
        simp only [hEqEnd, ↓reduceIte]
        refine buf_step_load_at 0 rfl rfl (BufCell.read_init_w32 _ _ _ _ (by rw [hscr1Len]; omega) (by rw [hscr1Len]; omega)) ?_
        buf_pure
        rw [word32OfBytesLE_gap_lo hgapBytes]
        by_cases hlo : piv.truncate 32 = gap.truncate 32
        · have hne : (piv.truncate 32 != gap.truncate 32) = false := by simp [hlo]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          -- B109: load gap.hi from ab 0 + 236
          buf_enter; buf_pure
          simp only [hEqEnd, ↓reduceIte]
          refine buf_step_load_at 0 (addr := ab 0 + BitVec.ofNat 64 236)
            (by change ab 0 + 232#64 + 4#64 = _; bv_solve) rfl
            (BufCell.read_init_w32 _ _ _ _ (by rw [hscr1Len]; omega) (by rw [hscr1Len]; omega)) ?_
          buf_pure
          rw [word32OfBytesLE_gap_hi hgapBytes]
          exact h107 _ (ule_sub_select_of_lo_eq piv gap hlo)
        · have hne : (piv.truncate 32 != gap.truncate 32) = true := by simp [hlo]
          simp only [hne, ↓reduceIte]
          exact h107 _ (ule_sub_select_of_lo_ne piv gap hlo)
      · -- cur < len: one more element in tail loop
        have hcurLt : cur < len := by omega
        simp only [show cur ≤ len by omega, ↓reduceIte] at hinv
        let w := Arm64.word64OfBytesLE bs (8 * cur)
        have hinv' := lomuto_step hinv hcurLt
        have hNeEnd : (vBase + BitVec.ofNat 64 (8 * cur) == vBase + BitVec.ofNat 64 (8 * len)) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have hsub : BitVec.ofNat 64 (8 * len) - BitVec.ofNat 64 (8 * cur) = 0#64 := by bv_solve
          rw [bv_sub_ofNat_eq (by omega) (by omega)] at hsub
          have := congrArg BitVec.toNat hsub
          simp [Nat.mod_eq_of_lt (by omega : 8 * len - 8 * cur < 2 ^ 64)] at this; omega
        have h107 : ∀ (bCur : Bool),
            (if bCur = true then (0#32 : BitVec 32) else 1#32) = (if pairLt64 piv w then 1#32 else 0#32) →
            BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 107
              [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
               .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim',
               .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
               .int .w64 ((piv.truncate 32).zeroExtend 64),
               .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
               .bool bCur,
               .int .w64 (vBase + BitVec.ofNat 64 (8 * cur)),
               .int .w64 (vBase + BitVec.ofNat 64 8),
               .int .w64 (((piv >>> 32).truncate 32).zeroExtend 64),
               .int .w64 (BitVec.ofNat 64 numLe),
               .int .w64 (vBase + BitVec.ofNat 64 (8 * (cur - 1))),
               .int .w64 (vBase + BitVec.ofNat 64 (8 * cur))] []
              [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bs] := by
          intro bCur hbCur
          buf_enter; buf_pure
          rw [bv_ofNat_shl3 (by have := hinv.hnumLe; omega), bv_add_ofNat, show 8 + 8 * numLe = 8 * (1 + numLe) by omega]
          refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; have := hinv.hnumLe; omega)) ?_
          buf_pure
          rw [hbCur]
          refine buf_step_store_at 1 rfl (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen, MemW.bytes]; omega)) ?_
          dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
          buf_pure
          refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen]; omega) (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen]; omega)) ?_
          buf_pure
          have hwUnchanged : Arm64.word64OfBytesLE (updateBytes bs (8 * (cur - 1)) (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bs (8 * (1 + numLe)))))) (8 * cur) = w := by
            rw [updateBytes_eq_writeBytesAt]
            exact word64OfBytesLE_writeBytesAt_disjoint (by rw [hinv.hbsLen, encodeLE_w64_len]; omega) (Or.inr (by rw [encodeLE_w64_len]; have := hinv.hcurLo; omega))
          rw [hwUnchanged]
          refine buf_step_store_at 1 (addr := vBase + BitVec.ofNat 64 (8 * (1 + numLe)))
            (by change vBase + 8#64 + (BitVec.ofNat 64 numLe <<< 3) = _; rw [bv_ofNat_shl3 (by have := hinv.hnumLe; omega), bv_add_ofNat, show 8 + 8 * numLe = 8 * (1 + numLe) by omega])
            (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen]; omega) (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen, MemW.bytes]; have := hinv.hnumLe; omega)) ?_
          dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
          buf_pure
          have hbs'Eq : updateBytes (updateBytes bs (8 * (cur - 1)) (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bs (8 * (1 + numLe))))))
              (8 * (1 + numLe)) (Val.encodeLE .w64 (.int .w64 w)) = lomutoWrite bs numLe cur w := rfl
          rw [hbs'Eq, bv_xor1_bool, bv_zext_bool_add, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_add_ofNat,
              show 8 * cur + 8 = 8 * (cur + 1) by omega]
          simp only [hNeEnd, Bool.false_eq_true, ↓reduceIte]
          have hcur1 : cur + 1 - 1 = cur := by omega
          have hinv'' : LomutoInv pred len piv (sliceWords64 len bs0) (cur + 1)
              (numLe + if (!pairLt64 piv w) = true then 1 else 0) gap (lomutoWrite bs numLe cur w) := hinv'
          simpa [hcur1, show cur + 1 ≤ len by omega] using ih (cur + 1) (numLe + if (!pairLt64 piv w) = true then 1 else 0)
            (lomutoWrite bs numLe cur w) (by omega) (by omega) (by omega) (by simpa [show cur + 1 ≤ len by omega] using hinv'')
        buf_enter; buf_pure
        simp only [hNeEnd, Bool.false_eq_true, ↓reduceIte]
        refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w32 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; omega)) ?_
        buf_pure
        rw [word32OfBytesLE_eq_truncate_word64]
        by_cases hlo : piv.truncate 32 = w.truncate 32
        · have hne : (piv.truncate 32 != w.truncate 32) = false := by simp [hlo]
          simp only [show Arm64.word64OfBytesLE bs (8 * cur) = w from rfl, hne, Bool.false_eq_true, ↓reduceIte]
          buf_enter; buf_pure
          simp only [hNeEnd, Bool.false_eq_true, ↓reduceIte]
          refine buf_step_load_at 1 (addr := vBase + BitVec.ofNat 64 (8 * cur + 4))
            (by change vBase + BitVec.ofNat 64 (8 * cur) + 4#64 = _; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat]) rfl
            (BufCell.read_init_w32 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; omega)) ?_
          buf_pure
          rw [word32OfBytesLE_hi_eq_shr_word64]
          exact h107 _ (ule_sub_select_of_lo_eq piv w hlo)
        · have hne : (piv.truncate 32 != w.truncate 32) = true := by simp [hlo]
          simp only [show Arm64.word64OfBytesLE bs (8 * cur) = w from rfl, hne, ↓reduceIte]
          exact h107 _ (ule_sub_select_of_lo_ne piv w hlo)
  -- Main unrolled 2-step loop B88..B91, B87 -> B106 -> B108
  have hMain : ∀ rem cur numLe bs,
      len - 1 ≤ cur + 2 * rem → cur < len - 1 →
      LomutoInv pred len piv (sliceWords64 len bs0) cur numLe gap bs →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 88
        [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
         .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim',
         .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
         .int .w64 ((piv.truncate 32).zeroExtend 64),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * cur)),
         .int .w64 (vBase + BitVec.ofNat 64 8),
         .int .w64 (((piv >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 numLe),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * len - 8))] []
        [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bs] := by
    intro rem
    induction rem with
    | zero => intro cur _ _ _ h1 h2; omega
    | succ rem' ih =>
      intro cur numLe bs hrem hcurLt1 hinv
      let w0 := Arm64.word64OfBytesLE bs (8 * cur)
      let bsA := lomutoWrite bs numLe cur w0
      let numLeA := numLe + if pred w0 then 1 else 0
      have hinvA := lomuto_step hinv (by omega)
      let w1 := Arm64.word64OfBytesLE bsA (8 * (cur + 1))
      let bsB := lomutoWrite bsA numLeA (cur + 1) w1
      let numLeB := numLeA + if pred w1 then 1 else 0
      have hinvB := lomuto_step hinvA (by omega)
      have h87 : ∀ (b1 : Bool),
          (if b1 = true then (0#32 : BitVec 32) else 1#32) = (if pairLt64 piv w1 then 1#32 else 0#32) →
          BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 87
            [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
             .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim',
             .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
             .int .w64 ((piv.truncate 32).zeroExtend 64),
             .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
             .bool b1,
             .int .w64 (vBase + BitVec.ofNat 64 (8 * cur)),
             .int .w64 (vBase + BitVec.ofNat 64 8),
             .int .w64 (((piv >>> 32).truncate 32).zeroExtend 64),
             .int .w64 (BitVec.ofNat 64 numLe),
             .int .w64 (vBase + BitVec.ofNat 64 (8 * len - 8)),
             .int .w64 ((if pairLt64 piv w0 then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] []
            [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bsA] := by
        intro b1 hb1
        buf_enter; buf_pure
        have hnumALe : numLeA + 2 ≤ cur + 1 := hinvA.hnumLe
        have hnumAEq : numLe + (if (!pairLt64 piv w0) = true then 1 else 0) = numLeA := rfl
        have hnumBEq : numLeA + (if (!pairLt64 piv w1) = true then 1 else 0) = numLeB := rfl
        rw [hb1, bv_xor1_bool, bv_zext_bool_add, hnumAEq, bv_ofNat_shl3 (by omega), bv_add_ofNat,
          show 8 + 8 * numLeA = 8 * (1 + numLeA) by omega]
        refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [hinvA.hbsLen]; omega) (by rw [hinvA.hbsLen]; omega)) ?_
        refine buf_step_store_at 1 rfl (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [hinvA.hbsLen]; omega) (by rw [hinvA.hbsLen, MemW.bytes]; omega)) ?_
        dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
        buf_pure
        refine buf_step_load_at 1 (addr := vBase + BitVec.ofNat 64 (8 * (cur + 1)))
          (by change vBase + BitVec.ofNat 64 (8 * cur) + 8#64 = _; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_add_ofNat, show 8 * cur + 8 = 8 * (cur + 1) by omega]) rfl
          (BufCell.read_init_w64 _ _ _ _ (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinvA.hbsLen, encodeLE_w64_len]; omega), hinvA.hbsLen]; omega) (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinvA.hbsLen, encodeLE_w64_len]; omega), hinvA.hbsLen]; omega)) ?_
        buf_pure
        have hw1Unchanged : Arm64.word64OfBytesLE (updateBytes bsA (8 * cur) (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bsA (8 * (1 + numLeA)))))) (8 * (cur + 1)) = w1 := by
          rw [updateBytes_eq_writeBytesAt]
          exact word64OfBytesLE_writeBytesAt_disjoint (by rw [hinvA.hbsLen, encodeLE_w64_len]; omega) (Or.inr (by rw [encodeLE_w64_len]; omega))
        rw [hw1Unchanged]
        refine buf_step_store_at 1 (addr := vBase + BitVec.ofNat 64 (8 * (1 + numLeA)))
          (by change vBase + 8#64 + (BitVec.ofNat 64 numLeA <<< 3) = _; rw [bv_ofNat_shl3 (by omega), bv_add_ofNat, show 8 + 8 * numLeA = 8 * (1 + numLeA) by omega])
          (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinvA.hbsLen, encodeLE_w64_len]; omega), hinvA.hbsLen]; omega) (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinvA.hbsLen, encodeLE_w64_len]; omega), hinvA.hbsLen, MemW.bytes]; omega)) ?_
        dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
        buf_pure
        have hbsBEq : updateBytes (updateBytes bsA (8 * cur) (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bsA (8 * (1 + numLeA))))))
            (8 * (1 + numLeA)) (Val.encodeLE .w64 (.int .w64 w1)) = bsB := by
          dsimp only [bsB, lomutoWrite]; rw [show cur + 1 - 1 = cur by omega]; rfl
        rw [hbsBEq, bv_xor1_bool, bv_zext_bool_add, hnumBEq, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv_add_ofNat, show 8 * cur + 16 = 8 * (cur + 2) by omega]
        by_cases hcont : cur + 2 < len - 1
        · have hgeFalse : (vBase + BitVec.ofNat 64 (8 * len - 8)).ule (vBase + BitVec.ofNat 64 (8 * (cur + 2))) = false := by
            rw [bv_add_ule_of_noWrap (by omega) (by omega)]; simp; omega
          simp only [hgeFalse, Bool.false_eq_true, ↓reduceIte]
          exact ih (cur + 2) numLeB bsB (by omega) hcont hinvB
        · have hgeTrue : (vBase + BitVec.ofNat 64 (8 * len - 8)).ule (vBase + BitVec.ofNat 64 (8 * (cur + 2))) = true := by
            rw [bv_add_ule_of_noWrap (by omega) (by omega)]; simp; omega
          simp only [hgeTrue, ↓reduceIte]
          -- B106 -> B108
          buf_enter; buf_pure
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_sub_ofNat _ (by omega : 8 ≤ 8 * (cur + 2)),
              show 8 * (cur + 2) - 8 = 8 * (cur + 2 - 1) by omega]
          exact hTail (len + 1 - (cur + 2)) (cur + 2) numLeB bsB (by omega) (by omega) (by omega)
            (by simpa [show cur + 2 ≤ len by omega] using hinvB)
      have h90 : ∀ (b0 : Bool),
          (if b0 = true then (0#32 : BitVec 32) else 1#32) = (if pairLt64 piv w0 then 1#32 else 0#32) →
          BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 90
            [.int .w64 (vBase + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 p1,
             .int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim',
             .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
             .int .w64 ((piv.truncate 32).zeroExtend 64),
             .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
             .bool b0,
             .int .w64 (vBase + BitVec.ofNat 64 (8 * cur)),
             .int .w64 (vBase + BitVec.ofNat 64 8),
             .int .w64 (((piv >>> 32).truncate 32).zeroExtend 64),
             .int .w64 (BitVec.ofNat 64 numLe),
             .int .w64 (vBase + BitVec.ofNat 64 (8 * len - 8))] []
            [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bs] := by
        intro b0 hb0
        buf_enter; buf_pure
        rw [bv_ofNat_shl3 (by have := hinv.hnumLe; omega), bv_add_ofNat, show 8 + 8 * numLe = 8 * (1 + numLe) by omega]
        refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; have := hinv.hnumLe; omega)) ?_
        try buf_pure
        refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; omega)) ?_
        buf_pure
        rw [hb0, bv_add_neg8 _ (by have := hinv.hcurLo; omega), show 8 * cur - 8 = 8 * (cur - 1) by have := hinv.hcurLo; omega]
        refine buf_step_store_at 1 rfl (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen, MemW.bytes]; omega)) ?_
        dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
        buf_pure
        refine buf_step_store_at 1 (addr := vBase + BitVec.ofNat 64 (8 * (1 + numLe)))
          (by change vBase + 8#64 + (BitVec.ofNat 64 numLe <<< 3) = _; rw [bv_ofNat_shl3 (by have := hinv.hnumLe; omega), bv_add_ofNat, show 8 + 8 * numLe = 8 * (1 + numLe) by omega])
          (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen]; omega) (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen, MemW.bytes]; have := hinv.hnumLe; omega)) ?_
        dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
        buf_pure
        have hbsAEq : updateBytes (updateBytes bs (8 * (cur - 1)) (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bs (8 * (1 + numLe))))))
            (8 * (1 + numLe)) (Val.encodeLE .w64 (.int .w64 w0)) = bsA := rfl
        rw [hbsAEq, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_add_ofNat, show 8 * cur + 8 = 8 * (cur + 1) by omega]
        refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w32 _ _ _ _ (by rw [hinvA.hbsLen]; omega) (by rw [hinvA.hbsLen]; omega)) ?_
        buf_pure
        rw [word32OfBytesLE_eq_truncate_word64]
        by_cases hlo1 : piv.truncate 32 = w1.truncate 32
        · have hne1 : (piv.truncate 32 != w1.truncate 32) = false := by simp [hlo1]
          simp only [show Arm64.word64OfBytesLE bsA (8 * (cur + 1)) = w1 from rfl, hne1, Bool.false_eq_true, ↓reduceIte]
          buf_enter; buf_pure
          refine buf_step_load_at 1 (addr := vBase + BitVec.ofNat 64 (8 * (cur + 1) + 4))
            (by change vBase + BitVec.ofNat 64 (8 * cur) + 12#64 = _; rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, bv_add_ofNat, show 8 * cur + 12 = 8 * (cur + 1) + 4 by omega]) rfl
            (BufCell.read_init_w32 _ _ _ _ (by rw [hinvA.hbsLen]; omega) (by rw [hinvA.hbsLen]; omega)) ?_
          buf_pure
          rw [word32OfBytesLE_hi_eq_shr_word64]
          exact h87 _ (ule_sub_select_of_lo_eq piv w1 hlo1)
        · have hne1 : (piv.truncate 32 != w1.truncate 32) = true := by simp [hlo1]
          simp only [show Arm64.word64OfBytesLE bsA (8 * (cur + 1)) = w1 from rfl, hne1, ↓reduceIte]
          exact h87 _ (ule_sub_select_of_lo_ne piv w1 hlo1)
      -- B88: compare piv vs w0
      buf_enter; try buf_pure
      refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w32 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; omega)) ?_
      buf_pure
      rw [word32OfBytesLE_eq_truncate_word64]
      by_cases hlo0 : piv.truncate 32 = w0.truncate 32
      · have hne0 : (piv.truncate 32 != w0.truncate 32) = false := by simp [hlo0]
        simp only [show Arm64.word64OfBytesLE bs (8 * cur) = w0 from rfl, hne0, Bool.false_eq_true, ↓reduceIte]
        buf_enter; buf_pure
        refine buf_step_load_at 1 (addr := vBase + BitVec.ofNat 64 (8 * cur + 4))
          (by change vBase + BitVec.ofNat 64 (8 * cur) + 4#64 = _; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat]) rfl
          (BufCell.read_init_w32 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; omega)) ?_
        buf_pure
        rw [word32OfBytesLE_hi_eq_shr_word64]
        exact h90 _ (ule_sub_select_of_lo_eq piv w0 hlo0)
      · have hne0 : (piv.truncate 32 != w0.truncate 32) = true := by simp [hlo0]
        simp only [show Arm64.word64OfBytesLE bs (8 * cur) = w0 from rfl, hne0, ↓reduceIte]
        exact h90 _ (ule_sub_select_of_lo_ne piv w0 hlo0)
  simp only [hInitLt, ↓reduceIte]
  exact hMain (len / 2) 2 0 bs1 (by omega) (by omega) hinv0

/-- Normal partition pre-call (`blk 93..104` → `blk 105`) in Tier-1 `BufReaches`. -/
public theorem partitionNormalPreCallBuf_ok
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {vBase isLess ancPtr lim' : BitVec 64} {len pivIdx : Nat} {scr0 bs0 : List (BitVec 8)}
    {Stop : StepOutcome → BufMem → Prop}
    (hlen33 : 33 ≤ len) (h8len : 8 * len < 2 ^ 64) (hpiv : pivIdx < len)
    (hscrLen : scr0.length = 496) (hbsLen : bs0.length = 8 * len)
    (hvb : vBase.toNat + 8 * len < 2 ^ 64)
    (h105 : ∀ numLt scr1 bsFin, numLt < len → scr1.length = 496 → bsFin.length = 8 * len →
      Arm64.word64OfBytesLE bsFin 0 = Arm64.word64OfBytesLE bs0 (8 * pivIdx) →
      List.Perm (sliceWords64 len bsFin) (sliceWords64 len bs0) →
      (∀ i, 1 ≤ i → i < 1 + numLt → pairLt64 (Arm64.word64OfBytesLE bsFin (8 * i)) (Arm64.word64OfBytesLE bs0 (8 * pivIdx)) = true) →
      (∀ i, 1 + numLt ≤ i → i < len → pairLt64 (Arm64.word64OfBytesLE bsFin (8 * i)) (Arm64.word64OfBytesLE bs0 (8 * pivIdx)) = false) →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 105
        [.int .w64 (BitVec.ofNat 64 numLt), .int .w64 (BitVec.ofNat 64 len),
         .int .w64 vBase, .int .w64 isLess, .int .w64 lim', .int .w64 ancPtr,
         .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232)] []
        [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bsFin]) :
    BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 93
      [.int .w64 (BitVec.ofNat 64 len), .int .w64 vBase, .int .w64 isLess, .int .w64 lim',
       .int .w64 ancPtr, .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
       .int .w64 (BitVec.ofNat 64 (8 * pivIdx))] []
      [BufCell.init (ab 0) .full scr0, BufCell.init vBase .full bs0] := by
  let piv := Arm64.word64OfBytesLE bs0 (8 * pivIdx)
  let pred : BitVec 64 → Bool := fun w => pairLt64 w piv
  let bs1 := swapElems64 bs0 0 pivIdx
  let gap := Arm64.word64OfBytesLE bs1 8
  have hinv0 : LomutoInv pred len piv (sliceWords64 len bs0) 2 0 gap bs1 := lomuto_init (by omega) hbsLen hpiv
  have hbs1Len : bs1.length = 8 * len := hinv0.hbsLen
  -- Step B93: swap 0 <-> pivIdx, stash gap at ab 0 + 232
  buf_enter; try buf_pure
  refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by omega) (by rw [hbsLen]; omega)) ?_
  try buf_pure
  refine buf_step_load_at 1 (by simp : vBase = vBase + BitVec.ofNat 64 0) rfl
    (BufCell.read_init_w64 _ _ _ _ (by omega) (by rw [hbsLen]; omega)) ?_
  try buf_pure
  refine buf_step_store_at 1 (by simp : vBase = vBase + BitVec.ofNat 64 0) (rfl : envGet _ _ = .int .w64 piv) rfl
    (BufCell.write_init_at _ _ _ _ _ (by omega) (by rw [hbsLen, MemW.bytes]; omega)) ?_
  dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
  try buf_pure
  refine buf_step_store_at 1 rfl (rfl : envGet _ _ = .int .w64 (Arm64.word64OfBytesLE bs0 0)) rfl
    (BufCell.write_init_at vBase (updateBytes bs0 0 (Val.encodeLE .w64 (.int .w64 piv))) (8 * pivIdx) .w64 _
      (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hbsLen]; simp [Val.encodeLE, Arm64.leBytes64]; omega), hbsLen]; omega)
      (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hbsLen]; simp [Val.encodeLE, Arm64.leBytes64]; omega), hbsLen, MemW.bytes]; omega)) ?_
  dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
  try buf_pure
  have hbs1Eq : updateBytes (updateBytes bs0 0 (Val.encodeLE .w64 (.int .w64 piv))) (8 * pivIdx)
      (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bs0 0))) = bs1 := rfl
  rw [hbs1Eq]
  refine buf_step_load_at 1 (by simp : vBase = vBase + BitVec.ofNat 64 0) rfl
    (BufCell.read_init_w32 _ _ _ _ (by omega) (by rw [hbs1Len]; omega)) ?_
  try buf_pure
  refine buf_step_load_at 1 (by rfl : vBase + 4#64 = vBase + BitVec.ofNat 64 4) rfl
    (BufCell.read_init_w32 _ _ _ _ (by omega) (by rw [hbs1Len]; omega)) ?_
  try buf_pure
  refine buf_step_load_at 1 (by rfl : vBase + 8#64 = vBase + BitVec.ofNat 64 8) rfl
    (BufCell.read_init_w32 _ _ _ _ (by omega) (by rw [hbs1Len]; omega)) ?_
  try buf_pure
  refine buf_step_load_at 1 (by rfl : vBase + 12#64 = vBase + BitVec.ofNat 64 12) rfl
    (BufCell.read_init_w32 _ _ _ _ (by omega) (by rw [hbs1Len]; omega)) ?_
  try buf_pure
  rw [bvInsertBits_32_eq_word64 bs1 8]
  refine buf_step_store_at 0 (by rfl : ab 0 + 232#64 = ab 0 + BitVec.ofNat 64 232) (rfl : envGet _ _ = .int .w64 gap) rfl
    (BufCell.write_init_at _ _ _ _ _ (by omega) (by rw [hscrLen, MemW.bytes]; omega)) ?_
  dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
  try buf_pure
  let scr1 := writeBytesAt scr0 232 (Arm64.leBytes64 gap)
  have hscr1Eq : updateBytes scr0 232 (Val.encodeLE .w64 (.int .w64 gap)) = scr1 := rfl
  rw [hscr1Eq]
  have hscr1Len : scr1.length = 496 := by
    dsimp only [scr1]; rw [writeBytesAt_length (by rw [hscrLen, leBytes64_len']; omega), hscrLen]
  have hgapBytes : (scr1.drop 232).take 8 = Arm64.leBytes64 gap := by
    dsimp only [scr1]
    simpa [leBytes64_len'] using drop_take_writeBytesAt_same (bs := scr0) (off := 232) (patch := Arm64.leBytes64 gap)
      (by rw [hscrLen, leBytes64_len']; omega)
  have hpivLo : Arm64.word32OfBytesLE bs1 0 = piv.truncate 32 := by rw [word32OfBytesLE_eq_truncate_word64, hinv0.hpiv0]
  have hpivHi : Arm64.word32OfBytesLE bs1 4 = (piv >>> 32).truncate 32 := by rw [word32OfBytesLE_hi_eq_shr_word64, hinv0.hpiv0]
  rw [hpivLo, hpivHi, bv_ofNat_shl3 h8len, bv_sub_ofNat _ (by omega : 8 ≤ 8 * len)]
  have hInitLt : (vBase + BitVec.ofNat 64 16).ult (vBase + BitVec.ofNat 64 (8 * len - 8)) = true := by
    rw [bv_add_ult_of_noWrap (by omega) (by omega)]; simp; omega
  -- Tail loop B102..B103 -> B101 -> B104 -> B105
  have hTail : ∀ rem cur numLt bs,
      cur + rem = len + 1 → 1 ≤ rem → cur ≤ len + 1 →
      LomutoInv pred len piv (sliceWords64 len bs0) (if cur ≤ len then cur else len) numLt gap bs →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 102
        [.int .w64 (BitVec.ofNat 64 numLt), .int .w64 (BitVec.ofNat 64 len),
         .int .w64 vBase, .int .w64 isLess, .int .w64 lim', .int .w64 ancPtr,
         .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
         .int .w64 ((piv.truncate 32).zeroExtend 64),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * cur)),
         .int .w64 (vBase + BitVec.ofNat 64 8),
         .int .w64 (((piv >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * (cur - 1)))] []
        [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bs] := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ h1; omega
    | succ rem' ih =>
      intro cur numLt bs hsum _ hcurLe hinv
      by_cases hlast : cur = len
      · subst cur
        simp only [Nat.le_refl, ↓reduceIte] at hinv
        have hfin := lomuto_finish hinv
        let bsFin := lomutoWrite bs numLt len gap
        let numLt' := numLt + if pred gap then 1 else 0
        have h101 : ∀ (bGap : Bool),
            (if bGap = true then (0#32 : BitVec 32) else 1#32) = (if pairLt64 gap piv then 1#32 else 0#32) →
            BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 101
              [.int .w64 (BitVec.ofNat 64 numLt), .int .w64 (BitVec.ofNat 64 len),
               .int .w64 vBase, .int .w64 isLess, .int .w64 lim', .int .w64 ancPtr,
               .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
               .int .w64 ((piv.truncate 32).zeroExtend 64),
               .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
               .bool bGap,
               .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
               .int .w64 (vBase + BitVec.ofNat 64 8),
               .int .w64 (((piv >>> 32).truncate 32).zeroExtend 64),
               .int .w64 (vBase + BitVec.ofNat 64 (8 * (len - 1))),
               .int .w64 (ab 0 + BitVec.ofNat 64 232)] []
              [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bs] := by
          intro bGap hbGap
          buf_enter; buf_pure
          rw [bv_ofNat_shl3 (by have := hinv.hnumLe; omega), bv_add_ofNat, show 8 + 8 * numLt = 8 * (1 + numLt) by omega]
          refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; have := hinv.hnumLe; omega)) ?_
          buf_pure
          rw [hbGap]
          refine buf_step_store_at 1 rfl (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen, MemW.bytes]; omega)) ?_
          dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
          try buf_pure
          refine buf_step_load_at 0 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [hscr1Len]; omega) (by rw [hscr1Len]; omega)) ?_
          buf_pure
          rw [word64OfBytesLE_gap hgapBytes]
          refine buf_step_store_at 1 (addr := vBase + BitVec.ofNat 64 (8 * (1 + numLt)))
            (by change vBase + 8#64 + (BitVec.ofNat 64 numLt <<< 3) = _; rw [bv_ofNat_shl3 (by have := hinv.hnumLe; omega), bv_add_ofNat, show 8 + 8 * numLt = 8 * (1 + numLt) by omega])
            (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen]; omega) (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen, MemW.bytes]; have := hinv.hnumLe; omega)) ?_
          dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
          buf_pure
          have hbsFinEq : updateBytes (updateBytes bs (8 * (len - 1)) (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bs (8 * (1 + numLt))))))
              (8 * (1 + numLt)) (Val.encodeLE .w64 (.int .w64 gap)) = bsFin := rfl
          rw [hbsFinEq, bv_zext_bool_add]
          have hDone : (vBase + BitVec.ofNat 64 (8 * len) == vBase + BitVec.ofNat 64 (8 * len)) = true := by simp
          simp only [show numLt + (if pairLt64 gap piv = true then 1 else 0) = numLt' from rfl, hDone, ↓reduceIte]
          -- B104 -> B105
          buf_enter; buf_pure
          have hNotGe : ((BitVec.ofNat 64 len).ule (BitVec.ofNat 64 numLt')) = false := by
            rw [BitVec.ule_eq_decide]; simp [Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
              Nat.mod_eq_of_lt (by have := hfin.2.1; omega : numLt' < 2 ^ 64)]; omega
          simp only [hNotGe, Bool.false_eq_true, ↓reduceIte]
          exact h105 numLt' scr1 bsFin hfin.2.1 hscr1Len hfin.1 hfin.2.2.1 hfin.2.2.2.1 hfin.2.2.2.2.1 hfin.2.2.2.2.2
        buf_enter; buf_pure
        have hEqEnd : (vBase + BitVec.ofNat 64 (8 * len) == vBase + BitVec.ofNat 64 (8 * len)) = true := by simp
        simp only [hEqEnd, ↓reduceIte]
        refine buf_step_load_at 0 rfl rfl (BufCell.read_init_w32 _ _ _ _ (by rw [hscr1Len]; omega) (by rw [hscr1Len]; omega)) ?_
        buf_pure
        rw [word32OfBytesLE_gap_lo hgapBytes]
        by_cases hlo : gap.truncate 32 = piv.truncate 32
        · have hne : (gap.truncate 32 != piv.truncate 32) = false := by simp [hlo]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          buf_enter; buf_pure
          simp only [hEqEnd, ↓reduceIte]
          refine buf_step_load_at 0 (addr := ab 0 + BitVec.ofNat 64 236)
            (by change ab 0 + 232#64 + 4#64 = _; bv_solve) rfl
            (BufCell.read_init_w32 _ _ _ _ (by rw [hscr1Len]; omega) (by rw [hscr1Len]; omega)) ?_
          buf_pure
          rw [word32OfBytesLE_gap_hi hgapBytes]
          exact h101 _ (ule_sub_select_of_lo_eq gap piv hlo)
        · have hne : (gap.truncate 32 != piv.truncate 32) = true := by simp [hlo]
          simp only [hne, ↓reduceIte]
          exact h101 _ (ule_sub_select_of_lo_ne gap piv hlo)
      · have hcurLt : cur < len := by omega
        simp only [show cur ≤ len by omega, ↓reduceIte] at hinv
        let w := Arm64.word64OfBytesLE bs (8 * cur)
        have hinv' := lomuto_step hinv hcurLt
        have hNeEnd : (vBase + BitVec.ofNat 64 (8 * cur) == vBase + BitVec.ofNat 64 (8 * len)) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have hsub : BitVec.ofNat 64 (8 * len) - BitVec.ofNat 64 (8 * cur) = 0#64 := by bv_solve
          rw [bv_sub_ofNat_eq (by omega) (by omega)] at hsub
          have := congrArg BitVec.toNat hsub
          simp [Nat.mod_eq_of_lt (by omega : 8 * len - 8 * cur < 2 ^ 64)] at this; omega
        have h101 : ∀ (bCur : Bool),
            (if bCur = true then (0#32 : BitVec 32) else 1#32) = (if pairLt64 w piv then 1#32 else 0#32) →
            BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 101
              [.int .w64 (BitVec.ofNat 64 numLt), .int .w64 (BitVec.ofNat 64 len),
               .int .w64 vBase, .int .w64 isLess, .int .w64 lim', .int .w64 ancPtr,
               .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
               .int .w64 ((piv.truncate 32).zeroExtend 64),
               .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
               .bool bCur,
               .int .w64 (vBase + BitVec.ofNat 64 (8 * cur)),
               .int .w64 (vBase + BitVec.ofNat 64 8),
               .int .w64 (((piv >>> 32).truncate 32).zeroExtend 64),
               .int .w64 (vBase + BitVec.ofNat 64 (8 * (cur - 1))),
               .int .w64 (vBase + BitVec.ofNat 64 (8 * cur))] []
              [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bs] := by
          intro bCur hbCur
          buf_enter; buf_pure
          rw [bv_ofNat_shl3 (by have := hinv.hnumLe; omega), bv_add_ofNat, show 8 + 8 * numLt = 8 * (1 + numLt) by omega]
          refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; have := hinv.hnumLe; omega)) ?_
          buf_pure
          rw [hbCur]
          refine buf_step_store_at 1 rfl (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen, MemW.bytes]; omega)) ?_
          dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
          try buf_pure
          refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen]; omega) (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen]; omega)) ?_
          buf_pure
          have hwUnchanged : Arm64.word64OfBytesLE (updateBytes bs (8 * (cur - 1)) (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bs (8 * (1 + numLt)))))) (8 * cur) = w := by
            rw [updateBytes_eq_writeBytesAt]
            exact word64OfBytesLE_writeBytesAt_disjoint (by rw [hinv.hbsLen, encodeLE_w64_len]; omega) (Or.inr (by rw [encodeLE_w64_len]; have := hinv.hcurLo; omega))
          rw [hwUnchanged]
          refine buf_step_store_at 1 (addr := vBase + BitVec.ofNat 64 (8 * (1 + numLt)))
            (by change vBase + 8#64 + (BitVec.ofNat 64 numLt <<< 3) = _; rw [bv_ofNat_shl3 (by have := hinv.hnumLe; omega), bv_add_ofNat, show 8 + 8 * numLt = 8 * (1 + numLt) by omega])
            (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen]; omega) (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen, MemW.bytes]; have := hinv.hnumLe; omega)) ?_
          dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
          buf_pure
          have hbs'Eq : updateBytes (updateBytes bs (8 * (cur - 1)) (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bs (8 * (1 + numLt))))))
              (8 * (1 + numLt)) (Val.encodeLE .w64 (.int .w64 w)) = lomutoWrite bs numLt cur w := rfl
          rw [hbs'Eq, bv_zext_bool_add, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_add_ofNat,
              show 8 * cur + 8 = 8 * (cur + 1) by omega]
          simp only [hNeEnd, Bool.false_eq_true, ↓reduceIte]
          have hcur1 : cur + 1 - 1 = cur := by omega
          simpa [hcur1, show cur + 1 ≤ len by omega] using ih (cur + 1) (numLt + if pairLt64 w piv = true then 1 else 0)
            (lomutoWrite bs numLt cur w) (by omega) (by omega) (by omega) (by simpa [show cur + 1 ≤ len by omega] using hinv')
        buf_enter; buf_pure
        simp only [hNeEnd, Bool.false_eq_true, ↓reduceIte]
        refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w32 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; omega)) ?_
        buf_pure
        rw [word32OfBytesLE_eq_truncate_word64]
        by_cases hlo : w.truncate 32 = piv.truncate 32
        · have hne : (w.truncate 32 != piv.truncate 32) = false := by simp [hlo]
          simp only [show Arm64.word64OfBytesLE bs (8 * cur) = w from rfl, hne, Bool.false_eq_true, ↓reduceIte]
          buf_enter; buf_pure
          simp only [hNeEnd, Bool.false_eq_true, ↓reduceIte]
          refine buf_step_load_at 1 (addr := vBase + BitVec.ofNat 64 (8 * cur + 4))
            (by change vBase + BitVec.ofNat 64 (8 * cur) + 4#64 = _; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat]) rfl
            (BufCell.read_init_w32 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; omega)) ?_
          buf_pure
          rw [word32OfBytesLE_hi_eq_shr_word64]
          exact h101 _ (ule_sub_select_of_lo_eq w piv hlo)
        · have hne : (w.truncate 32 != piv.truncate 32) = true := by simp [hlo]
          simp only [show Arm64.word64OfBytesLE bs (8 * cur) = w from rfl, hne, ↓reduceIte]
          exact h101 _ (ule_sub_select_of_lo_ne w piv hlo)
  -- Main unrolled 2-step loop B96..B99, B95 -> B100 -> B102
  have hMain : ∀ rem cur numLt bs,
      len - 1 ≤ cur + 2 * rem → cur < len - 1 →
      LomutoInv pred len piv (sliceWords64 len bs0) cur numLt gap bs →
      BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 96
        [.int .w64 (BitVec.ofNat 64 numLt), .int .w64 (BitVec.ofNat 64 len),
         .int .w64 vBase, .int .w64 isLess, .int .w64 lim', .int .w64 ancPtr,
         .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
         .int .w64 ((piv.truncate 32).zeroExtend 64),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * cur)),
         .int .w64 (vBase + BitVec.ofNat 64 8),
         .int .w64 (((piv >>> 32).truncate 32).zeroExtend 64),
         .int .w64 (vBase + BitVec.ofNat 64 (8 * len - 8))] []
        [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bs] := by
    intro rem
    induction rem with
    | zero => intro cur _ _ _ h1 h2; omega
    | succ rem' ih =>
      intro cur numLt bs hrem hcurLt1 hinv
      let w0 := Arm64.word64OfBytesLE bs (8 * cur)
      let bsA := lomutoWrite bs numLt cur w0
      let numLtA := numLt + if pred w0 then 1 else 0
      have hinvA := lomuto_step hinv (by omega)
      let w1 := Arm64.word64OfBytesLE bsA (8 * (cur + 1))
      let bsB := lomutoWrite bsA numLtA (cur + 1) w1
      let numLtB := numLtA + if pred w1 then 1 else 0
      have hinvB := lomuto_step hinvA (by omega)
      have h95 : ∀ (b1 : Bool),
          (if b1 = true then (0#32 : BitVec 32) else 1#32) = (if pairLt64 w1 piv then 1#32 else 0#32) →
          BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 95
            [.int .w64 (BitVec.ofNat 64 numLt), .int .w64 (BitVec.ofNat 64 len),
             .int .w64 vBase, .int .w64 isLess, .int .w64 lim', .int .w64 ancPtr,
             .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
             .int .w64 ((piv.truncate 32).zeroExtend 64),
             .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
             .bool b1,
             .int .w64 (vBase + BitVec.ofNat 64 (8 * cur)),
             .int .w64 (vBase + BitVec.ofNat 64 8),
             .int .w64 (((piv >>> 32).truncate 32).zeroExtend 64),
             .int .w64 (vBase + BitVec.ofNat 64 (8 * len - 8)),
             .int .w64 ((if pairLt64 w0 piv then (1#32 : BitVec 32) else 0#32).zeroExtend 64)] []
            [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bsA] := by
        intro b1 hb1
        buf_enter; buf_pure
        have hnumALe : numLtA + 2 ≤ cur + 1 := hinvA.hnumLe
        have hnumAEq : numLt + (if pairLt64 w0 piv = true then 1 else 0) = numLtA := rfl
        have hnumBEq : numLtA + (if pairLt64 w1 piv = true then 1 else 0) = numLtB := rfl
        rw [hb1, bv_zext_bool_add, hnumAEq, bv_ofNat_shl3 (by omega), bv_add_ofNat,
          show 8 + 8 * numLtA = 8 * (1 + numLtA) by omega]
        refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [hinvA.hbsLen]; omega) (by rw [hinvA.hbsLen]; omega)) ?_
        buf_pure
        rw [bv_zext_bool_add, hnumBEq]
        refine buf_step_store_at 1 rfl (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [hinvA.hbsLen]; omega) (by rw [hinvA.hbsLen, MemW.bytes]; omega)) ?_
        dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
        buf_pure
        refine buf_step_load_at 1 (addr := vBase + BitVec.ofNat 64 (8 * (cur + 1)))
          (by change vBase + BitVec.ofNat 64 (8 * cur) + 8#64 = _; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_add_ofNat, show 8 * cur + 8 = 8 * (cur + 1) by omega]) rfl
          (BufCell.read_init_w64 _ _ _ _ (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinvA.hbsLen, encodeLE_w64_len]; omega), hinvA.hbsLen]; omega) (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinvA.hbsLen, encodeLE_w64_len]; omega), hinvA.hbsLen]; omega)) ?_
        buf_pure
        have hw1Unchanged : Arm64.word64OfBytesLE (updateBytes bsA (8 * cur) (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bsA (8 * (1 + numLtA)))))) (8 * (cur + 1)) = w1 := by
          rw [updateBytes_eq_writeBytesAt]
          exact word64OfBytesLE_writeBytesAt_disjoint (by rw [hinvA.hbsLen, encodeLE_w64_len]; omega) (Or.inr (by rw [encodeLE_w64_len]; omega))
        rw [hw1Unchanged]
        refine buf_step_store_at 1 (addr := vBase + BitVec.ofNat 64 (8 * (1 + numLtA)))
          (by change vBase + 8#64 + (BitVec.ofNat 64 numLtA <<< 3) = _; rw [bv_ofNat_shl3 (by have := hinvA.hnumLe; omega), bv_add_ofNat, show 8 + 8 * numLtA = 8 * (1 + numLtA) by omega])
          (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinvA.hbsLen, encodeLE_w64_len]; omega), hinvA.hbsLen]; omega) (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinvA.hbsLen, encodeLE_w64_len]; omega), hinvA.hbsLen, MemW.bytes]; have := hinvA.hnumLe; omega)) ?_
        dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
        buf_pure
        have hbsBEq : updateBytes (updateBytes bsA (8 * cur) (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bsA (8 * (1 + numLtA))))))
            (8 * (1 + numLtA)) (Val.encodeLE .w64 (.int .w64 w1)) = bsB := by
          dsimp only [bsB, lomutoWrite]; rw [show cur + 1 - 1 = cur by omega]; rfl
        rw [hbsBEq, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv_add_ofNat, show 8 * cur + 16 = 8 * (cur + 2) by omega]
        by_cases hcont : cur + 2 < len - 1
        · have hgeFalse : (vBase + BitVec.ofNat 64 (8 * len - 8)).ule (vBase + BitVec.ofNat 64 (8 * (cur + 2))) = false := by
            rw [bv_add_ule_of_noWrap (by omega) (by omega)]; simp; omega
          simp only [hgeFalse, Bool.false_eq_true, ↓reduceIte]
          exact ih (cur + 2) numLtB bsB (by omega) hcont hinvB
        · have hgeTrue : (vBase + BitVec.ofNat 64 (8 * len - 8)).ule (vBase + BitVec.ofNat 64 (8 * (cur + 2))) = true := by
            rw [bv_add_ule_of_noWrap (by omega) (by omega)]; simp; omega
          simp only [hgeTrue, ↓reduceIte]
          -- B100 -> B102
          buf_enter; buf_pure
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_sub_ofNat _ (by omega : 8 ≤ 8 * (cur + 2)),
              show 8 * (cur + 2) - 8 = 8 * (cur + 2 - 1) by omega]
          exact hTail (len + 1 - (cur + 2)) (cur + 2) numLtB bsB (by omega) (by omega) (by omega)
            (by simpa [show cur + 2 ≤ len by omega] using hinvB)
      have h98 : ∀ (b0 : Bool),
          (if b0 = true then (0#32 : BitVec 32) else 1#32) = (if pairLt64 w0 piv then 1#32 else 0#32) →
          BufReaches (promoteFn quicksortU32U32_l2 Mem2RegPlan.empty) symAddr ab tls Stop 98
            [.int .w64 (BitVec.ofNat 64 numLt), .int .w64 (BitVec.ofNat 64 len),
             .int .w64 vBase, .int .w64 isLess, .int .w64 lim', .int .w64 ancPtr,
             .int .w64 56#64, .int .w64 (ab 0 + BitVec.ofNat 64 232),
             .int .w64 ((piv.truncate 32).zeroExtend 64),
             .int .w64 (vBase + BitVec.ofNat 64 (8 * len)),
             .bool b0,
             .int .w64 (vBase + BitVec.ofNat 64 (8 * cur)),
             .int .w64 (vBase + BitVec.ofNat 64 8),
             .int .w64 (((piv >>> 32).truncate 32).zeroExtend 64),
             .int .w64 (vBase + BitVec.ofNat 64 (8 * len - 8))] []
            [BufCell.init (ab 0) .full scr1, BufCell.init vBase .full bs] := by
        intro b0 hb0
        buf_enter; buf_pure
        rw [bv_ofNat_shl3 (by have := hinv.hnumLe; omega), bv_add_ofNat, show 8 + 8 * numLt = 8 * (1 + numLt) by omega]
        refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; have := hinv.hnumLe; omega)) ?_
        try buf_pure
        refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w64 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; omega)) ?_
        buf_pure
        rw [hb0, bv_add_neg8 _ (by have := hinv.hcurLo; omega), show 8 * cur - 8 = 8 * (cur - 1) by have := hinv.hcurLo; omega]
        refine buf_step_store_at 1 rfl (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen, MemW.bytes]; omega)) ?_
        dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
        buf_pure
        refine buf_step_store_at 1 (addr := vBase + BitVec.ofNat 64 (8 * (1 + numLt)))
          (by change vBase + 8#64 + (BitVec.ofNat 64 numLt <<< 3) = _; rw [bv_ofNat_shl3 (by have := hinv.hnumLe; omega), bv_add_ofNat, show 8 + 8 * numLt = 8 * (1 + numLt) by omega])
          (rfl : envGet _ _ = .int .w64 _) rfl (BufCell.write_init_at _ _ _ _ _ (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen]; omega) (by rw [updateBytes_eq_writeBytesAt, writeBytesAt_length (by rw [hinv.hbsLen, encodeLE_w64_len]; omega), hinv.hbsLen, MemW.bytes]; have := hinv.hnumLe; omega)) ?_
        dsimp only [BufMem.replaceAt, List.take, List.drop, List.cons_append, List.nil_append]
        buf_pure
        have hbsAEq : updateBytes (updateBytes bs (8 * (cur - 1)) (Val.encodeLE .w64 (.int .w64 (Arm64.word64OfBytesLE bs (8 * (1 + numLt))))))
            (8 * (1 + numLt)) (Val.encodeLE .w64 (.int .w64 w0)) = bsA := rfl
        rw [hbsAEq, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_add_ofNat, show 8 * cur + 8 = 8 * (cur + 1) by omega]
        refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w32 _ _ _ _ (by rw [hinvA.hbsLen]; omega) (by rw [hinvA.hbsLen]; omega)) ?_
        buf_pure
        rw [word32OfBytesLE_eq_truncate_word64]
        by_cases hlo1 : w1.truncate 32 = piv.truncate 32
        · have hne1 : (w1.truncate 32 != piv.truncate 32) = false := by simp [hlo1]
          simp only [show Arm64.word64OfBytesLE bsA (8 * (cur + 1)) = w1 from rfl, hne1, Bool.false_eq_true, ↓reduceIte]
          buf_enter; buf_pure
          refine buf_step_load_at 1 (addr := vBase + BitVec.ofNat 64 (8 * (cur + 1) + 4))
            (by change vBase + BitVec.ofNat 64 (8 * cur) + 12#64 = _; rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, bv_add_ofNat, show 8 * cur + 12 = 8 * (cur + 1) + 4 by omega]) rfl
            (BufCell.read_init_w32 _ _ _ _ (by rw [hinvA.hbsLen]; omega) (by rw [hinvA.hbsLen]; omega)) ?_
          buf_pure
          rw [word32OfBytesLE_hi_eq_shr_word64]
          exact h95 _ (ule_sub_select_of_lo_eq w1 piv hlo1)
        · have hne1 : (w1.truncate 32 != piv.truncate 32) = true := by simp [hlo1]
          simp only [show Arm64.word64OfBytesLE bsA (8 * (cur + 1)) = w1 from rfl, hne1, ↓reduceIte]
          exact h95 _ (ule_sub_select_of_lo_ne w1 piv hlo1)
      -- B96: compare w0 vs piv
      buf_enter; try buf_pure
      refine buf_step_load_at 1 rfl rfl (BufCell.read_init_w32 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; omega)) ?_
      buf_pure
      rw [word32OfBytesLE_eq_truncate_word64]
      by_cases hlo0 : w0.truncate 32 = piv.truncate 32
      · have hne0 : (w0.truncate 32 != piv.truncate 32) = false := by simp [hlo0]
        simp only [show Arm64.word64OfBytesLE bs (8 * cur) = w0 from rfl, hne0, Bool.false_eq_true, ↓reduceIte]
        buf_enter; buf_pure
        refine buf_step_load_at 1 (addr := vBase + BitVec.ofNat 64 (8 * cur + 4))
          (by change vBase + BitVec.ofNat 64 (8 * cur) + 4#64 = _; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv_add_ofNat]) rfl
          (BufCell.read_init_w32 _ _ _ _ (by rw [hinv.hbsLen]; omega) (by rw [hinv.hbsLen]; omega)) ?_
        buf_pure
        rw [word32OfBytesLE_hi_eq_shr_word64]
        exact h98 _ (ule_sub_select_of_lo_eq w0 piv hlo0)
      · have hne0 : (w0.truncate 32 != piv.truncate 32) = true := by simp [hlo0]
        simp only [show Arm64.word64OfBytesLE bs (8 * cur) = w0 from rfl, hne0, ↓reduceIte]
        exact h98 _ (ule_sub_select_of_lo_ne w0 piv hlo0)
  simp only [hInitLt, ↓reduceIte]
  exact hMain (len / 2) 2 0 bs1 (by omega) (by omega) hinv0


end VerifiedLibraries.RustStd.Sort.QuicksortU32U32
