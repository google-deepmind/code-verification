/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.IpnsortPure

/-!
# ISA-Free Pure Theory for Rust 1.98.1 Pair `core::slice::sort::unstable` (`(u32, u32)` & `(u32, usize)`)

Pure mathematical specifications, byte-slice codecs, key-order equivalences, and generic sorting
theory for Rust 1.98.1 lexicographic `PartialOrd::lt` unstable sort on 8-byte `(u32, u32)` and
16-byte `(u32, usize)` pairs:

1. Pair types (`U32Pair`, `U32UsizePair`), lexicographic orders (`u32PairLe`/`Lt`,
   `u32UsizeLe`/`Lt`), injective integer keys (`u32PairKey`, `u32UsizeKey`), and equivalences with
   `SortedByKey` / `UnstableSortedByKey`.
2. Little-endian byte-slice codecs (`decodeU32PairAt`, `decodeU32PairSlice`, `decodeU32UsizeAt`,
   `decodeU32UsizeSlice`, `u32PairListBytes`) with round-trip, append, and `readSlice`/`writeSlice`/
   `swapSlice` lemmas.
3. Generic total-order sorting theory (`SortOrder`, `bvLexOrd`, `u32PairOrd`, `u32UsizeOrd`,
   `bvLex_cmp_cases`, `uge_bvLex_ne`, `uge_bvLex_eq`), max-heap / sift-down invariants
   (`IsMaxHeapAt`, `IsMaxHeap`, `SiftInv`, `HeapsortPhase2Inv`), 4-element stable sorting network
   (`sort4_stable_net_ok`), and 8-element bidirectional merge (`upStep`, `dnStep`, `mergeUp4`,
   `mergeDn4`, `merge8_bidir_ok`).
4. Recursion-depth bounds for `Pure.Driftsort.driftsortMedian3Depth`.

Strictly ISA-free (`ProofLib.Core.Pure` + `IpnsortPure` only; zero `Arm64` or `ProofLib.Arm64`
imports) so it builds inside `VerifiedLibraries/Core`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

open AtomSep.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort

/-! ## 1. Pair Types, Lexicographic Orders, Keys, & `UnstableSortedByKey` Bridges -/

/-- Rust `(u32, u32)` element represented as a pair of 32-bit bitvectors. -/
abbrev U32Pair := BitVec 32 × BitVec 32

/-- Rust `(u32, usize)` element on 64-bit targets represented as `(BitVec 32, BitVec 64)`. -/
abbrev U32UsizePair := BitVec 32 × BitVec 64

/-- Lexicographic non-strict order on `(u32, u32)`. -/
@[expose] def u32PairLe (a b : U32Pair) : Prop :=
  a.1.toNat < b.1.toNat ∨ (a.1 = b.1 ∧ a.2.toNat ≤ b.2.toNat)

/-- Lexicographic strict order on `(u32, u32)`. -/
@[expose] def u32PairLt (a b : U32Pair) : Prop :=
  a.1.toNat < b.1.toNat ∨ (a.1 = b.1 ∧ a.2.toNat < b.2.toNat)

/-- Order-preserving injective `Nat` key for `(u32, u32)`. -/
@[expose] def u32PairKey (p : U32Pair) : Nat :=
  p.1.toNat * 2 ^ 32 + p.2.toNat

/-- Lexicographic non-strict order on `(u32, usize)`. -/
@[expose] def u32UsizeLe (a b : U32UsizePair) : Prop :=
  a.1.toNat < b.1.toNat ∨ (a.1 = b.1 ∧ a.2.toNat ≤ b.2.toNat)

/-- Lexicographic strict order on `(u32, usize)`. -/
@[expose] def u32UsizeLt (a b : U32UsizePair) : Prop :=
  a.1.toNat < b.1.toNat ∨ (a.1 = b.1 ∧ a.2.toNat < b.2.toNat)

/-- Order-preserving injective `Nat` key for `(u32, usize)`. -/
@[expose] def u32UsizeKey (p : U32UsizePair) : Nat :=
  p.1.toNat * 2 ^ 64 + p.2.toNat

theorem u32PairLe_iff_key (a b : U32Pair) :
    u32PairLe a b ↔ u32PairKey a ≤ u32PairKey b := by
  unfold u32PairLe u32PairKey
  have ha2 := a.2.isLt
  have hb2 := b.2.isLt
  constructor
  · rintro (h | ⟨heq, h⟩)
    · omega
    · rw [heq]; omega
  · intro h
    by_cases h1 : a.1.toNat < b.1.toNat
    · exact Or.inl h1
    · have h1eq : a.1.toNat = b.1.toNat := by omega
      exact Or.inr ⟨BitVec.eq_of_toNat_eq h1eq, by omega⟩

theorem u32PairLt_iff_key (a b : U32Pair) :
    u32PairLt a b ↔ u32PairKey a < u32PairKey b := by
  unfold u32PairLt u32PairKey
  have ha2 := a.2.isLt
  have hb2 := b.2.isLt
  constructor
  · rintro (h | ⟨heq, h⟩)
    · omega
    · rw [heq]; omega
  · intro h
    by_cases h1 : a.1.toNat < b.1.toNat
    · exact Or.inl h1
    · have h1eq : a.1.toNat = b.1.toNat := by omega
      exact Or.inr ⟨BitVec.eq_of_toNat_eq h1eq, by omega⟩

theorem u32PairKey_inj {a b : U32Pair} (h : u32PairKey a = u32PairKey b) : a = b := by
  unfold u32PairKey at h
  have ha2 := a.2.isLt
  have hb2 := b.2.isLt
  exact Prod.ext (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega))

theorem u32UsizeLe_iff_key (a b : U32UsizePair) :
    u32UsizeLe a b ↔ u32UsizeKey a ≤ u32UsizeKey b := by
  unfold u32UsizeLe u32UsizeKey
  have ha2 := a.2.isLt
  have hb2 := b.2.isLt
  constructor
  · rintro (h | ⟨heq, h⟩)
    · omega
    · rw [heq]; omega
  · intro h
    by_cases h1 : a.1.toNat < b.1.toNat
    · exact Or.inl h1
    · have h1eq : a.1.toNat = b.1.toNat := by omega
      exact Or.inr ⟨BitVec.eq_of_toNat_eq h1eq, by omega⟩

theorem u32UsizeLt_iff_key (a b : U32UsizePair) :
    u32UsizeLt a b ↔ u32UsizeKey a < u32UsizeKey b := by
  unfold u32UsizeLt u32UsizeKey
  have ha2 := a.2.isLt
  have hb2 := b.2.isLt
  constructor
  · rintro (h | ⟨heq, h⟩)
    · omega
    · rw [heq]; omega
  · intro h
    by_cases h1 : a.1.toNat < b.1.toNat
    · exact Or.inl h1
    · have h1eq : a.1.toNat = b.1.toNat := by omega
      exact Or.inr ⟨BitVec.eq_of_toNat_eq h1eq, by omega⟩

theorem u32UsizeKey_inj {a b : U32UsizePair} (h : u32UsizeKey a = u32UsizeKey b) : a = b := by
  unfold u32UsizeKey at h
  have ha2 := a.2.isLt
  have hb2 := b.2.isLt
  exact Prod.ext (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega))

theorem sortedByKey_u32PairKey_iff_pairwise {xs : List U32Pair} :
    SortedByKey u32PairKey xs ↔ List.Pairwise u32PairLe xs := by
  rw [SortedByKey.iff_pairwise]
  exact ⟨fun h => h.imp (fun {a b} hab => (u32PairLe_iff_key a b).mpr hab),
         fun h => h.imp (fun {a b} hab => (u32PairLe_iff_key a b).mp hab)⟩

theorem unstableSortedByKey_u32PairKey_iff {xs ys : List U32Pair} :
    UnstableSortedByKey u32PairKey xs ys ↔ ys.Perm xs ∧ List.Pairwise u32PairLe ys := by
  unfold UnstableSortedByKey
  rw [sortedByKey_u32PairKey_iff_pairwise]

theorem sortedByKey_u32UsizeKey_iff_pairwise {xs : List U32UsizePair} :
    SortedByKey u32UsizeKey xs ↔ List.Pairwise u32UsizeLe xs := by
  rw [SortedByKey.iff_pairwise]
  exact ⟨fun h => h.imp (fun {a b} hab => (u32UsizeLe_iff_key a b).mpr hab),
         fun h => h.imp (fun {a b} hab => (u32UsizeLe_iff_key a b).mp hab)⟩

theorem unstableSortedByKey_u32UsizeKey_iff {xs ys : List U32UsizePair} :
    UnstableSortedByKey u32UsizeKey xs ys ↔ ys.Perm xs ∧ List.Pairwise u32UsizeLe ys := by
  unfold UnstableSortedByKey
  rw [sortedByKey_u32UsizeKey_iff_pairwise]

/-! ## 2. Little-Endian Pair Byte Codecs & Slice Algebra -/

/-- Decode the `i`-th 8-byte `(u32, u32)` pair `[u32 @ +0, u32 @ +4]` from `bs`. -/
@[expose] def decodeU32PairAt (bs : List (BitVec 8)) (i : Nat) : U32Pair :=
  (AsmCore.word32OfBytesLE bs (8 * i), AsmCore.word32OfBytesLE bs (8 * i + 4))

/-- Decode a byte buffer into a list of 8-byte `(u32, u32)` pairs. -/
@[expose] def decodeU32PairSlice (bs : List (BitVec 8)) : List U32Pair :=
  List.ofFn (fun i : Fin (bs.length / 8) => decodeU32PairAt bs i.val)

/-- Decode the `i`-th 16-byte `(u32, usize)` pair `[u32 @ +0, 4B pad @ +4, usize @ +8]` from `bs`. -/
@[expose] def decodeU32UsizeAt (bs : List (BitVec 8)) (i : Nat) : U32UsizePair :=
  (AsmCore.word32OfBytesLE bs (16 * i), AsmCore.word64OfBytesLE bs (16 * i + 8))

/-- Decode a byte buffer into a list of 16-byte `(u32, usize)` pairs. -/
@[expose] def decodeU32UsizeSlice (bs : List (BitVec 8)) : List U32UsizePair :=
  List.ofFn (fun i : Fin (bs.length / 16) => decodeU32UsizeAt bs i.val)

/-- Little-endian byte serialization of `List U32Pair` (`8` bytes per `(u32, u32)`). -/
@[expose] def u32PairListBytes : List U32Pair → List (BitVec 8)
  | [] => []
  | p :: ps => AsmCore.leBytes32 p.1 ++ AsmCore.leBytes32 p.2 ++ u32PairListBytes ps

theorem u32PairListBytes_nil : u32PairListBytes [] = [] := rfl

theorem u32PairListBytes_cons (p : U32Pair) (ps : List U32Pair) :
    u32PairListBytes (p :: ps) =
      AsmCore.leBytes32 p.1 ++ AsmCore.leBytes32 p.2 ++ u32PairListBytes ps := rfl

theorem u32PairListBytes_append (xs ys : List U32Pair) :
    u32PairListBytes (xs ++ ys) = u32PairListBytes xs ++ u32PairListBytes ys := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, u32PairListBytes, ih, List.append_assoc]

theorem u32PairListBytes_length (xs : List U32Pair) :
    (u32PairListBytes xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have h4a : (AsmCore.leBytes32 p.1).length = 4 := rfl
    have h4b : (AsmCore.leBytes32 p.2).length = 4 := rfl
    simp only [u32PairListBytes, List.length_append, h4a, h4b, ih, List.length_cons]
    omega

theorem decodeU32PairSlice_length {bs : List (BitVec 8)} {n : Nat} (h : bs.length = 8 * n) :
    (decodeU32PairSlice bs).length = n := by
  simp [decodeU32PairSlice, h]

theorem decodeU32PairSlice_getElem {bs : List (BitVec 8)} {n k : Nat} (h : bs.length = 8 * n)
    (hk : k < n) :
    (decodeU32PairSlice bs)[k]'(by rw [decodeU32PairSlice_length h]; exact hk) =
      decodeU32PairAt bs k := by
  simp [decodeU32PairSlice]

theorem decodeU32UsizeSlice_length {bs : List (BitVec 8)} {n : Nat} (h : bs.length = 16 * n) :
    (decodeU32UsizeSlice bs).length = n := by
  simp [decodeU32UsizeSlice, h]

theorem decodeU32UsizeSlice_getElem {bs : List (BitVec 8)} {n k : Nat} (h : bs.length = 16 * n)
    (hk : k < n) :
    (decodeU32UsizeSlice bs)[k]'(by rw [decodeU32UsizeSlice_length h]; exact hk) =
      decodeU32UsizeAt bs k := by
  simp [decodeU32UsizeSlice]

private theorem word32OfBytesLE_append_left {a b : List (BitVec 8)} {off : Nat}
    (h : off + 4 ≤ a.length) :
    AsmCore.word32OfBytesLE (a ++ b) off = AsmCore.word32OfBytesLE a off := by
  have h1 := leBytes32_word32OfBytesLE_eq_readSlice (bs := a ++ b) (off := off) (by simp; omega)
  have h2 := leBytes32_word32OfBytesLE_eq_readSlice (bs := a) (off := off) h
  rw [readSlice_append_left h] at h1
  simpa using congrArg (fun x => AsmCore.word32OfBytesLE x 0) (h1.trans h2.symm)

private theorem word32OfBytesLE_append_right {a b : List (BitVec 8)} {off : Nat}
    (h : off + 4 ≤ b.length) :
    AsmCore.word32OfBytesLE (a ++ b) (a.length + off) = AsmCore.word32OfBytesLE b off := by
  have h1 := leBytes32_word32OfBytesLE_eq_readSlice (bs := a ++ b) (off := a.length + off)
    (by simp; omega)
  have h2 := leBytes32_word32OfBytesLE_eq_readSlice (bs := b) (off := off) h
  rw [readSlice_append_right (by omega), Nat.add_sub_cancel_left] at h1
  simpa using congrArg (fun x => AsmCore.word32OfBytesLE x 0) (h1.trans h2.symm)

theorem decodeU32PairAt_u32PairListBytes (xs : List U32Pair) {i : Nat} (hi : i < xs.length) :
    decodeU32PairAt (u32PairListBytes xs) i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      unfold decodeU32PairAt u32PairListBytes
      have h4a : (AsmCore.leBytes32 p.1).length = 4 := rfl
      have h4b : (AsmCore.leBytes32 p.2).length = 4 := rfl
      have hfst : AsmCore.word32OfBytesLE
          (AsmCore.leBytes32 p.1 ++ (AsmCore.leBytes32 p.2 ++ u32PairListBytes ps)) 0 = p.1 := by
        rw [word32OfBytesLE_append_left (by omega), word32OfBytesLE_leBytes32]
      have hsnd : AsmCore.word32OfBytesLE
          (AsmCore.leBytes32 p.1 ++ (AsmCore.leBytes32 p.2 ++ u32PairListBytes ps)) 4 = p.2 := by
        change AsmCore.word32OfBytesLE
          (AsmCore.leBytes32 p.1 ++ (AsmCore.leBytes32 p.2 ++ u32PairListBytes ps))
          ((AsmCore.leBytes32 p.1).length + 0) = p.2
        rw [word32OfBytesLE_append_right (by simp),
          word32OfBytesLE_append_left (by omega), word32OfBytesLE_leBytes32]
      exact Prod.ext hfst hsnd
    | succ k =>
      have hk : k < ps.length := by simpa using hi
      have hpsLen : (u32PairListBytes ps).length = 8 * ps.length := u32PairListBytes_length ps
      unfold decodeU32PairAt u32PairListBytes
      have h8 : (AsmCore.leBytes32 p.1 ++ AsmCore.leBytes32 p.2).length = 8 := rfl
      have hfst : AsmCore.word32OfBytesLE
          (AsmCore.leBytes32 p.1 ++ (AsmCore.leBytes32 p.2 ++ u32PairListBytes ps))
          (8 * (k + 1)) = AsmCore.word32OfBytesLE (u32PairListBytes ps) (8 * k) := by
        rw [← List.append_assoc,
          show 8 * (k + 1) = (AsmCore.leBytes32 p.1 ++ AsmCore.leBytes32 p.2).length + 8 * k by
            rw [h8]; omega]
        exact word32OfBytesLE_append_right (by omega)
      have hsnd : AsmCore.word32OfBytesLE
          (AsmCore.leBytes32 p.1 ++ (AsmCore.leBytes32 p.2 ++ u32PairListBytes ps))
          (8 * (k + 1) + 4) = AsmCore.word32OfBytesLE (u32PairListBytes ps) (8 * k + 4) := by
        rw [← List.append_assoc,
          show 8 * (k + 1) + 4 =
            (AsmCore.leBytes32 p.1 ++ AsmCore.leBytes32 p.2).length + (8 * k + 4) by rw [h8]; omega]
        exact word32OfBytesLE_append_right (by omega)
      simpa [decodeU32PairAt, hfst, hsnd] using ih hk

theorem decodeU32PairSlice_u32PairListBytes (xs : List U32Pair) :
    decodeU32PairSlice (u32PairListBytes xs) = xs := by
  have hlen := u32PairListBytes_length xs
  refine List.ext_getElem (decodeU32PairSlice_length hlen) fun i hi _ => ?_
  rw [decodeU32PairSlice_length hlen] at hi
  rw [decodeU32PairSlice_getElem hlen hi, decodeU32PairAt_u32PairListBytes xs hi]

theorem u32PairListBytes_decodeU32PairSlice {bs : List (BitVec 8)} (h : bs.length % 8 = 0) :
    u32PairListBytes (decodeU32PairSlice bs) = bs := by
  obtain ⟨n, hn⟩ : ∃ n, bs.length = 8 * n := ⟨bs.length / 8, by omega⟩
  induction n generalizing bs with
  | zero =>
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rfl
  | succ n ih =>
    have hdrop_len : (bs.drop 8).length = 8 * n := by simp [hn]; omega
    have hhead : decodeU32PairSlice bs = decodeU32PairAt bs 0 :: decodeU32PairSlice (bs.drop 8) := by
      refine List.ext_getElem (by simp [decodeU32PairSlice, hn, hdrop_len]) fun i hi _ => ?_
      rw [decodeU32PairSlice_length hn] at hi
      rw [decodeU32PairSlice_getElem hn hi]
      cases i with
      | zero => rfl
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [decodeU32PairSlice_getElem hdrop_len (by omega)]
        unfold decodeU32PairAt
        have hdrop_eq : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
        have ht8 : (bs.take 8).length = 8 := by simp [hn]; omega
        conv => lhs; rw [hdrop_eq]
        rw [show 8 * (k + 1) = (bs.take 8).length + 8 * k by rw [ht8]; omega,
          show (bs.take 8).length + 8 * k + 4 = (bs.take 8).length + (8 * k + 4) by omega,
          word32OfBytesLE_append_right (by omega), word32OfBytesLE_append_right (by omega)]
    rw [hhead, u32PairListBytes_cons, ih (by omega) hdrop_len]
    unfold decodeU32PairAt
    have h0 := leBytes32_word32OfBytesLE_eq_readSlice (bs := bs) (off := 0) (by omega)
    have h4 := leBytes32_word32OfBytesLE_eq_readSlice (bs := bs) (off := 4) (by omega)
    rw [show 8 * 0 = 0 by omega, h0, h4]
    have hsplit8 : readSlice bs 0 4 ++ readSlice bs 4 4 = bs.take 8 := by
      have h4_eq : bs.take 8 = (bs.take 8).take 4 ++ (bs.take 8).drop 4 :=
        (List.take_append_drop 4 (bs.take 8)).symm
      rw [h4_eq, List.take_take, Nat.min_eq_left (by omega)]
      simp only [readSlice, List.drop_zero, List.drop_take]
    rw [hsplit8, List.take_append_drop]

/-! ## 3. Pure Word-Slice Read / Write / Swap Algebra -/

theorem leBytes128_word128OfBytesLE_eq {bs : List (BitVec 8)} (h : bs.length = 16) :
    AsmCore.leBytes128 (AsmCore.word128OfBytesLE bs 0) = bs := by
  rw [leBytes128_word128OfBytesLE_eq_readSlice (by omega), ← h, readSlice_full]

theorem word32OfBytesLE_readSlice {bs : List (BitVec 8)} {off k d : Nat}
    (hk : d + 4 ≤ k) (h : off + k ≤ bs.length) :
    AsmCore.word32OfBytesLE (readSlice bs off k) d = AsmCore.word32OfBytesLE bs (off + d) := by
  have h1 := leBytes32_word32OfBytesLE_eq_readSlice (bs := readSlice bs off k) (off := d)
    (by rw [readSlice_length h]; omega)
  have h2 := leBytes32_word32OfBytesLE_eq_readSlice (bs := bs) (off := off + d) (by omega)
  rw [readSlice_readSlice bs off k d 4 hk] at h1
  simpa using congrArg (fun x => AsmCore.word32OfBytesLE x 0) (h1.trans h2.symm)

theorem word64OfBytesLE_readSlice {bs : List (BitVec 8)} {off k d : Nat}
    (hk : d + 8 ≤ k) (h : off + k ≤ bs.length) :
    AsmCore.word64OfBytesLE (readSlice bs off k) d = AsmCore.word64OfBytesLE bs (off + d) := by
  have h1 := leBytes64_word64OfBytesLE_eq_readSlice (bs := readSlice bs off k) (off := d)
    (by rw [readSlice_length h]; omega)
  have h2 := leBytes64_word64OfBytesLE_eq_readSlice (bs := bs) (off := off + d) (by omega)
  rw [readSlice_readSlice bs off k d 8 hk] at h1
  simpa using congrArg (fun x => AsmCore.word64OfBytesLE x 0) (h1.trans h2.symm)

theorem word32_writeSlice_within {bs patch : List (BitVec 8)} {off d : Nat}
    (hle : off + patch.length ≤ bs.length) (hd : d + 4 ≤ patch.length) :
    AsmCore.word32OfBytesLE (writeSlice bs off patch) (off + d) =
      AsmCore.word32OfBytesLE patch d := by
  have h1 := leBytes32_word32OfBytesLE_eq_readSlice (bs := writeSlice bs off patch)
    (off := off + d) (by rw [writeSlice_length hle]; omega)
  have h2 := leBytes32_word32OfBytesLE_eq_readSlice (bs := patch) (off := d) hd
  rw [readSlice_writeSlice_sub bs patch off (off + d) 4 (by omega) (by omega) hle,
    Nat.add_sub_cancel_left] at h1
  simpa using congrArg (fun x => AsmCore.word32OfBytesLE x 0) (h1.trans h2.symm)

theorem word32_writeSlice_disjoint {bs patch : List (BitVec 8)} {off q : Nat}
    (hle : off + patch.length ≤ bs.length) (hq : q + 4 ≤ bs.length)
    (hdisj : q + 4 ≤ off ∨ off + patch.length ≤ q) :
    AsmCore.word32OfBytesLE (writeSlice bs off patch) q = AsmCore.word32OfBytesLE bs q := by
  have h1 := leBytes32_word32OfBytesLE_eq_readSlice (bs := writeSlice bs off patch)
    (off := q) (by rw [writeSlice_length hle]; omega)
  have h2 := leBytes32_word32OfBytesLE_eq_readSlice (bs := bs) (off := q) hq
  rw [readSlice_writeSlice_disjoint hle hdisj] at h1
  simpa using congrArg (fun x => AsmCore.word32OfBytesLE x 0) (h1.trans h2.symm)

theorem word64_writeSlice_within {bs patch : List (BitVec 8)} {off d : Nat}
    (hle : off + patch.length ≤ bs.length) (hd : d + 8 ≤ patch.length) :
    AsmCore.word64OfBytesLE (writeSlice bs off patch) (off + d) =
      AsmCore.word64OfBytesLE patch d := by
  unfold AsmCore.word64OfBytesLE
  rw [show off + d + 4 = off + (d + 4) from by omega,
    word32_writeSlice_within hle (by omega), word32_writeSlice_within hle (by omega)]

theorem word64_writeSlice_disjoint {bs patch : List (BitVec 8)} {off q : Nat}
    (hle : off + patch.length ≤ bs.length) (hq : q + 8 ≤ bs.length)
    (hdisj : q + 8 ≤ off ∨ off + patch.length ≤ q) :
    AsmCore.word64OfBytesLE (writeSlice bs off patch) q = AsmCore.word64OfBytesLE bs q := by
  unfold AsmCore.word64OfBytesLE
  rw [word32_writeSlice_disjoint hle (by omega) (by omega),
    word32_writeSlice_disjoint hle (by omega) (by omega)]

theorem writeSlice_append_split {bs p1 p2 : List (BitVec 8)} {off : Nat}
    (h : off + p1.length + p2.length ≤ bs.length) :
    writeSlice (writeSlice bs off p1) (off + p1.length) p2 = writeSlice bs off (p1 ++ p2) :=
  writeSlice_writeSlice_adjacent bs p1 p2 off h

/-- Swap two `s`-byte elements at indices `i` and `j` inside byte buffer `bs`. -/
@[expose] def swapSlice (s : Nat) (bs : List (BitVec 8)) (i j : Nat) : List (BitVec 8) :=
  writeSlice (writeSlice bs (s * i) (readSlice bs (s * j) s)) (s * j) (readSlice bs (s * i) s)

private theorem mul_add_le_mul {s k n : Nat} (hk : k < n) : s * k + s ≤ s * n := by
  have h := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hk)
  rw [Nat.mul_succ] at h
  exact h

private theorem mul_disj_of_ne {s a b : Nat} (hne : a ≠ b) :
    s * a + s ≤ s * b ∨ s * b + s ≤ s * a :=
  (Nat.lt_or_gt_of_ne hne).imp mul_add_le_mul mul_add_le_mul

theorem swapSlice_length {s i j n : Nat} {bs : List (BitVec 8)} (hlen : bs.length = s * n)
    (hi : i < n) (hj : j < n) :
    (swapSlice s bs i j).length = bs.length := by
  have hi' := mul_add_le_mul (s := s) hi
  have hj' := mul_add_le_mul (s := s) hj
  have h1 : s * i + (readSlice bs (s * j) s).length ≤ bs.length := by
    rw [readSlice_length (by omega)]; omega
  rw [swapSlice, writeSlice_length (by rw [writeSlice_length h1, readSlice_length (by omega)]; omega),
    writeSlice_length h1]

theorem readSlice_swapSlice {s i j k n : Nat} {bs : List (BitVec 8)} (hlen : bs.length = s * n)
    (hi : i < n) (hj : j < n) (_hk : k < n) :
    readSlice (swapSlice s bs i j) (s * k) s =
      if k = j then readSlice bs (s * i) s
      else if k = i then readSlice bs (s * j) s
      else readSlice bs (s * k) s := by
  have hi' := mul_add_le_mul (s := s) hi
  have hj' := mul_add_le_mul (s := s) hj
  have hs1 : (readSlice bs (s * i) s).length = s := readSlice_length (by omega)
  have hs2 : (readSlice bs (s * j) s).length = s := readSlice_length (by omega)
  have h1 : s * i + (readSlice bs (s * j) s).length ≤ bs.length := by omega
  have h2 : s * j + (readSlice bs (s * i) s).length ≤
      (writeSlice bs (s * i) (readSlice bs (s * j) s)).length := by
    rw [writeSlice_length h1]; omega
  unfold swapSlice
  by_cases hkj : k = j
  · subst hkj; simp only [↓reduceIte]; simpa [hs1] using readSlice_writeSlice_same h2
  · simp only [hkj, ↓reduceIte]
    rw [readSlice_writeSlice_disjoint h2 (by rw [hs1]; exact mul_disj_of_ne hkj)]
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte]; simpa [hs2] using readSlice_writeSlice_same h1
    · simp only [hki, ↓reduceIte]
      exact readSlice_writeSlice_disjoint h1 (by rw [hs2]; exact mul_disj_of_ne hki)

theorem decodeSlice_swapSlice {α : Type} {s i j n : Nat} {bs : List (BitVec 8)}
    (dec : List (BitVec 8) → List α) (decAt : List (BitVec 8) → Nat → α)
    (decChunk : List (BitVec 8) → α)
    (hlen : bs.length = s * n) (hi : i < n) (hj : j < n)
    (hL : ∀ x, x.length = s * n → (dec x).length = n)
    (hG : ∀ x k (hk : k < n) (hx : x.length = s * n),
      (dec x)[k]'(by rw [hL x hx]; exact hk) = decAt x k)
    (hC : ∀ x k, s * k + s ≤ x.length → decChunk (readSlice x (s * k) s) = decAt x k) :
    dec (swapSlice s bs i j) = listSwap (dec bs) i j := by
  have hlen' : (swapSlice s bs i j).length = s * n := by
    rw [swapSlice_length hlen hi hj, hlen]
  apply List.ext_getElem (by rw [hL _ hlen', listSwap_length, hL _ hlen])
  intro k hk _
  rw [hL _ hlen'] at hk
  rw [hG _ k hk hlen',
    listSwap_getElem _ (by rw [hL _ hlen]; exact hi) (by rw [hL _ hlen]; exact hj)
      (by rw [hL _ hlen]; exact hk),
    hG _ i hi hlen, hG _ j hj hlen, hG _ k hk hlen]
  have hi' := mul_add_le_mul (s := s) hi
  have hj' := mul_add_le_mul (s := s) hj
  have hk' := mul_add_le_mul (s := s) hk
  rw [← hC _ k (by omega), readSlice_swapSlice hlen hi hj hk]
  split
  · exact hC _ i (by omega)
  · split
    · exact hC _ j (by omega)
    · exact hC _ k (by omega)

theorem decodeU32PairSlice_swapSlice {bs : List (BitVec 8)} {i j n : Nat}
    (hlen : bs.length = 8 * n) (hi : i < n) (hj : j < n) :
    decodeU32PairSlice (swapSlice 8 bs i j) = listSwap (decodeU32PairSlice bs) i j :=
  decodeSlice_swapSlice decodeU32PairSlice decodeU32PairAt
    (fun c => (AsmCore.word32OfBytesLE c 0, AsmCore.word32OfBytesLE c 4)) hlen hi hj
    (fun _ h => decodeU32PairSlice_length h)
    (fun _ _ hk h => decodeU32PairSlice_getElem h hk)
    fun _ _ hx => by
      simp [decodeU32PairAt, word32OfBytesLE_readSlice (by omega : 0 + 4 ≤ 8) hx,
        word32OfBytesLE_readSlice (by omega : 4 + 4 ≤ 8) hx]

theorem decodeU32UsizeSlice_swapSlice {bs : List (BitVec 8)} {i j n : Nat}
    (hlen : bs.length = 16 * n) (hi : i < n) (hj : j < n) :
    decodeU32UsizeSlice (swapSlice 16 bs i j) = listSwap (decodeU32UsizeSlice bs) i j :=
  decodeSlice_swapSlice decodeU32UsizeSlice decodeU32UsizeAt
    (fun c => (AsmCore.word32OfBytesLE c 0, AsmCore.word64OfBytesLE c 8)) hlen hi hj
    (fun _ h => decodeU32UsizeSlice_length h)
    (fun _ _ hk h => decodeU32UsizeSlice_getElem h hk)
    fun _ _ hx => by
      simp [decodeU32UsizeAt, word32OfBytesLE_readSlice (by omega : 0 + 4 ≤ 16) hx,
        word64OfBytesLE_readSlice (by omega : 8 + 8 ≤ 16) hx]

theorem decodeU32UsizeAt_congr {bs1 bs2 : List (BitVec 8)} {i j : Nat}
    (h : ∀ t < 16, bs1.getD (16 * i + t) 0#8 = bs2.getD (16 * j + t) 0#8) :
    decodeU32UsizeAt bs1 i = decodeU32UsizeAt bs2 j := by
  unfold decodeU32UsizeAt AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h8 := h 8 (by omega); have h9 := h 9 (by omega)
  have h10 := h 10 (by omega); have h11 := h 11 (by omega)
  have h12 := h 12 (by omega); have h13 := h 13 (by omega)
  have h14 := h 14 (by omega); have h15 := h 15 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [show 16 * i + 8 + 1 = 16 * i + 9 by omega,
    show 16 * i + 8 + 2 = 16 * i + 10 by omega, show 16 * i + 8 + 3 = 16 * i + 11 by omega,
    show 16 * i + 8 + 4 = 16 * i + 12 by omega, show 16 * i + 8 + 4 + 1 = 16 * i + 13 by omega,
    show 16 * i + 8 + 4 + 2 = 16 * i + 14 by omega, show 16 * i + 8 + 4 + 3 = 16 * i + 15 by omega,
    show 16 * j + 8 + 1 = 16 * j + 9 by omega, show 16 * j + 8 + 2 = 16 * j + 10 by omega,
    show 16 * j + 8 + 3 = 16 * j + 11 by omega, show 16 * j + 8 + 4 = 16 * j + 12 by omega,
    show 16 * j + 8 + 4 + 1 = 16 * j + 13 by omega, show 16 * j + 8 + 4 + 2 = 16 * j + 14 by omega,
    show 16 * j + 8 + 4 + 3 = 16 * j + 15 by omega]
  rw [h0, h1, h2, h3, h8, h9, h10, h11, h12, h13, h14, h15]

theorem decodeU32UsizeSlice_append {a b : List (BitVec 8)} (ha : a.length % 16 = 0) :
    decodeU32UsizeSlice (a ++ b) = decodeU32UsizeSlice a ++ decodeU32UsizeSlice b := by
  refine List.ext_getElem (by simp [decodeU32UsizeSlice]; omega) fun i hi _ => ?_
  simp only [decodeU32UsizeSlice, List.getElem_ofFn, List.length_ofFn, List.length_append] at hi ⊢
  by_cases hlt : i < a.length / 16
  · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
    exact decodeU32UsizeAt_congr fun t ht => by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    simp only [List.length_ofFn]
    exact decodeU32UsizeAt_congr fun t ht => by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega)]
      congr 2; omega

theorem decodeU32UsizeSlice_16 {c : List (BitVec 8)} (hc : c.length = 16) :
    decodeU32UsizeSlice c = [decodeU32UsizeAt c 0] :=
  List.ext_getElem (by simp [decodeU32UsizeSlice, hc]) fun i hi _ => by
    simp only [decodeU32UsizeSlice, List.length_ofFn, hc] at hi ⊢
    have : i = 0 := by omega
    subst this
    simp

theorem decodeU32UsizeSlice_flatten (cs : List (List (BitVec 8)))
    (hc : ∀ c ∈ cs, c.length = 16) :
    decodeU32UsizeSlice cs.flatten = cs.map (fun c => decodeU32UsizeAt c 0) := by
  induction cs with
  | nil => simp [decodeU32UsizeSlice]
  | cons a tl ih =>
    have ha := hc a (by simp)
    rw [List.flatten_cons, decodeU32UsizeSlice_append (by omega), decodeU32UsizeSlice_16 ha,
      ih (fun c h => hc c (by simp [h]))]
    rfl

/-- Split-field 16-byte swap used by `ipnsort<(u32, usize)>` (stores 16B to `i`, then `u32` @ `+0`
    and `u64` @ `+8` to `j`, leaving `j`'s 4-byte padding untouched). -/
@[expose] def swapSlice16Split (bs : List (BitVec 8)) (i j : Nat) : List (BitVec 8) :=
  writeSlice
    (writeSlice (writeSlice bs (16 * i) (readSlice bs (16 * j) 16))
      (16 * j) (readSlice bs (16 * i) 4))
    (16 * j + 8) (readSlice bs (16 * i + 8) 8)

theorem swapSlice16Split_length {bs : List (BitVec 8)} {i j : Nat}
    (hi : 16 * i + 16 ≤ bs.length) (hj : 16 * j + 16 ≤ bs.length) :
    (swapSlice16Split bs i j).length = bs.length := by
  unfold swapSlice16Split
  have l1 : (writeSlice bs (16 * i) (readSlice bs (16 * j) 16)).length = bs.length := by
    rw [writeSlice_length (by rw [readSlice_length hj]; omega)]
  have l2 : (writeSlice (writeSlice bs (16 * i) (readSlice bs (16 * j) 16))
      (16 * j) (readSlice bs (16 * i) 4)).length = bs.length := by
    rw [writeSlice_length (by rw [l1, readSlice_length (by omega)]; omega), l1]
  rw [writeSlice_length (by rw [l2, readSlice_length (by omega)]; omega), l2]

theorem decodeU32UsizeSlice_swapSlice16Split {bs : List (BitVec 8)} {len i j : Nat}
    (hlen : bs.length = 16 * len) (hi : i < len) (hj : j < len) (hne : i ≠ j) :
    decodeU32UsizeSlice (swapSlice16Split bs i j) = listSwap (decodeU32UsizeSlice bs) i j := by
  obtain ⟨bs1, hbs1⟩ : ∃ x, x = writeSlice bs (16 * i) (readSlice bs (16 * j) 16) := ⟨_, rfl⟩
  obtain ⟨bs2, hbs2⟩ : ∃ x, x = writeSlice bs1 (16 * j) (readSlice bs (16 * i) 4) := ⟨_, rfl⟩
  obtain ⟨bs3, hbs3⟩ : ∃ x, x = writeSlice bs2 (16 * j + 8) (readSlice bs (16 * i + 8) 8) :=
    ⟨_, rfl⟩
  have hp1 : (readSlice bs (16 * j) 16).length = 16 := readSlice_length (by omega)
  have hp2 : (readSlice bs (16 * i) 4).length = 4 := readSlice_length (by omega)
  have hp3 : (readSlice bs (16 * i + 8) 8).length = 8 := readSlice_length (by omega)
  have l1 : bs1.length = 16 * len := by rw [hbs1, writeSlice_length (by omega), hlen]
  have l2 : bs2.length = 16 * len := by rw [hbs2, writeSlice_length (by omega), l1]
  have l3 : bs3.length = 16 * len := by rw [hbs3, writeSlice_length (by omega), l2]
  have h1 : 16 * i + (readSlice bs (16 * j) 16).length ≤ bs.length := by omega
  have h2 : 16 * j + (readSlice bs (16 * i) 4).length ≤ bs1.length := by omega
  have h3 : 16 * j + 8 + (readSlice bs (16 * i + 8) 8).length ≤ bs2.length := by omega
  have hsw : swapSlice16Split bs i j = bs3 := by rw [hbs3, hbs2, hbs1]; rfl
  rw [hsw]
  apply List.ext_getElem
    (by rw [decodeU32UsizeSlice_length l3, listSwap_length, decodeU32UsizeSlice_length hlen])
  intro k hk _
  rw [decodeU32UsizeSlice_length l3] at hk
  rw [decodeU32UsizeSlice_getElem l3 hk,
    listSwap_getElem _ (by rw [decodeU32UsizeSlice_length hlen]; exact hi)
      (by rw [decodeU32UsizeSlice_length hlen]; exact hj)
      (by rw [decodeU32UsizeSlice_length hlen]; exact hk),
    decodeU32UsizeSlice_getElem hlen hi, decodeU32UsizeSlice_getElem hlen hj,
    decodeU32UsizeSlice_getElem hlen hk]
  unfold decodeU32UsizeAt
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte]
    have hfst : AsmCore.word32OfBytesLE bs3 (16 * k) =
        AsmCore.word32OfBytesLE (readSlice bs (16 * i) 4) 0 := by
      rw [hbs3, word32_writeSlice_disjoint h3 (by omega) (by omega), hbs2]
      simpa using word32_writeSlice_within (d := 0) h2 (by omega)
    have hsnd : AsmCore.word64OfBytesLE bs3 (16 * k + 8) =
        AsmCore.word64OfBytesLE (readSlice bs (16 * i + 8) 8) 0 := by
      rw [hbs3]
      simpa using word64_writeSlice_within (d := 0) h3 (by omega)
    rw [hfst, hsnd, word32OfBytesLE_readSlice (by omega : 0 + 4 ≤ 4) (by omega),
      word64OfBytesLE_readSlice (by omega : 0 + 8 ≤ 8) (by omega)]
    simp
  · simp only [hkj, ↓reduceIte]
    have hdisj_kj := mul_disj_of_ne (s := 16) hkj
    have hfst3 : AsmCore.word32OfBytesLE bs3 (16 * k) = AsmCore.word32OfBytesLE bs1 (16 * k) := by
      rw [hbs3, word32_writeSlice_disjoint h3 (by omega) (by omega), hbs2,
        word32_writeSlice_disjoint h2 (by omega) (by omega)]
    have hsnd3 : AsmCore.word64OfBytesLE bs3 (16 * k + 8) =
        AsmCore.word64OfBytesLE bs1 (16 * k + 8) := by
      rw [hbs3, word64_writeSlice_disjoint h3 (by omega) (by omega), hbs2,
        word64_writeSlice_disjoint h2 (by omega) (by omega)]
    rw [hfst3, hsnd3]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte]
      have hfst1 : AsmCore.word32OfBytesLE bs1 (16 * k) =
          AsmCore.word32OfBytesLE (readSlice bs (16 * j) 16) 0 := by
        rw [hbs1]
        simpa using word32_writeSlice_within (d := 0) h1 (by omega)
      have hsnd1 : AsmCore.word64OfBytesLE bs1 (16 * k + 8) =
          AsmCore.word64OfBytesLE (readSlice bs (16 * j) 16) 8 := by
        rw [hbs1]
        exact word64_writeSlice_within (d := 8) h1 (by omega)
      rw [hfst1, hsnd1, word32OfBytesLE_readSlice (by omega : 0 + 4 ≤ 16) (by omega),
        word64OfBytesLE_readSlice (by omega : 8 + 8 ≤ 16) (by omega)]
      simp
    · simp only [hki, ↓reduceIte]
      have hdisj_ki := mul_disj_of_ne (s := 16) hki
      rw [hbs1, word32_writeSlice_disjoint h1 (by omega) (by omega),
        word64_writeSlice_disjoint h1 (by omega) (by omega)]

/-! ## 4. Generic Total Order (`SortOrder`) & Pairwise/Reversal Lemmas -/

/-- Decidable total preorder with strict/non-strict order duality for sorting proofs. -/
structure SortOrder (α : Type) where
  lt : α → α → Prop
  le : α → α → Prop
  decLt : DecidableRel lt
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_of_lt : ∀ {a b}, lt a b → le a b
  lt_iff_not_le : ∀ a b, lt a b ↔ ¬ le b a

theorem SortOrder.not_lt_iff_le {α : Type} (ord : SortOrder α) (a b : α) :
    ¬ ord.lt a b ↔ ord.le b a := by
  rw [ord.lt_iff_not_le]
  exact Classical.not_not

theorem SortOrder.lt_of_lt_of_le {α : Type} (ord : SortOrder α) {a b c : α}
    (h1 : ord.lt a b) (h2 : ord.le b c) : ord.lt a c := by
  rw [ord.lt_iff_not_le] at h1 ⊢
  exact fun h => h1 (ord.le_trans h2 h)

theorem SortOrder.lt_of_le_of_lt {α : Type} (ord : SortOrder α) {a b c : α}
    (h1 : ord.le a b) (h2 : ord.lt b c) : ord.lt a c := by
  rw [ord.lt_iff_not_le] at h2 ⊢
  exact fun h => h2 (ord.le_trans h h1)

/-- Lexicographic unsigned `SortOrder` on `BitVec w1 × BitVec w2`. -/
@[expose] def bvLexOrd (w1 w2 : Nat) : SortOrder (BitVec w1 × BitVec w2) where
  lt a b := a.1.toNat < b.1.toNat ∨ (a.1 = b.1 ∧ a.2.toNat < b.2.toNat)
  le a b := a.1.toNat < b.1.toNat ∨ (a.1 = b.1 ∧ a.2.toNat ≤ b.2.toNat)
  decLt _ _ := inferInstance
  le_refl _ := Or.inr ⟨rfl, Nat.le_refl _⟩
  le_trans := fun hab hbc => by
    rcases hab with h1 | ⟨e1, h2⟩ <;> rcases hbc with h3 | ⟨e3, h4⟩
    · exact Or.inl (Nat.lt_trans h1 h3)
    · exact Or.inl (e3 ▸ h1)
    · exact Or.inl (e1.symm ▸ h3)
    · exact Or.inr ⟨e1.trans e3, Nat.le_trans h2 h4⟩
  le_of_lt h := h.imp id fun ⟨e, h2⟩ => ⟨e, Nat.le_of_lt h2⟩
  lt_iff_not_le a b :=
    ⟨fun h hle => by
      rcases h with h1 | ⟨e1, h2⟩ <;> rcases hle with h3 | ⟨e3, h4⟩ <;>
        (try rw [e3] at h1) <;> (try rw [e1] at h3) <;> omega,
     fun hnot => by
      by_cases h1 : a.1.toNat < b.1.toNat
      · exact Or.inl h1
      · by_cases he : a.1 = b.1
        · by_cases h2 : a.2.toNat < b.2.toNat
          · exact Or.inr ⟨he, h2⟩
          · exact False.elim (hnot (Or.inr ⟨he.symm, Nat.le_of_not_lt h2⟩))
        · have : a.1.toNat ≠ b.1.toNat := fun h => he (BitVec.eq_of_toNat_eq h)
          exact False.elim (hnot (Or.inl (by omega)))⟩

/-- `SortOrder` instance for `(u32, u32)`. -/
abbrev u32PairOrd : SortOrder U32Pair := bvLexOrd 32 32

/-- `SortOrder` instance for `(u32, usize)`. -/
abbrev u32UsizeOrd : SortOrder U32UsizePair := bvLexOrd 32 64

theorem bvLex_cmp_cases {w1 w2 : Nat} (a b : BitVec w1 × BitVec w2) :
    (a.1 = b.1 →
      (b.2.toNat ≤ a.2.toNat ↔ (bvLexOrd w1 w2).le b a) ∧
      (a.2.toNat < b.2.toNat ↔ (bvLexOrd w1 w2).lt a b)) ∧
    (a.1 ≠ b.1 →
      (b.1.toNat ≤ a.1.toNat ↔ (bvLexOrd w1 w2).le b a) ∧
      (a.1.toNat < b.1.toNat ↔ (bvLexOrd w1 w2).lt a b)) := by
  refine ⟨fun he =>
    ⟨⟨fun h => Or.inr ⟨he.symm, h⟩,
      fun h => by rcases h with h | ⟨_, h⟩; rw [he] at h; omega; exact h⟩,
     ⟨fun h => Or.inr ⟨he, h⟩,
      fun h => by rcases h with h | ⟨_, h⟩; rw [he] at h; omega; exact h⟩⟩,
    fun hne => ?_⟩
  have : a.1.toNat ≠ b.1.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  exact ⟨⟨fun h => Or.inl (by omega),
          fun h => by rcases h with h | ⟨e, _⟩; omega; exact False.elim (hne e.symm)⟩,
         ⟨fun h => Or.inl h,
          fun h => by rcases h with h | ⟨e, _⟩; exact h; exact False.elim (hne e)⟩⟩

theorem uge_bvLex_ne {w1 w2 : Nat} (a b : BitVec w1 × BitVec w2) (hne : a.1 ≠ b.1) :
    BitVec.ule b.1 a.1 = !@decide ((bvLexOrd w1 w2).lt a b) ((bvLexOrd w1 w2).decLt a b) := by
  have hc := (bvLex_cmp_cases a b).2 hne
  by_cases hlt : (bvLexOrd w1 w2).lt a b
  · have := hc.2.mpr hlt
    simp only [hlt, decide_true, Bool.not_true, BitVec.ule_eq_decide, decide_eq_false_iff_not]
    omega
  · have := hc.1.mpr (((bvLexOrd w1 w2).not_lt_iff_le _ _).mp hlt)
    simp only [hlt, decide_false, Bool.not_false, BitVec.ule_eq_decide, decide_eq_true_eq]
    omega

theorem uge_bvLex_eq {w1 w2 : Nat} (a b : BitVec w1 × BitVec w2) (heq : a.1 = b.1) :
    BitVec.ule b.2 a.2 = !@decide ((bvLexOrd w1 w2).lt a b) ((bvLexOrd w1 w2).decLt a b) := by
  have hc := (bvLex_cmp_cases a b).1 heq
  by_cases hlt : (bvLexOrd w1 w2).lt a b
  · have := hc.2.mpr hlt
    simp only [hlt, decide_true, Bool.not_true, BitVec.ule_eq_decide, decide_eq_false_iff_not]
    omega
  · have := hc.1.mpr (((bvLexOrd w1 w2).not_lt_iff_le _ _).mp hlt)
    simp only [hlt, decide_false, Bool.not_false, BitVec.ule_eq_decide, decide_eq_true_eq]
    omega

theorem listSwap_rev_step {α : Type} (orig cur : List α) (i : Nat) (hl : cur.length = orig.length)
    (hi : i < orig.length / 2)
    (hinv : ∀ k (hk : k < orig.length), cur[k]'(by omega) =
      if k < i ∨ orig.length - i ≤ k then orig[orig.length - 1 - k]'(by omega) else orig[k]) :
    ∀ k (hk : k < orig.length),
      (listSwap cur i (orig.length - 1 - i))[k]'(by rw [listSwap_length]; omega) =
        if k < i + 1 ∨ orig.length - (i + 1) ≤ k then orig[orig.length - 1 - k]'(by omega)
        else orig[k] := fun k hk => by
  rw [listSwap_getElem cur (by omega) (by omega) (by omega)]
  by_cases hkj : k = orig.length - 1 - i
  · subst hkj
    simp only [↓reduceIte, hinv i (by omega),
      show ¬ (i < i ∨ orig.length - i ≤ i) by omega,
      show orig.length - 1 - i < i + 1 ∨ orig.length - (i + 1) ≤ orig.length - 1 - i from
        Or.inr (by omega)]
    congr 1; omega
  · by_cases hki : k = i
    · subst hki
      simp only [hkj, ↓reduceIte, hinv (orig.length - 1 - k) (by omega),
        show ¬ (orig.length - 1 - k < k ∨ orig.length - k ≤ orig.length - 1 - k) by omega,
        show k < k + 1 ∨ orig.length - (k + 1) ≤ k from Or.inl (by omega)]
    · simp only [hkj, hki, ↓reduceIte, hinv k hk,
        show (k < i ∨ orig.length - i ≤ k) ↔ (k < i + 1 ∨ orig.length - (i + 1) ≤ k) by omega]

theorem listSwap_rev_done {α : Type} (orig cur : List α) (hl : cur.length = orig.length)
    (hinv : ∀ k (hk : k < orig.length), cur[k]'(by omega) =
      if k < orig.length / 2 ∨ orig.length - orig.length / 2 ≤ k
      then orig[orig.length - 1 - k]'(by omega) else orig[k]) :
    cur = orig.reverse :=
  List.ext_getElem (by simp [hl]) fun k hk _ => by
    rw [List.getElem_reverse, hinv k (by omega)]
    by_cases hc : k < orig.length / 2 ∨ orig.length - orig.length / 2 ≤ k <;>
      simp only [hc, ↓reduceIte]
    congr 1; omega

theorem extend_adj {P : Nat → Prop} {k : Nat} (hk : 1 ≤ k)
    (h1 : ∀ j, j + 1 < k → P j) (h2 : P (k - 1)) : ∀ j, j + 1 < k + 1 → P j := fun j hj => by
  by_cases h : j + 1 = k
  · have : j = k - 1 := by omega
    subst this; exact h2
  · exact h1 j (by omega)

theorem pairwise_iff_forall_lt {α : Type} {R : α → α → Prop} {l : List α} :
    List.Pairwise R l ↔ ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → R l[i] l[j] :=
  List.pairwise_iff_getElem

theorem pairwise_of_adj {α : Type} {R : α → α → Prop}
    (htrans : ∀ {a b c}, R a b → R b c → R a c) {l : List α}
    (hadj : ∀ i (hi : i + 1 < l.length), R l[i] l[i + 1]) :
    List.Pairwise R l := by
  rw [pairwise_iff_forall_lt]
  intro i j hi hj hij
  obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
  induction d with
  | zero => exact hadj i hj
  | succ d ih => exact htrans (ih (by omega) (by omega)) (hadj (i + 1 + d) hj)

theorem pairwise_reverse_of_adj_gt {α : Type} (ord : SortOrder α) {l : List α}
    (hadj : ∀ i (hi : i + 1 < l.length), ord.lt l[i + 1] l[i]) :
    List.Pairwise ord.le l.reverse := by
  apply pairwise_of_adj (R := ord.le) (fun h1 h2 => ord.le_trans h1 h2)
  intro i hi
  simp only [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  simpa only [show l.length - 1 - (i + 1) + 1 = l.length - 1 - i from by omega] using
    ord.le_of_lt (hadj (l.length - 1 - (i + 1)) (by omega))

/-! ## 5. Generic Max-Heap & Sift-Down Invariants (`heapsort`) -/

/-- Local max-heap property at node `j` within prefix `[0, hi)`. -/
@[expose] def IsMaxHeapAt {α : Type} (ord : SortOrder α) (l : List α) (hi j : Nat) : Prop :=
  ∀ d, d = 1 ∨ d = 2 →
    ∀ (_ : 2 * j + d < hi) (hj : j < l.length) (hd : 2 * j + d < l.length),
      ord.le l[2 * j + d] l[j]

/-- Max-heap property on all nodes `j ∈ [lo, hi)`. -/
@[expose] def IsMaxHeap {α : Type} (ord : SortOrder α) (l : List α) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → IsMaxHeapAt ord l hi j

/-- Sift-down invariant: every node in `[lo, hi)` except possibly `node` satisfies `IsMaxHeapAt`,
    and `node`'s children are bounded by `node`'s parent when `node` has a parent in `[lo, hi)`. -/
@[expose] def SiftInv {α : Type} (ord : SortOrder α) (l : List α) (lo hi node : Nat) : Prop :=
  lo ≤ node ∧ node < hi ∧ hi ≤ l.length ∧
  (∀ j, lo ≤ j → j ≠ node → IsMaxHeapAt ord l hi j) ∧
  (∀ (_ : 0 < node) (_ : lo ≤ (node - 1) / 2) d, d = 1 ∨ d = 2 →
    ∀ (_ : 2 * node + d < hi) (hd : 2 * node + d < l.length) (hp : (node - 1) / 2 < l.length),
      ord.le l[2 * node + d] l[(node - 1) / 2])

/-- @[inv_witness SiftInv reachable]
    Initialize `SiftInv` at `node = lo` when `[lo + 1, hi)` already satisfies `IsMaxHeap`. -/
theorem siftInv_init {α : Type} (ord : SortOrder α) (l : List α) {lo hi : Nat}
    (hlo : lo < hi) (hhi : hi ≤ l.length) (hheap : IsMaxHeap ord l (lo + 1) hi) :
    SiftInv ord l lo hi lo :=
  ⟨Nat.le_refl _, hlo, hhi, fun j hj hne => hheap j (by omega),
    fun _ hpar => False.elim (by omega)⟩

theorem siftInv_done_no_child {α : Type} (ord : SortOrder α) (l : List α) {lo hi node : Nat}
    (hinv : SiftInv ord l lo hi node) (hno : hi ≤ 2 * node + 1) :
    IsMaxHeap ord l lo hi :=
  fun j hj =>
    if hjn : j = node then hjn ▸ fun _ hd _ _ _ => by rcases hd with rfl | rfl <;> omega
    else hinv.2.2.2.1 j hj hjn

theorem siftInv_done_ge_child {α : Type} (ord : SortOrder α) (l : List α) {lo hi node c : Nat}
    (hinv : SiftInv ord l lo hi node) (hcb : c < hi)
    (hmax : ∀ d, d = 1 ∨ d = 2 →
      ∀ (_ : 2 * node + d < hi) (hd : 2 * node + d < l.length) (hc' : c < l.length),
        ord.le l[2 * node + d] l[c])
    (hge : ∀ (hc' : c < l.length) (hn' : node < l.length), ord.le l[c] l[node]) :
    IsMaxHeap ord l lo hi :=
  fun j hj =>
    if hjn : j = node then
      hjn ▸ fun d hd h1 hj' hd' =>
        ord.le_trans (hmax d hd h1 hd' (by have := hinv.2.2.1; omega)) (hge _ hj')
    else hinv.2.2.2.1 j hj hjn

theorem siftInv_swap_step {α : Type} (ord : SortOrder α) (l : List α) {lo hi node c : Nat}
    (hinv : SiftInv ord l lo hi node) (hc : c = 2 * node + 1 ∨ c = 2 * node + 2) (hcb : c < hi)
    (hmax : ∀ d, d = 1 ∨ d = 2 →
      ∀ (_ : 2 * node + d < hi) (hd : 2 * node + d < l.length) (hc' : c < l.length),
        ord.le l[2 * node + d] l[c])
    (hlt : ∀ (hn' : node < l.length) (hc' : c < l.length), ord.lt l[node] l[c])
    (hnl : node < l.length) (hcl : c < l.length) :
    SiftInv ord (listSwap l node c) lo hi c := by
  rcases hinv with ⟨hlo, hnode, hhi, hrest, hgp⟩
  have hne : node ≠ c := by omega
  have hlen' : (listSwap l node c).length = l.length := listSwap_length l node c
  have hget : ∀ k (hk : k < l.length),
      (listSwap l node c)[k]'(by omega) =
        if k = c then l[node] else if k = node then l[c] else l[k] :=
    fun k hk => listSwap_getElem l hnl hcl hk
  refine ⟨by omega, hcb, by omega, fun j hj hne_jc d hd h1 hj' hd' => ?_,
    fun _ _ d hd h1 hd' hp' => ?_⟩
  · rw [hget _ (by omega), hget j (by omega)]
    by_cases hjn : j = node
    · subst hjn; simp only [hne, ↓reduceIte]
      by_cases hkc : 2 * j + d = c
      · simp only [hkc, ↓reduceIte]; exact ord.le_of_lt (hlt hnl hcl)
      · simp only [hkc, show 2 * j + d ≠ j by rcases hd with rfl | rfl <;> omega, ↓reduceIte]
        exact hmax d hd h1 (by omega) hcl
    · simp only [hne_jc, hjn,
        show 2 * j + d ≠ c by rcases hd with rfl | rfl <;> omega, ↓reduceIte]
      by_cases hkn : 2 * j + d = node
      · simp only [hkn, ↓reduceIte]
        have hjp : j = (node - 1) / 2 := by rcases hd with rfl | rfl <;> omega
        subst hjp
        rcases hc with rfl | rfl
        · exact hgp (by omega) (by omega) 1 (Or.inl rfl) hcb hcl (by omega)
        · exact hgp (by omega) (by omega) 2 (Or.inr rfl) hcb hcl (by omega)
      · simp only [hkn, ↓reduceIte]
        exact hrest j hj hjn d hd h1 (by omega) (by omega)
  · have hpar : (c - 1) / 2 = node := by omega
    rw [hget _ (by omega), hget ((c - 1) / 2) (by omega)]
    simp only [show 2 * c + d ≠ c by rcases hd with rfl | rfl <;> omega,
      show 2 * c + d ≠ node by rcases hd with rfl | rfl <;> omega, hpar, hne, ↓reduceIte]
    exact hrest c (by omega) (by omega) d hd h1 hcl (by omega)

theorem isMaxHeap_root_ge {α : Type} (ord : SortOrder α) (l : List α) {hi : Nat}
    (hhi : hi ≤ l.length) (hheap : IsMaxHeap ord l 0 hi) :
    ∀ k (hk : k < hi), ord.le (l[k]'(by omega)) (l[0]'(by omega)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    cases k with
    | zero => exact ord.le_refl _
    | succ k' =>
      let p := k' / 2
      have hd : (k' % 2 + 1) = 1 ∨ (k' % 2 + 1) = 2 := by omega
      have hch : ord.le (l[k' + 1]'(by omega)) (l[p]'(by omega)) := by
        simpa [show 2 * p + (k' % 2 + 1) = k' + 1 by omega] using
          hheap p (Nat.zero_le _) (k' % 2 + 1) hd (by omega) (by omega) (by omega)
      exact ord.le_trans hch (ih p (by omega) (by omega))

/-- Phase-2 heapsort loop invariant: prefix `[0, i)` is a max-heap, suffix `[i, n)` is sorted,
    and every element in `[0, i)` is `≤` every element in `[i, n)`. -/
@[expose] def HeapsortPhase2Inv {α : Type} (ord : SortOrder α) (init l : List α) (i : Nat) : Prop :=
  i ≤ l.length ∧ l.length = init.length ∧ List.Perm l init ∧ IsMaxHeap ord l 0 i ∧
  (∀ a b (_ : a < i) (_ : i ≤ b) (hb2 : b < l.length), ord.le (l[a]'(by omega)) (l[b]'hb2)) ∧
  (∀ a b (_ : i ≤ a) (_ : a < b) (hb : b < l.length), ord.le (l[a]'(by omega)) (l[b]'hb))

/-- @[inv_witness HeapsortPhase2Inv reachable]
    Initialize `HeapsortPhase2Inv` at the start of phase 2 (`i = init.length`) from a full max-heap. -/
theorem heapsortPhase2Inv_init {α : Type} (ord : SortOrder α) (init : List α)
    (hheap : IsMaxHeap ord init 0 init.length) :
    HeapsortPhase2Inv ord init init init.length :=
  ⟨Nat.le_refl _, rfl, .refl _, hheap,
    fun _ _ _ hi hb2 => False.elim (by omega),
    fun _ _ hi hab hb => False.elim (by omega)⟩

theorem heapsort_phase2_swap {α : Type} (ord : SortOrder α) {init l : List α} {i : Nat}
    (hpos : 0 < i) (hinv : HeapsortPhase2Inv ord init l i)
    (h0l : 0 < l.length) (hi'l : i - 1 < l.length) :
    let i' := i - 1
    let l' := listSwap l 0 i'
    List.Perm l' init ∧ (0 < i' → SiftInv ord l' 0 i' 0) ∧
    (∀ a b (_ : a < i') (_ : i' ≤ b) (hb2 : b < l'.length), ord.le (l'[a]'(by omega)) (l'[b]'hb2)) ∧
    (∀ a b (_ : i' ≤ a) (_ : a < b) (hb : b < l'.length), ord.le (l'[a]'(by omega)) (l'[b]'hb)) := by
  rcases hinv with ⟨hi, hlen, hperm, hheap, hpart, hsort⟩
  dsimp only []
  have hlen' : (listSwap l 0 (i - 1)).length = l.length := listSwap_length l 0 (i - 1)
  have hget : ∀ k (hk : k < l.length),
      (listSwap l 0 (i - 1))[k]'(by omega) =
        if k = i - 1 then l[0] else if k = 0 then l[i - 1] else l[k] :=
    fun k hk => listSwap_getElem l h0l hi'l hk
  have hroot := isMaxHeap_root_ge ord l hi hheap
  refine ⟨(listSwap_perm l 0 (i - 1)).trans hperm,
    fun hi'pos => ⟨Nat.le_refl _, hi'pos, by omega, fun j _ hne d hd h1 _ _ => ?_,
      fun _ => by omega⟩,
    fun a b ha hb1 hb2 => ?_, fun a b ha hab hb => ?_⟩
  · rw [hget _ (by omega), hget j (by omega)]
    simp only [show 2 * j + d ≠ i - 1 by omega,
      show 2 * j + d ≠ 0 by rcases hd with rfl | rfl <;> omega,
      show j ≠ i - 1 by omega, hne, ↓reduceIte]
    exact hheap j (Nat.zero_le _) d hd (by omega) (by omega) (by omega)
  · rw [hget a (by omega), hget b (by omega)]
    simp only [show a ≠ i - 1 by omega, ↓reduceIte]
    by_cases hbi : b = i - 1
    · subst hbi; simp only [↓reduceIte]
      by_cases ha0 : a = 0 <;> simp only [ha0, ↓reduceIte]
      · exact hroot (i - 1) (by omega)
      · exact hroot a (by omega)
    · simp only [hbi, show b ≠ 0 by omega, ↓reduceIte]
      by_cases ha0 : a = 0 <;> simp only [ha0, ↓reduceIte]
      · exact hpart (i - 1) b (by omega) (by omega) (by omega)
      · exact hpart a b (by omega) (by omega) (by omega)
  · rw [hget a (by omega), hget b (by omega)]
    simp only [show b ≠ i - 1 by omega, show b ≠ 0 by omega, ↓reduceIte]
    by_cases hai : a = i - 1
    · subst hai; simp only [↓reduceIte]; exact hpart 0 b hpos (by omega) (by omega)
    · simp only [hai, show a ≠ 0 by omega, ↓reduceIte]; exact hsort a b (by omega) hab (by omega)

/-! ## 6. 4-Element Stable Sorting Network & 8-Element Bidirectional Merge -/

theorem sort4_stable_net_ok {α : Type} (ord : SortOrder α) (e0 e1 e2 e3 : α) :
    letI := ord.decLt
    let a0 := if ord.lt e1 e0 then e1 else e0
    let a1 := if ord.lt e1 e0 then e0 else e1
    let b0 := if ord.lt e3 e2 then e3 else e2
    let b1 := if ord.lt e3 e2 then e2 else e3
    let c1 := ord.lt b0 a0
    let c2 := ord.lt b1 a1
    let m1 := if c1 then a0 else if c2 then b0 else a1
    let m2 := if c2 then b1 else if c1 then a1 else b0
    let o0 := if c1 then b0 else a0
    let o1 := if ord.lt m2 m1 then m2 else m1
    let o2 := if ord.lt m2 m1 then m1 else m2
    let o3 := if c2 then a1 else b1
    List.Pairwise ord.le [o0, o1, o2, o3] ∧ List.Perm [o0, o1, o2, o3] [e0, e1, e2, e3] := by
  letI := ord.decLt
  intro a0 a1 b0 b1 c1 c2 m1 m2 o0 o1 o2 o3
  have ha : ord.le a0 a1 ∧ List.Perm [a0, a1] [e0, e1] := by
    by_cases h : ord.lt e1 e0 <;> simp only [a0, a1, h, ↓reduceIte]
    · exact ⟨ord.le_of_lt h, .swap e0 e1 []⟩
    · exact ⟨(ord.not_lt_iff_le _ _).mp h, .refl _⟩
  have hb : ord.le b0 b1 ∧ List.Perm [b0, b1] [e2, e3] := by
    by_cases h : ord.lt e3 e2 <;> simp only [b0, b1, h, ↓reduceIte]
    · exact ⟨ord.le_of_lt h, .swap e2 e3 []⟩
    · exact ⟨(ord.not_lt_iff_le _ _).mp h, .refl _⟩
  have hpair : ∀ x y z w, ord.le x y → ord.le y z → ord.le z w →
      List.Pairwise ord.le [x, y, z, w] := fun _ _ _ _ h1 h2 h3 =>
    List.pairwise_cons.mpr
      ⟨by simp [h1, ord.le_trans h1 h2, ord.le_trans h1 (ord.le_trans h2 h3)],
       List.pairwise_cons.mpr
        ⟨by simp [h2, ord.le_trans h2 h3],
         List.pairwise_cons.mpr ⟨by simp [h3], List.pairwise_singleton _ _⟩⟩⟩
  have hp4 : ∀ x y z w, List.Perm [x, y, z, w] [a0, a1, b0, b1] →
      List.Perm [x, y, z, w] [e0, e1, e2, e3] := fun _ _ _ _ hp => hp.trans (ha.2.append hb.2)
  by_cases h1 : ord.lt b0 a0 <;> by_cases h2 : ord.lt b1 a1 <;>
    simp only [o0, o1, o2, o3, m1, m2, c1, c2, h1, h2, ↓reduceIte]
  · by_cases h3 : ord.lt b1 a0 <;> simp only [h3, ↓reduceIte]
    · exact ⟨hpair _ _ _ _ hb.1 (ord.le_of_lt h3) ha.1,
        hp4 _ _ _ _ (List.perm_append_comm (l₁ := [b0, b1]) (l₂ := [a0, a1]))⟩
    · exact ⟨hpair _ _ _ _ (ord.le_of_lt h1) ((ord.not_lt_iff_le _ _).mp h3) (ord.le_of_lt h2),
        hp4 _ _ _ _ ((List.Perm.cons b0 (List.Perm.cons a0 (List.Perm.swap a1 b1 []))).trans
          ((List.Perm.swap a0 b0 [a1, b1]).trans (List.Perm.cons a0 (List.Perm.swap a1 b0 [b1]))))⟩
  · simp only [show ¬ ord.lt a1 a0 from fun h => (ord.lt_iff_not_le _ _).mp h ha.1, ↓reduceIte]
    exact ⟨hpair _ _ _ _ (ord.le_of_lt h1) ha.1 ((ord.not_lt_iff_le _ _).mp h2),
      hp4 _ _ _ _ ((List.Perm.swap a0 b0 [a1, b1]).trans
        (List.Perm.cons a0 (List.Perm.swap a1 b0 [b1])))⟩
  · simp only [show ¬ ord.lt b1 b0 from fun h => (ord.lt_iff_not_le _ _).mp h hb.1, ↓reduceIte]
    exact ⟨hpair _ _ _ _ ((ord.not_lt_iff_le _ _).mp h1) hb.1 (ord.le_of_lt h2),
      hp4 _ _ _ _ (List.Perm.cons a0
        ((List.Perm.cons b0 (.swap a1 b1 [])).trans (.swap a1 b0 [b1])))⟩
  · by_cases h3 : ord.lt b0 a1 <;> simp only [h3, ↓reduceIte]
    · exact ⟨hpair _ _ _ _ ((ord.not_lt_iff_le _ _).mp h1) (ord.le_of_lt h3)
        ((ord.not_lt_iff_le _ _).mp h2),
        hp4 _ _ _ _ (List.Perm.cons a0 (.swap a1 b0 [b1]))⟩
    · exact ⟨hpair _ _ _ _ ha.1 ((ord.not_lt_iff_le _ _).mp h3) hb.1, hp4 _ _ _ _ (.refl _)⟩

/-- Single forward merge step for 8-element bidirectional merge. -/
@[expose] def upStep {α : Type} (ord : SortOrder α) (s : Nat → α) (l r : Nat) : α × Nat × Nat :=
  letI := ord.decLt
  if ord.lt (s r) (s l) then (s r, l, r + 1) else (s l, l + 1, r)

/-- Single backward merge step for 8-element bidirectional merge. -/
@[expose] def dnStep {α : Type} (ord : SortOrder α) (s : Nat → α) (rl1 rr1 : Nat) :
    α × Nat × Nat :=
  letI := ord.decLt
  if ord.lt (s (rr1 - 1)) (s (rl1 - 1)) then (s (rl1 - 1), rl1 - 1, rr1)
  else (s (rr1 - 1), rl1, rr1 - 1)

theorem upStep_eq_ite {α : Type} (ord : SortOrder α) (s : Nat → α) (l r : Nat) :
    let b := @decide (ord.lt (s r) (s l)) (ord.decLt _ _)
    upStep ord s l r = (s (if b then r else l), if b then l else l + 1, if b then r + 1 else r) := by
  dsimp only [upStep]
  letI := ord.decLt
  by_cases h : ord.lt (s r) (s l) <;> simp [h]

theorem dnStep_eq_ite {α : Type} (ord : SortOrder α) (s : Nat → α) (rl1 rr1 : Nat) :
    let b := @decide (ord.lt (s (rr1 - 1)) (s (rl1 - 1))) (ord.decLt _ _)
    dnStep ord s rl1 rr1 =
      (s (if b then rl1 - 1 else rr1 - 1),
       if b then rl1 - 1 else rl1,
       if b then rr1 else rr1 - 1) := by
  dsimp only [dnStep]
  letI := ord.decLt
  by_cases h : ord.lt (s (rr1 - 1)) (s (rl1 - 1)) <;> simp [h]

/-- `k` forward steps of the 8-element bidirectional merge. -/
@[expose] def mergeUp4 {α : Type} (ord : SortOrder α) (s : Nat → α) :
    Nat → Nat → Nat → List α × Nat × Nat
  | 0, l, r => ([], l, r)
  | k + 1, l, r =>
    let (v, l', r') := upStep ord s l r
    let (vs, lf, rf) := mergeUp4 ord s k l' r'
    (v :: vs, lf, rf)

/-- `k` backward steps of the 8-element bidirectional merge. -/
@[expose] def mergeDn4 {α : Type} (ord : SortOrder α) (s : Nat → α) :
    Nat → Nat → Nat → List α × Nat × Nat
  | 0, rl1, rr1 => ([], rl1, rr1)
  | k + 1, rl1, rr1 =>
    let (v, rl1', rr1') := dnStep ord s rl1 rr1
    let (vs, rlf, rrf) := mergeDn4 ord s k rl1' rr1'
    (vs ++ [v], rlf, rrf)

private theorem list_range_slice {α : Type} (s : Nat → α) (a b : Nat) (h : a < b) :
    List.ofFn (fun i : Fin (b - a) => s (a + i.val)) =
      s a :: List.ofFn (fun i : Fin (b - (a + 1)) => s (a + 1 + i.val)) :=
  List.ext_getElem (by simp; omega) fun i _ _ => by
    cases i with
    | zero => simp
    | succ i => simp only [List.getElem_ofFn, List.getElem_cons_succ]; congr 1; omega

private theorem list_range_snoc {α : Type} (s : Nat → α) (a b : Nat) (h : a < b) :
    List.ofFn (fun i : Fin (b - a) => s (a + i.val)) =
      List.ofFn (fun i : Fin ((b - 1) - a) => s (a + i.val)) ++ [s (b - 1)] :=
  List.ext_getElem (by simp; omega) fun i hi _ => by
    simp only [List.length_ofFn] at hi
    by_cases hlt : i < (b - 1) - a
    · rw [List.getElem_append_left (by simp; omega)]; simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, List.getElem_singleton]
      congr 1; omega

private theorem mem_range_slice {α : Type} {s : Nat → α} {a b : Nat} {x : α}
    (hx : x ∈ List.ofFn (fun i : Fin (b - a) => s (a + i.val))) :
    ∃ i, a ≤ i ∧ i < b ∧ x = s i := by
  rcases List.mem_ofFn.mp hx with ⟨⟨k, hk⟩, rfl⟩
  exact ⟨a + k, by omega, by omega, rfl⟩

private theorem mergeUp4_spec {α : Type} (ord : SortOrder α) (s : Nat → α)
    (hL : ∀ i j, i ≤ j → j < 4 → ord.le (s i) (s j))
    (hR : ∀ i j, 4 ≤ i → i ≤ j → j < 8 → ord.le (s i) (s j)) :
    ∀ k l r (_ : k + l + (r - 4) = 4) (_ : 4 ≤ r)
      (_ : 0 < l → r < 8 → ord.le (s (l - 1)) (s r))
      (_ : 4 < r → l < 4 → ord.lt (s (r - 1)) (s l)) vs lf rf,
      mergeUp4 ord s k l r = (vs, lf, rf) →
      l ≤ lf ∧ r ≤ rf ∧ lf ≤ 4 ∧ 4 ≤ rf ∧ rf ≤ 8 ∧ lf + (rf - 4) = 4 ∧
      (0 < lf → rf < 8 → ord.le (s (lf - 1)) (s rf)) ∧
      (4 < rf → lf < 4 → ord.lt (s (rf - 1)) (s lf)) ∧
      List.Pairwise ord.le vs ∧
      List.Perm vs (List.ofFn (fun i : Fin (lf - l) => s (l + i.val)) ++
        List.ofFn (fun i : Fin (rf - r) => s (r + i.val))) := by
  letI := ord.decLt
  intro k
  induction k with
  | zero =>
    intro l r _ hr4 hbl hbr vs lf rf heq
    simp only [mergeUp4, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, Nat.le_refl _, by omega, hr4, by omega, by omega, hbl, hbr, .nil, by simp⟩
  | succ k ih =>
    intro l r hsum hr4 hbl hbr vs lf rf heq
    dsimp only [mergeUp4, upStep] at heq
    by_cases hlt : ord.lt (s r) (s l)
    · simp only [hlt, ↓reduceIte] at heq
      rcases hsub : mergeUp4 ord s k l (r + 1) with ⟨vs', lf', rf'⟩
      rw [hsub] at heq; simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      rcases ih l (r + 1) (by omega) (by omega)
        (fun hl hr1 => ord.le_trans (hbl hl (by omega)) (hR r (r + 1) hr4 (by omega) hr1))
        (fun _ _ => by simpa [Nat.add_sub_cancel] using hlt) vs' lf' rf' hsub with
        ⟨hlle, hrle, hlf, hrf4, hrf8, hsumf, hblf, hbrf, hpairs, hperm⟩
      refine ⟨hlle, by omega, hlf, hrf4, hrf8, hsumf, hblf, hbrf,
        List.pairwise_cons.mpr ⟨fun y hy => ?_, hpairs⟩,
        by rw [list_range_slice s r rf' (by omega)]
           exact (List.Perm.cons (s r) hperm).trans List.perm_middle.symm⟩
      rcases List.mem_append.mp (hperm.subset hy) with h1 | h2
      · rcases mem_range_slice h1 with ⟨i, hi1, _, rfl⟩
        exact ord.le_trans (ord.le_of_lt hlt) (hL l i hi1 (by omega))
      · rcases mem_range_slice h2 with ⟨j, _, _, rfl⟩
        exact hR r j hr4 (by omega) (by omega)
    · have hle_lr := (ord.not_lt_iff_le _ _).mp hlt
      simp only [hlt, ↓reduceIte] at heq
      rcases hsub : mergeUp4 ord s k (l + 1) r with ⟨vs', lf', rf'⟩
      rw [hsub] at heq; simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      rcases ih (l + 1) r (by omega) hr4
        (fun _ _ => by simpa [Nat.add_sub_cancel] using hle_lr)
        (fun hr1 hl1 => ord.lt_of_lt_of_le (hbr hr1 (by omega)) (hL l (l + 1) (by omega) hl1))
        vs' lf' rf' hsub with
        ⟨hlle, hrle, hlf, hrf4, hrf8, hsumf, hblf, hbrf, hpairs, hperm⟩
      refine ⟨by omega, hrle, hlf, hrf4, hrf8, hsumf, hblf, hbrf,
        List.pairwise_cons.mpr ⟨fun y hy => ?_, hpairs⟩,
        by rw [list_range_slice s l lf' (by omega), List.cons_append]
           exact List.Perm.cons (s l) hperm⟩
      rcases List.mem_append.mp (hperm.subset hy) with h1 | h2
      · rcases mem_range_slice h1 with ⟨i, _, _, rfl⟩
        exact hL l i (by omega) (by omega)
      · rcases mem_range_slice h2 with ⟨j, hj1, _, rfl⟩
        exact ord.le_trans hle_lr (hR r j hr4 hj1 (by omega))

private theorem mergeDn4_spec {α : Type} (ord : SortOrder α) (s : Nat → α)
    (hL : ∀ i j, i ≤ j → j < 4 → ord.le (s i) (s j))
    (hR : ∀ i j, 4 ≤ i → i ≤ j → j < 8 → ord.le (s i) (s j))
    (kL kR : Nat) (hkL : kL ≤ 4) (hkR4 : 4 ≤ kR) (hkR8 : kR ≤ 8) (hksum : kL + (kR - 4) = 4)
    (hbl : 0 < kL → kR < 8 → ord.le (s (kL - 1)) (s kR))
    (hbr : 4 < kR → kL < 4 → ord.lt (s (kR - 1)) (s kL)) :
    ∀ k rl1 rr1 (_ : k = (rl1 - kL) + (rr1 - kR))
      (_ : kL ≤ rl1) (_ : rl1 ≤ 4) (_ : kR ≤ rr1) (_ : rr1 ≤ 8),
      let res := mergeDn4 ord s k rl1 rr1
      res.2.1 = kL ∧ res.2.2 = kR ∧ List.Pairwise ord.le res.1 ∧
      List.Perm res.1 (List.ofFn (fun i : Fin (rl1 - kL) => s (kL + i.val)) ++
        List.ofFn (fun i : Fin (rr1 - kR) => s (kR + i.val))) := by
  letI := ord.decLt
  intro k
  induction k with
  | zero =>
    intro rl1 rr1 _ _ _ _ _
    have h1 : rl1 = kL := by omega
    have h2 : rr1 = kR := by omega
    subst h1; subst h2
    exact ⟨rfl, rfl, .nil, by simp [mergeDn4]⟩
  | succ k ih =>
    intro rl1 rr1 hsum hrl_lo hrl_hi hrr_lo hrr_hi
    dsimp only [mergeDn4, dnStep]
    by_cases hlt : ord.lt (s (rr1 - 1)) (s (rl1 - 1))
    · simp only [hlt, ↓reduceIte]
      have hrl_gt : kL < rl1 := by
        by_cases h : rl1 = kL
        · subst h
          exact False.elim ((ord.lt_iff_not_le _ _).mp hlt
            (ord.le_trans (hbl (by omega) (by omega)) (hR kR (rr1 - 1) hkR4 (by omega) (by omega))))
        · omega
      rcases ih (rl1 - 1) rr1 (by omega) (by omega) (by omega) hrr_lo hrr_hi with
        ⟨hrlf, hrrf, hpairs, hperm⟩
      refine ⟨hrlf, hrrf,
        List.pairwise_append.mpr ⟨hpairs, List.pairwise_singleton _ _, fun y hy z hz => ?_⟩,
        by rw [list_range_snoc s kL rl1 hrl_gt, List.append_assoc]
           exact (hperm.append_right _).trans
             (by rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm)⟩
      simp only [List.mem_singleton] at hz; subst hz
      rcases List.mem_append.mp (hperm.subset hy) with h1 | h2
      · rcases mem_range_slice h1 with ⟨i, _, _, rfl⟩
        exact hL i (rl1 - 1) (by omega) (by omega)
      · rcases mem_range_slice h2 with ⟨j, _, _, rfl⟩
        exact ord.le_trans (hR j (rr1 - 1) (by omega) (by omega) (by omega)) (ord.le_of_lt hlt)
    · simp only [hlt, ↓reduceIte]
      have hle_lr := (ord.not_lt_iff_le _ _).mp hlt
      have hrr_gt : kR < rr1 := by
        by_cases h : rr1 = kR
        · subst h
          exact False.elim (hlt (ord.lt_of_lt_of_le (hbr (by omega) (by omega))
            (hL kL (rl1 - 1) (by omega) (by omega))))
        · omega
      rcases ih rl1 (rr1 - 1) (by omega) hrl_lo hrl_hi (by omega) (by omega) with
        ⟨hrlf, hrrf, hpairs, hperm⟩
      refine ⟨hrlf, hrrf,
        List.pairwise_append.mpr ⟨hpairs, List.pairwise_singleton _ _, fun y hy z hz => ?_⟩,
        by rw [list_range_snoc s kR rr1 hrr_gt, ← List.append_assoc]
           exact hperm.append_right _⟩
      simp only [List.mem_singleton] at hz; subst hz
      rcases List.mem_append.mp (hperm.subset hy) with h1 | h2
      · rcases mem_range_slice h1 with ⟨i, _, _, rfl⟩
        exact ord.le_trans (hL i (rl1 - 1) (by omega) (by omega)) hle_lr
      · rcases mem_range_slice h2 with ⟨j, _, _, rfl⟩
        exact hR j (rr1 - 1) (by omega) (by omega) (by omega)

theorem merge8_bidir_ok {α : Type} (ord : SortOrder α) (s : Nat → α)
    (hL : ∀ i j, i ≤ j → j < 4 → ord.le (s i) (s j))
    (hR : ∀ i j, 4 ≤ i → i ≤ j → j < 8 → ord.le (s i) (s j)) :
    let u := mergeUp4 ord s 4 0 4
    let d := mergeDn4 ord s 4 4 8
    d.2.1 = u.2.1 ∧ d.2.2 = u.2.2 ∧
    List.Pairwise ord.le (u.1 ++ d.1) ∧
    List.Perm (u.1 ++ d.1) (List.ofFn (fun i : Fin 8 => s i.val)) := by
  rcases hu : mergeUp4 ord s 4 0 4 with ⟨u1, kL, kR⟩
  rcases mergeUp4_spec ord s hL hR 4 0 4 (by omega) (by omega) (by omega) (by omega)
      u1 kL kR hu with
    ⟨_, _, hkL, hkR4, hkR8, hksum, hbl, hbr, hpairsU, hpermU⟩
  have hmd := mergeDn4_spec ord s hL hR kL kR hkL hkR4 hkR8 hksum hbl hbr 4 4 8
    (by omega) hkL (by omega) hkR8 (by omega)
  rcases hd : mergeDn4 ord s 4 4 8 with ⟨d1, dL, dR⟩
  rw [hd] at hmd; dsimp only [] at hmd ⊢
  rcases hmd with ⟨hd1, hd2, hpairsD, hpermD⟩
  refine ⟨hd1, hd2, List.pairwise_append.mpr ⟨hpairsU, hpairsD, fun x hx y hy => ?_⟩, ?_⟩
  · rcases List.mem_append.mp (hpermU.subset hx) with hxL | hxR <;>
      rcases List.mem_append.mp (hpermD.subset hy) with hyL | hyR
    · rcases mem_range_slice hxL with ⟨i, _, _, rfl⟩
      rcases mem_range_slice hyL with ⟨j, _, hj2, rfl⟩
      exact hL i j (by omega) hj2
    · rcases mem_range_slice hxL with ⟨i, _, _, rfl⟩
      rcases mem_range_slice hyR with ⟨j, hj1, hj2, rfl⟩
      exact ord.le_trans (hL i (kL - 1) (by omega) (by omega))
        (ord.le_trans (hbl (by omega) (by omega)) (hR kR j hkR4 hj1 hj2))
    · rcases mem_range_slice hxR with ⟨i, hi1, _, rfl⟩
      rcases mem_range_slice hyL with ⟨j, hj1, hj2, rfl⟩
      exact ord.le_trans (hR i (kR - 1) hi1 (by omega) (by omega))
        (ord.le_trans (ord.le_of_lt (hbr (by omega) (by omega))) (hL kL j hj1 hj2))
    · rcases mem_range_slice hxR with ⟨i, hi1, _, rfl⟩
      rcases mem_range_slice hyR with ⟨j, _, hj2, rfl⟩
      exact hR i j hi1 (by omega) hj2
  · have hcat := hpermU.append hpermD
    have hsplit : ∀ a b c (h1 : a ≤ b) (h2 : b ≤ c),
        List.ofFn (fun i : Fin (b - a) => s (a + i.val)) ++
          List.ofFn (fun i : Fin (c - b) => s (b + i.val)) =
          List.ofFn (fun i : Fin (c - a) => s (a + i.val)) := fun a b c h1 h2 =>
      List.ext_getElem (by simp; omega) fun i _ _ => by
        by_cases hlt : i < b - a
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_ofFn, List.length_ofFn]; congr 1; omega
    have hp1 : List.Perm
        ((List.ofFn (fun i : Fin (kL - 0) => s (0 + i.val)) ++
          List.ofFn (fun i : Fin (kR - 4) => s (4 + i.val))) ++
         (List.ofFn (fun i : Fin (4 - kL) => s (kL + i.val)) ++
          List.ofFn (fun i : Fin (8 - kR) => s (kR + i.val))))
        ((List.ofFn (fun i : Fin (kL - 0) => s (0 + i.val)) ++
          List.ofFn (fun i : Fin (4 - kL) => s (kL + i.val))) ++
         (List.ofFn (fun i : Fin (kR - 4) => s (4 + i.val)) ++
          List.ofFn (fun i : Fin (8 - kR) => s (kR + i.val)))) := by
      simp only [List.append_assoc]
      exact List.Perm.append_left _
        (by rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right _ List.perm_append_comm)
    rw [hsplit 0 kL 4 (Nat.zero_le _) hkL, hsplit 4 kR 8 hkR4 hkR8,
      hsplit 0 4 8 (by omega) (by omega)] at hp1
    exact hcat.trans (by simpa using hp1)

/-! ## 7. `driftsortMedian3Depth` Bounds & Monotonicity -/

theorem driftsortMedian3Depth_pos (n : Nat) : 1 ≤ driftsortMedian3Depth n := by
  conv => rhs; unfold driftsortMedian3Depth
  dsimp only
  split <;> omega

theorem driftsortMedian3Depth_ge8 {n : Nat} (hn : 8 ≤ n) :
    driftsortMedian3Depth n = 1 + driftsortMedian3Depth (n / 8) := by
  conv => lhs; unfold driftsortMedian3Depth
  simp [show ¬ n < 8 by omega]

theorem driftsortMedian3Depth_mono {n m : Nat} (hle : n ≤ m) :
    driftsortMedian3Depth n ≤ driftsortMedian3Depth m := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    rw [driftsortMedian3Depth.eq_def, driftsortMedian3Depth.eq_def]
    dsimp only
    split
    · split <;> omega
    · split
      · omega
      · have hdiv : n / 8 ≤ m / 8 := Nat.div_le_div_right hle
        have := ih (n / 8) (by omega) hdiv
        omega

/-- General depth bound: `n < 8 ^ (k + 1)` implies `driftsortMedian3Depth n ≤ k + 1`. -/
theorem driftsortMedian3Depth_le_of_lt_pow (k n : Nat) (hn : n < 8 ^ (k + 1)) :
    driftsortMedian3Depth n ≤ k + 1 := by
  induction k generalizing n with
  | zero =>
    unfold driftsortMedian3Depth
    have h8 : n < 8 := by simpa using hn
    simp [h8]
  | succ k ih =>
    unfold driftsortMedian3Depth
    by_cases h8 : n < 8
    · simp [h8]
    · simp only [h8, ↓reduceIte]
      have hpow : 8 ^ (k + 2) = 8 * 8 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv : n / 8 < 8 ^ (k + 1) := by omega
      have hrec := ih (n / 8) hdiv
      omega

/-- Exact `≤ 20` depth bound for all `n < 2 ^ 60 = 8 ^ 20` (covering every `len / 8` for
    8-byte and 16-byte slices where `8 * len < 2 ^ 64`). -/
theorem driftsortMedian3Depth_le_20 {n : Nat} (hn : n < 2 ^ 60) :
    driftsortMedian3Depth n ≤ 20 :=
  driftsortMedian3Depth_le_of_lt_pow 19 n (by
    have hpow : (2 : Nat) ^ 60 = 8 ^ 20 := by
      rw [show (8 : Nat) = 2 ^ 3 by rfl, ← Nat.pow_mul]
    omega)

/-- Exact `≤ 21` depth bound for all `n < 2 ^ 63 = 8 ^ 21`. -/
theorem driftsortMedian3Depth_le_21_of_lt_pow63 {n : Nat} (hn : n < 2 ^ 63) :
    driftsortMedian3Depth n ≤ 21 :=
  driftsortMedian3Depth_le_of_lt_pow 20 n (by
    have hpow : (2 : Nat) ^ 63 = 8 ^ 21 := by
      rw [show (8 : Nat) = 2 ^ 3 by rfl, ← Nat.pow_mul]
    omega)

end VerifiedLibraries.RustStd.Pure

end
