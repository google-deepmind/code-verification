/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairAtoms
public import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortPairV5Helpers
public import VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32UsizeDecomp
import ProofLib.Arm64.Sep.Tactics

/-!
# Shared ProofLib V5 Helpers for `quicksort<(u32, usize)>`

Provides pure lexicographic ordering, byte-slice, insertion-sort, bidirectional-merge, cyclic
partition, `Mem2RegPlan`, and `BufCell`/`wpFuncM` helpers shared across
`QuicksortU32UsizeSmall`, `QuicksortU32UsizePart`, and `QuicksortU32Usize`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Sort.QuicksortU32Usize

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 ProofLib.V4.Tactics
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Sort
open VerifiedLibraries.RustStd.Generated.Sort.QuicksortU32UsizeDecomp

/-! ## 1. Ancestor-Pivot Helpers -/

@[expose] def ancOwnUsize : PairAncPivot → SepProp
  | none => emp
  | some (ap, dq, abs) => ptsTo ap dq abs

@[expose] def ancPtrUsize : PairAncPivot → BitVec 64
  | none => 0#64
  | some (ap, _, _) => ap

@[expose] def ancValidUsize : PairAncPivot → List (BitVec 8) → Prop
  | none, _ => True
  | some (ap, _, abs), bs =>
      ap ≠ 0#64 ∧ abs.length = 16 ∧
      ∀ x ∈ decodeU32UsizeSlice bs, u32UsizeLe (decodeU32UsizeAt abs 0) x

theorem ancPivotU32UsizeRes_to_split (anc : PairAncPivot) (bs : List (BitVec 8)) (x2 : BitVec 64) :
    ancPivotU32UsizeRes anc bs x2 ⊢ ⌜x2 = ancPtrUsize anc ∧ ancValidUsize anc bs⌝ ∗ ancOwnUsize anc := by
  cases anc with
  | none =>
    simp only [ancPivotU32UsizeRes, ancPtrUsize, ancValidUsize, ancOwnUsize]
    refine pure_elim fun h => ?_
    exact pure_sepConj_intro_left ⟨h, trivial⟩ (.refl _)
  | some p =>
    rcases p with ⟨ap, dq, abs⟩
    simp only [ancPivotU32UsizeRes, ancPtrUsize, ancValidUsize, ancOwnUsize]
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ (.refl _)

theorem ancPivotU32UsizeRes_of_split (anc : PairAncPivot) (bs : List (BitVec 8)) (x2 : BitVec 64)
    (hx2 : x2 = ancPtrUsize anc) (hval : ancValidUsize anc bs) :
    ancOwnUsize anc ⊢ ancPivotU32UsizeRes anc bs x2 := by
  cases anc with
  | none =>
    simp only [ancPivotU32UsizeRes, ancPtrUsize, ancOwnUsize] at hx2 ⊢
    exact pure_intro hx2
  | some p =>
    rcases p with ⟨ap, dq, abs⟩
    simp only [ancPivotU32UsizeRes, ancPtrUsize, ancValidUsize, ancOwnUsize] at hx2 hval ⊢
    exact pure_sepConj_intro_left ⟨hx2, hval.1, hval.2.1, hval.2.2⟩ (.refl _)

theorem ancValid_of_sub {anc : PairAncPivot} {bs sub : List (BitVec 8)}
    (hanc : ancValidUsize anc bs)
    (hsub : ∀ x ∈ decodeU32UsizeSlice sub, x ∈ decodeU32UsizeSlice bs) :
    ancValidUsize anc sub := by
  cases anc with
  | none => trivial
  | some p =>
    rcases p with ⟨ap, dq, abs⟩
    exact ⟨hanc.1, hanc.2.1, fun x hx => hanc.2.2 x (hsub x hx)⟩

/-! ## 2. Lexicographic `(u32, usize)` Order Helpers -/

theorem u32UsizeLe_refl (a : U32UsizePair) : u32UsizeLe a a :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

theorem u32UsizeLe_trans {a b c : U32UsizePair}
    (h1 : u32UsizeLe a b) (h2 : u32UsizeLe b c) : u32UsizeLe a c := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Nat.le_trans h1 h2⟩

theorem u32UsizeLe_of_lt {a b : U32UsizePair} (h : u32UsizeLt a b) : u32UsizeLe a b := by
  rcases h with h | ⟨e, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, Nat.le_of_lt h⟩

theorem u32UsizeLt_iff_not_le (a b : U32UsizePair) : u32UsizeLt a b ↔ ¬ u32UsizeLe b a := by
  constructor
  · rintro (h | ⟨e, h⟩) (h' | ⟨e', h'⟩) <;>
      first | omega | (rw [e] at h'; omega) | (rw [e'] at h; omega)
  · intro h
    by_cases h1 : a.1.toNat < b.1.toNat
    · exact Or.inl h1
    · by_cases h2 : b.1.toNat < a.1.toNat
      · exact False.elim (h (Or.inl h2))
      · have heq : a.1 = b.1 := BitVec.eq_of_toNat_eq (by omega)
        exact Or.inr ⟨heq, Classical.byContradiction fun hge => h (Or.inr ⟨heq.symm, by omega⟩)⟩

theorem u32UsizeLe_iff_not_lt (a b : U32UsizePair) : u32UsizeLe a b ↔ ¬ u32UsizeLt b a := by
  rw [u32UsizeLt_iff_not_le]
  exact Classical.not_not.symm

theorem u32UsizeLt_of_le_of_lt {a b c : U32UsizePair}
    (h1 : u32UsizeLe a b) (h2 : u32UsizeLt b c) : u32UsizeLt a c := by
  rw [u32UsizeLt_iff_not_le] at h2 ⊢
  exact fun h => h2 (u32UsizeLe_trans h h1)

theorem u32UsizeLt_of_lt_of_le {a b c : U32UsizePair}
    (h1 : u32UsizeLt a b) (h2 : u32UsizeLe b c) : u32UsizeLt a c := by
  rw [u32UsizeLt_iff_not_le] at h1 ⊢
  exact fun h => h1 (u32UsizeLe_trans h2 h)

@[expose, instance_reducible] def decU32UsizeLt : DecidableRel u32UsizeLt := fun a b =>
  if h1 : a.1.toNat < b.1.toNat then isTrue (Or.inl h1)
  else if h2 : a.1 = b.1 then
    if h3 : a.2.toNat < b.2.toNat then isTrue (Or.inr ⟨h2, h3⟩)
    else isFalse (by rintro (h | ⟨_, h⟩) <;> omega)
  else isFalse (by rintro (h | ⟨e, _⟩); omega; exact h2 e)

@[expose, instance_reducible] def decU32UsizeLe : DecidableRel u32UsizeLe := fun a b =>
  letI := decU32UsizeLt
  decidable_of_iff (¬ u32UsizeLt b a) (u32UsizeLe_iff_not_lt a b).symm

theorem ule_u32Usize_ne (a b : U32UsizePair) (hne : a.1 ≠ b.1) :
    BitVec.ule b.1 a.1 = !@decide (u32UsizeLt a b) (decU32UsizeLt a b) := by
  have hne' : a.1.toNat ≠ b.1.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  by_cases hlt : a.1.toNat < b.1.toNat
  · have h1 : u32UsizeLt a b := Or.inl hlt
    simp only [h1, decide_true, Bool.not_true, BitVec.ule_eq_decide, decide_eq_false_iff_not]; omega
  · have h1 : ¬ u32UsizeLt a b := by rintro (h | ⟨e, _⟩); omega; exact hne e
    simp only [h1, decide_false, Bool.not_false, BitVec.ule_eq_decide, decide_eq_true_eq]; omega

theorem ule_u32Usize_eq (a b : U32UsizePair) (heq : a.1 = b.1) :
    BitVec.ule b.2 a.2 = !@decide (u32UsizeLt a b) (decU32UsizeLt a b) := by
  by_cases hlt : a.2.toNat < b.2.toNat
  · have h1 : u32UsizeLt a b := Or.inr ⟨heq, hlt⟩
    simp only [h1, decide_true, Bool.not_true, BitVec.ule_eq_decide, decide_eq_false_iff_not]; omega
  · have h1 : ¬ u32UsizeLt a b := by rintro (h | ⟨_, h⟩); (rw [heq] at h; omega); omega
    simp only [h1, decide_false, Bool.not_false, BitVec.ule_eq_decide, decide_eq_true_eq]; omega

/-! ## 3. BitVector, Pointer, & Byte-Slice Helpers -/

theorem bv64_beq_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false :=
  beq_eq_false_iff_ne.mpr (bv64_ne ha hb h)

theorem bv32_trunc_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by bv_solve

theorem bv64_shr1 {n : Nat} (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  simpa using bv64_shr (s := 1) h

theorem bv64_shr3 {n : Nat} (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 3 = BitVec.ofNat 64 (n / 8) := by
  simpa using bv64_shr (s := 3) h

theorem val_int64_inj {a b : BitVec 64} (h : Val.int .w64 a = Val.int .w64 b) : a = b := by
  cases h; rfl

theorem ptr_add_sub_nat (p : BitVec 64) (a b : Nat) (h : b ≤ a) :
    p + BitVec.ofNat 64 a - BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a - b) := by
  rw [show a = (a - b) + b by omega, ← ofNat64_add_ofNat]; bv_solve

theorem ptr_sub16 (base : BitVec 64) (k : Nat) (hk : 1 ≤ k) :
    base + BitVec.ofNat 64 (16 * k) - 0x10#64 = base + BitVec.ofNat 64 (16 * (k - 1)) := by
  rw [show (16 * k : Nat) = 16 * (k - 1) + 16 by omega, ← ofNat64_add_ofNat]; bv_solve

theorem ptr_add_neg16 (base : BitVec 64) (k : Nat) (hk : 1 ≤ k) :
    base + BitVec.ofNat 64 (16 * k) + 0xfffffffffffffff0#64 = base + BitVec.ofNat 64 (16 * (k - 1)) := by
  rw [show (16 * k : Nat) = 16 * (k - 1) + 16 by omega, ← ofNat64_add_ofNat]; bv_solve

theorem ptr_add_neg32 (base : BitVec 64) (k : Nat) (hk : 2 ≤ k) :
    base + BitVec.ofNat 64 (16 * k) + 0xffffffffffffffe0#64 = base + BitVec.ofNat 64 (16 * (k - 2)) := by
  rw [show (16 * k : Nat) = 16 * (k - 2) + 32 by omega, ← ofNat64_add_ofNat]; bv_solve

theorem ptr_add_neg24 (base : BitVec 64) (k : Nat) (hk : 2 ≤ k) :
    base + BitVec.ofNat 64 (16 * k) + 0xffffffffffffffe8#64 = base + BitVec.ofNat 64 (16 * (k - 2) + 8) := by
  rw [show (16 * k : Nat) = 16 * (k - 2) + 8 + 24 by omega, ← ofNat64_add_ofNat]; bv_solve

theorem ptr_add_neg8 (base : BitVec 64) (k : Nat) (hk : 1 ≤ k) :
    base + BitVec.ofNat 64 (16 * k) + 0xfffffffffffffff8#64 = base + BitVec.ofNat 64 (16 * (k - 1) + 8) := by
  rw [show (16 * k : Nat) = 16 * (k - 1) + 8 + 8 by omega, ← ofNat64_add_ofNat]; bv_solve

theorem bv64_add_not_eq_sub {len k : Nat} (hk : k < len) (_hlen : len < 2 ^ 64) :
    BitVec.ofNat 64 len + ~~~BitVec.ofNat 64 k = BitVec.ofNat 64 (len - (k + 1)) := by
  have hnot : ~~~BitVec.ofNat 64 k = -BitVec.ofNat 64 (k + 1) := by
    have : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := (ofNat64_add_ofNat k 1).symm
    rw [this]; bv_solve
  rw [hnot, ← BitVec.sub_eq_add_neg]; exact ofNat64_sub_ofNat (by omega)

theorem ptr_va_lt_iff {ptr : BitVec 64} {len a b : Nat}
    (hva : ptr.toNat + 16 * len ≤ USER_VA_LIMIT) (ha : a ≤ len) (hb : b ≤ len) :
    (ptr + BitVec.ofNat 64 (16 * a) < ptr + BitVec.ofNat 64 (16 * b)) ↔ a < b := by
  have hva' : ptr.toNat + 16 * len ≤ 281474976710656 := hva
  simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 16 * a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 16 * b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : ptr.toNat + 16 * a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : ptr.toNat + 16 * b < 2 ^ 64)]
  omega

theorem ptr_va_le_iff {ptr : BitVec 64} {len a b : Nat}
    (hva : ptr.toNat + 16 * len ≤ USER_VA_LIMIT) (ha : a ≤ len) (hb : b ≤ len) :
    (ptr + BitVec.ofNat 64 (16 * a) ≤ ptr + BitVec.ofNat 64 (16 * b)) ↔ a ≤ b := by
  have hva' : ptr.toNat + 16 * len ≤ 281474976710656 := hva
  simp only [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 16 * a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 16 * b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : ptr.toNat + 16 * a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : ptr.toNat + 16 * b < 2 ^ 64)]
  omega

theorem ptr_va_ne {ptr : BitVec 64} {len a b : Nat}
    (hva : ptr.toNat + 16 * len ≤ USER_VA_LIMIT) (ha : a ≤ len) (hb : b ≤ len) (hne : a ≠ b) :
    ptr + BitVec.ofNat 64 (16 * a) ≠ ptr + BitVec.ofNat 64 (16 * b) := fun heq => by
  have h1 := ptr_va_lt_iff hva ha hb
  have h2 := ptr_va_lt_iff hva hb ha
  rw [heq] at h1 h2
  by_cases hlt : a < b
  · exact (BitVec.lt_irrefl _) (h1.mpr hlt)
  · exact (BitVec.lt_irrefl _) (h2.mpr (by omega))

theorem bv_flag_lt_add (k : Nat) (P : Prop) [Decidable P] :
    BitVec.ofNat 64 k + BitVec.zeroExtend 64 (if (!decide P) = true then 0x0#32 else 0x1#32) =
      BitVec.ofNat 64 (k + if P then 1 else 0) := by
  by_cases h : P <;>
    simp only [h, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · rw [show BitVec.zeroExtend 64 0x1#32 = BitVec.ofNat 64 1 from by decide, ofNat64_add_ofNat]
  · rw [show BitVec.zeroExtend 64 0x0#32 = 0#64 from by decide, BitVec.add_zero, Nat.add_zero]

theorem bv_flag_le_add (k : Nat) (a b : U32UsizePair) :
    letI := decU32UsizeLt
    letI := decU32UsizeLe
    BitVec.ofNat 64 k + BitVec.zeroExtend 64 ((if (!decide (u32UsizeLt b a)) = true then 0x0#32 else 0x1#32) ^^^ 0x1#32) =
      BitVec.ofNat 64 (k + if u32UsizeLe a b then 1 else 0) := by
  letI := decU32UsizeLt
  letI := decU32UsizeLe
  by_cases h : u32UsizeLt b a
  · have hnot : ¬ u32UsizeLe a b := fun hle => (u32UsizeLt_iff_not_le _ _).mp h hle
    simp only [h, hnot, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (0x1#32 ^^^ 0x1#32 : BitVec 32) = 0x0#32 from by decide,
        show BitVec.zeroExtend 64 0x0#32 = 0#64 from by decide, BitVec.add_zero, Nat.add_zero]
  · have hle : u32UsizeLe a b := (u32UsizeLe_iff_not_lt _ _).mpr h
    simp only [h, hle, decide_false, Bool.not_false, ↓reduceIte]
    rw [show (0x0#32 ^^^ 0x1#32 : BitVec 32) = 0x1#32 from by decide,
        show BitVec.zeroExtend 64 0x1#32 = BitVec.ofNat 64 1 from by decide, ofNat64_add_ofNat]

theorem readSlice_getElem_local {bs : List (BitVec 8)} {off k i : Nat}
    (h : off + k ≤ bs.length) (hi : i < k) :
    (readSlice bs off k)[i]'(by rw [readSlice_length h]; exact hi) = bs[off + i]'(by omega) := by
  simp only [readSlice, List.getElem_take, List.getElem_drop]

theorem word32OfBytesLE_ext {a b : List (BitVec 8)} {oa ob : Nat}
    (h : ∀ j < 4, a[oa + j]? = b[ob + j]?) :
    Arm64.word32OfBytesLE a oa = Arm64.word32OfBytesLE b ob := by
  unfold Arm64.word32OfBytesLE
  simp only [List.getD_eq_getElem?_getD]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  rw [Nat.add_zero, Nat.add_zero] at h0; rw [h0, h1, h2, h3]

theorem word64OfBytesLE_ext {a b : List (BitVec 8)} {oa ob : Nat}
    (h : ∀ j < 8, a[oa + j]? = b[ob + j]?) :
    Arm64.word64OfBytesLE a oa = Arm64.word64OfBytesLE b ob := by
  unfold Arm64.word64OfBytesLE
  have hhi : Arm64.word32OfBytesLE a (oa + 4) = Arm64.word32OfBytesLE b (ob + 4) :=
    word32OfBytesLE_ext fun j hj => by simpa [Nat.add_assoc] using h (4 + j) (by omega)
  have hlo : Arm64.word32OfBytesLE a oa = Arm64.word32OfBytesLE b ob :=
    word32OfBytesLE_ext fun j hj => h j (by omega)
  rw [hhi, hlo]

theorem word32OfBytesLE_append_left {a b : List (BitVec 8)} {off : Nat} (h : off + 4 ≤ a.length) :
    Arm64.word32OfBytesLE (a ++ b) off = Arm64.word32OfBytesLE a off :=
  word32OfBytesLE_ext fun j hj => List.getElem?_append_left (by omega)

theorem word64OfBytesLE_append_left {a b : List (BitVec 8)} {off : Nat} (h : off + 8 ≤ a.length) :
    Arm64.word64OfBytesLE (a ++ b) off = Arm64.word64OfBytesLE a off :=
  word64OfBytesLE_ext fun j hj => List.getElem?_append_left (by omega)

theorem word32OfBytesLE_append_right {a b : List (BitVec 8)} {off : Nat} :
    Arm64.word32OfBytesLE (a ++ b) (a.length + off) = Arm64.word32OfBytesLE b off :=
  word32OfBytesLE_ext fun j hj => by
    rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem word64OfBytesLE_append_right {a b : List (BitVec 8)} {off : Nat} :
    Arm64.word64OfBytesLE (a ++ b) (a.length + off) = Arm64.word64OfBytesLE b off :=
  word64OfBytesLE_ext fun j hj => by
    rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem decodeU32UsizeSlice_take {bs : List (BitVec 8)} {k : Nat} (hk : 16 * k ≤ bs.length) :
    decodeU32UsizeSlice (bs.take (16 * k)) = (decodeU32UsizeSlice bs).take k := by
  have h := decodeU32UsizeSlice_append (a := bs.take (16 * k)) (b := bs.drop (16 * k)) (by simp [Nat.min_eq_left hk])
  rw [List.take_append_drop] at h
  have hl : (decodeU32UsizeSlice (bs.take (16 * k))).length = k := by
    simp [decodeU32UsizeSlice, Nat.min_eq_left hk]
  rw [h, List.take_append_of_le_length (by omega : k ≤ (decodeU32UsizeSlice (bs.take (16 * k))).length)]
  exact (List.take_of_length_le (by omega : (decodeU32UsizeSlice (bs.take (16 * k))).length ≤ k)).symm

theorem decodeU32UsizeSlice_drop {bs : List (BitVec 8)} {k : Nat} (hk : 16 * k ≤ bs.length) :
    decodeU32UsizeSlice (bs.drop (16 * k)) = (decodeU32UsizeSlice bs).drop k := by
  have h := decodeU32UsizeSlice_append (a := bs.take (16 * k)) (b := bs.drop (16 * k)) (by simp [Nat.min_eq_left hk])
  rw [List.take_append_drop] at h
  have hl : (decodeU32UsizeSlice (bs.take (16 * k))).length = k := by
    simp [decodeU32UsizeSlice, Nat.min_eq_left hk]
  rw [h, List.drop_append_of_le_length (by omega : k ≤ (decodeU32UsizeSlice (bs.take (16 * k))).length)]
  simp [hl]

theorem decodeU32UsizeAt_readSlice {bs : List (BitVec 8)} {i : Nat} (h : 16 * i + 16 ≤ bs.length) :
    decodeU32UsizeAt (readSlice bs (16 * i) 16) 0 = decodeU32UsizeAt bs i := by
  simp only [decodeU32UsizeAt, word32OfBytesLE_readSlice (by omega : 0 + 4 ≤ 16) h,
    word64OfBytesLE_readSlice (by omega : 8 + 8 ≤ 16) h, Nat.add_zero]

theorem pairwise_append_iff {α : Type} {R : α → α → Prop} {l1 l2 : List α} :
    List.Pairwise R (l1 ++ l2) ↔ List.Pairwise R l1 ∧ List.Pairwise R l2 ∧ ∀ a ∈ l1, ∀ b ∈ l2, R a b :=
  List.pairwise_append

theorem writeSlice_length {bs patch : List (BitVec 8)} {off : Nat} (h : off + patch.length ≤ bs.length) :
    (writeSlice bs off patch).length = bs.length := by simp [writeSlice]; omega

theorem writeSlice_getElem {bs patch : List (BitVec 8)} {off i : Nat}
    (h : off + patch.length ≤ bs.length) (hi : i < bs.length) :
    (writeSlice bs off patch)[i]'(by rw [writeSlice_length h]; exact hi) =
      if hlt : off ≤ i ∧ i < off + patch.length then patch[i - off]'(by omega) else bs[i] := by
  simp only [writeSlice]; by_cases h1 : i < off
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_take, dite_eq_right_of_eq_false (eq_false (by omega))]
  · by_cases h2 : i < off + patch.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
        dite_eq_left (show off ≤ i ∧ i < off + patch.length from ⟨by omega, h2⟩)]
      congr 1; simp [Nat.min_eq_left (by omega : off ≤ bs.length)]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_drop,
        dite_eq_right_of_eq_false (eq_false (by omega))]
      congr 1; simp [Nat.min_eq_left (by omega : off ≤ bs.length)]; omega

theorem decodeU32UsizeAt_writeSlice_hit {bs patch : List (BitVec 8)} {i : Nat}
    (hp : patch.length = 16) (h : 16 * i + 16 ≤ bs.length) :
    decodeU32UsizeAt (writeSlice bs (16 * i) patch) i = decodeU32UsizeAt patch 0 := by
  have heq : readSlice (writeSlice bs (16 * i) patch) (16 * i) 16 = patch := by
    refine List.ext_getElem
      (by rw [readSlice_length (by rw [writeSlice_length (by omega)]; omega), hp]) fun k hk1 hk2 => ?_
    rw [readSlice_getElem_local (by rw [writeSlice_length (by omega)]; omega) (by omega),
        writeSlice_getElem (by omega) (by omega)]
    simp [show 16 * i ≤ 16 * i + k ∧ 16 * i + k < 16 * i + patch.length by omega]
  rw [← decodeU32UsizeAt_readSlice (by rw [writeSlice_length (by omega)]; omega), heq]

theorem decodeU32UsizeAt_writeSlice_miss {bs patch : List (BitVec 8)} {i j : Nat}
    (hp : patch.length = 16) (hi : 16 * i + 16 ≤ bs.length) (hj : 16 * j + 16 ≤ bs.length) (hne : j ≠ i) :
    decodeU32UsizeAt (writeSlice bs (16 * i) patch) j = decodeU32UsizeAt bs j := by
  have heq : readSlice (writeSlice bs (16 * i) patch) (16 * j) 16 = readSlice bs (16 * j) 16 := by
    refine List.ext_getElem
      (by rw [readSlice_length (by rw [writeSlice_length (by omega)]; omega), readSlice_length hj]) fun k hk1 hk2 => ?_
    have hk16 : k < 16 := by rw [readSlice_length hj] at hk2; exact hk2
    rw [readSlice_getElem_local (by rw [writeSlice_length (by omega)]; omega) hk16,
        readSlice_getElem_local hj hk16, writeSlice_getElem (by omega) (by omega)]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  rw [← decodeU32UsizeAt_readSlice (by rw [writeSlice_length (by omega)]; omega), heq, decodeU32UsizeAt_readSlice hj]

theorem decodeU32UsizeSlice_writeSlice {bs patch : List (BitVec 8)} {n i : Nat}
    (hlen : bs.length = 16 * n) (hp : patch.length = 16) (hi : i < n) :
    decodeU32UsizeSlice (writeSlice bs (16 * i) patch) =
      (decodeU32UsizeSlice bs).set i (decodeU32UsizeAt patch 0) := by
  have hlen' : (writeSlice bs (16 * i) patch).length = 16 * n := by
    rw [writeSlice_length (by omega), hlen]
  refine List.ext_getElem
    (by rw [decodeU32UsizeSlice_length hlen', List.length_set, decodeU32UsizeSlice_length hlen]) fun k hk1 hk2 => ?_
  have hk : k < n := by rw [decodeU32UsizeSlice_length hlen'] at hk1; exact hk1
  rw [decodeU32UsizeSlice_getElem hlen' hk, List.getElem_set]
  by_cases he : i = k
  · subst he; simp only [↓reduceIte]; exact decodeU32UsizeAt_writeSlice_hit hp (by omega)
  · simp only [he, ↓reduceIte, decodeU32UsizeSlice_getElem hlen hk]
    exact decodeU32UsizeAt_writeSlice_miss hp (by omega) (by omega) (Ne.symm he)

theorem readSlice_writeSlice_disjoint {bs patch : List (BitVec 8)} {woff roff k : Nat}
    (hw : woff + patch.length ≤ bs.length) (hr : roff + k ≤ bs.length)
    (hdisj : roff + k ≤ woff ∨ woff + patch.length ≤ roff) :
    readSlice (writeSlice bs woff patch) roff k = readSlice bs roff k := by
  have hlen' : (writeSlice bs woff patch).length = bs.length := writeSlice_length hw
  refine List.ext_getElem (by rw [readSlice_length (by omega), readSlice_length hr]) fun j hj _ => ?_
  rw [readSlice_length (by omega)] at hj
  rw [readSlice_getElem_local (by omega) hj, readSlice_getElem_local hr hj,
      writeSlice_getElem hw (by omega), dite_eq_right_of_eq_false (eq_false (by omega))]

theorem decodeU32UsizeAt_writeFields {bs : List (BitVec 8)} {i : Nat} {a : BitVec 32} {b : BitVec 64}
    (hi : 16 * i + 16 ≤ bs.length) :
    let bs1 := writeSlice bs (16 * i) (Arm64.leBytes32 a)
    let bs2 := writeSlice bs1 (16 * i + 8) (Arm64.leBytes64 b)
    bs2.length = bs.length ∧
    decodeU32UsizeAt bs2 i = (a, b) ∧
    (∀ j, 16 * j + 16 ≤ bs.length → j ≠ i → decodeU32UsizeAt bs2 j = decodeU32UsizeAt bs j) := by
  intro bs1 bs2
  have h4 : (Arm64.leBytes32 a).length = 4 := by simp [Arm64.leBytes32]
  have h8 : (Arm64.leBytes64 b).length = 8 := by simp [Arm64.leBytes64]
  have hl1 : bs1.length = bs.length := writeSlice_length (by omega)
  have hl2 : bs2.length = bs.length := by dsimp only [bs2]; rw [writeSlice_length (by omega), hl1]
  have hget2 : ∀ k < bs.length, bs2.getD k 0#8 =
      if 16 * i + 8 ≤ k ∧ k < 16 * i + 16 then (Arm64.leBytes64 b).getD (k - (16 * i + 8)) 0#8
      else if 16 * i ≤ k ∧ k < 16 * i + 4 then (Arm64.leBytes32 a).getD (k - 16 * i) 0#8
      else bs.getD k 0#8 := by
    intro k hk
    have hws_getD : ∀ (l p : List (BitVec 8)) (off idx : Nat), off + p.length ≤ l.length → idx < l.length →
        (writeSlice l off p).getD idx 0#8 =
          if off ≤ idx ∧ idx < off + p.length then p.getD (idx - off) 0#8 else l.getD idx 0#8 := by
      intro l p off idx hbd hidx
      rw [List.getD_eq_getElem?_getD, writeSlice, List.append_assoc]
      by_cases h1 : idx < off
      · simp only [show ¬ (off ≤ idx ∧ idx < off + p.length) by omega, ↓reduceIte]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h1, List.getD_eq_getElem?_getD]
      · by_cases h2 : idx < off + p.length
        · simp only [show off ≤ idx ∧ idx < off + p.length by omega, and_self, ↓reduceIte]
          rw [List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take,
              Nat.min_eq_left (by omega), List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        · simp only [show ¬ (off ≤ idx ∧ idx < off + p.length) by omega, ↓reduceIte]
          rw [List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take,
              Nat.min_eq_left (by omega), List.getElem?_append_right (by omega), List.getElem?_drop,
              show off + p.length + (idx - off - p.length) = idx by omega, ← List.getD_eq_getElem?_getD]
    have h1 := hws_getD bs1 (Arm64.leBytes64 b) (16 * i + 8) k (by rw [hl1, h8]; omega) (by rw [hl1]; exact hk)
    rw [h8] at h1
    change (writeSlice bs1 (16 * i + 8) (Arm64.leBytes64 b)).getD k 0#8 = _
    rw [h1]
    by_cases hc8 : 16 * i + 8 ≤ k ∧ k < 16 * i + 16
    · rw [ite_eq_left hc8, ite_eq_left hc8]
    · rw [ite_eq_right (fun h => hc8 h), ite_eq_right (fun h => hc8 h)]
      have h2 := hws_getD bs (Arm64.leBytes32 a) (16 * i) k (by rw [h4]; omega) hk
      rw [h4] at h2
      exact h2
  have h32_eq : ∀ (x y : List (BitVec 8)) (ox oy : Nat),
      (∀ t < 4, x.getD (ox + t) 0#8 = y.getD (oy + t) 0#8) →
      Arm64.word32OfBytesLE x ox = Arm64.word32OfBytesLE y oy := fun x y ox oy h => by
    unfold Arm64.word32OfBytesLE
    rw [show x.getD ox 0#8 = y.getD oy 0#8 by simpa using h 0 (by omega),
        h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  have h64_eq : ∀ (x y : List (BitVec 8)) (ox oy : Nat),
      (∀ t < 8, x.getD (ox + t) 0#8 = y.getD (oy + t) 0#8) →
      Arm64.word64OfBytesLE x ox = Arm64.word64OfBytesLE y oy := fun x y ox oy h => by
    unfold Arm64.word64OfBytesLE
    rw [h32_eq x y (ox + 4) (oy + 4) (fun t ht => by rw [Nat.add_assoc, Nat.add_assoc]; exact h (4 + t) (by omega)),
        h32_eq x y ox oy (fun t ht => h t (by omega))]
  refine ⟨hl2, ?_, fun j hj hne => ?_⟩
  · apply Prod.ext
    · simp only [decodeU32UsizeAt]
      rw [h32_eq bs2 (Arm64.leBytes32 a) (16 * i) 0 (fun t ht => by
        rw [hget2 (16 * i + t) (by omega)]
        rw [ite_eq_right (fun h => by omega),
            ite_eq_left (by omega : 16 * i ≤ 16 * i + t ∧ 16 * i + t < 16 * i + 4)]
        congr 1; omega)]
      exact AtomSep.Pure.word32OfBytesLE_leBytes32 a
    · simp only [decodeU32UsizeAt]
      rw [h64_eq bs2 (Arm64.leBytes64 b) (16 * i + 8) 0 (fun t ht => by
        rw [hget2 (16 * i + 8 + t) (by omega)]
        rw [ite_eq_left (by omega : 16 * i + 8 ≤ 16 * i + 8 + t ∧ 16 * i + 8 + t < 16 * i + 16)]
        congr 1; omega)]
      exact AtomSep.Pure.word64OfBytesLE_leBytes64 b
  · apply Prod.ext
    · exact h32_eq bs2 bs (16 * j) (16 * j) fun t ht => by
        rw [hget2 (16 * j + t) (by omega)]
        simp only [show ¬ (16 * i + 8 ≤ 16 * j + t ∧ 16 * j + t < 16 * i + 16) by omega,
          show ¬ (16 * i ≤ 16 * j + t ∧ 16 * j + t < 16 * i + 4) by omega, ↓reduceIte]
    · exact h64_eq bs2 bs (16 * j + 8) (16 * j + 8) fun t ht => by
        rw [hget2 (16 * j + 8 + t) (by omega)]
        simp only [show ¬ (16 * i + 8 ≤ 16 * j + 8 + t ∧ 16 * j + 8 + t < 16 * i + 16) by omega,
          show ¬ (16 * i ≤ 16 * j + 8 + t ∧ 16 * j + 8 + t < 16 * i + 4) by omega, ↓reduceIte]

/-! ## 4. Pure Algorithmic Correctness Lemmas -/

theorem insertion_sort_insert_ok {xs : List U32UsizePair} {val : U32UsizePair} {pos : Nat}
    (hsort : List.Pairwise u32UsizeLe xs) (hpos : pos ≤ xs.length)
    (hlt : ∀ j (hj : j < pos), u32UsizeLe (xs[j]'(by omega)) val)
    (hgt : ∀ j (_ : pos ≤ j) (hj2 : j < xs.length), u32UsizeLt val (xs[j]'hj2)) :
    let res := xs.take pos ++ [val] ++ xs.drop pos
    res.length = xs.length + 1 ∧ List.Perm res (xs ++ [val]) ∧ List.Pairwise u32UsizeLe res := by
  intro res
  have hlen : res.length = xs.length + 1 := by simp [res]; omega
  have hperm : List.Perm res (xs ++ [val]) := by
    have h1 : List.Perm (xs.take pos ++ ([val] ++ xs.drop pos)) (xs.take pos ++ (xs.drop pos ++ [val])) :=
      List.Perm.append_left _ List.perm_append_comm
    have h2 : xs.take pos ++ (xs.drop pos ++ [val]) = xs ++ [val] := by
      rw [← List.append_assoc, List.take_append_drop]
    rw [h2] at h1; simpa only [res, List.append_assoc] using h1
  have hpw : List.Pairwise u32UsizeLe res := by
    have hsplit : List.Pairwise u32UsizeLe (xs.take pos ++ xs.drop pos) := by rwa [List.take_append_drop]
    rcases pairwise_append_iff.mp hsplit with ⟨hp1, hp2, h12⟩
    dsimp only [res]; rw [List.append_assoc, pairwise_append_iff]; refine ⟨hp1, ?_, ?_⟩
    · simp only [List.singleton_append, List.pairwise_cons]; refine ⟨fun b hb => ?_, hp2⟩
      rcases List.mem_iff_getElem.mp hb with ⟨k, hk, rfl⟩
      simp only [List.length_drop] at hk; rw [List.getElem_drop]
      exact u32UsizeLe_of_lt (hgt (pos + k) (by omega) (by omega))
    · intro a ha b hb
      rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
      simp only [List.length_take] at hk; rw [List.getElem_take]
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hlt k (by omega)
      · have hmem : xs[k]'(by omega) ∈ xs.take pos :=
          List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩
        exact h12 _ hmem _ hb'
  exact ⟨hlen, hperm, hpw⟩

theorem insertion_sort_insert_fn (s : Nat → U32UsizePair) (v : U32UsizePair) (n pos : Nat)
    (hpos : pos ≤ n)
    (hsort : ∀ a b, a ≤ b → b < n → u32UsizeLe (s a) (s b))
    (hle : ∀ k, k < pos → u32UsizeLe (s k) v)
    (hlt : ∀ k, pos ≤ k → k < n → u32UsizeLt v (s k)) :
    let s' : Nat → U32UsizePair := fun k => if k < pos then s k else if k = pos then v else s (k - 1)
    List.Perm (List.ofFn (fun j : Fin (n + 1) => s' j.val))
              (List.ofFn (fun j : Fin n => s j.val) ++ [v]) ∧
    (∀ a b, a ≤ b → b < n + 1 → u32UsizeLe (s' a) (s' b)) := by
  intro s'
  let xs := List.ofFn (fun j : Fin n => s j.val)
  have hxs_len : xs.length = n := List.length_ofFn
  have hpw : List.Pairwise u32UsizeLe xs := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [xs, List.getElem_ofFn]; exact hsort a b (Nat.le_of_lt hab) (by simpa [xs] using hb)
  have hins := insertion_sort_insert_ok hpw (by omega : pos ≤ xs.length)
    (fun j hj => by simpa [xs] using hle j hj)
    (fun j hj1 hj2 => by simpa [xs] using hlt j hj1 (by simpa [xs] using hj2))
  have hres : List.ofFn (fun j : Fin (n + 1) => s' j.val) = xs.take pos ++ [v] ++ xs.drop pos := by
    refine List.ext_getElem (by simp [hxs_len]; omega) fun j hj _ => ?_
    simp only [List.getElem_ofFn, s']
    by_cases h1 : j < pos
    · simp only [h1, ↓reduceIte]
      rw [List.getElem_append_left (by simp [hxs_len]; omega),
          List.getElem_append_left (by simp [hxs_len]; omega), List.getElem_take]
      simp [xs]
    · by_cases h2 : j = pos
      · subst h2; simp only [h1, ↓reduceIte]
        rw [List.getElem_append_left (by simp [hxs_len]; omega),
            List.getElem_append_right (by simp [hxs_len]; omega)]
        simp [hxs_len, Nat.min_eq_left hpos]
      · simp only [h1, h2, ↓reduceIte]
        rw [List.getElem_append_right (by simp [hxs_len]; omega), List.getElem_drop]
        simp only [xs, List.getElem_ofFn, List.length_append, List.length_take, hxs_len,
          Nat.min_eq_left hpos, List.length_singleton]
        congr 1; omega
  rw [← hres] at hins
  refine ⟨hins.2.1, fun a b hab hb => ?_⟩
  by_cases heq : a = b
  · subst heq; exact u32UsizeLe_refl _
  · have hpw' := List.pairwise_iff_getElem.mp hins.2.2 a b (by simp; omega) (by simp; omega) (by omega)
    simpa only [List.getElem_ofFn] using hpw'

@[expose] def bidirUpStep (s : Nat → U32UsizePair) (ul ur : Nat) : U32UsizePair × Nat × Nat :=
  letI := decU32UsizeLt
  if u32UsizeLt (s ur) (s ul) then (s ur, ul, ur + 1) else (s ul, ul + 1, ur)

@[expose] def bidirDnStep (s : Nat → U32UsizePair) (dl dr : Nat) : U32UsizePair × Nat × Nat :=
  letI := decU32UsizeLt
  if u32UsizeLt (s (dr - 1)) (s (dl - 1)) then (s (dl - 1), dl - 1, dr) else (s (dr - 1), dl, dr - 1)

@[expose] def bidirRunUp (s : Nat → U32UsizePair) : Nat → Nat → Nat → List U32UsizePair × Nat × Nat
  | 0, ul, ur => ([], ul, ur)
  | k + 1, ul, ur =>
    let (v, ul', ur') := bidirUpStep s ul ur
    let (rest, ul'', ur'') := bidirRunUp s k ul' ur'
    (v :: rest, ul'', ur'')

@[expose] def bidirRunDn (s : Nat → U32UsizePair) : Nat → Nat → Nat → List U32UsizePair × Nat × Nat
  | 0, dl, dr => ([], dl, dr)
  | k + 1, dl, dr =>
    let (v, dl', dr') := bidirDnStep s dl dr
    let (rest, dl'', dr'') := bidirRunDn s k dl' dr'
    (rest ++ [v], dl'', dr'')

theorem bidirRunUp_spec (s : Nat → U32UsizePair) (half len : Nat)
    (hsL : ∀ i j, i ≤ j → j < half → u32UsizeLe (s i) (s j))
    (hsR : ∀ i j, half ≤ i → i ≤ j → j < len → u32UsizeLe (s i) (s j)) :
    ∀ k ul ur out ul' ur', ul ≤ half → half ≤ ur → ur ≤ len → ul + (ur - half) + k ≤ half → half ≤ len - half →
      bidirRunUp s k ul ur = (out, ul', ur') →
      ul ≤ ul' ∧ ul' ≤ half ∧ ur ≤ ur' ∧ ur' ≤ len ∧
      ul' + (ur' - half) = ul + (ur - half) + k ∧ out.length = k ∧
      List.Pairwise u32UsizeLe out ∧
      List.Perm out (List.ofFn (fun i : Fin (ul' - ul) => s (ul + i.val)) ++ List.ofFn (fun i : Fin (ur' - ur) => s (ur + i.val))) ∧
      (∀ x ∈ out, (∀ i, ul' ≤ i → i < half → u32UsizeLe x (s i)) ∧ (∀ j, ur' ≤ j → j < len → u32UsizeLe x (s j))) ∧
      (∀ i, ul ≤ i → i < ul' → ∀ j, ur' ≤ j → j < len → u32UsizeLe (s i) (s j)) ∧
      (∀ j, ur ≤ j → j < ur' → ∀ i, ul' ≤ i → i < half → u32UsizeLt (s j) (s i)) := by
  letI := decU32UsizeLt
  intro k; induction k with
  | zero =>
    intro ul ur out ul' ur' hul hur1 hur2 hsum hhalf heq
    simp only [bidirRunUp, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨Nat.le_refl _, hul, Nat.le_refl _, hur2, by omega, rfl, List.Pairwise.nil, by simp, ?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ h1 h2; omega
    · intro _ h1 h2; omega
  | succ k ih =>
    intro ul ur out ul' ur' hul hur1 hur2 hsum hhalf heq
    have hul_lt : ul < half := by omega
    have hur_lt : ur < len := by omega
    dsimp only [bidirRunUp, bidirUpStep] at heq
    by_cases hlt : u32UsizeLt (s ur) (s ul)
    · simp only [hlt, ↓reduceIte] at heq
      rcases hrun : bidirRunUp s k ul (ur + 1) with ⟨rest, ul1, ur1⟩
      rw [hrun] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      rcases ih ul (ur + 1) rest ul1 ur1 hul (by omega) (by omega) (by omega) hhalf hrun with
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      have hsr_le_rest : ∀ x ∈ rest, u32UsizeLe (s ur) x := fun x hx => by
        have hmem := h8.subset hx; simp only [List.mem_append, List.mem_ofFn] at hmem
        rcases hmem with ⟨⟨i, hi⟩, rfl⟩ | ⟨⟨j, hj⟩, rfl⟩
        · exact u32UsizeLe_of_lt (u32UsizeLt_of_lt_of_le hlt (hsL ul (ul + i) (by omega) (by omega)))
        · exact hsR ur (ur + 1 + j) hur1 (by omega) (by omega)
      refine ⟨h1, h2, by omega, h4, by omega, by simp [h6], List.pairwise_cons.mpr ⟨hsr_le_rest, h7⟩, ?_, ?_, ?_, ?_⟩
      · have hsplitR : List.ofFn (fun i : Fin (ur1 - ur) => s (ur + i.val)) =
            s ur :: List.ofFn (fun i : Fin (ur1 - (ur + 1)) => s (ur + 1 + i.val)) := by
          refine List.ext_getElem (by simp; omega) fun idx hidx1 hidx2 => ?_
          cases idx with
          | zero => simp
          | succ idx' => simp only [List.getElem_ofFn, List.getElem_cons_succ]; congr 1; omega
        exact (List.Perm.cons (s ur) h8).trans
          (List.perm_middle.symm.trans (List.Perm.append_left _ (List.Perm.of_eq hsplitR.symm)))
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨fun i hi1 hi2 => u32UsizeLe_of_lt (u32UsizeLt_of_lt_of_le hlt (hsL ul i (by omega) hi2)),
                 fun j hj1 hj2 => hsR ur j hur1 (by omega) hj2⟩
        · exact h9 x hx'
      · exact h10
      · intro j hj1 hj2 i hi1 hi2
        by_cases hje : j = ur
        · subst hje; exact u32UsizeLt_of_lt_of_le hlt (hsL ul i (by omega) hi2)
        · exact h11 j (by omega) hj2 i hi1 hi2
    · simp only [hlt, ↓reduceIte] at heq
      have hle_lr : u32UsizeLe (s ul) (s ur) := (u32UsizeLe_iff_not_lt _ _).mpr hlt
      rcases hrun : bidirRunUp s k (ul + 1) ur with ⟨rest, ul1, ur1⟩
      rw [hrun] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      rcases ih (ul + 1) ur rest ul1 ur1 (by omega) hur1 hur2 (by omega) hhalf hrun with
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      have hsl_le_rest : ∀ x ∈ rest, u32UsizeLe (s ul) x := fun x hx => by
        have hmem := h8.subset hx; simp only [List.mem_append, List.mem_ofFn] at hmem
        rcases hmem with ⟨⟨i, hi⟩, rfl⟩ | ⟨⟨j, hj⟩, rfl⟩
        · exact hsL ul (ul + 1 + i) (by omega) (by omega)
        · exact u32UsizeLe_trans hle_lr (hsR ur (ur + j) hur1 (by omega) (by omega))
      refine ⟨by omega, h2, h3, h4, by omega, by simp [h6], List.pairwise_cons.mpr ⟨hsl_le_rest, h7⟩, ?_, ?_, ?_, ?_⟩
      · have hsplitL : List.ofFn (fun i : Fin (ul1 - ul) => s (ul + i.val)) =
            s ul :: List.ofFn (fun i : Fin (ul1 - (ul + 1)) => s (ul + 1 + i.val)) := by
          refine List.ext_getElem (by simp; omega) fun idx hidx1 hidx2 => ?_
          cases idx with
          | zero => simp
          | succ idx' => simp only [List.getElem_ofFn, List.getElem_cons_succ]; congr 1; omega
        exact (List.Perm.cons (s ul) h8).trans (List.Perm.append_right _ (List.Perm.of_eq hsplitL.symm))
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨fun i hi1 hi2 => hsL ul i (by omega) hi2,
                 fun j hj1 hj2 => u32UsizeLe_trans hle_lr (hsR ur j hur1 (by omega) hj2)⟩
        · exact h9 x hx'
      · intro i hi1 hi2 j hj1 hj2
        by_cases hie : i = ul
        · subst hie; exact u32UsizeLe_trans hle_lr (hsR ur j hur1 (by omega) hj2)
        · exact h10 i (by omega) hi2 j hj1 hj2
      · exact h11

theorem bidirRunDn_spec (s : Nat → U32UsizePair) (half len : Nat)
    (hsL : ∀ i j, i ≤ j → j < half → u32UsizeLe (s i) (s j))
    (hsR : ∀ i j, half ≤ i → i ≤ j → j < len → u32UsizeLe (s i) (s j)) :
    ∀ k dl dr out dl' dr', dl ≤ half → half ≤ dr → dr ≤ len → (half - dl) + (len - dr) + k ≤ half → half ≤ len - half →
      bidirRunDn s k dl dr = (out, dl', dr') →
      dl' ≤ dl ∧ half ≤ dr' ∧ dr' ≤ dr ∧
      (half - dl') + (len - dr') = (half - dl) + (len - dr) + k ∧ out.length = k ∧
      List.Pairwise u32UsizeLe out ∧
      List.Perm out (List.ofFn (fun i : Fin (dl - dl') => s (dl' + i.val)) ++ List.ofFn (fun i : Fin (dr - dr') => s (dr' + i.val))) ∧
      (∀ x ∈ out, (∀ i, i < dl' → u32UsizeLe (s i) x) ∧ (∀ j, half ≤ j → j < dr' → u32UsizeLe (s j) x)) ∧
      (∀ i, dl' ≤ i → i < dl → ∀ j, half ≤ j → j < dr' → u32UsizeLt (s j) (s i)) ∧
      (∀ j, dr' ≤ j → j < dr → ∀ i, i < dl' → u32UsizeLe (s i) (s j)) := by
  letI := decU32UsizeLt
  intro k; induction k with
  | zero =>
    intro dl dr out dl' dr' hdl hdr1 hdr2 hsum hhalf heq
    simp only [bidirRunDn, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    refine ⟨Nat.le_refl _, hdr1, Nat.le_refl _, by omega, rfl, List.Pairwise.nil, by simp, ?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ h1 h2; omega
    · intro _ h1 h2; omega
  | succ k ih =>
    intro dl dr out dl' dr' hdl hdr1 hdr2 hsum hhalf heq
    have hdl_pos : 0 < dl := by omega
    have hdr_gt : half < dr := by omega
    dsimp only [bidirRunDn, bidirDnStep] at heq
    by_cases hlt : u32UsizeLt (s (dr - 1)) (s (dl - 1))
    · simp only [hlt, ↓reduceIte] at heq
      rcases hrun : bidirRunDn s k (dl - 1) dr with ⟨rest, dl1, dr1⟩
      rw [hrun] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      rcases ih (dl - 1) dr rest dl1 dr1 (by omega) hdr1 hdr2 (by omega) hhalf hrun with
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      have hrest_le : ∀ x ∈ rest, u32UsizeLe x (s (dl - 1)) := fun x hx => by
        have hmem := h7.subset hx; simp only [List.mem_append, List.mem_ofFn] at hmem
        rcases hmem with ⟨⟨i, hi⟩, rfl⟩ | ⟨⟨j, hj⟩, rfl⟩
        · exact hsL (dl1 + i) (dl - 1) (by omega) (by omega)
        · exact u32UsizeLe_of_lt (u32UsizeLt_of_le_of_lt (hsR (dr1 + j) (dr - 1) (by omega) (by omega) (by omega)) hlt)
      refine ⟨by omega, h2, h3, by omega, by simp [h5], ?_, ?_, ?_, ?_, ?_⟩
      · exact pairwise_append_iff.mpr ⟨h6, List.pairwise_singleton _ _, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact hrest_le a ha⟩
      · have hsplitL : List.ofFn (fun i : Fin (dl - dl1) => s (dl1 + i.val)) =
            List.ofFn (fun i : Fin (dl - 1 - dl1) => s (dl1 + i.val)) ++ [s (dl - 1)] := by
          refine List.ext_getElem (by simp; omega) fun idx hidx1 hidx2 => ?_
          by_cases hlast : idx < dl - 1 - dl1
          · rw [List.getElem_ofFn, List.getElem_append_left (by simp; exact hlast), List.getElem_ofFn]
          · have : idx = dl - 1 - dl1 := by simp at hidx1; omega
            subst this; rw [List.getElem_ofFn, List.getElem_append_right (by simp)]; simp; congr 1; omega
        have hp1 : List.Perm ((List.ofFn (fun i : Fin (dl - 1 - dl1) => s (dl1 + i.val)) ++ List.ofFn (fun i : Fin (dr - dr1) => s (dr1 + i.val))) ++ [s (dl - 1)])
            ((List.ofFn (fun i : Fin (dl - 1 - dl1) => s (dl1 + i.val)) ++ [s (dl - 1)]) ++ List.ofFn (fun i : Fin (dr - dr1) => s (dr1 + i.val))) := by
          simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
        exact (h7.append_right [s (dl - 1)]).trans (hp1.trans (List.Perm.append_right _ (List.Perm.of_eq hsplitL.symm)))
      · intro x hx; rcases List.mem_append.mp hx with hx' | hx'
        · exact h8 x hx'
        · rw [List.mem_singleton.mp hx']
          exact ⟨fun i hi => hsL i (dl - 1) (by omega) (by omega),
                 fun j hj1 hj2 => u32UsizeLe_of_lt (u32UsizeLt_of_le_of_lt (hsR j (dr - 1) hj1 (by omega) (by omega)) hlt)⟩
      · intro i hi1 hi2 j hj1 hj2
        by_cases hie : i = dl - 1
        · subst hie; exact u32UsizeLt_of_le_of_lt (hsR j (dr - 1) hj1 (by omega) (by omega)) hlt
        · exact h9 i hi1 (by omega) j hj1 hj2
      · exact h10
    · simp only [hlt, ↓reduceIte] at heq
      have hle_lr : u32UsizeLe (s (dl - 1)) (s (dr - 1)) := (u32UsizeLe_iff_not_lt _ _).mpr hlt
      rcases hrun : bidirRunDn s k dl (dr - 1) with ⟨rest, dl1, dr1⟩
      rw [hrun] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      rcases ih dl (dr - 1) rest dl1 dr1 hdl (by omega) (by omega) (by omega) hhalf hrun with
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      have hrest_le : ∀ x ∈ rest, u32UsizeLe x (s (dr - 1)) := fun x hx => by
        have hmem := h7.subset hx; simp only [List.mem_append, List.mem_ofFn] at hmem
        rcases hmem with ⟨⟨i, hi⟩, rfl⟩ | ⟨⟨j, hj⟩, rfl⟩
        · exact u32UsizeLe_trans (hsL (dl1 + i) (dl - 1) (by omega) (by omega)) hle_lr
        · exact hsR (dr1 + j) (dr - 1) (by omega) (by omega) (by omega)
      refine ⟨h1, h2, by omega, by omega, by simp [h5], ?_, ?_, ?_, ?_, ?_⟩
      · exact pairwise_append_iff.mpr ⟨h6, List.pairwise_singleton _ _, fun a ha b hb => by
          rw [List.mem_singleton.mp hb]; exact hrest_le a ha⟩
      · have hsplitR : List.ofFn (fun i : Fin (dr - dr1) => s (dr1 + i.val)) =
            List.ofFn (fun i : Fin (dr - 1 - dr1) => s (dr1 + i.val)) ++ [s (dr - 1)] := by
          refine List.ext_getElem (by simp; omega) fun idx hidx1 hidx2 => ?_
          by_cases hlast : idx < dr - 1 - dr1
          · rw [List.getElem_ofFn, List.getElem_append_left (by simp; exact hlast), List.getElem_ofFn]
          · have : idx = dr - 1 - dr1 := by simp at hidx1; omega
            subst this; rw [List.getElem_ofFn, List.getElem_append_right (by simp)]; simp; congr 1; omega
        have hp1 : List.Perm ((List.ofFn (fun i : Fin (dl - dl1) => s (dl1 + i.val)) ++ List.ofFn (fun i : Fin (dr - 1 - dr1) => s (dr1 + i.val))) ++ [s (dr - 1)])
            (List.ofFn (fun i : Fin (dl - dl1) => s (dl1 + i.val)) ++ List.ofFn (fun i : Fin (dr - dr1) => s (dr1 + i.val))) := by
          rw [List.append_assoc]; exact List.Perm.append_left _ (List.Perm.of_eq hsplitR.symm)
        exact (h7.append_right [s (dr - 1)]).trans hp1
      · intro x hx; rcases List.mem_append.mp hx with hx' | hx'
        · exact h8 x hx'
        · rw [List.mem_singleton.mp hx']
          exact ⟨fun i hi => u32UsizeLe_trans (hsL i (dl - 1) (by omega) (by omega)) hle_lr,
                 fun j hj1 hj2 => hsR j (dr - 1) hj1 (by omega) (by omega)⟩
      · exact h9
      · intro j hj1 hj2 i hi
        by_cases hje : j = dr - 1
        · subst hje; exact u32UsizeLe_trans (hsL i (dl - 1) (by omega) (by omega)) hle_lr
        · exact h10 j hj1 (by omega) i hi

theorem merge_bidir_ok (s : Nat → U32UsizePair) (half len : Nat) (hhalf : 1 ≤ half)
    (hlen : len = 2 * half ∨ len = 2 * half + 1)
    (hsL : ∀ i j, i ≤ j → j < half → u32UsizeLe (s i) (s j))
    (hsR : ∀ i j, half ≤ i → i ≤ j → j < len → u32UsizeLe (s i) (s j)) :
    let (up, ul, ur) := bidirRunUp s half 0 half
    let (dn, dl, dr) := bidirRunDn s half half len
    ul ≤ dl ∧ ur ≤ dr ∧
    (len = 2 * half → ul = dl ∧ ur = dr ∧
      List.Pairwise u32UsizeLe (up ++ dn) ∧ List.Perm (up ++ dn) (List.ofFn (fun i : Fin len => s i.val))) ∧
    (len = 2 * half + 1 →
      ((ul + 1 = dl ∧ ur = dr ∧ List.Pairwise u32UsizeLe (up ++ [s ul] ++ dn) ∧ List.Perm (up ++ [s ul] ++ dn) (List.ofFn (fun i : Fin len => s i.val))) ∨
       (ul = dl ∧ ur + 1 = dr ∧ List.Pairwise u32UsizeLe (up ++ [s ur] ++ dn) ∧ List.Perm (up ++ [s ur] ++ dn) (List.ofFn (fun i : Fin len => s i.val))))) := by
  rcases hru : bidirRunUp s half 0 half with ⟨up, ul, ur⟩
  rcases hrd : bidirRunDn s half half len with ⟨dn, dl, dr⟩
  have hup := bidirRunUp_spec s half len hsL hsR half 0 half up ul ur (by omega) (Nat.le_refl _) (by omega) (by omega) (by omega) hru
  have hdn := bidirRunDn_spec s half len hsL hsR half half len dn dl dr (Nat.le_refl _) (by omega) (Nat.le_refl _) (by omega) (by omega) hrd
  dsimp only
  rcases hup with ⟨_, hul_le, hur_ge, hur_le, hsumU, _, hpwU, hpermU, hU_le, hU_L, hU_R⟩
  rcases hdn with ⟨hdl_le, hdr_ge, hdr_le, hsumD, _, hpwD, hpermD, hD_ge, hD_L, hD_R⟩
  have hul_dl : ul ≤ dl := Classical.byContradiction fun h => by
    have hlt : dl < ul := by omega
    have hur_dr : ur < dr := by omega
    have h1 := hU_L dl (by omega) hlt ur (Nat.le_refl _) (by omega)
    have h2 := hD_L dl (Nat.le_refl _) (by omega) ur hur_ge hur_dr
    exact (u32UsizeLt_iff_not_le _ _).mp h2 h1
  have hur_dr : ur ≤ dr := Classical.byContradiction fun h => by
    have hlt : dr < ur := by omega
    have hul_dl' : ul < dl := by omega
    have h1 := hU_R dr hdr_ge hlt ul (Nat.le_refl _) (by omega)
    have h2 := hD_R dr (Nat.le_refl _) (by omega) ul hul_dl'
    exact (u32UsizeLt_iff_not_le _ _).mp h1 h2
  have hofFn_split : ∀ a b c, a ≤ b → b ≤ c →
      List.ofFn (fun i : Fin (c - a) => s (a + i.val)) =
        List.ofFn (fun i : Fin (b - a) => s (a + i.val)) ++ List.ofFn (fun i : Fin (c - b) => s (b + i.val)) := fun a b c hab hbc => by
    refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
    by_cases hlt : k < b - a
    · rw [List.getElem_ofFn, List.getElem_append_left (by simp; exact hlt), List.getElem_ofFn]
    · rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega), List.getElem_ofFn]; congr 1; simp; omega
  have htotal : List.ofFn (fun i : Fin len => s i.val) =
      List.ofFn (fun i : Fin (half - 0) => s (0 + i.val)) ++ List.ofFn (fun i : Fin (len - half) => s (half + i.val)) := by
    have := hofFn_split 0 half len (Nat.zero_le _) (by omega); simpa only [Nat.sub_zero, Nat.zero_add] using this
  refine ⟨hul_dl, hur_dr, fun hev => ?_, fun hodd => ?_⟩
  · have h1 : ul = dl := by omega
    have h2 : ur = dr := by omega
    refine ⟨h1, h2, pairwise_append_iff.mpr ⟨hpwU, hpwD, fun a ha b hb => ?_⟩, ?_⟩
    · have hb_mem := hpermD.subset hb; simp only [List.mem_append, List.mem_ofFn] at hb_mem
      rcases hb_mem with ⟨⟨i, hi⟩, rfl⟩ | ⟨⟨j, hj⟩, rfl⟩
      · exact (hU_le a ha).1 (dl + i) (by omega) (by omega)
      · exact (hU_le a ha).2 (dr + j) (by omega) (by omega)
    · rw [htotal, hofFn_split 0 ul half (Nat.zero_le _) hul_le, hofFn_split half ur len hur_ge hur_le]
      rw [← h1, ← h2] at hpermD
      have hp := hpermU.append hpermD
      simp only [List.append_assoc] at hp ⊢
      refine hp.trans (List.Perm.append_left _ ?_)
      have hsw := List.perm_append_comm (l₁ := List.ofFn (fun i : Fin (ur - half) => s (half + i.val))) (l₂ := List.ofFn (fun i : Fin (half - ul) => s (ul + i.val)))
      simpa only [List.append_assoc] using hsw.append_right (List.ofFn (fun i : Fin (len - ur) => s (ur + i.val)))
  · by_cases hcase : ul + 1 = dl
    · left; have h2 : ur = dr := by omega
      refine ⟨hcase, h2, ?_, ?_⟩
      · rw [List.append_assoc, pairwise_append_iff]
        refine ⟨hpwU, List.pairwise_cons.mpr ⟨fun b hb => (hD_ge b hb).1 ul (by omega), hpwD⟩, fun a ha b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact (hU_le a ha).1 ul (Nat.le_refl _) (by omega)
        · exact u32UsizeLe_trans ((hU_le a ha).1 ul (Nat.le_refl _) (by omega)) ((hD_ge b hb').1 ul (by omega))
      · rw [htotal, hofFn_split 0 ul half (Nat.zero_le _) hul_le, hofFn_split ul dl half hul_dl hdl_le,
            hofFn_split half ur len hur_ge hur_le]
        have hmid : List.ofFn (fun i : Fin (dl - ul) => s (ul + i.val)) = [s ul] := by
          refine List.ext_getElem (by simp; omega) fun k hk1 _ => ?_
          have : k = 0 := by simp at hk1; omega
          subst this; simp
        rw [hmid]; rw [← h2] at hpermD
        have hp := (hpermU.append (List.Perm.refl [s ul])).append hpermD
        simp only [List.append_assoc] at hp ⊢
        refine hp.trans (List.Perm.append_left _ ?_)
        have hswap1 := List.perm_append_comm
          (l₁ := List.ofFn (fun i : Fin (ur - half) => s (half + i.val)))
          (l₂ := [s ul] ++ List.ofFn (fun i : Fin (half - dl) => s (dl + i.val)))
        simpa only [List.append_assoc] using hswap1.append_right (List.ofFn (fun i : Fin (len - ur) => s (ur + i.val)))
    · right; have h1 : ul = dl := (by omega); have h2 : ur + 1 = dr := (by omega)
      refine ⟨h1, h2, ?_, ?_⟩
      · rw [List.append_assoc, pairwise_append_iff]
        refine ⟨hpwU, List.pairwise_cons.mpr ⟨fun b hb => (hD_ge b hb).2 ur hur_ge (by omega), hpwD⟩, fun a ha b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact (hU_le a ha).2 ur (Nat.le_refl _) (by omega)
        · exact u32UsizeLe_trans ((hU_le a ha).2 ur (Nat.le_refl _) (by omega)) ((hD_ge b hb').2 ur hur_ge (by omega))
      · rw [htotal, hofFn_split 0 ul half (Nat.zero_le _) hul_le, hofFn_split half ur len hur_ge hur_le,
            hofFn_split ur dr len hur_dr hdr_le]
        have hmid : List.ofFn (fun i : Fin (dr - ur) => s (ur + i.val)) = [s ur] := by
          refine List.ext_getElem (by simp; omega) fun k hk1 _ => ?_
          have : k = 0 := by simp at hk1; omega
          subst this; simp
        rw [hmid]; rw [← h1] at hpermD
        have hp := (hpermU.append (List.Perm.refl [s ur])).append hpermD
        simp only [List.append_assoc] at hp ⊢
        refine hp.trans (List.Perm.append_left _ ?_)
        have hswap := List.perm_append_comm
          (l₁ := List.ofFn (fun i : Fin (ur - half) => s (half + i.val)) ++ [s ur])
          (l₂ := List.ofFn (fun i : Fin (half - ul) => s (ul + i.val)))
        simpa only [List.append_assoc] using hswap.append_right (List.ofFn (fun i : Fin (len - dr) => s (dr + i.val)))

theorem perm_cons_eraseIdx {α : Type} : ∀ (l : List α) (i : Nat) (hi : i < l.length),
    List.Perm (l[i]'hi :: l.eraseIdx i) l := by
  intro l; induction l with
  | nil => intro _ hi; cases hi
  | cons a t ih =>
    intro i hi; cases i with
    | zero => exact .refl _
    | succ i' =>
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
      exact (List.Perm.swap _ _ _).trans (List.Perm.cons a (ih i' (by simpa using hi)))

structure CyclicInv (bsOrig bs : List (BitVec 8)) (saved : U32UsizePair) (n leftCnt r : Nat)
    (P : U32UsizePair → Prop) : Prop where
  hlen : bs.length = 16 * n
  hleft : 1 + leftCnt ≤ r - 1
  hr_lo : 2 ≤ r
  hr_hi : r ≤ n
  h0 : decodeU32UsizeAt bs 0 = decodeU32UsizeAt bsOrig 0
  hP : ∀ k, 1 ≤ k → k < 1 + leftCnt → P (decodeU32UsizeAt bs k)
  hnP : ∀ k, 1 + leftCnt ≤ k → k < r - 1 → ¬ P (decodeU32UsizeAt bs k)
  hrest : ∀ k, r ≤ k → k < n → decodeU32UsizeAt bs k = decodeU32UsizeAt bsOrig k
  hperm : List.Perm (saved :: (decodeU32UsizeSlice bs).eraseIdx (r - 1)) (decodeU32UsizeSlice bsOrig)

theorem perm_eraseIdx_set {α : Type} {l : List α} {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) (x : α) :
    List.Perm (l[j] :: ((l.set i l[j]).set j x).eraseIdx i) (x :: l.eraseIdx i) := by
  letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  rw [List.perm_iff_count]; intro a
  have hcount_erase : ∀ (xs : List α) (idx : Nat) (hidx : idx < xs.length),
      xs.count a = (xs.eraseIdx idx).count a + if xs[idx] = a then 1 else 0 := fun xs idx hidx => by
    have hp : List.Perm xs (xs[idx] :: xs.eraseIdx idx) := (perm_cons_eraseIdx xs idx hidx).symm
    rw [hp.count_eq, List.count_cons]; simp [beq_iff_eq]
  have hcount_set : ∀ (xs : List α) (idx : Nat) (hidx : idx < xs.length) (y : α),
      (xs.set idx y).count a + (if xs[idx] = a then 1 else 0) = xs.count a + (if y = a then 1 else 0) := fun xs idx hidx y => by
    have h1 := hcount_erase xs idx hidx
    have h2 := hcount_erase (xs.set idx y) idx (by simp [hidx])
    rw [List.eraseIdx_set_eq, List.getElem_set_self] at h2; omega
  have h1 := hcount_erase l i hi
  have h2 := hcount_erase ((l.set i l[j]).set j x) i (by simp [hi])
  have h3 := hcount_set (l.set i l[j]) j (by simp [hj]) x
  have h4 := hcount_set l i hi l[j]
  have hget1 : ((l.set i l[j]).set j x)[i]'(by simp [hi]) = l[j] := by
    rw [List.getElem_set_ne (Ne.symm hne), List.getElem_set_self]
  have hget2 : (l.set i l[j])[j]'(by simp [hj]) = l[j] := by rw [List.getElem_set_ne hne]
  rw [hget1] at h2; rw [hget2] at h3
  simp only [List.count_cons, beq_iff_eq]; omega

theorem perm_eraseIdx_swap_hole {α : Type} {l : List α} {p r : Nat}
    (hp : p ≤ r - 1) (hr2 : 2 ≤ r) (hrn : r < l.length) :
    List.Perm (((l.set (r - 1) l[p]).set p l[r]).eraseIdx r) (l.eraseIdx (r - 1)) := by
  letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  rw [List.perm_iff_count]; intro a
  have hcount_erase : ∀ (xs : List α) (idx : Nat) (hidx : idx < xs.length),
      xs.count a = (xs.eraseIdx idx).count a + if xs[idx] = a then 1 else 0 := fun xs idx hidx => by
    have hp' : List.Perm xs (xs[idx] :: xs.eraseIdx idx) := (perm_cons_eraseIdx xs idx hidx).symm
    rw [hp'.count_eq, List.count_cons]; simp [beq_iff_eq]
  have hcount_set : ∀ (xs : List α) (idx : Nat) (hidx : idx < xs.length) (y : α),
      (xs.set idx y).count a + (if xs[idx] = a then 1 else 0) = xs.count a + (if y = a then 1 else 0) := fun xs idx hidx y => by
    have h1 := hcount_erase xs idx hidx
    have h2 := hcount_erase (xs.set idx y) idx (by simp [hidx])
    rw [List.eraseIdx_set_eq, List.getElem_set_self] at h2; omega
  have h1 := hcount_erase l (r - 1) (by omega)
  have h2 := hcount_erase ((l.set (r - 1) l[p]).set p l[r]) r (by simp; omega)
  have h3 := hcount_set (l.set (r - 1) l[p]) p (by simp; omega) l[r]
  have h4 := hcount_set l (r - 1) (by omega) l[p]
  have hgetR : ((l.set (r - 1) l[p]).set p l[r])[r]'(by simp; omega) = l[r] := by
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
  have hgetP : (l.set (r - 1) l[p])[p]'(by simp; omega) = l[p] := by
    by_cases hpe : p = r - 1
    · subst hpe; rw [List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm hpe)]
  rw [hgetR] at h2; rw [hgetP] at h3; omega

theorem cyclicInv_init {bsOrig : List (BitVec 8)} {n : Nat}
    (hlen : bsOrig.length = 16 * n) (hn : 2 ≤ n) (P : U32UsizePair → Prop) :
    CyclicInv bsOrig bsOrig (decodeU32UsizeAt bsOrig 1) n 0 2 P :=
  { hlen := hlen, hleft := by omega, hr_lo := Nat.le_refl _, hr_hi := hn, h0 := rfl,
    hP := fun _ _ h => by omega, hnP := fun _ _ h => by omega, hrest := fun _ _ _ => rfl,
    hperm := by
      have h1 : 1 < (decodeU32UsizeSlice bsOrig).length := by rw [decodeU32UsizeSlice_length hlen]; omega
      simpa [decodeU32UsizeSlice_getElem hlen (by omega : 1 < n)] using
        perm_cons_eraseIdx (decodeU32UsizeSlice bsOrig) 1 h1 }

theorem cyclicInv_step {bsOrig bs : List (BitVec 8)} {saved : U32UsizePair} {n leftCnt r : Nat}
    {P : U32UsizePair → Prop} [DecidablePred P]
    (hinv : CyclicInv bsOrig bs saved n leftCnt r P) (hr : r < n) :
    let vP := readSlice bs (16 * (1 + leftCnt)) 16
    let vR := readSlice bs (16 * r) 16
    let bs' := writeSlice (writeSlice bs (16 * (r - 1)) vP) (16 * (1 + leftCnt)) vR
    let leftCnt' := leftCnt + if P (decodeU32UsizeAt bs r) then 1 else 0
    CyclicInv bsOrig bs' saved n leftCnt' (r + 1) P := by
  intro vP vR bs' leftCnt'
  have hlen := hinv.hlen; have hleft := hinv.hleft; have hr_lo := hinv.hr_lo
  have hvP : vP.length = 16 := readSlice_length (by omega)
  have hvR : vR.length = 16 := readSlice_length (by omega)
  have hlen1 : (writeSlice bs (16 * (r - 1)) vP).length = 16 * n := by rw [writeSlice_length (by omega), hlen]
  have hlen' : bs'.length = 16 * n := by rw [writeSlice_length (by omega), hlen1]
  have hdec' : decodeU32UsizeSlice bs' =
      ((decodeU32UsizeSlice bs).set (r - 1) (decodeU32UsizeAt bs (1 + leftCnt))).set (1 + leftCnt) (decodeU32UsizeAt bs r) := by
    rw [decodeU32UsizeSlice_writeSlice hlen1 hvR (by omega), decodeU32UsizeSlice_writeSlice hlen hvP (by omega),
        decodeU32UsizeAt_readSlice (by omega), decodeU32UsizeAt_readSlice (by omega)]
  have hget : ∀ k, k < n → decodeU32UsizeAt bs' k =
      if k = 1 + leftCnt then decodeU32UsizeAt bs r
      else if k = r - 1 then decodeU32UsizeAt bs (1 + leftCnt) else decodeU32UsizeAt bs k := fun k hk => by
    have h1 : decodeU32UsizeAt bs' k = (decodeU32UsizeSlice bs')[k]'(by rw [decodeU32UsizeSlice_length hlen']; exact hk) :=
      (decodeU32UsizeSlice_getElem hlen' hk).symm
    have h2 : (decodeU32UsizeSlice bs')[k]'(by rw [decodeU32UsizeSlice_length hlen']; exact hk) =
        (((decodeU32UsizeSlice bs).set (r - 1) (decodeU32UsizeAt bs (1 + leftCnt))).set (1 + leftCnt) (decodeU32UsizeAt bs r))[k]'(by simp [decodeU32UsizeSlice_length hlen, hk]) := by
      simp only [hdec']
    rw [h1, h2]
    by_cases h1e : k = 1 + leftCnt
    · subst h1e; simp [List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm h1e)]; simp only [h1e, ↓reduceIte]
      by_cases h2e : k = r - 1
      · subst h2e; simp [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm h2e)]; simp [h2e, decodeU32UsizeSlice_getElem hlen hk]
  exact {
    hlen := hlen',
    hleft := (by dsimp [leftCnt']; split <;> omega),
    hr_lo := (by omega),
    hr_hi := (by omega),
    h0 := (by rw [hget 0 (by omega)]; simp [show (0 : Nat) ≠ 1 + leftCnt by omega, show (0 : Nat) ≠ r - 1 by omega, hinv.h0]),
    hP := fun k hk1 hk2 => by
      have hkn : k < n := by dsimp [leftCnt'] at hk2; split at hk2 <;> omega
      rw [hget k hkn]
      by_cases h1 : k = 1 + leftCnt
      · subst h1; simp only [↓reduceIte]; dsimp [leftCnt'] at hk2; split at hk2; assumption; omega
      · simp only [h1, ↓reduceIte, show k ≠ r - 1 by dsimp [leftCnt'] at hk2; split at hk2 <;> omega]
        exact hinv.hP k hk1 (by dsimp [leftCnt'] at hk2; split at hk2 <;> omega),
    hnP := fun k hk1 hk2 => by
      rw [hget k (by omega)]
      by_cases h1 : k = 1 + leftCnt
      · subst h1; simp only [↓reduceIte]; dsimp [leftCnt'] at hk1; split at hk1; omega; assumption
      · simp only [h1, ↓reduceIte]; by_cases h2 : k = r - 1
        · subst h2; simp only [↓reduceIte]; exact hinv.hnP (1 + leftCnt) (Nat.le_refl _) (by omega)
        · simp only [h2, ↓reduceIte]; exact hinv.hnP k (by dsimp [leftCnt'] at hk1; split at hk1 <;> omega) (by omega),
    hrest := fun k hk1 hk2 => by
      rw [hget k hk2]; simp only [show k ≠ 1 + leftCnt by omega, show k ≠ r - 1 by omega, ↓reduceIte]
      exact hinv.hrest k (by omega) hk2,
    hperm := by
      have hp := perm_eraseIdx_swap_hole (l := decodeU32UsizeSlice bs) (p := 1 + leftCnt) (r := r)
        hleft hr_lo (by rw [decodeU32UsizeSlice_length hlen]; exact hr)
      simp only [decodeU32UsizeSlice_getElem hlen (by omega : 1 + leftCnt < n),
        decodeU32UsizeSlice_getElem hlen hr, ← hdec'] at hp
      exact (List.Perm.cons saved hp).trans hinv.hperm }

theorem cyclicInv_finish {bsOrig bs : List (BitVec 8)} {saved16 : List (BitVec 8)} {n leftCnt : Nat}
    {P : U32UsizePair → Prop} [DecidablePred P] (hs16 : saved16.length = 16)
    (hinv : CyclicInv bsOrig bs (decodeU32UsizeAt saved16 0) n leftCnt n P) :
    let vP := readSlice bs (16 * (1 + leftCnt)) 16
    let bs' := writeSlice (writeSlice bs (16 * (n - 1)) vP) (16 * (1 + leftCnt)) saved16
    let leftCnt' := leftCnt + if P (decodeU32UsizeAt saved16 0) then 1 else 0
    bs'.length = 16 * n ∧ leftCnt' < n ∧
    decodeU32UsizeAt bs' 0 = decodeU32UsizeAt bsOrig 0 ∧
    (∀ k, 1 ≤ k → k < 1 + leftCnt' → P (decodeU32UsizeAt bs' k)) ∧
    (∀ k, 1 + leftCnt' ≤ k → k < n → ¬ P (decodeU32UsizeAt bs' k)) ∧
    List.Perm (decodeU32UsizeSlice bs') (decodeU32UsizeSlice bsOrig) := by
  intro vP bs' leftCnt'
  have hlen := hinv.hlen; have hleft := hinv.hleft; have hr_lo := hinv.hr_lo
  have hvP : vP.length = 16 := readSlice_length (by omega)
  have hlen1 : (writeSlice bs (16 * (n - 1)) vP).length = 16 * n := by rw [writeSlice_length (by omega), hlen]
  have hlen' : bs'.length = 16 * n := by rw [writeSlice_length (by omega), hlen1]
  have hdec' : decodeU32UsizeSlice bs' =
      ((decodeU32UsizeSlice bs).set (n - 1) (decodeU32UsizeAt bs (1 + leftCnt))).set (1 + leftCnt) (decodeU32UsizeAt saved16 0) := by
    rw [decodeU32UsizeSlice_writeSlice hlen1 hs16 (by omega),
        decodeU32UsizeSlice_writeSlice hlen hvP (by omega), decodeU32UsizeAt_readSlice (by omega)]
  have hget : ∀ k, k < n → decodeU32UsizeAt bs' k =
      if k = 1 + leftCnt then decodeU32UsizeAt saved16 0
      else if k = n - 1 then decodeU32UsizeAt bs (1 + leftCnt) else decodeU32UsizeAt bs k := fun k hk => by
    have h1 : decodeU32UsizeAt bs' k = (decodeU32UsizeSlice bs')[k]'(by rw [decodeU32UsizeSlice_length hlen']; exact hk) :=
      (decodeU32UsizeSlice_getElem hlen' hk).symm
    have h2 : (decodeU32UsizeSlice bs')[k]'(by rw [decodeU32UsizeSlice_length hlen']; exact hk) =
        (((decodeU32UsizeSlice bs).set (n - 1) (decodeU32UsizeAt bs (1 + leftCnt))).set (1 + leftCnt) (decodeU32UsizeAt saved16 0))[k]'(by simp [decodeU32UsizeSlice_length hlen, hk]) := by
      simp only [hdec']
    rw [h1, h2]
    by_cases h1e : k = 1 + leftCnt
    · subst h1e; simp [List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm h1e)]; simp only [h1e, ↓reduceIte]
      by_cases h2e : k = n - 1
      · subst h2e; simp [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm h2e)]; simp [h2e, decodeU32UsizeSlice_getElem hlen hk]
  refine ⟨hlen', by dsimp [leftCnt']; split <;> omega,
    by rw [hget 0 (by omega)]; simp [show (0 : Nat) ≠ 1 + leftCnt by omega, show (0 : Nat) ≠ n - 1 by omega, hinv.h0],
    fun k hk1 hk2 => by
      have hkn : k < n := by dsimp [leftCnt'] at hk2; split at hk2 <;> omega
      rw [hget k hkn]
      by_cases h1 : k = 1 + leftCnt
      · subst h1; simp only [↓reduceIte]; dsimp [leftCnt'] at hk2; split at hk2; assumption; omega
      · simp only [h1, ↓reduceIte, show k ≠ n - 1 by dsimp [leftCnt'] at hk2; split at hk2 <;> omega]
        exact hinv.hP k hk1 (by dsimp [leftCnt'] at hk2; split at hk2 <;> omega),
    fun k hk1 hk2 => by
      rw [hget k hk2]
      by_cases h1 : k = 1 + leftCnt
      · subst h1; simp only [↓reduceIte]; dsimp [leftCnt'] at hk1; split at hk1; omega; assumption
      · simp only [h1, ↓reduceIte]; by_cases h2 : k = n - 1
        · subst h2; simp only [↓reduceIte]; exact hinv.hnP (1 + leftCnt) (Nat.le_refl _) (by omega)
        · simp only [h2, ↓reduceIte]; exact hinv.hnP k (by dsimp [leftCnt'] at hk1; split at hk1 <;> omega) (by omega),
    ?_⟩
  by_cases he : n - 1 = 1 + leftCnt
  · have hdec_eq : decodeU32UsizeSlice bs' = (decodeU32UsizeSlice bs).set (n - 1) (decodeU32UsizeAt saved16 0) := by
      rw [hdec', ← he, List.set_set]
    have hidx' : n - 1 < ((decodeU32UsizeSlice bs).set (n - 1) (decodeU32UsizeAt saved16 0)).length := by
      rw [List.length_set, decodeU32UsizeSlice_length hlen]; omega
    have hp := (perm_cons_eraseIdx _ (n - 1) hidx').symm
    rw [List.getElem_set_self, List.eraseIdx_set_eq, ← hdec_eq] at hp
    exact hp.trans hinv.hperm
  · have hidx_n : n - 1 < (decodeU32UsizeSlice bs').length := by rw [decodeU32UsizeSlice_length hlen']; omega
    have hp1 : List.Perm (decodeU32UsizeSlice bs') ((decodeU32UsizeSlice bs')[n - 1]'hidx_n :: (decodeU32UsizeSlice bs').eraseIdx (n - 1)) :=
      (perm_cons_eraseIdx _ (n - 1) hidx_n).symm
    have hget_last : (decodeU32UsizeSlice bs')[n - 1]'hidx_n = decodeU32UsizeAt bs (1 + leftCnt) := by
      rw [decodeU32UsizeSlice_getElem hlen' (by omega), hget (n - 1) (by omega)]
      simp only [he, ↓reduceIte]
    have hp2 := perm_eraseIdx_set (l := decodeU32UsizeSlice bs) (i := n - 1) (j := 1 + leftCnt)
      (by rw [decodeU32UsizeSlice_length hlen]; omega) (by rw [decodeU32UsizeSlice_length hlen]; omega) he (decodeU32UsizeAt saved16 0)
    simp only [decodeU32UsizeSlice_getElem hlen (by omega : 1 + leftCnt < n), ← hdec'] at hp2
    rw [hget_last] at hp1
    exact (hp1.trans hp2).trans hinv.hperm

theorem swap0_perm {bs : List (BitVec 8)} {len pivIdx : Nat}
    (hlen : bs.length = 16 * len) (hpiv : pivIdx < len) :
    let bs0 := writeSlice (writeSlice bs 0 (readSlice bs (16 * pivIdx) 16)) (16 * pivIdx) (readSlice bs 0 16)
    bs0.length = 16 * len ∧
    decodeU32UsizeAt bs0 0 = decodeU32UsizeAt bs pivIdx ∧
    List.Perm (decodeU32UsizeSlice bs0) (decodeU32UsizeSlice bs) := by
  intro bs0
  have h16_0 : (readSlice bs 0 16).length = 16 := readSlice_length (by omega)
  have h16_p : (readSlice bs (16 * pivIdx) 16).length = 16 := readSlice_length (by omega)
  have hbl1 : (writeSlice bs 0 (readSlice bs (16 * pivIdx) 16)).length = 16 * len := by
    rw [writeSlice_length (by omega), hlen]
  have hbl0 : bs0.length = 16 * len := by rw [writeSlice_length (by omega), hbl1]
  have hswap : decodeU32UsizeSlice bs0 =
      ((decodeU32UsizeSlice bs).set 0 (decodeU32UsizeAt bs pivIdx)).set pivIdx (decodeU32UsizeAt bs 0) := by
    dsimp only [bs0]
    rw [decodeU32UsizeSlice_writeSlice hbl1 h16_0 hpiv,
        show (0 : Nat) = 16 * 0 from rfl,
        decodeU32UsizeSlice_writeSlice hlen h16_p (by omega),
        decodeU32UsizeAt_readSlice (by omega), decodeU32UsizeAt_readSlice (by omega)]
  have hlen_dec : (decodeU32UsizeSlice bs).length = len := decodeU32UsizeSlice_length hlen
  have h0_val : decodeU32UsizeAt bs0 0 = decodeU32UsizeAt bs pivIdx := by
    have hget := decodeU32UsizeSlice_getElem hbl0 (by omega : 0 < len)
    rw [← hget]; simp only [hswap]
    by_cases hp0 : pivIdx = 0
    · subst hp0; rw [List.getElem_set_self]
    · rw [List.getElem_set_ne hp0, List.getElem_set_self]
  refine ⟨hbl0, h0_val, ?_⟩
  rw [hswap]
  by_cases hp0 : pivIdx = 0
  · subst hp0
    have heq : ((decodeU32UsizeSlice bs).set 0 (decodeU32UsizeAt bs 0)).set 0 (decodeU32UsizeAt bs 0) = decodeU32UsizeSlice bs := by
      refine List.ext_getElem (by simp) fun k hk _ => ?_
      rw [List.getElem_set]; split
      · rename_i heq0; subst heq0; exact (decodeU32UsizeSlice_getElem hlen (by omega)).symm
      · rw [List.getElem_set_ne (by omega)]
    exact List.Perm.of_eq heq
  · have hget0 : (((decodeU32UsizeSlice bs).set 0 (decodeU32UsizeAt bs pivIdx)).set pivIdx (decodeU32UsizeAt bs 0))[0]'(by simp [hlen_dec]; omega) = decodeU32UsizeAt bs pivIdx := by
      rw [List.getElem_set_ne hp0, List.getElem_set_self]
    have hp1 : List.Perm (((decodeU32UsizeSlice bs).set 0 (decodeU32UsizeAt bs pivIdx)).set pivIdx (decodeU32UsizeAt bs 0))
        ((decodeU32UsizeAt bs pivIdx) :: (((decodeU32UsizeSlice bs).set 0 (decodeU32UsizeAt bs pivIdx)).set pivIdx (decodeU32UsizeAt bs 0)).eraseIdx 0) := by
      have := perm_cons_eraseIdx (l := ((decodeU32UsizeSlice bs).set 0 (decodeU32UsizeAt bs pivIdx)).set pivIdx (decodeU32UsizeAt bs 0)) (i := 0) (by simp [hlen_dec]; omega)
      rw [hget0] at this; exact this.symm
    have hp2 := perm_eraseIdx_set (l := decodeU32UsizeSlice bs) (i := 0) (j := pivIdx) (by omega) (by omega) (Ne.symm hp0) (decodeU32UsizeAt bs 0)
    simp only [decodeU32UsizeSlice_getElem hlen hpiv] at hp2
    have hp3 := perm_cons_eraseIdx (l := decodeU32UsizeSlice bs) (i := 0) (by omega)
    rw [decodeU32UsizeSlice_getElem hlen (by omega)] at hp3
    exact hp1.trans (hp2.trans hp3)

theorem swap0_partition_props {bs : List (BitVec 8)} {len leftOut : Nat} {P Q : U32UsizePair → Prop}
    (hlen : bs.length = 16 * len) (hlo : leftOut < len)
    (hL : ∀ j, 1 ≤ j → j < 1 + leftOut → P (decodeU32UsizeAt bs j))
    (hR : ∀ j, 1 + leftOut ≤ j → j < len → Q (decodeU32UsizeAt bs j)) :
    let bsSw := writeSlice (writeSlice bs 0 (readSlice bs (16 * leftOut) 16)) (16 * leftOut) (readSlice bs 0 16)
    bsSw.length = 16 * len ∧
    List.Perm (decodeU32UsizeSlice bsSw) (decodeU32UsizeSlice bs) ∧
    decodeU32UsizeAt bsSw leftOut = decodeU32UsizeAt bs 0 ∧
    (∀ j, j < leftOut → P (decodeU32UsizeAt bsSw j)) ∧
    (∀ j, leftOut + 1 ≤ j → j < len → Q (decodeU32UsizeAt bsSw j)) := by
  intro bsSw
  rcases swap0_perm hlen hlo with ⟨hbl, _, hperm⟩
  have h16_0 : (readSlice bs 0 16).length = 16 := readSlice_length (by omega)
  have h16_l : (readSlice bs (16 * leftOut) 16).length = 16 := readSlice_length (by omega)
  have hbl1 : (writeSlice bs 0 (readSlice bs (16 * leftOut) 16)).length = 16 * len := by
    rw [writeSlice_length (by omega), hlen]
  have hpiv : decodeU32UsizeAt bsSw leftOut = decodeU32UsizeAt bs 0 := by
    dsimp only [bsSw]
    rw [decodeU32UsizeAt_writeSlice_hit h16_0 (by omega), show (0 : Nat) = 16 * 0 from rfl,
        decodeU32UsizeAt_readSlice (by omega)]
  refine ⟨hbl, hperm, hpiv, ?_, ?_⟩
  · intro j hj
    dsimp only [bsSw]; rw [decodeU32UsizeAt_writeSlice_miss h16_0 (by omega) (by omega) (by omega)]
    by_cases hj0 : j = 0
    · subst hj0
      rw [show (0 : Nat) = 16 * 0 from rfl, decodeU32UsizeAt_writeSlice_hit h16_l (by omega),
          decodeU32UsizeAt_readSlice (by omega)]
      exact hL leftOut (by omega) (by omega)
    · rw [show (0 : Nat) = 16 * 0 from rfl, decodeU32UsizeAt_writeSlice_miss h16_l (by omega) (by omega) hj0]
      exact hL j (by omega) (by omega)
  · intro j hj1 hj2
    dsimp only [bsSw]
    rw [decodeU32UsizeAt_writeSlice_miss h16_0 (by omega) (by omega) (by omega),
        show (0 : Nat) = 16 * 0 from rfl, decodeU32UsizeAt_writeSlice_miss h16_l (by omega) (by omega) (by omega)]
    exact hR j (by omega) hj2

theorem sorted_concat3 {l r : List U32UsizePair} {p : U32UsizePair}
    (hl : List.Pairwise u32UsizeLe l) (hr : List.Pairwise u32UsizeLe r)
    (hlp : ∀ x ∈ l, u32UsizeLe x p) (hpr : ∀ y ∈ r, u32UsizeLe p y) :
    List.Pairwise u32UsizeLe (l ++ [p] ++ r) := by
  rw [pairwise_append_iff]; refine ⟨?_, hr, ?_⟩
  · rw [pairwise_append_iff]
    exact ⟨hl, List.pairwise_singleton _ _, fun a ha b hb => by simp at hb; subst hb; exact hlp a ha⟩
  · intro a ha b hb
    rcases List.mem_append.mp ha with ha' | ha'
    · exact u32UsizeLe_trans (hlp a ha') (hpr b hb)
    · simp at ha'; subst ha'; exact hpr b hb

theorem perm_bs_of_split3 {bsL bsP bsR bsL' bsR' : List (BitVec 8)} {leftOut rightLen : Nat}
    (hL : bsL.length = 16 * leftOut) (hP : bsP.length = 16)
    (hL' : bsL'.length = 16 * leftOut) (hR' : bsR'.length = 16 * rightLen)
    (hpL : List.Perm (decodeU32UsizeSlice bsL') (decodeU32UsizeSlice bsL))
    (hpR : List.Perm (decodeU32UsizeSlice bsR') (decodeU32UsizeSlice bsR)) :
    (bsL' ++ bsP ++ bsR').length = 16 * (leftOut + 1 + rightLen) ∧
    List.Perm (decodeU32UsizeSlice (bsL' ++ bsP ++ bsR')) (decodeU32UsizeSlice (bsL ++ bsP ++ bsR)) := by
  refine ⟨by simp [hL', hP, hR']; omega, ?_⟩
  rw [decodeU32UsizeSlice_append (a := bsL' ++ bsP) (by simp [hL', hP]),
      decodeU32UsizeSlice_append (a := bsL') (by rw [hL']; omega),
      decodeU32UsizeSlice_append (a := bsL ++ bsP) (by simp [hL, hP]),
      decodeU32UsizeSlice_append (a := bsL) (by rw [hL]; omega)]
  exact (hpL.append (List.Perm.refl _)).append hpR

/-! ## 5. `Mem2RegPlan` & ProofLib V5 Memory Helpers -/

@[expose] def qsPlan : Mem2RegPlan :=
  { fields := [], kept := [⟨0, 0, 784⟩], retArities := [], entryAbs := [] }

theorem qsPlan_ok : checkMem2Reg quicksortU32Usize_l2 qsPlan = true := by
  decide +kernel

abbrev qsPfn : PromotedFn := promoteFn quicksortU32Usize_l2 qsPlan

theorem updateBytes_length {bs patch : List (BitVec 8)} {off : Nat}
    (h : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  rw [updateBytes_eq_writeSlice, writeSlice_length h]

theorem updateBytes_w128_length {bs : List (BitVec 8)} {off : Nat} {w : BitVec 128}
    (hoff : off + 16 ≤ bs.length) :
    (updateBytes bs off (Val.encodeLE .w128 (.v128 w))).length = bs.length := by
  rw [val_encodeLE_w128, updateBytes_eq_writeSlice, writeSlice_length (by simp [Arm64.leBytes128]; omega)]

theorem updateBytes_w32_length {bs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (hoff : off + 4 ≤ bs.length) :
    (updateBytes bs off (Val.encodeLE .w32 (.int .w32 w))).length = bs.length := by
  rw [val_encodeLE_w32, updateBytes_eq_writeSlice, writeSlice_length (by simp [Arm64.leBytes32]; omega)]

@[expose] def ab16Own (ab : AllocaId → BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 16 ∨ₛ (∃ₛ scr : List (BitVec 8), ⌜scr.length = 16⌝ ∗ ptsTo (ab 0) .full scr)

/-- @[inv_witness ab16Own reachable] -/
theorem ab16Own_of_uninit (ab : AllocaId → BitVec 64) :
    ptsToUninit (ab 0) 16 ⊢ ab16Own ab :=
  sepOr_intro_left _ _

theorem ab16Own_of_ptsTo (ab : AllocaId → BitVec 64) (scr : List (BitVec 8)) (h : scr.length = 16) :
    ptsTo (ab 0) .full scr ⊢ ab16Own ab :=
  Entails.trans (pure_sepConj_intro_left h (.refl _))
    (Entails.trans (sepExists_intro (fun s : List (BitVec 8) => ⌜s.length = 16⌝ ∗ ptsTo (ab 0) .full s) scr)
      (sepOr_intro_right (ptsToUninit (ab 0) 16) _))

theorem ab16Own_reclaim (ab : AllocaId → BitVec 64) :
    ab16Own ab ⊢ |==> ptsToUninit (ab 0) 16 :=
  sepOr_elim (bupd_intro _)
    (sepExists_elim fun scr => pure_sepConj_elim_left fun h => bupd_reclaim_ptsTo_len (ab 0) scr 16 h)

theorem buf_write_ab16_w128 (base : BitVec 64) (c : BufCell) (v : Val)
    (hc : c = .uninit base 16 ∨ ∃ scr : List (BitVec 8), scr.length = 16 ∧ c = .init base .full scr) :
    c.write base .w128 v = some [.init base .full (Val.encodeLE .w128 v)] := by
  rcases hc with rfl | ⟨scr, hscr, rfl⟩
  · exact BufCell.write_uninit_zero_eq base .w128 v
  · rw [BufCell.write_init_zero base scr .w128 v (by omega) (by simp [MemW.bytes]; omega)]
    have hlen : (Val.encodeLE .w128 v).length = 16 := by
      cases v <;> simp [Val.encodeLE, Arm64.leBytes128, Arm64.leBytes64]
    congr 2; rw [updateBytes_eq_writeSlice]; simp [writeSlice, hscr, hlen]

theorem wpFuncM_call_bupd_progN {α : Type} {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {d : Nat} {sym : SymId} {cc : CallConvId} {args : List Val}
    {k : List Val → FuncM α} {spec : V4CallSpec SepProp} {Pre F : SepProp}
    {post : α → SepProp} {tailPost : List Val → SepProp}
    (hCall : (progArchN arm64V4Arch .erased P ext cfg (fun o _ => onExit o) d).hasCall ext sym cc spec)
    (hPre : Pre ⊢ |==> (spec.pre args ∗ F))
    (hK : ∀ retVals : List Val, F ∗ spec.post args retVals ⊢
      wpFuncM (progArchN arm64V4Arch .erased P ext cfg (fun o _ => onExit o) d) ext cfg (fun o _ => onExit o) post tailPost (k retVals)) :
    Pre ⊢ wpFuncM (progArchN arm64V4Arch .erased P ext cfg (fun o _ => onExit o) d) ext cfg (fun o _ => onExit o) post tailPost (.call sym cc args k) := by
  let spec' : V4CallSpec SepProp :=
    { cc := spec.cc, pre := fun a => |==> (F ∗ spec.pre a), post := fun a r => F ∗ spec.post a r }
  have hCall' : (progArchN arm64V4Arch .erased P ext cfg (fun o _ => onExit o) d).hasCall ext sym cc spec' := fun a =>
    Entails.trans (bupd_mono (Entails.trans (sepConj_mono (.refl _) (hCall a))
      (wpProgCallN_frame_l arm64V4Arch .erased P ext cfg (fun o _ => onExit o)
        (arm64WpSyscall_frame_l .erased cfg (fun o _ => onExit o)) d F sym cc a (spec.post a))))
      (wpProgCallN_bupd_elim arm64V4Arch .erased P ext cfg (fun o _ => onExit o) d sym cc a _)
  refine Entails.trans (Entails.trans hPre (bupd_mono (by sep_perm : spec.pre args ∗ F ⊢ F ∗ spec.pre args))) ?_
  refine Entails.trans (by sep_perm : (|==> (F ∗ spec.pre args)) ⊢ (|==> (F ∗ spec.pre args)) ∗ emp) ?_
  exact wpFuncM_call_intro (A := progArchN arm64V4Arch .erased P ext cfg (fun o _ => onExit o) d)
    (envCtx := ext) (cfg := cfg) (onExit := fun o _ => onExit o) spec' hCall' fun retVals =>
    Entails.trans (by sep_perm : emp ∗ (F ∗ spec.post args retVals) ⊢ F ∗ spec.post args retVals) (hK retVals)

theorem wpFuncM_undef_intro {α : Type} {P_prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {d : Nat} {post : α → SepProp} {tailPost : List Val → SepProp}
    {P : SepProp} {ty : Ty} {k : Val → FuncM α}
    (h : ∀ v : Val, v.ty = ty →
      P ⊢ wpFuncM (progArchN arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o) d) ext cfg (fun o _ => onExit o) post tailPost (k v)) :
    P ⊢ wpFuncM (progArchN arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o) d) ext cfg (fun o _ => onExit o) post tailPost (.undef ty k) :=
  sepForall_intro fun v => sepImp_intro (by rw [sepConj_comm]; exact pure_sepConj_elim_left fun hty => h v hty)

theorem buf_write_init_w128 (base : BitVec 64) (_dq : Dfrac) (bs : List (BitVec 8)) (off : Nat) (v : Val)
    (h1 : bs.length ≤ 2 ^ 64) (h2 : off + 16 ≤ bs.length) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 off) .w128 v =
      some [.init base .full (updateBytes bs off (Val.encodeLE .w128 v))] :=
  BufCell.write_init_at base bs off .w128 v h1 h2

theorem buf_write_init_w128_0 (base : BitVec 64) (bs : List (BitVec 8)) (v : Val)
    (h1 : bs.length ≤ 2 ^ 64) (h2 : 16 ≤ bs.length) :
    (BufCell.init base .full bs).write base .w128 v =
      some [.init base .full (updateBytes bs 0 (Val.encodeLE .w128 v))] :=
  BufCell.write_init_zero base bs .w128 v h1 h2

theorem buf_write_init_w64 (base : BitVec 64) (_dq : Dfrac) (bs : List (BitVec 8)) (off : Nat) (v : Val)
    (h1 : bs.length ≤ 2 ^ 64) (h2 : off + 8 ≤ bs.length) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 off) .w64 v =
      some [.init base .full (updateBytes bs off (Val.encodeLE .w64 v))] :=
  BufCell.write_init_at base bs off .w64 v h1 h2

theorem buf_write_init_w32 (base : BitVec 64) (_dq : Dfrac) (bs : List (BitVec 8)) (off : Nat) (v : Val)
    (h1 : bs.length ≤ 2 ^ 64) (h2 : off + 4 ≤ bs.length) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 off) .w32 v =
      some [.init base .full (updateBytes bs off (Val.encodeLE .w32 v))] :=
  BufCell.write_init_at base bs off .w32 v h1 h2

theorem buf_write_init_w32_0 (base : BitVec 64) (bs : List (BitVec 8)) (v : Val)
    (h1 : bs.length ≤ 2 ^ 64) (h2 : 4 ≤ bs.length) :
    (BufCell.init base .full bs).write base .w32 v =
      some [.init base .full (updateBytes bs 0 (Val.encodeLE .w32 v))] :=
  BufCell.write_init_zero base bs .w32 v h1 h2

theorem buf_read_init_w128_0 (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h1 : bs.length ≤ 2 ^ 64) (h2 : 16 ≤ bs.length) :
    (BufCell.init base dq bs).read base .w128 = some (.v128 (AsmCore.word128OfBytesLE bs 0)) := by
  simpa using BufCell.read_init_w128 base dq bs 0 h1 h2

theorem buf_read_init_w32_0 (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h1 : bs.length ≤ 2 ^ 64) (h2 : 4 ≤ bs.length) :
    (BufCell.init base dq bs).read base .w32 = some (.int .w32 (AsmCore.word32OfBytesLE bs 0)) := by
  simpa using BufCell.read_init_w32 base dq bs 0 h1 h2

theorem ptsTo_split_at {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {k : Nat}
    (hk : k ≤ bs.length) (hlim : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs = (ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have h1 := ptsTo_append (addr := addr) (dq := dq) (bs1 := bs.take k) (bs2 := bs.drop k) (by simp; omega)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk] at h1
  exact h1

theorem split3_ptsTo {ptr : BitVec 64} {bs : List (BitVec 8)} {len k : Nat}
    (hlen : bs.length = 16 * len) (hk : k < len) (hlim : 16 * len < 2 ^ 64) :
    ptsTo ptr .full bs =
      ptsTo ptr .full (bs.take (16 * k)) ∗
      ptsTo (ptr + BitVec.ofNat 64 (16 * k)) .full (readSlice bs (16 * k) 16) ∗
      ptsTo (ptr + BitVec.ofNat 64 (16 * (k + 1))) .full (bs.drop (16 * (k + 1))) := by
  rw [ptsTo_split_at (k := 16 * k) (by omega) (by omega),
      ptsTo_split_at (bs := bs.drop (16 * k)) (k := 16) (by simp; omega) (by simp; omega),
      ptr_add_add, show 16 * k + 16 = 16 * (k + 1) by omega,
      List.drop_drop, show 16 * k + 16 = 16 * (k + 1) by omega]
  rfl

theorem ptsTo_extract_va {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (hne : bs ≠ []) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ USER_VA_LIMIT⌝ ∗ ptsTo addr dq bs := by
  by_cases hva : addr.toNat + bs.length ≤ USER_VA_LIMIT
  · exact pure_sepConj_intro_left hva (.refl _)
  · exact Entails.trans (AtomSep.ptsTo_va_bound hne)
      (by rw [← sepConj_emp ⌜_⌝]; exact pure_sepConj_elim_left fun h => False.elim (hva h))

theorem ptsToUninit_extract_va {addr : BitVec 64} {len : Nat} (hpos : 0 < len) :
    ptsToUninit addr len ⊢ ⌜addr.toNat + len ≤ USER_VA_LIMIT⌝ ∗ ptsToUninit addr len := by
  by_cases hva : addr.toNat + len ≤ USER_VA_LIMIT
  · exact pure_sepConj_intro_left hva (.refl _)
  · exact Entails.trans (AtomSep.ptsToUninit_va_bound hpos)
      (by rw [← sepConj_emp ⌜_⌝]; exact pure_sepConj_elim_left fun h => False.elim (hva h))

theorem ab16Own_extract_va (ab : AllocaId → BitVec 64) :
    ab16Own ab ⊢ ⌜(ab 0).toNat + 16 ≤ USER_VA_LIMIT⌝ ∗ ab16Own ab :=
  sepOr_elim
    (Entails.trans (ptsToUninit_extract_va (addr := ab 0) (len := 16) (by omega))
      (sepConj_mono (.refl _) (ab16Own_of_uninit ab)))
    (sepExists_elim fun scr => pure_sepConj_elim_left fun h =>
      Entails.trans (ptsTo_extract_va (addr := ab 0) (bs := scr) (by intro he; simp [he] at h))
        (by rw [h]; exact sepConj_mono (.refl _) (ab16Own_of_ptsTo ab scr h)))

theorem wpFuncM_load_slice_w128 {α : Type} {A : V4Arch SepProp} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {post : α → SepProp} {tailPost : List Val → SepProp}
    {base addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {F : SepProp} {k : Val → FuncM α}
    (hL : A.logic = arm64V4Arch.logic)
    (off : Nat) (hBound : off + 16 ≤ bs.length) (hAddr : addr = base + BitVec.ofNat 64 off)
    (hK : ptsTo base dq bs ∗ F ⊢ wpFuncM A envCtx cfg onExit post tailPost (k (.v128 (Arm64.word128OfBytesLE bs off)))) :
    ptsTo base dq bs ∗ F ⊢ wpFuncM A envCtx cfg onExit post tailPost (.load .w128 addr k) := by
  subst hAddr
  have hdec : Val.decodeLE .w128 ((bs.drop off).take 16) = .v128 (Arm64.word128OfBytesLE bs off) :=
    ProofLib.Core.V5.val_decodeLE_w128_slice bs off
  have hpull := funcm_load_slice_pulled (A := A) (envCtx := envCtx) (cfg := cfg) (onExit := onExit)
    (post := post) (tailPost := tailPost) (w := .w128) (base := base) (addr := base + BitVec.ofNat 64 off)
    (off := off) (kL := k) (dq := dq) (bs := bs) (F := F) (P := ptsTo base dq bs ∗ F)
    (by rw [hL]; rfl) rfl hBound
  rw [hL, MemW.bytes, hdec] at hpull
  exact hpull hK

theorem wpFuncM_store_slice_w128 {α : Type} {A : V4Arch SepProp} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {post : α → SepProp} {tailPost : List Val → SepProp}
    {base addr : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {v : BitVec 128} {k : Unit → FuncM α}
    (hL : A.logic = arm64V4Arch.logic)
    (off : Nat) (hBound : off + 16 ≤ bs.length) (hlim : bs.length < 2 ^ 64)
    (hAddr : addr = base + BitVec.ofNat 64 off)
    (hK : ptsTo base .full (writeSlice bs off (Arm64.leBytes128 v)) ∗ F ⊢ wpFuncM A envCtx cfg onExit post tailPost (k ())) :
    ptsTo base .full bs ∗ F ⊢ wpFuncM A envCtx cfg onExit post tailPost (.store .w128 addr (.v128 v) k) := by
  subst hAddr
  have h16 : (readSlice bs off 16).length = 16 := readSlice_length hBound
  have hsplit : ptsTo base .full bs ∗ F ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full (readSlice bs off 16) ∗
      (ptsTo base .full (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (bs.drop (off + 16)) ∗ F) := by
    rw [ptsTo_split_at (k := off) (by omega) (by omega),
        ptsTo_split_at (bs := bs.drop off) (k := 16) (by simp; omega) (by simp; omega),
        ptr_add_add, List.drop_drop]
    sep_perm
  have hre : (ptsTo base .full (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (bs.drop (off + 16)) ∗ F) ∗
      ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE .w128 (.v128 v)) ⊢
      ptsTo base .full (writeSlice bs off (Arm64.leBytes128 v)) ∗ F := by
    rw [val_encodeLE_w128]
    have hlen128 : (Arm64.leBytes128 v).length = 16 := by simp [Arm64.leBytes128]
    have hws : writeSlice bs off (Arm64.leBytes128 v) = bs.take off ++ (Arm64.leBytes128 v ++ bs.drop (off + 16)) := by
      simp only [writeSlice, hlen128, List.append_assoc]
    rw [hws, ptsTo_append (by simp; omega), ptsTo_append (by simp [hlen128]; omega),
        List.length_take, Nat.min_eq_left (by omega), hlen128, ptr_add_add]
    sep_perm
  refine Entails.trans hsplit ?_
  have hst := wpFuncM_store_full (A := A) (envCtx := envCtx) (cfg := cfg) (onExit := onExit)
    (w := .w128) (a := base + BitVec.ofNat 64 off) (v := .v128 v) (k := k)
    (oldBs := readSlice bs off 16)
    (P := ptsTo base .full (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (bs.drop (off + 16)) ∗ F)
    (post := post) (tailPost := tailPost) h16
  rw [hL] at hst
  exact hst (Entails.trans hre hK)

end VerifiedLibraries.RustStd.Sort.QuicksortU32Usize

end
