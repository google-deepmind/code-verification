/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Generated.Sync.ArcLayoutDecomp

/-!
# `alloc::sync::arcinner_layout_for_value_layout` (`VerifiedLibraries.RustStd.Proofs.Sync.ArcLayout`)

Placement-generic ProofLib V5 Tier-1 (`Mem2RegPlan.empty` + `BufReaches`) verification of
`alloc::sync::arcinner_layout_for_value_layout(valAlign : x0, valSize : x1) -> (align : x0, size : x1)`
(`_RNvNtCshlmZ2E5RoO1_5alloc4sync32arcinner_layout_for_value_layout`, `28` instructions total with
dead panicking cold path at `+0x40`, leaving `16` pure straight-line fast-path instructions, `0`
stack frame, `0` memory accesses, and `0` live callees).

Exports:
1. Pure machine-exact layout helpers (`arcInnerAlign`, `arcInnerHdrPadded`, `arcInnerTotal`,
   `arcInnerLayoutOk`, `arcInnerSize`) together with power-of-two arithmetic equivalence lemmas
   and concrete specializations for `valAlign ∈ {1, 2, 4, 8, 16}`,
2. Placement-generic `AbiSpec` (`arcinnerLayoutForValueLayoutSpec`, `stackNeed := 0`) and V2
   `CallSpec` (`arcinnerLayoutForValueLayoutCallSpec`),
3. Atom-level and `@[fn_spec]` symbol-level theorems in both `AbiCallOk` and `FnSpecAt` forms
   (`arcinner_layout_for_value_layout_atom_ok`, `arcinner_layout_for_value_layout_sym_ok`,
   `arcinner_layout_for_value_layout_fn_spec_atom_ok`,
   `arcinner_layout_for_value_layout_fn_spec_sym_ok`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Generated.Sync.ArcLayoutDecomp

/-! ## 1. Pure Layout Helpers & Power-of-Two Arithmetic Equivalence -/

public section

/-- Output alignment of `alloc::sync::arcinner_layout_for_value_layout`:
    `max(valAlign, 8)` as a 64-bit unsigned word. -/
@[expose] def arcInnerAlign (valAlign : BitVec 64) : BitVec 64 :=
  if 8#64 < valAlign then valAlign else 8#64

/-- Padded 16-byte `ArcInner` header size (`[strong: AtomicUsize, weak: AtomicUsize]`)
    aligned up to `valAlign`: `(valAlign + 15) &&& (-valAlign)`. -/
@[expose] def arcInnerHdrPadded (valAlign : BitVec 64) : BitVec 64 :=
  (valAlign + 15#64) &&& (-valAlign)

/-- Unpadded `ArcInner<T>` byte size before trailing alignment rounding:
    `arcInnerHdrPadded valAlign + valSize`. -/
@[expose] def arcInnerTotal (valAlign valSize : BitVec 64) : BitVec 64 :=
  arcInnerHdrPadded valAlign + valSize

/-- Exact non-overflow precondition of `alloc::sync::arcinner_layout_for_value_layout`:
    `total ≤ 0x8000000000000000 - align` (unsigned), matching `cmp x8, x9; b.hi 0x40`. -/
@[expose] def arcInnerLayoutOk (valAlign valSize : BitVec 64) : Prop :=
  ¬(0x8000000000000000#64 - arcInnerAlign valAlign < arcInnerTotal valAlign valSize)

/-- Output size of `alloc::sync::arcinner_layout_for_value_layout`:
    `arcInnerTotal valAlign valSize` rounded up to a multiple of `arcInnerAlign valAlign`. -/
@[expose] def arcInnerSize (valAlign valSize : BitVec 64) : BitVec 64 :=
  let a := arcInnerAlign valAlign
  (a + arcInnerTotal valAlign valSize - 1#64) &&& (-a)

/-- `arcInnerAlign` computes `Nat.max valAlign.toNat 8`. -/
theorem arcInnerAlign_toNat (valAlign : BitVec 64) :
    (arcInnerAlign valAlign).toNat = Nat.max valAlign.toNat 8 := by
  unfold arcInnerAlign
  split <;> simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.max_def] at * <;> split <;> omega

/-- `arcInnerAlign` on a power-of-two alignment `2^k` (`k < 64`). -/
theorem arcInnerAlign_two_pow {k : Nat} (hk : k < 64) :
    arcInnerAlign (BitVec.ofNat 64 (2 ^ k)) = BitVec.ofNat 64 (Nat.max (2 ^ k) 8) := by
  have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  have hmlt : Nat.max (2 ^ k) 8 < 2 ^ 64 := by simp only [Nat.max_def]; split <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [arcInnerAlign_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hmlt]

/-- `toNat` form of `arcInnerAlign_two_pow`. -/
theorem arcInnerAlign_two_pow_toNat {k : Nat} (hk : k < 64) :
    (arcInnerAlign (BitVec.ofNat 64 (2 ^ k))).toNat = Nat.max (2 ^ k) 8 := by
  have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  rw [arcInnerAlign_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

end

private theorem nat_max_two_pow_8 {k : Nat} :
    Nat.max (2 ^ k) 8 = 2 ^ Nat.max k 3 := by
  by_cases h : k ≤ 3
  · have hle : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) h
    have hm1 : Nat.max (2 ^ k) 8 = 8 := by simp only [Nat.max_def]; split <;> omega
    have hm2 : Nat.max k 3 = 3 := by simp only [Nat.max_def]; split <;> omega
    rw [hm1, hm2]
  · have hlt : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hm1 : Nat.max (2 ^ k) 8 = 2 ^ k := by simp only [Nat.max_def]; split <;> omega
    have hm2 : Nat.max k 3 = k := by simp only [Nat.max_def]; split <;> omega
    rw [hm1, hm2]

private theorem testBit_neg_two_pow {m i : Nat} (hm : m < 64) (hi : i < 64) :
    (-(BitVec.ofNat 64 (2 ^ m))).toNat.testBit i = decide (m ≤ i) := by
  have hpm_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hpm_lt : 2 ^ m < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hm
  have hneg : (-(BitVec.ofNat 64 (2 ^ m))).toNat = (2 ^ (64 - m) - 1) * 2 ^ m := by
    rw [BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpm_lt]
    have hsplit : 2 ^ (64 - m) * 2 ^ m = 2 ^ 64 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [Nat.mod_eq_of_lt (by omega), Nat.sub_mul, Nat.one_mul, hsplit]
  rw [hneg, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases hmi : m ≤ i
  · have hge : decide (m ≤ i) = true := decide_eq_true hmi
    have him : i - m < 64 - m := by omega
    rw [hge, Bool.true_and, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true him
  · have hlt : decide (m ≤ i) = false := decide_eq_false hmi
    rw [hlt, Bool.false_and]

/-- Masking a 64-bit word with `-(2^m)` (`m < 64`) clears the low `m` bits, rounding down to a
    multiple of `2^m`. -/
private theorem bv64_and_neg_two_pow (y : BitVec 64) {m : Nat} (hm : m < 64) :
    y &&& -(BitVec.ofNat 64 (2 ^ m)) = BitVec.ofNat 64 ((y.toNat / 2 ^ m) * 2 ^ m) := by
  have hmul_le : (y.toNat / 2 ^ m) * 2 ^ m ≤ y.toNat := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le y.toNat (2 ^ m)
  have hmul_lt : (y.toNat / 2 ^ m) * 2 ^ m < 2 ^ 64 := Nat.lt_of_le_of_lt hmul_le y.isLt
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · rw [BitVec.toNat_and, Nat.testBit_and, testBit_neg_two_pow hm hi,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul_lt,
      ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,
      Nat.testBit_div_two_pow]
    by_cases hmi : m ≤ i
    · simp [hmi]
    · simp [hmi]
  · have hlhs : (y &&& -(BitVec.ofNat 64 (2 ^ m))).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega))
    have hrhs : (BitVec.ofNat 64 ((y.toNat / 2 ^ m) * 2 ^ m)).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlhs, Nat.testBit_lt_two_pow hrhs]

public section

/-- For any power-of-two alignment `2^k` (`k < 63`), `arcInnerHdrPadded` equals `16` when
    `2^k ≤ 16` and `2^k` when `2^k > 16`. -/
theorem arcInnerHdrPadded_two_pow {k : Nat} (hk : k < 63) :
    arcInnerHdrPadded (BitVec.ofNat 64 (2 ^ k)) =
      BitVec.ofNat 64 (if 2 ^ k ≤ 16 then 16 else 2 ^ k) := by
  have hk64 : k < 64 := by omega
  have hpk_le : 2 ^ k ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpk_lt : 2 ^ k < 2 ^ 64 := by omega
  have hadd_toNat : (BitVec.ofNat 64 (2 ^ k) + 15#64).toNat = 2 ^ k + 15 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpk_lt]
    have h15 : 15 % 2 ^ 64 = 15 := by decide
    rw [h15, Nat.mod_eq_of_lt (by omega)]
  unfold arcInnerHdrPadded
  rw [bv64_and_neg_two_pow _ hk64, hadd_toNat]
  congr 1
  by_cases hle4 : k ≤ 4
  · have hle16 : 2 ^ k ≤ 16 := Nat.pow_le_pow_right (by omega) hle4
    simp only [hle16, ↓reduceIte]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  · have hge32 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hnot16 : ¬ 2 ^ k ≤ 16 := by omega
    simp only [hnot16, ↓reduceIte]
    have h15lt : 15 < 2 ^ k := by omega
    have hdiv : (2 ^ k + 15) / 2 ^ k = 1 := by
      rw [Nat.add_comm, Nat.add_div_right 15 (Nat.two_pow_pos k), Nat.div_eq_of_lt h15lt]
    rw [hdiv, Nat.one_mul]

/-- `toNat` form of `arcInnerHdrPadded_two_pow`. -/
theorem arcInnerHdrPadded_two_pow_toNat {k : Nat} (hk : k < 63) :
    (arcInnerHdrPadded (BitVec.ofNat 64 (2 ^ k))).toNat =
      if 2 ^ k ≤ 16 then 16 else 2 ^ k := by
  have hpk_le : 2 ^ k ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [arcInnerHdrPadded_two_pow hk, BitVec.toNat_ofNat]
  split <;> exact Nat.mod_eq_of_lt (by omega)

/-- Exact arithmetic characterization of `arcInnerLayoutOk` for power-of-two alignments `2^k`
    (`k < 63`) and `valSize < 2^63`. -/
theorem arcInnerLayoutOk_two_pow_iff {k valSize : Nat} (hk : k < 63) (hvs : valSize < 2 ^ 63) :
    arcInnerLayoutOk (BitVec.ofNat 64 (2 ^ k)) (BitVec.ofNat 64 valSize) ↔
      (if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize ≤ 2 ^ 63 - Nat.max (2 ^ k) 8 := by
  have hk64 : k < 64 := by omega
  have hpk_le : 2 ^ k ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have hhdr_le : (if 2 ^ k ≤ 16 then 16 else 2 ^ k) ≤ 2 ^ 62 := by split <;> omega
  have halign_le : Nat.max (2 ^ k) 8 ≤ 2 ^ 62 := by simp only [Nat.max_def]; split <;> omega
  unfold arcInnerLayoutOk arcInnerTotal
  rw [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_add,
    arcInnerAlign_two_pow_toNat hk64, arcInnerHdrPadded_two_pow_toNat hk]
  have hlim : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 := by decide
  have hvs_nat : (BitVec.ofNat 64 valSize).toNat = valSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : (2 ^ 64 - Nat.max (2 ^ k) 8 + 2 ^ 63) % 2 ^ 64 = 2 ^ 63 - Nat.max (2 ^ k) 8 := by
    have h1 : 2 ^ 64 - Nat.max (2 ^ k) 8 + 2 ^ 63 = (2 ^ 63 - Nat.max (2 ^ k) 8) + 2 ^ 64 := by
      omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hlim, hvs_nat, hsub, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Sufficient condition for `arcInnerLayoutOk` on power-of-two alignment `2^k` (`k < 63`). -/
theorem arcInnerLayoutOk_two_pow {k valSize : Nat} (hk : k < 63)
    (hbound : (if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize ≤ 2 ^ 63 - Nat.max (2 ^ k) 8) :
    arcInnerLayoutOk (BitVec.ofNat 64 (2 ^ k)) (BitVec.ofNat 64 valSize) := by
  have halign_ge : 8 ≤ Nat.max (2 ^ k) 8 := Nat.le_max_right _ _
  exact (arcInnerLayoutOk_two_pow_iff hk (by omega)).mpr hbound

/-- Closed-form `BitVec 64` formula for `arcInnerSize` on power-of-two alignment `2^k` (`k < 63`). -/
theorem arcInnerSize_two_pow {k valSize : Nat} (hk : k < 63)
    (hbound : (if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize ≤ 2 ^ 63 - Nat.max (2 ^ k) 8) :
    arcInnerSize (BitVec.ofNat 64 (2 ^ k)) (BitVec.ofNat 64 valSize) =
      BitVec.ofNat 64
        ((((if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize + Nat.max (2 ^ k) 8 - 1) /
          Nat.max (2 ^ k) 8) * Nat.max (2 ^ k) 8) := by
  have hk64 : k < 64 := by omega
  have hm64 : Nat.max k 3 < 64 := by simp only [Nat.max_def]; split <;> omega
  have hpk_le : 2 ^ k ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have hhdr_le : (if 2 ^ k ≤ 16 then 16 else 2 ^ k) ≤ 2 ^ 62 := by split <;> omega
  have halign_le : Nat.max (2 ^ k) 8 ≤ 2 ^ 62 := by simp only [Nat.max_def]; split <;> omega
  have halign_ge : 8 ≤ Nat.max (2 ^ k) 8 := Nat.le_max_right _ _
  unfold arcInnerSize arcInnerTotal
  dsimp only
  rw [arcInnerAlign_two_pow hk64, arcInnerHdrPadded_two_pow hk, nat_max_two_pow_8]
  rw [bv64_and_neg_two_pow _ hm64, ← nat_max_two_pow_8]
  congr 1
  have hsum_lt :
      Nat.max (2 ^ k) 8 + ((if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize) < 2 ^ 64 := by
    omega
  have hnum :
      (BitVec.ofNat 64 (Nat.max (2 ^ k) 8) +
        (BitVec.ofNat 64 (if 2 ^ k ≤ 16 then 16 else 2 ^ k) + BitVec.ofNat 64 valSize) - 1#64).toNat =
      (if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize + Nat.max (2 ^ k) 8 - 1 := by
    have ha_nat : (BitVec.ofNat 64 (Nat.max (2 ^ k) 8)).toNat = Nat.max (2 ^ k) 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hhdr_nat :
        (BitVec.ofNat 64 (if 2 ^ k ≤ 16 then 16 else 2 ^ k)).toNat =
        (if 2 ^ k ≤ 16 then 16 else 2 ^ k) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hvs_nat : (BitVec.ofNat 64 valSize).toNat = valSize := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h1_nat : (1#64 : BitVec 64).toNat = 1 := by decide
    have hinner :
        (BitVec.ofNat 64 (if 2 ^ k ≤ 16 then 16 else 2 ^ k) + BitVec.ofNat 64 valSize).toNat =
        (if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize := by
      rw [BitVec.toNat_add, hhdr_nat, hvs_nat, Nat.mod_eq_of_lt (by omega)]
    have hsum :
        (BitVec.ofNat 64 (Nat.max (2 ^ k) 8) +
          (BitVec.ofNat 64 (if 2 ^ k ≤ 16 then 16 else 2 ^ k) + BitVec.ofNat 64 valSize)).toNat =
        Nat.max (2 ^ k) 8 + ((if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize) := by
      rw [BitVec.toNat_add, ha_nat, hinner, Nat.mod_eq_of_lt hsum_lt]
    rw [BitVec.toNat_sub, hsum, h1_nat]
    have h2 :
        2 ^ 64 - 1 + (Nat.max (2 ^ k) 8 + ((if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize)) =
        ((if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize + Nat.max (2 ^ k) 8 - 1) + 2 ^ 64 := by
      omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hnum]

/-- `toNat` form of `arcInnerSize_two_pow`. -/
theorem arcInnerSize_two_pow_toNat {k valSize : Nat} (hk : k < 63)
    (hbound : (if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize ≤ 2 ^ 63 - Nat.max (2 ^ k) 8) :
    (arcInnerSize (BitVec.ofNat 64 (2 ^ k)) (BitVec.ofNat 64 valSize)).toNat =
      (((if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize + Nat.max (2 ^ k) 8 - 1) /
        Nat.max (2 ^ k) 8) * Nat.max (2 ^ k) 8 := by
  have hpk_le : 2 ^ k ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have halign_le : Nat.max (2 ^ k) 8 ≤ 2 ^ 62 := by simp only [Nat.max_def]; split <;> omega
  have hle :
      (((if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize + Nat.max (2 ^ k) 8 - 1) /
        Nat.max (2 ^ k) 8) * Nat.max (2 ^ k) 8 ≤
      (if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize + Nat.max (2 ^ k) 8 - 1 := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  rw [arcInnerSize_two_pow hk hbound, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Minimality and divisibility specification of `arcInnerSize` for any power-of-two alignment
    `2^k` (`k < 63`): `arcInnerSize` is the smallest multiple of `align = max(2^k, 8)` that is
    `≥ hdrPadded + valSize`, and remains `≤ 2^63 - align`. -/
theorem arcInnerSize_two_pow_spec {k valSize : Nat} (hk : k < 63)
    (hbound : (if 2 ^ k ≤ 16 then 16 else 2 ^ k) + valSize ≤ 2 ^ 63 - Nat.max (2 ^ k) 8) :
    let a := Nat.max (2 ^ k) 8
    let hdr := if 2 ^ k ≤ 16 then 16 else 2 ^ k
    let sz := (arcInnerSize (BitVec.ofNat 64 (2 ^ k)) (BitVec.ofNat 64 valSize)).toNat
    a ∣ sz ∧
    hdr + valSize ≤ sz ∧
    sz < hdr + valSize + a ∧
    (∀ m : Nat, a ∣ m → hdr + valSize ≤ m → sz ≤ m) ∧
    sz ≤ 2 ^ 63 - a := by
  intro a hdr sz
  have hsz : sz = ((hdr + valSize + a - 1) / a) * a := arcInnerSize_two_pow_toNat hk hbound
  have ha_pos : 0 < a := by dsimp only [a]; simp only [Nat.max_def]; split <;> omega
  have hdvd : a ∣ sz := ⟨(hdr + valSize + a - 1) / a, by rw [hsz, Nat.mul_comm]⟩
  have hdiv_mod := Nat.div_add_mod (hdr + valSize + a - 1) a
  have hmod_lt : (hdr + valSize + a - 1) % a < a := Nat.mod_lt _ ha_pos
  have hge : hdr + valSize ≤ sz := by
    rw [hsz, Nat.mul_comm]; omega
  have hlt : sz < hdr + valSize + a := by
    rw [hsz, Nat.mul_comm]; omega
  have hmin : ∀ m : Nat, a ∣ m → hdr + valSize ≤ m → sz ≤ m := by
    intro m ⟨q, hq⟩ hm
    rw [hsz, hq, Nat.mul_comm a q]
    apply Nat.mul_le_mul_right a
    have hqm : a * q = q * a := Nat.mul_comm a q
    have hle : hdr + valSize + a - 1 < (q + 1) * a := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hlt_q : (hdr + valSize + a - 1) / a < q + 1 :=
      (Nat.div_lt_iff_lt_mul ha_pos).mpr hle
    omega
  have ha_dvd_2_63 : a ∣ 2 ^ 63 := by
    have ha_pow : a = 2 ^ Nat.max k 3 := nat_max_two_pow_8
    rw [ha_pow]
    exact Nat.pow_dvd_pow 2 (by simp only [Nat.max_def]; split <;> omega)
  have ha_dvd_lim : a ∣ 2 ^ 63 - a := by
    rcases ha_dvd_2_63 with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      cases q with
      | zero => simp at hq
      | succ _ => omega
    exact ⟨q - 1, by rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hq]⟩
  exact ⟨hdvd, hge, hlt, hmin, hmin (2 ^ 63 - a) ha_dvd_lim hbound⟩

/-! ### Common Concrete Alignment Specializations (`valAlign ∈ {1, 2, 4, 8, 16}`) -/

theorem arcInnerAlign_1 : arcInnerAlign 1#64 = 8#64 := by decide
theorem arcInnerAlign_2 : arcInnerAlign 2#64 = 8#64 := by decide
theorem arcInnerAlign_4 : arcInnerAlign 4#64 = 8#64 := by decide
theorem arcInnerAlign_8 : arcInnerAlign 8#64 = 8#64 := by decide
theorem arcInnerAlign_16 : arcInnerAlign 16#64 = 16#64 := by decide

theorem arcInnerHdrPadded_1 : arcInnerHdrPadded 1#64 = 16#64 := by decide
theorem arcInnerHdrPadded_2 : arcInnerHdrPadded 2#64 = 16#64 := by decide
theorem arcInnerHdrPadded_4 : arcInnerHdrPadded 4#64 = 16#64 := by decide
theorem arcInnerHdrPadded_8 : arcInnerHdrPadded 8#64 = 16#64 := by decide
theorem arcInnerHdrPadded_16 : arcInnerHdrPadded 16#64 = 16#64 := by decide

theorem arcInnerLayoutOk_1 {valSize : Nat} (h : valSize ≤ 2 ^ 63 - 24) :
    arcInnerLayoutOk 1#64 (BitVec.ofNat 64 valSize) :=
  arcInnerLayoutOk_two_pow (k := 0) (by omega) (by simp; omega)

theorem arcInnerLayoutOk_2 {valSize : Nat} (h : valSize ≤ 2 ^ 63 - 24) :
    arcInnerLayoutOk 2#64 (BitVec.ofNat 64 valSize) :=
  arcInnerLayoutOk_two_pow (k := 1) (by omega) (by simp; omega)

theorem arcInnerLayoutOk_4 {valSize : Nat} (h : valSize ≤ 2 ^ 63 - 24) :
    arcInnerLayoutOk 4#64 (BitVec.ofNat 64 valSize) :=
  arcInnerLayoutOk_two_pow (k := 2) (by omega) (by simp; omega)

theorem arcInnerLayoutOk_8 {valSize : Nat} (h : valSize ≤ 2 ^ 63 - 24) :
    arcInnerLayoutOk 8#64 (BitVec.ofNat 64 valSize) :=
  arcInnerLayoutOk_two_pow (k := 3) (by omega) (by simp; omega)

theorem arcInnerLayoutOk_16 {valSize : Nat} (h : valSize ≤ 2 ^ 63 - 32) :
    arcInnerLayoutOk 16#64 (BitVec.ofNat 64 valSize) :=
  arcInnerLayoutOk_two_pow (k := 4) (by omega) (by simp; omega)

theorem arcInnerSize_1 {valSize : Nat} (h : valSize ≤ 2 ^ 63 - 24) :
    arcInnerSize 1#64 (BitVec.ofNat 64 valSize) = BitVec.ofNat 64 (((valSize + 23) / 8) * 8) := by
  have h0 := arcInnerSize_two_pow (k := 0) (valSize := valSize) (by omega) (by simp; omega)
  simpa [show 16 + valSize + 8 - 1 = valSize + 23 by omega] using h0

theorem arcInnerSize_2 {valSize : Nat} (h : valSize ≤ 2 ^ 63 - 24) :
    arcInnerSize 2#64 (BitVec.ofNat 64 valSize) = BitVec.ofNat 64 (((valSize + 23) / 8) * 8) := by
  have h0 := arcInnerSize_two_pow (k := 1) (valSize := valSize) (by omega) (by simp; omega)
  simpa [show 16 + valSize + 8 - 1 = valSize + 23 by omega] using h0

theorem arcInnerSize_4 {valSize : Nat} (h : valSize ≤ 2 ^ 63 - 24) :
    arcInnerSize 4#64 (BitVec.ofNat 64 valSize) = BitVec.ofNat 64 (((valSize + 23) / 8) * 8) := by
  have h0 := arcInnerSize_two_pow (k := 2) (valSize := valSize) (by omega) (by simp; omega)
  simpa [show 16 + valSize + 8 - 1 = valSize + 23 by omega] using h0

theorem arcInnerSize_8 {valSize : Nat} (h : valSize ≤ 2 ^ 63 - 24) :
    arcInnerSize 8#64 (BitVec.ofNat 64 valSize) = BitVec.ofNat 64 (((valSize + 23) / 8) * 8) := by
  have h0 := arcInnerSize_two_pow (k := 3) (valSize := valSize) (by omega) (by simp; omega)
  simpa [show 16 + valSize + 8 - 1 = valSize + 23 by omega] using h0

theorem arcInnerSize_16 {valSize : Nat} (h : valSize ≤ 2 ^ 63 - 32) :
    arcInnerSize 16#64 (BitVec.ofNat 64 valSize) = BitVec.ofNat 64 (((valSize + 31) / 16) * 16) := by
  have h0 := arcInnerSize_two_pow (k := 4) (valSize := valSize) (by omega) (by simp; omega)
  simpa [show 16 + valSize + 16 - 1 = valSize + 31 by omega] using h0

/-! ## 2. Machine Specifications (`AbiSpec` & V2 `CallSpec`) -/

/-- Mangled symbol name of `alloc::sync::arcinner_layout_for_value_layout`. -/
abbrev arcinnerLayoutForValueLayoutSym : String :=
  "_RNvNtCshlmZ2E5RoO1_5alloc4sync32arcinner_layout_for_value_layout"

/-- `CodeAtom` for `alloc::sync::arcinner_layout_for_value_layout`. -/
abbrev arcinnerLayoutForValueLayoutAtom : CodeAtom :=
  rNvNtCshlmZ2E5RoO1_5alloc4sync32arcinner_layout_for_value_layoutAtom

/-- Placement-generic `AbiSpec` for `alloc::sync::arcinner_layout_for_value_layout(valAlign, valSize)`. -/
@[expose] def arcinnerLayoutForValueLayoutSpec (valAlign valSize : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = valAlign ∧ rb.x1 = valSize ∧ arcInnerLayoutOk valAlign valSize⌝
  post := fun _ rb' =>
    ⌜rb'.x0 = arcInnerAlign valAlign ∧ rb'.x1 = arcInnerSize valAlign valSize⌝

#derive_abi_frames arcinnerLayoutForValueLayoutSpec

/-- Placement-generic V2 `CallSpec` for `alloc::sync::arcinner_layout_for_value_layout(valAlign, valSize)`. -/
@[expose] def arcinnerLayoutForValueLayoutCallSpec (valAlign valSize : BitVec 64) : CallSpec :=
  .fn2_pair (stackNeed := 0)
    (pre := fun x0 x1 => ⌜x0 = valAlign ∧ x1 = valSize ∧ arcInnerLayoutOk valAlign valSize⌝)
    (post := fun _ _ r0 r1 => ⌜r0 = arcInnerAlign valAlign ∧ r1 = arcInnerSize valAlign valSize⌝)

end

/-! ## 3. ProofLib V5 Tier-1 (`BufReaches`) Proof -/

private theorem bv64_hi_iff (a b : BitVec 64) :
    ((a.ule b && !(b - a == 0#64)) = true) ↔ a < b := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule_eq_decide,
    decide_eq_true_eq, BitVec.lt_def, ne_eq]
  constructor
  · rintro ⟨hle, hne⟩
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hba : b = a := BitVec.eq_of_toNat_eq heq.symm
      exact hne (by rw [hba, BitVec.sub_self])
  · intro hlt
    refine ⟨by omega, fun hsub => ?_⟩
    have hto := congrArg BitVec.toNat hsub
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hto
    have hltA := a.isLt
    have hltB := b.isLt
    omega

private theorem arcinner_live_veneers (pl : LinkPlacement) :
    emp ⊢ AtomLiveVeneersLoaded arcinnerLayoutForValueLayoutAtom
      arcinnerLayoutForValueLayout_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hMem hKind hLive => ?_
  exfalso
  have hCheck : ∀ r' ∈ arcinnerLayoutForValueLayoutAtom.relocs,
      !((r'.kind == .call26 || r'.kind == .jump26) &&
        arcinnerLayoutForValueLayout_hints.blocks.any fun b =>
          !b.dead && b.off ≤ r'.offset && r'.offset < b.off + b.insnsLen * 4) = true := by
    decide
  have h1 := hCheck r hMem
  rcases hLive with ⟨b, hbMem, hbDead, hbLo, hbHi⟩
  have hAny : (arcinnerLayoutForValueLayout_hints.blocks.any fun b =>
      !b.dead && b.off ≤ r.offset && r.offset < b.off + b.insnsLen * 4) = true := by
    rw [List.any_eq_true]
    exact ⟨b, hbMem, by simp [hbDead, hbLo, hbHi]⟩
  rcases hKind with hk | hk <;> simp [hk, hAny] at h1

private def arcinnerEnvCtx : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun _ => 0#64)

private theorem arcinner_lower_sound_l1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded arcinnerLayoutForValueLayoutAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr arcinnerLayoutForValueLayoutAtom.id) ctx
      arcinnerEnvCtx (aapcs64CallConv 2 2 0 0 false) 0 .sysv
      arcinnerLayoutForValueLayout_l1 := by
  have hcc : arcinnerLayoutForValueLayout_ccTable.lookup arcinnerLayoutForValueLayout_l1.cc =
      some (aapcs64CallConv 2 2 0 0 false) := by decide
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved,
      l ∈ (aapcs64CallConv 2 2 0 0 false).preservedLocs := fun _ h => h
  have hNoTls : fnUsesTlsBase arcinnerLayoutForValueLayout_l1 = false := by decide
  have hVen : ctx ⊢ AtomLiveVeneersLoaded arcinnerLayoutForValueLayoutAtom
      arcinnerLayoutForValueLayout_hints pl := by
    refine Entails.trans ?_ (arcinner_live_veneers pl)
    sep_frame
  have hSn : arcinnerLayoutForValueLayout_hints.frameSize +
      arcinnerLayoutForValueLayout_hints.maxCalleeStack = 0 := by decide
  have hMod := arm64AtomBridge_abiLowerSoundTermNoTpidrMod16_liveVeneers
    onExit arcinnerLayoutForValueLayoutAtom pl ctx
    arcinnerLayoutForValueLayout_ccTable (aapcs64CallConv 2 2 0 0 false)
    arcinnerLayoutForValueLayout_hints arcinnerLayoutForValueLayout_l1
    arcinnerEnvCtx hcc hPres hNoTls hcode hVen
    arcinnerLayoutForValueLayout_atom_ok
    (fun _ _ _ _ h => by cases h)
  rw [hSn] at hMod
  exact hMod.to_noTpidr

private theorem arcinner_buf_reaches (ab : AllocaId → BitVec 64) (valAlign valSize : BitVec 64)
    (hok : arcInnerLayoutOk valAlign valSize) :
    BufReaches (promoteFn arcinnerLayoutForValueLayout_l1 Mem2RegPlan.empty)
      arcinnerEnvCtx.symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [Val.int .w64 (arcInnerAlign valAlign),
          Val.int .w64 (arcInnerSize valAlign valSize)] nrs) ∧ m' = [])
      arcinnerLayoutForValueLayout_l1.entry
      [Val.int .w64 valAlign, Val.int .w64 valSize]
      (initRegs Mem2RegPlan.empty) [] := by
  buf_enter
  buf_pure 30
  have hAlignEq :
      (if ((8#64).ule valAlign && !valAlign - 8#64 == 0#64) = true then valAlign else 8#64) =
      arcInnerAlign valAlign := by
    unfold arcInnerAlign
    simp only [bv64_hi_iff]
  have hHdrEq : (valAlign + 15#64 &&& 0#64 - valAlign) = arcInnerHdrPadded valAlign := by
    unfold arcInnerHdrPadded; rw [BitVec.zero_sub]
  have hNoOvf :
      ¬(((9223372036854775808#64 - arcInnerAlign valAlign).ule
          (arcInnerHdrPadded valAlign + valSize) &&
        !(arcInnerHdrPadded valAlign + valSize -
          (9223372036854775808#64 - arcInnerAlign valAlign) == 0#64)) = true) := by
    rw [bv64_hi_iff]
    exact hok
  rw [hAlignEq, hHdrEq]
  simp only [hNoOvf]
  buf_branch
  · rename_i h; cases h
  · buf_enter
    buf_pure 20
    buf_ret
    refine ⟨⟨[], ?_⟩, rfl⟩
    unfold arcInnerSize arcInnerTotal
    dsimp only
    rw [BitVec.zero_sub]

/-! ## 4. Public Atom & `@[fn_spec]` Symbol Theorems (`FnSpecAt` & `AbiCallOk`) -/

public section

/-- Atom-level V2 `FnSpecAt` proof of `alloc::sync::arcinner_layout_for_value_layout`. -/
theorem arcinner_layout_for_value_layout_fn_spec_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (valAlign valSize : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded arcinnerLayoutForValueLayoutAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr arcinnerLayoutForValueLayoutAtom.id)
      (arcinnerLayoutForValueLayoutCallSpec valAlign valSize) := by
  refine fnSpecAt_of_callSpec_funcIR_buf_noTpidr (ccId := 0)
    (plan := Mem2RegPlan.empty)
    (checkMem2Reg_empty arcinnerLayoutForValueLayout_l1) rfl rfl (Nat.le_refl 0)
    (arcinner_lower_sound_l1 hcode) ?_
  intro args ab
  cases args with
  | nil => exact pure_elim False.elim
  | cons a0 tl =>
    cases a0 with
    | int w0 x0 =>
      cases w0 <;> try exact pure_elim False.elim
      cases tl with
      | nil => exact pure_elim False.elim
      | cons a1 tl1 =>
        cases a1 with
        | int w1 x1 =>
          cases w1 <;> try exact pure_elim False.elim
          cases tl1 with
          | cons _ _ => exact pure_elim False.elim
          | nil =>
            dsimp only [V4CallSpec.ofCallSpecExact, arcinnerLayoutForValueLayoutCallSpec,
              CallSpec.fn2_pair, matchGprList, mkV4GprSpec]
            refine pure_elim fun ⟨hx0, hx1, hok⟩ => ?_
            dsimp only [CallSpec.a64, List.map, List.getD, AbiVal.as64] at hx0 hx1
            subst hx0; subst hx1
            refine bufWitness_intro (m₀ := []) (m₁ := []) (F := emp)
              (arcinner_buf_reaches ab x0 x1 hok)
              (by simp only [interpBufMem, sepConj_emp]; exact Entails.rfl)
              (by
                dsimp only [interpBufMem, matchGprList, CallSpec.a64, List.map, List.getD,
                  AbiVal.as64]
                rw [sepConj_emp]
                exact pure_intro ⟨rfl, rfl⟩)
        | _ => exact pure_elim False.elim
    | _ => exact pure_elim False.elim

/-- Atom-level `AbiCallOk` proof of `alloc::sync::arcinner_layout_for_value_layout`. -/
theorem arcinner_layout_for_value_layout_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (valAlign valSize : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded arcinnerLayoutForValueLayoutAtom pl) :
    AbiCallOk onExit (pl.atomAddr arcinnerLayoutForValueLayoutAtom.id) ctx
      (arcinnerLayoutForValueLayoutSpec valAlign valSize) := by
  refine abiCallOk_of_fnSpecAt_c (nArgs := 2) (nRets := 2) (sn := 0) rfl (Nat.le_refl 0)
    (fun rb => by
      dsimp only [arcinnerLayoutForValueLayoutSpec, arcinnerLayoutForValueLayoutCallSpec,
        CallSpec.fn2_pair, aapcs64GprVals, List.map]
      exact Entails.rfl)
    (fun rb rb' => by
      dsimp only [arcinnerLayoutForValueLayoutSpec, arcinnerLayoutForValueLayoutCallSpec,
        CallSpec.fn2_pair, aapcs64GprVals, List.map]
      exact Entails.rfl)
    (arcinner_layout_for_value_layout_fn_spec_atom_ok valAlign valSize hcode)

#derive_fn_specs sym "_RNvNtCshlmZ2E5RoO1_5alloc4sync32arcinner_layout_for_value_layout"
  from arcinner_layout_for_value_layout_atom_ok as arcinner_layout_for_value_layout_sym_ok

/-- Symbol-level `@[fn_spec]` V2 `FnSpecAt` contract for
    `alloc::sync::arcinner_layout_for_value_layout`. -/
@[fn_spec "_RNvNtCshlmZ2E5RoO1_5alloc4sync32arcinner_layout_for_value_layout"]
theorem arcinner_layout_for_value_layout_fn_spec_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (valAlign valSize : BitVec 64)
    (hsym : pl.symAddr arcinnerLayoutForValueLayoutSym =
      pl.atomAddr arcinnerLayoutForValueLayoutAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded arcinnerLayoutForValueLayoutAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr arcinnerLayoutForValueLayoutSym)
      (arcinnerLayoutForValueLayoutCallSpec valAlign valSize) := by
  rw [hsym]
  exact arcinner_layout_for_value_layout_fn_spec_atom_ok valAlign valSize hcode

end

end VerifiedLibraries.RustStd
