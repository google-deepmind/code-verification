/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
public import ProofLib.Core.BV.BitExt
public import ProofLib.Core.BV.KernelSat
public import ProofLib.Core.BV.BvSmt
public import ProofLib.Core.BV.Addr
public import ProofLib.Core.BV.AC
public meta import Lean
public meta import ProofLib.Core.BV.BitExt
public meta import ProofLib.Core.BV.KernelSat
public meta import ProofLib.Core.BV.BvSmt
public meta import ProofLib.Core.BV.Addr
public meta import ProofLib.Core.BV.AC

/-!
# Tiered Kernel `BitVec` Solver (`ProofLib.BV.Solve`)

- **Layer / Role**: Untrusted bitvector proof automation (`ProofLib:Proof`, zero extra axioms).
- **Purpose**: Exports `bv_norm`, `bv_arith`, `bv_solve_fast`, and the tiered kernel solver `bv_solve`:
  - **Tier 0**: `BitVec`-safe `rfl` (`tryFastRfl?`) / closed ground `decide +kernel`.
  - **Tier 0b**: `< 1 ms` zero-`LCtx` reflective affine `BitVec w` equality (`tryCloseBvAffineEq?`).
  - **Tier 1**: domain normalization (`bv_norm` with `@[bv_norm]` + concrete-mask simprocs).
  - **Tier 2**: width-independent bitwise extensionality (`bv_bits`).
  - **Tier 3**: modular arithmetic & E-graph (`grind` / `bv_omega`).
  - **Tier 4**: hybrid pipeline (`bv_norm` + `bv_disjoint_or` + `bv_arith` / `bv_normalize` / `grind` / `bv_bits`).
  - **Tier 5**: direct proof-term AIG + trimmed-LRAT kernel check (`bv_kernel`).
  - **Tier 6**: proof-producing custom `QF_UFBVLIA` solver + zero-TCB hybrid Lean importer
    (`bv_smt`, enabled by default; toggle with `proofLib.bv.useSmt`).
-/

set_option autoImplicit false

public section

namespace AtomSep.BV

/-- Normalize `(BitVec.ofNat w (2 ^ k - 1) &&& x).toNat` to `x.toNat % 2 ^ k` (`k ≤ w`). -/
theorem toNat_two_pow_sub_one_and {w k : Nat} (x : BitVec w) (hk : k ≤ w) :
    (BitVec.ofNat w (2 ^ k - 1) &&& x).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.and_comm]
  exact toNat_and_two_pow_sub_one x hk

theorem bv_eq_of_beq_true {α : Type _} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h

theorem bv_eq_of_bne_false {α : Type _} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b :=
  bne_eq_false_iff_eq.mp h

theorem bv_ne_of_beq_false {α : Type _} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a == b) = false) : a ≠ b :=
  beq_eq_false_iff_ne.mp h

theorem bv_ne_of_bne_true {α : Type _} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = true) : a ≠ b :=
  bne_iff_ne.mp h

theorem bv_beq_true_of_eq {α : Type _} [BEq α] [LawfulBEq α] {a b : α}
    (h : a = b) : (a == b) = true :=
  beq_iff_eq.mpr h

theorem bv_bne_false_of_eq {α : Type _} [BEq α] [LawfulBEq α] {a b : α}
    (h : a = b) : (a != b) = false :=
  bne_eq_false_iff_eq.mpr h

theorem bv_beq_false_of_ne {α : Type _} [BEq α] [LawfulBEq α] {a b : α}
    (h : a ≠ b) : (a == b) = false :=
  beq_eq_false_iff_ne.mpr h

theorem bv_bne_true_of_ne {α : Type _} [BEq α] [LawfulBEq α] {a b : α}
    (h : a ≠ b) : (a != b) = true :=
  bne_iff_ne.mpr h

/-- Fold a concrete non-negative `BitVec.ofInt w i` literal to `BitVec.ofNat w n` without
    reducing `Int.emod` or `Int.toNat` in the kernel. -/
theorem bv_ofInt_eq_ofNat_pos {w n : Nat} {i : Int}
    (hi : i = Int.ofNat n) :
    BitVec.ofInt w i = BitVec.ofNat w n := by
  subst hi
  exact bv_ofInt_ofNat n

/-- Fold a concrete negative `BitVec.ofInt w i` literal to `-BitVec.ofNat w n` (which
    `bv_add_neg_eq_sub` then normalizes to subtraction `p - n#w`) without exposing huge
    two's-complement literals or `Int.emod` to kernel reduction. -/
theorem bv_ofInt_eq_neg_ofNat {w n : Nat} {i : Int}
    (hi : i = -(Int.ofNat n)) :
    BitVec.ofInt w i = -(BitVec.ofNat w n) := by
  subst hi
  exact bv_ofInt_neg_ofNat n

/-- Non-`rfl` wrapper for `BitVec.toNat_add` so `simp` emits the lemma explicitly instead of
    eliding a `rfl` proof and forcing the kernel to unroll `Nat.add x.toNat k` on large constants. -/
theorem bv_toNat_add {w : Nat} (x y : BitVec w) :
    (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w :=
  BitVec.toNat_add x y

/-- Non-`rfl` wrapper for `BitVec.toNat_sub` preventing `rfl`-elision kernel unrolling. -/
theorem bv_toNat_sub {w : Nat} (x y : BitVec w) :
    (x - y).toNat = ((2 ^ w - y.toNat) + x.toNat) % 2 ^ w :=
  BitVec.toNat_sub x y

/-- Non-`rfl` wrapper for `BitVec.toNat_mul` preventing `rfl`-elision kernel unrolling. -/
theorem bv_toNat_mul {w : Nat} (x y : BitVec w) :
    (x * y).toNat = (x.toNat * y.toNat) % 2 ^ w :=
  BitVec.toNat_mul x y

/-- Non-`rfl` wrapper for `BitVec.toNat_ofNat` preventing `rfl`-elision kernel unrolling. -/
theorem bv_toNat_ofNat (w n : Nat) :
    (BitVec.ofNat w n).toNat = n % 2 ^ w :=
  BitVec.toNat_ofNat n w

/-- Right multiplication by a concrete power-of-two bitvector `c = BitVec.ofNat w (1 <<< k)`
    equals logical left shift `x <<< k`. -/
theorem bv_mul_pow2_eq_shiftLeft {w k : Nat} (x c : BitVec w)
    (hc : c = BitVec.ofNat w (1 <<< k)) :
    x * c = x <<< k := by
  rw [hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_mod_mod]

/-- Left multiplication by a concrete power-of-two bitvector `c = BitVec.ofNat w (1 <<< k)`
    equals logical left shift `x <<< k`. -/
theorem bv_pow2_mul_eq_shiftLeft {w k : Nat} (c x : BitVec w)
    (hc : c = BitVec.ofNat w (1 <<< k)) :
    c * x = x <<< k := by
  rw [BitVec.mul_comm]
  exact bv_mul_pow2_eq_shiftLeft x c hc

/-- Right multiplication by `c = 1#w` is the identity. -/
theorem bv_mul_one_eq {w : Nat} (x c : BitVec w) (hc : c = 1#w) :
    x * c = x := by
  rw [hc, BitVec.mul_one]

/-- Left multiplication by `c = 1#w` is the identity. -/
theorem bv_one_mul_eq {w : Nat} (c x : BitVec w) (hc : c = 1#w) :
    c * x = x := by
  rw [hc, BitVec.one_mul]

/-- Right multiplication by `c = 0#w` yields `0#w`. -/
theorem bv_mul_zero_eq {w : Nat} (x c : BitVec w) (hc : c = 0#w) :
    x * c = 0#w := by
  rw [hc, BitVec.mul_zero]

/-- Left multiplication by `c = 0#w` yields `0#w`. -/
theorem bv_zero_mul_eq {w : Nat} (c x : BitVec w) (hc : c = 0#w) :
    c * x = 0#w := by
  rw [hc, BitVec.zero_mul]

/-- Truncating a logical right shift `v >>> k` to width `m` equals `v.extractLsb' k m`. -/
theorem bv_setWidth_ushiftRight_eq_extractLsb' {w m : Nat} (v : BitVec w) (k : Nat) :
    (v >>> k).setWidth m = v.extractLsb' k m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and]

/-- Truncating `v` to width `m` equals `v.extractLsb' 0 m`. -/
theorem bv_setWidth_eq_extractLsb'_zero {w m : Nat} (v : BitVec w) :
    v.setWidth m = v.extractLsb' 0 m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true,
    Bool.true_and, Nat.zero_add]

theorem bv_or_congr {w : Nat} {a₁ a₂ b₁ b₂ : BitVec w} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (a₁ ||| b₁) = (a₂ ||| b₂) := by
  rw [ha, hb]

theorem bv_or_assoc_left {w : Nat} (x y z : BitVec w) :
    x ||| (y ||| z) = (x ||| y) ||| z :=
  (BitVec.or_assoc x y z).symm

theorem bv_or_swap_right {w : Nat} (a b c : BitVec w) :
    (a ||| b) ||| c = (a ||| c) ||| b := by
  rw [BitVec.or_assoc, BitVec.or_comm b c, ← BitVec.or_assoc]

theorem bv_add_congr {w : Nat} {a₁ a₂ b₁ b₂ : BitVec w} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (a₁ + b₁) = (a₂ + b₂) := by
  rw [ha, hb]

theorem bv_add_assoc_left {w : Nat} (x y z : BitVec w) :
    x + (y + z) = (x + y) + z :=
  (BitVec.add_assoc x y z).symm

theorem bv_add_swap_right {w : Nat} (a b c : BitVec w) :
    (a + b) + c = (a + c) + b := by
  rw [BitVec.add_assoc, BitVec.add_comm b c, ← BitVec.add_assoc]

theorem bv_add_zero_byte_lane {w : Nat} (x : BitVec w) (k : Nat) :
    x = x + ((0#8).setWidth w <<< k) := by
  rw [BitVec.setWidth_zero, BitVec.zero_shiftLeft, BitVec.add_zero]

theorem bv_add_zero_byte_lane0 {w : Nat} (x : BitVec w) :
    x = x + (0#8).setWidth w := by
  rw [BitVec.setWidth_zero, BitVec.add_zero]

theorem bv_or_zero_byte_lane {w : Nat} (x : BitVec w) (k : Nat) :
    x = x ||| ((0#8).setWidth w <<< k) := by
  rw [BitVec.setWidth_zero, BitVec.zero_shiftLeft, BitVec.or_zero]

theorem bv_or_zero_byte_lane0 {w : Nat} (x : BitVec w) :
    x = x ||| (0#8).setWidth w := by
  rw [BitVec.setWidth_zero, BitVec.or_zero]

theorem bv_extractLsb'_congr {w off len : Nat} {a b : BitVec w} (h : a = b) :
    a.extractLsb' off len = b.extractLsb' off len :=
  congrArg (fun x => BitVec.extractLsb' off len x) h

theorem bv_setWidth_congr {w v : Nat} {a b : BitVec w} (h : a = b) :
    a.setWidth v = b.setWidth v :=
  congrArg (BitVec.setWidth v) h

theorem bv_setWidth_shiftLeft_congr {w v k : Nat} {a b : BitVec w} (h : a = b) :
    a.setWidth v <<< k = b.setWidth v <<< k := by
  rw [h]

theorem bv_setWidth_shiftLeft_zero_congr {w v : Nat} {a b : BitVec w} (h : a = b) :
    a.setWidth v <<< 0 = b.setWidth v := by
  rw [h, BitVec.shiftLeft_zero]

/-- Reassemble a 16-bit word from its two little-endian `extractLsb'` byte slices via `|||`. -/
theorem bv_reassemble_u16_le (v : BitVec 16) :
    (v.extractLsb' 0 8).setWidth 16 ||| ((v.extractLsb' 8 8).setWidth 16 <<< 8) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, show i - 8 < 8 by omega, show i - 8 < 16 by omega, show 8 + (i - 8) = i by omega]

/-- Reassemble a 32-bit word from its four little-endian `extractLsb'` byte slices via `|||`. -/
theorem bv_reassemble_u32_le (v : BitVec 32) :
    (((v.extractLsb' 0 8).setWidth 32 ||| ((v.extractLsb' 8 8).setWidth 32 <<< 8)) |||
      ((v.extractLsb' 16 8).setWidth 32 <<< 16)) |||
      ((v.extractLsb' 24 8).setWidth 32 <<< 24) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i < 24 by omega, show i - 8 < 8 by omega, show i - 8 < 32 by omega,
        show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega,
          show i - 16 < 32 by omega, show 16 + (i - 16) = i by omega]
      · simp [h8, h16, h24, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
          show i - 24 < 8 by omega, show i - 24 < 32 by omega, show 24 + (i - 24) = i by omega]

private theorem bv_byte_lane_getLsbD {w : Nat} (b : BitVec 8) (k i : Nat) (hi : i < w) :
    (b.setWidth w <<< k).getLsbD i =
      if k ≤ i ∧ i < k + 8 then b.getLsbD (i - k) else false := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hlo : k ≤ i
  · by_cases hhi : i < k + 8
    · have hsub : i - k < w := by omega
      simp [hlo, hhi, hsub, show ¬ (i < k) by omega]
    · have hge : 8 ≤ i - k := by omega
      simp [hlo, hhi, show ¬ (i < k) by omega, BitVec.getLsbD_of_ge b (i - k) hge]
  · simp [hlo, show i < k by omega]

private theorem bv_byte_lane0_getLsbD {w : Nat} (b : BitVec 8) (i : Nat) (hi : i < w) :
    (b.setWidth w).getLsbD i = if i < 8 then b.getLsbD i else false := by
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, BitVec.getLsbD_of_ge b i (Nat.le_of_not_lt h8)]

private theorem bv_add_byte_lane_eq_or {w : Nat} (acc : BitVec w) (b : BitVec 8) (k : Nat)
    (hacc : ∀ i, i < w → k ≤ i → acc.getLsbD i = false) :
    acc + (b.setWidth w <<< k) = acc ||| (b.setWidth w <<< k) := by
  apply add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, bv_byte_lane_getLsbD b k i hi]
  by_cases hk : k ≤ i
  · simp [hacc i hi hk]
  · simp [hk]

/-- 2-byte disjoint shift-ADD equals shift-OR in `BitVec 16`. -/
theorem bv_pack2_add_eq_or (b0 b1 : BitVec 8) :
    b0.setWidth 16 + (b1.setWidth 16 <<< 8) =
    b0.setWidth 16 ||| (b1.setWidth 16 <<< 8) := by
  apply bv_add_byte_lane_eq_or
  intro i hi h8
  rw [bv_byte_lane0_getLsbD b0 i hi]
  simp [show ¬ (i < 8) by omega]

/-- 4-byte disjoint shift-ADD equals shift-OR in `BitVec 32`. -/
theorem bv_pack4_add_eq_or (b0 b1 b2 b3 : BitVec 8) :
    (((b0.setWidth 32 + (b1.setWidth 32 <<< 8)) + (b2.setWidth 32 <<< 16)) +
      (b3.setWidth 32 <<< 24)) =
    (((b0.setWidth 32 ||| (b1.setWidth 32 <<< 8)) ||| (b2.setWidth 32 <<< 16)) |||
      (b3.setWidth 32 <<< 24)) := by
  have h1 : b0.setWidth 32 + (b1.setWidth 32 <<< 8) = b0.setWidth 32 ||| (b1.setWidth 32 <<< 8) :=
    bv_add_byte_lane_eq_or _ b1 8 fun i hi h => by
      rw [bv_byte_lane0_getLsbD b0 i hi]; simp [show ¬ (i < 8) by omega]
  rw [h1]
  have h2 : (b0.setWidth 32 ||| (b1.setWidth 32 <<< 8)) + (b2.setWidth 32 <<< 16) =
      (b0.setWidth 32 ||| (b1.setWidth 32 <<< 8)) ||| (b2.setWidth 32 <<< 16) :=
    bv_add_byte_lane_eq_or _ b2 16 fun i hi h => by
      rw [BitVec.getLsbD_or, bv_byte_lane0_getLsbD b0 i hi, bv_byte_lane_getLsbD b1 8 i hi]
      simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega]
  rw [h2]
  exact bv_add_byte_lane_eq_or _ b3 24 fun i hi h => by
    simp only [BitVec.getLsbD_or, bv_byte_lane0_getLsbD b0 i hi,
      bv_byte_lane_getLsbD b1 8 i hi, bv_byte_lane_getLsbD b2 16 i hi]
    simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega]

/-- 8-byte disjoint shift-ADD equals shift-OR in `BitVec 64`. -/
theorem bv_pack8_add_eq_or (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (((((((b0.setWidth 64 + (b1.setWidth 64 <<< 8)) + (b2.setWidth 64 <<< 16)) +
      (b3.setWidth 64 <<< 24)) + (b4.setWidth 64 <<< 32)) + (b5.setWidth 64 <<< 40)) +
      (b6.setWidth 64 <<< 48)) + (b7.setWidth 64 <<< 56)) =
    (((((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) ||| (b5.setWidth 64 <<< 40)) |||
      (b6.setWidth 64 <<< 48)) ||| (b7.setWidth 64 <<< 56)) := by
  have h1 : b0.setWidth 64 + (b1.setWidth 64 <<< 8) = b0.setWidth 64 ||| (b1.setWidth 64 <<< 8) :=
    bv_add_byte_lane_eq_or _ b1 8 fun i hi h => by
      rw [bv_byte_lane0_getLsbD b0 i hi]; simp [show ¬ (i < 8) by omega]
  rw [h1]
  have h2 : (b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) + (b2.setWidth 64 <<< 16) =
      (b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16) :=
    bv_add_byte_lane_eq_or _ b2 16 fun i hi h => by
      simp only [BitVec.getLsbD_or, bv_byte_lane0_getLsbD b0 i hi, bv_byte_lane_getLsbD b1 8 i hi]
      simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega]
  rw [h2]
  have h3 : ((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) +
      (b3.setWidth 64 <<< 24) =
      ((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24) :=
    bv_add_byte_lane_eq_or _ b3 24 fun i hi h => by
      simp only [BitVec.getLsbD_or, bv_byte_lane0_getLsbD b0 i hi,
        bv_byte_lane_getLsbD b1 8 i hi, bv_byte_lane_getLsbD b2 16 i hi]
      simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega]
  rw [h3]
  have h4 : (((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) + (b4.setWidth 64 <<< 32) =
      (((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32) :=
    bv_add_byte_lane_eq_or _ b4 32 fun i hi h => by
      simp only [BitVec.getLsbD_or, bv_byte_lane0_getLsbD b0 i hi,
        bv_byte_lane_getLsbD b1 8 i hi, bv_byte_lane_getLsbD b2 16 i hi,
        bv_byte_lane_getLsbD b3 24 i hi]
      simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega,
        show ¬ (i < 24) by omega, show ¬ (i < 32) by omega]
  rw [h4]
  have h5 : ((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) + (b5.setWidth 64 <<< 40) =
      ((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) ||| (b5.setWidth 64 <<< 40) :=
    bv_add_byte_lane_eq_or _ b5 40 fun i hi h => by
      simp only [BitVec.getLsbD_or, bv_byte_lane0_getLsbD b0 i hi,
        bv_byte_lane_getLsbD b1 8 i hi, bv_byte_lane_getLsbD b2 16 i hi,
        bv_byte_lane_getLsbD b3 24 i hi, bv_byte_lane_getLsbD b4 32 i hi]
      simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega,
        show ¬ (i < 32) by omega, show ¬ (i < 40) by omega]
  rw [h5]
  have h6 : (((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) ||| (b5.setWidth 64 <<< 40)) +
      (b6.setWidth 64 <<< 48) =
      (((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) ||| (b5.setWidth 64 <<< 40)) |||
      (b6.setWidth 64 <<< 48) :=
    bv_add_byte_lane_eq_or _ b6 48 fun i hi h => by
      simp only [BitVec.getLsbD_or, bv_byte_lane0_getLsbD b0 i hi,
        bv_byte_lane_getLsbD b1 8 i hi, bv_byte_lane_getLsbD b2 16 i hi,
        bv_byte_lane_getLsbD b3 24 i hi, bv_byte_lane_getLsbD b4 32 i hi,
        bv_byte_lane_getLsbD b5 40 i hi]
      simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega,
        show ¬ (i < 32) by omega, show ¬ (i < 40) by omega, show ¬ (i < 48) by omega]
  rw [h6]
  exact bv_add_byte_lane_eq_or _ b7 56 fun i hi h => by
    simp only [BitVec.getLsbD_or, bv_byte_lane0_getLsbD b0 i hi,
      bv_byte_lane_getLsbD b1 8 i hi, bv_byte_lane_getLsbD b2 16 i hi,
      bv_byte_lane_getLsbD b3 24 i hi, bv_byte_lane_getLsbD b4 32 i hi,
      bv_byte_lane_getLsbD b5 40 i hi, bv_byte_lane_getLsbD b6 48 i hi]
    simp [show ¬ (i < 8) by omega, show ¬ (i < 16) by omega, show ¬ (i < 24) by omega,
      show ¬ (i < 32) by omega, show ¬ (i < 40) by omega, show ¬ (i < 48) by omega,
      show ¬ (i < 56) by omega]

/-- Reassemble a 16-bit word from its two little-endian `extractLsb'` byte slices via `+`. -/
theorem bv_reassemble_u16_le_add (v : BitVec 16) :
    (v.extractLsb' 0 8).setWidth 16 + ((v.extractLsb' 8 8).setWidth 16 <<< 8) = v :=
  (bv_pack2_add_eq_or _ _).trans (bv_reassemble_u16_le v)

/-- Reassemble a 32-bit word from its four little-endian `extractLsb'` byte slices via `+`. -/
theorem bv_reassemble_u32_le_add (v : BitVec 32) :
    (((v.extractLsb' 0 8).setWidth 32 + ((v.extractLsb' 8 8).setWidth 32 <<< 8)) +
      ((v.extractLsb' 16 8).setWidth 32 <<< 16)) +
      ((v.extractLsb' 24 8).setWidth 32 <<< 24) = v :=
  (bv_pack4_add_eq_or _ _ _ _).trans (bv_reassemble_u32_le v)

/-- Extract byte `0` from a 2-byte shift-OR `BitVec 16`. -/
theorem bv_extract_pack2_or_0 (b0 b1 : BitVec 8) :
    (b0.setWidth 16 ||| (b1.setWidth 16 <<< 8)).extractLsb' 0 8 = b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_or,
    bv_byte_lane0_getLsbD b0 i (by omega), bv_byte_lane_getLsbD b1 8 i (by omega)]
  simp [hi, show ¬ (8 ≤ i) by omega]

/-- Extract byte `1` from a 2-byte shift-OR `BitVec 16`. -/
theorem bv_extract_pack2_or_1 (b0 b1 : BitVec 8) :
    (b0.setWidth 16 ||| (b1.setWidth 16 <<< 8)).extractLsb' 8 8 = b1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    bv_byte_lane0_getLsbD b0 (8 + i) (by omega), bv_byte_lane_getLsbD b1 8 (8 + i) (by omega)]
  simp [hi, show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega]

theorem bv_extract_pack2_add_0 (b0 b1 : BitVec 8) :
    (b0.setWidth 16 + (b1.setWidth 16 <<< 8)).extractLsb' 0 8 = b0 := by
  rw [bv_pack2_add_eq_or]; exact bv_extract_pack2_or_0 b0 b1

theorem bv_extract_pack2_add_1 (b0 b1 : BitVec 8) :
    (b0.setWidth 16 + (b1.setWidth 16 <<< 8)).extractLsb' 8 8 = b1 := by
  rw [bv_pack2_add_eq_or]; exact bv_extract_pack2_or_1 b0 b1

/-- Extract byte `0..3` from a 4-byte shift-OR `BitVec 32`. -/
theorem bv_extract_pack4_or_0 (b0 b1 b2 b3 : BitVec 8) :
    ((((b0.setWidth 32 ||| (b1.setWidth 32 <<< 8)) ||| (b2.setWidth 32 <<< 16)) |||
      (b3.setWidth 32 <<< 24)).extractLsb' 0 8) = b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add,
    BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    bv_byte_lane0_getLsbD (w := 32) b0 i (by omega),
    bv_byte_lane_getLsbD (w := 32) b1 8 i (by omega),
    bv_byte_lane_getLsbD (w := 32) b2 16 i (by omega),
    bv_byte_lane_getLsbD (w := 32) b3 24 i (by omega)]
  simp [hi, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]

theorem bv_extract_pack4_or_1 (b0 b1 b2 b3 : BitVec 8) :
    ((((b0.setWidth 32 ||| (b1.setWidth 32 <<< 8)) ||| (b2.setWidth 32 <<< 16)) |||
      (b3.setWidth 32 <<< 24)).extractLsb' 8 8) = b1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    bv_byte_lane0_getLsbD (w := 32) b0 (8 + i) (by omega),
    bv_byte_lane_getLsbD (w := 32) b1 8 (8 + i) (by omega),
    bv_byte_lane_getLsbD (w := 32) b2 16 (8 + i) (by omega),
    bv_byte_lane_getLsbD (w := 32) b3 24 (8 + i) (by omega)]
  simp [hi, show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega,
    show ¬ (16 ≤ 8 + i) by omega, show ¬ (24 ≤ 8 + i) by omega]

theorem bv_extract_pack4_or_2 (b0 b1 b2 b3 : BitVec 8) :
    ((((b0.setWidth 32 ||| (b1.setWidth 32 <<< 8)) ||| (b2.setWidth 32 <<< 16)) |||
      (b3.setWidth 32 <<< 24)).extractLsb' 16 8) = b2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    bv_byte_lane0_getLsbD (w := 32) b0 (16 + i) (by omega),
    bv_byte_lane_getLsbD (w := 32) b1 8 (16 + i) (by omega),
    bv_byte_lane_getLsbD (w := 32) b2 16 (16 + i) (by omega),
    bv_byte_lane_getLsbD (w := 32) b3 24 (16 + i) (by omega)]
  simp [hi, show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega,
    show 16 + i < 24 by omega, show ¬ (24 ≤ 16 + i) by omega]

theorem bv_extract_pack4_or_3 (b0 b1 b2 b3 : BitVec 8) :
    ((((b0.setWidth 32 ||| (b1.setWidth 32 <<< 8)) ||| (b2.setWidth 32 <<< 16)) |||
      (b3.setWidth 32 <<< 24)).extractLsb' 24 8) = b3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or,
    bv_byte_lane0_getLsbD (w := 32) b0 (24 + i) (by omega),
    bv_byte_lane_getLsbD (w := 32) b1 8 (24 + i) (by omega),
    bv_byte_lane_getLsbD (w := 32) b2 16 (24 + i) (by omega),
    bv_byte_lane_getLsbD (w := 32) b3 24 (24 + i) (by omega)]
  simp [hi, show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega,
    show ¬ (24 + i < 24) by omega, show 24 + i < 32 by omega]

theorem bv_extract_pack4_add_0 (b0 b1 b2 b3 : BitVec 8) :
    ((((b0.setWidth 32 + (b1.setWidth 32 <<< 8)) + (b2.setWidth 32 <<< 16)) +
      (b3.setWidth 32 <<< 24)).extractLsb' 0 8) = b0 := by
  rw [bv_pack4_add_eq_or]; exact bv_extract_pack4_or_0 b0 b1 b2 b3

theorem bv_extract_pack4_add_1 (b0 b1 b2 b3 : BitVec 8) :
    ((((b0.setWidth 32 + (b1.setWidth 32 <<< 8)) + (b2.setWidth 32 <<< 16)) +
      (b3.setWidth 32 <<< 24)).extractLsb' 8 8) = b1 := by
  rw [bv_pack4_add_eq_or]; exact bv_extract_pack4_or_1 b0 b1 b2 b3

theorem bv_extract_pack4_add_2 (b0 b1 b2 b3 : BitVec 8) :
    ((((b0.setWidth 32 + (b1.setWidth 32 <<< 8)) + (b2.setWidth 32 <<< 16)) +
      (b3.setWidth 32 <<< 24)).extractLsb' 16 8) = b2 := by
  rw [bv_pack4_add_eq_or]; exact bv_extract_pack4_or_2 b0 b1 b2 b3

theorem bv_extract_pack4_add_3 (b0 b1 b2 b3 : BitVec 8) :
    ((((b0.setWidth 32 + (b1.setWidth 32 <<< 8)) + (b2.setWidth 32 <<< 16)) +
      (b3.setWidth 32 <<< 24)).extractLsb' 24 8) = b3 := by
  rw [bv_pack4_add_eq_or]; exact bv_extract_pack4_or_3 b0 b1 b2 b3

/-- Extract byte `k ∈ [0..7]` from an 8-byte shift-OR `BitVec 64`. -/
private theorem bv_extract_pack8_or_lane (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (k : Nat)
    (hk : k < 8) :
    ((((((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) ||| (b5.setWidth 64 <<< 40)) |||
      (b6.setWidth 64 <<< 48)) ||| (b7.setWidth 64 <<< 56)).extractLsb' (8 * k) 8) =
    match k with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
    | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hl (b : BitVec 8) (m : Nat) :
      (b.setWidth 64 <<< (8 * m)).getLsbD (8 * k + i) =
        if m = k then b.getLsbD i else false := by
    rw [bv_byte_lane_getLsbD b (8 * m) (8 * k + i) (by omega)]
    by_cases hmk : m = k
    · subst hmk
      simp [show 8 * m + i < 8 * m + 8 by omega]
    · simp [hmk, show ¬ (8 * m ≤ 8 * k + i ∧ 8 * k + i < 8 * m + 8) by omega]
  have h0 : (b0.setWidth 64).getLsbD (8 * k + i) = if 0 = k then b0.getLsbD i else false := by
    simpa [BitVec.shiftLeft_zero] using hl b0 0
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hi, decide_true, Bool.true_and, h0]
  rw [hl b1 1, hl b2 2, hl b3 3, hl b4 4, hl b5 5, hl b6 6, hl b7 7]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

theorem bv_extract_pack8_or_0 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) ||| (b5.setWidth 64 <<< 40)) |||
      (b6.setWidth 64 <<< 48)) ||| (b7.setWidth 64 <<< 56)).extractLsb' 0 8) = b0 :=
  bv_extract_pack8_or_lane b0 b1 b2 b3 b4 b5 b6 b7 0 (by decide)

theorem bv_extract_pack8_or_1 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) ||| (b5.setWidth 64 <<< 40)) |||
      (b6.setWidth 64 <<< 48)) ||| (b7.setWidth 64 <<< 56)).extractLsb' 8 8) = b1 :=
  bv_extract_pack8_or_lane b0 b1 b2 b3 b4 b5 b6 b7 1 (by decide)

theorem bv_extract_pack8_or_2 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) ||| (b5.setWidth 64 <<< 40)) |||
      (b6.setWidth 64 <<< 48)) ||| (b7.setWidth 64 <<< 56)).extractLsb' 16 8) = b2 :=
  bv_extract_pack8_or_lane b0 b1 b2 b3 b4 b5 b6 b7 2 (by decide)

theorem bv_extract_pack8_or_3 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) ||| (b5.setWidth 64 <<< 40)) |||
      (b6.setWidth 64 <<< 48)) ||| (b7.setWidth 64 <<< 56)).extractLsb' 24 8) = b3 :=
  bv_extract_pack8_or_lane b0 b1 b2 b3 b4 b5 b6 b7 3 (by decide)

theorem bv_extract_pack8_or_4 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) ||| (b5.setWidth 64 <<< 40)) |||
      (b6.setWidth 64 <<< 48)) ||| (b7.setWidth 64 <<< 56)).extractLsb' 32 8) = b4 :=
  bv_extract_pack8_or_lane b0 b1 b2 b3 b4 b5 b6 b7 4 (by decide)

theorem bv_extract_pack8_or_5 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) ||| (b5.setWidth 64 <<< 40)) |||
      (b6.setWidth 64 <<< 48)) ||| (b7.setWidth 64 <<< 56)).extractLsb' 40 8) = b5 :=
  bv_extract_pack8_or_lane b0 b1 b2 b3 b4 b5 b6 b7 5 (by decide)

theorem bv_extract_pack8_or_6 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) ||| (b5.setWidth 64 <<< 40)) |||
      (b6.setWidth 64 <<< 48)) ||| (b7.setWidth 64 <<< 56)).extractLsb' 48 8) = b6 :=
  bv_extract_pack8_or_lane b0 b1 b2 b3 b4 b5 b6 b7 6 (by decide)

theorem bv_extract_pack8_or_7 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 ||| (b1.setWidth 64 <<< 8)) ||| (b2.setWidth 64 <<< 16)) |||
      (b3.setWidth 64 <<< 24)) ||| (b4.setWidth 64 <<< 32)) ||| (b5.setWidth 64 <<< 40)) |||
      (b6.setWidth 64 <<< 48)) ||| (b7.setWidth 64 <<< 56)).extractLsb' 56 8) = b7 :=
  bv_extract_pack8_or_lane b0 b1 b2 b3 b4 b5 b6 b7 7 (by decide)

theorem bv_extract_pack8_add_0 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 + (b1.setWidth 64 <<< 8)) + (b2.setWidth 64 <<< 16)) +
      (b3.setWidth 64 <<< 24)) + (b4.setWidth 64 <<< 32)) + (b5.setWidth 64 <<< 40)) +
      (b6.setWidth 64 <<< 48)) + (b7.setWidth 64 <<< 56)).extractLsb' 0 8) = b0 := by
  rw [bv_pack8_add_eq_or]; exact bv_extract_pack8_or_0 b0 b1 b2 b3 b4 b5 b6 b7

theorem bv_extract_pack8_add_1 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 + (b1.setWidth 64 <<< 8)) + (b2.setWidth 64 <<< 16)) +
      (b3.setWidth 64 <<< 24)) + (b4.setWidth 64 <<< 32)) + (b5.setWidth 64 <<< 40)) +
      (b6.setWidth 64 <<< 48)) + (b7.setWidth 64 <<< 56)).extractLsb' 8 8) = b1 := by
  rw [bv_pack8_add_eq_or]; exact bv_extract_pack8_or_1 b0 b1 b2 b3 b4 b5 b6 b7

theorem bv_extract_pack8_add_2 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 + (b1.setWidth 64 <<< 8)) + (b2.setWidth 64 <<< 16)) +
      (b3.setWidth 64 <<< 24)) + (b4.setWidth 64 <<< 32)) + (b5.setWidth 64 <<< 40)) +
      (b6.setWidth 64 <<< 48)) + (b7.setWidth 64 <<< 56)).extractLsb' 16 8) = b2 := by
  rw [bv_pack8_add_eq_or]; exact bv_extract_pack8_or_2 b0 b1 b2 b3 b4 b5 b6 b7

theorem bv_extract_pack8_add_3 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 + (b1.setWidth 64 <<< 8)) + (b2.setWidth 64 <<< 16)) +
      (b3.setWidth 64 <<< 24)) + (b4.setWidth 64 <<< 32)) + (b5.setWidth 64 <<< 40)) +
      (b6.setWidth 64 <<< 48)) + (b7.setWidth 64 <<< 56)).extractLsb' 24 8) = b3 := by
  rw [bv_pack8_add_eq_or]; exact bv_extract_pack8_or_3 b0 b1 b2 b3 b4 b5 b6 b7

theorem bv_extract_pack8_add_4 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 + (b1.setWidth 64 <<< 8)) + (b2.setWidth 64 <<< 16)) +
      (b3.setWidth 64 <<< 24)) + (b4.setWidth 64 <<< 32)) + (b5.setWidth 64 <<< 40)) +
      (b6.setWidth 64 <<< 48)) + (b7.setWidth 64 <<< 56)).extractLsb' 32 8) = b4 := by
  rw [bv_pack8_add_eq_or]; exact bv_extract_pack8_or_4 b0 b1 b2 b3 b4 b5 b6 b7

theorem bv_extract_pack8_add_5 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 + (b1.setWidth 64 <<< 8)) + (b2.setWidth 64 <<< 16)) +
      (b3.setWidth 64 <<< 24)) + (b4.setWidth 64 <<< 32)) + (b5.setWidth 64 <<< 40)) +
      (b6.setWidth 64 <<< 48)) + (b7.setWidth 64 <<< 56)).extractLsb' 40 8) = b5 := by
  rw [bv_pack8_add_eq_or]; exact bv_extract_pack8_or_5 b0 b1 b2 b3 b4 b5 b6 b7

theorem bv_extract_pack8_add_6 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 + (b1.setWidth 64 <<< 8)) + (b2.setWidth 64 <<< 16)) +
      (b3.setWidth 64 <<< 24)) + (b4.setWidth 64 <<< 32)) + (b5.setWidth 64 <<< 40)) +
      (b6.setWidth 64 <<< 48)) + (b7.setWidth 64 <<< 56)).extractLsb' 48 8) = b6 := by
  rw [bv_pack8_add_eq_or]; exact bv_extract_pack8_or_6 b0 b1 b2 b3 b4 b5 b6 b7

theorem bv_extract_pack8_add_7 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((((((((b0.setWidth 64 + (b1.setWidth 64 <<< 8)) + (b2.setWidth 64 <<< 16)) +
      (b3.setWidth 64 <<< 24)) + (b4.setWidth 64 <<< 32)) + (b5.setWidth 64 <<< 40)) +
      (b6.setWidth 64 <<< 48)) + (b7.setWidth 64 <<< 56)).extractLsb' 56 8) = b7 := by
  rw [bv_pack8_add_eq_or]; exact bv_extract_pack8_or_7 b0 b1 b2 b3 b4 b5 b6 b7

/-- Reassemble a 32-bit word from left-associated `++` of its four `extractLsb'` byte slices. -/
theorem bv_append_u32_le (v : BitVec 32) :
    ((v.extractLsb' 24 8 ++ v.extractLsb' 16 8) ++ v.extractLsb' 8 8) ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h8, show ¬ (i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
          show 16 + (i - 8 - 8) = i by omega]
      · simp [h8, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

/-- Reassemble a 32-bit word from right-associated `++` of its four `extractLsb'` byte slices. -/
theorem bv_append_u32_le_rassoc (v : BitVec 32) :
    v.extractLsb' 24 8 ++ (v.extractLsb' 16 8 ++ (v.extractLsb' 8 8 ++ v.extractLsb' 0 8)) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i < 24 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h16, h24, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
      · simp [h24, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]

/-- Reassemble a 32-bit word from balanced `++` of its four `extractLsb'` byte slices. -/
theorem bv_append_u32_le_bal (v : BitVec 32) :
    (v.extractLsb' 24 8 ++ v.extractLsb' 16 8) ++ (v.extractLsb' 8 8 ++ v.extractLsb' 0 8) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h16, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
      · simp [h16, show ¬ (i - 16 < 8) by omega, show i - 16 - 8 < 8 by omega,
          show 24 + (i - 16 - 8) = i by omega]

theorem bv_append_u32_le_of_eq {v : BitVec 32} {b3 b2 b1 b0 : BitVec 8}
    (h3 : b3 = v.extractLsb' 24 8) (h2 : b2 = v.extractLsb' 16 8)
    (h1 : b1 = v.extractLsb' 8 8) (h0 : b0 = v.extractLsb' 0 8) :
    ((b3 ++ b2) ++ b1) ++ b0 = v := by
  rw [h3, h2, h1, h0]
  exact bv_append_u32_le v

theorem bv_append_u32_le_rassoc_of_eq {v : BitVec 32} {b3 b2 b1 b0 : BitVec 8}
    (h3 : b3 = v.extractLsb' 24 8) (h2 : b2 = v.extractLsb' 16 8)
    (h1 : b1 = v.extractLsb' 8 8) (h0 : b0 = v.extractLsb' 0 8) :
    b3 ++ (b2 ++ (b1 ++ b0)) = v := by
  rw [h3, h2, h1, h0]
  exact bv_append_u32_le_rassoc v

theorem bv_append_u32_le_bal_of_eq {v : BitVec 32} {b3 b2 b1 b0 : BitVec 8}
    (h3 : b3 = v.extractLsb' 24 8) (h2 : b2 = v.extractLsb' 16 8)
    (h1 : b1 = v.extractLsb' 8 8) (h0 : b0 = v.extractLsb' 0 8) :
    (b3 ++ b2) ++ (b1 ++ b0) = v := by
  rw [h3, h2, h1, h0]
  exact bv_append_u32_le_bal v

/-- Direct `@[bv_norm]` roundtrip for `AsmCore.word16OfBytesLE (AsmCore.leBytes16 v) 0 = v`. -/
theorem bv_word16OfBytesLE_leBytes16 (v : BitVec 16) :
    AsmCore.word16OfBytesLE (AsmCore.leBytes16 v) 0 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [AsmCore.word16OfBytesLE, AsmCore.leBytes16, List.getD_cons_zero,
    List.getD_cons_succ, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]

/-- Direct `@[bv_norm]` roundtrip for `AsmCore.word32OfBytesLE (AsmCore.leBytes32 v) 0 = v`. -/
theorem bv_word32OfBytesLE_leBytes32 (v : BitVec 32) :
    AsmCore.word32OfBytesLE (AsmCore.leBytes32 v) 0 = v := by
  simpa only [AsmCore.word32OfBytesLE, AsmCore.leBytes32,
    List.getD_cons_zero, List.getD_cons_succ] using bv_append_u32_le v

/-- Direct `@[bv_norm]` roundtrip for `AsmCore.Obj.wordOfBytesLE (AsmCore.leBytes32 v) 0 = v`. -/
theorem bv_wordOfBytesLE_leBytes32 (v : BitVec 32) :
    AsmCore.Obj.wordOfBytesLE (AsmCore.leBytes32 v) 0 = v := by
  simpa only [AsmCore.Obj.wordOfBytesLE, AsmCore.leBytes32,
    List.getD_cons_zero, List.getD_cons_succ, BitVec.zeroExtend_eq_setWidth] using
    bv_reassemble_u32_le v

attribute [bv_norm]
  BitVec.shiftLeft_eq'
  BitVec.ushiftRight_eq'
  BitVec.toNat_zero
  Nat.zero_mod
  Nat.mod_self
  AtomSep.BV.toNat_and_two_pow_sub_one
  AtomSep.BV.toNat_two_pow_sub_one_and
  AtomSep.BV.bv_word16OfBytesLE_leBytes16
  AtomSep.BV.bv_word32OfBytesLE_leBytes32
  AtomSep.BV.bv_wordOfBytesLE_leBytes32

end AtomSep.BV

end

public meta section

namespace AtomSep.BV

open Lean Meta Elab Tactic

/-- Simproc: rewrite `BitVec.setWidth v m` for any concrete `BitVec` literal `m` and concrete
    target width `v` directly to `BitVec.ofNat v (m.toNat % 2 ^ v)`. -/
simproc_decl bvSetWidthLitSimproc (BitVec.setWidth _ _) := fun e => do
  unless e.isAppOfArity ``BitVec.setWidth 3 do return .continue
  let vExpr := e.getArg! 1
  let mExpr := e.getArg! 2
  let some v ← getNatValue? vExpr | return .continue
  if v > 256 then return .continue
  let some ⟨_, bv⟩ ← evalConcreteBV? mExpr | return .continue
  let resVal := bv.toNat % (1 <<< v)
  let res := mkApp2 (mkConst ``BitVec.ofNat) vExpr (mkNatLit resVal)
  let prf ← mkKernelDecideProof (← mkEq e res)
  return .done { expr := res, proof? := some prf }

/-- Simproc: rewrite `(BitVec.setWidth v x).toNat` to `x.toNat` whenever `w ≤ v` is concrete,
    before the general `BitVec.toNat_setWidth` fallback leaves `% 2 ^ v`. -/
simproc_decl bvSetWidthToNatSimproc (BitVec.toNat _) := fun e => do
  unless e.isAppOfArity ``BitVec.toNat 2 do return .continue
  let arg := e.appArg!
  unless arg.isAppOfArity ``BitVec.setWidth 3 do return .continue
  let wExpr := arg.getArg! 0
  let vExpr := arg.getArg! 1
  let x := arg.getArg! 2
  let some w ← getNatValue? wExpr | return .continue
  let some v ← getNatValue? vExpr | return .continue
  unless w ≤ v do return .continue
  let hle ← mkKernelDecideProof (← mkAppM ``LE.le #[wExpr, vExpr])
  let prf := mkAppN (mkConst ``BitVec.toNat_setWidth_of_le) #[wExpr, vExpr, x, hle]
  let res := mkApp2 (mkConst ``BitVec.toNat) wExpr x
  return .visit { expr := res, proof? := some prf }

/-- Simproc: collapse nested `BitVec.setWidth u (BitVec.setWidth v x)` to `BitVec.setWidth u x`
    whenever `u ≤ v` or `w ≤ v` are concrete `Nat` widths, so `truncate`/`zeroExtend`
    round-trips collapse in Tier 1 `bv_norm` without reaching `bv_bits` or `grind`. -/
simproc_decl bvSetWidthSetWidthSimproc (BitVec.setWidth _ _) := fun e => do
  unless e.isAppOfArity ``BitVec.setWidth 3 do return .continue
  let vExpr := e.getArg! 0
  let uExpr := e.getArg! 1
  let inner := e.getArg! 2
  unless inner.isAppOfArity ``BitVec.setWidth 3 do return .continue
  let wExpr := inner.getArg! 0
  let vExpr' := inner.getArg! 1
  let x := inner.getArg! 2
  let some v ← getNatValue? vExpr | return .continue
  let some v' ← getNatValue? vExpr' | return .continue
  unless v == v' do return .continue
  let vMatch ← if vExpr == vExpr' then pure true else withReducible (isDefEq vExpr vExpr')
  unless vMatch do return .continue
  if let some u ← getNatValue? uExpr then
    if u ≤ v then
      let hle ← mkKernelDecideProof (← mkAppM ``LE.le #[uExpr, vExpr])
      let prf := mkAppN (mkConst ``AtomSep.BV.bv_setWidth_setWidth_of_le) #[wExpr, vExpr, uExpr, x, hle]
      let res := mkAppN (mkConst ``BitVec.setWidth) #[wExpr, uExpr, x]
      return .visit { expr := res, proof? := some prf }
  if let some w ← getNatValue? wExpr then
    if w ≤ v then
      let hle ← mkKernelDecideProof (← mkAppM ``LE.le #[wExpr, vExpr])
      let prf := mkAppN (mkConst ``AtomSep.BV.bv_setWidth_setWidth_of_le_left) #[wExpr, vExpr, uExpr, x, hle]
      let res := mkAppN (mkConst ``BitVec.setWidth) #[wExpr, uExpr, x]
      return .visit { expr := res, proof? := some prf }
  return .continue

/-- Simproc: fold concrete `BitVec.ofInt w i` literals (`i ≥ 0` to `BitVec.ofNat w n`, and
    `i < 0` to `-BitVec.ofNat w n`, which `bv_add_neg_eq_sub` collapses to `x - n#w`) so
    `BitVec.toNat_ofInt` never exposes ground `Int.emod` / `Int.toNat` terms to `omega` or
    kernel reduction. -/
simproc_decl bvOfIntLitSimproc (BitVec.ofInt _ _) := fun e => do
  unless e.isAppOfArity ``BitVec.ofInt 2 do return .continue
  let wExpr := e.getArg! 0
  let iExpr := e.getArg! 1
  let some w ← getNatValue? wExpr | return .continue
  if w > 256 then return .continue
  let some i ← getIntValue? iExpr | return .continue
  if i ≥ 0 then
    let nExpr := mkNatLit i.toNat
    let rhsInt := mkApp (mkConst ``Int.ofNat) nExpr
    let hi ← mkKernelDecideProof (← mkEq iExpr rhsInt)
    let prf := mkAppN (mkConst ``AtomSep.BV.bv_ofInt_eq_ofNat_pos) #[wExpr, nExpr, iExpr, hi]
    let res := mkApp2 (mkConst ``BitVec.ofNat) wExpr nExpr
    return .visit { expr := res, proof? := some prf }
  else
    let nExpr := mkNatLit (-i).toNat
    let negInt ← mkAppM ``Neg.neg #[mkApp (mkConst ``Int.ofNat) nExpr]
    let hi ← mkKernelDecideProof (← mkEq iExpr negInt)
    let prf := mkAppN (mkConst ``AtomSep.BV.bv_ofInt_eq_neg_ofNat) #[wExpr, nExpr, iExpr, hi]
    let bvLit := mkApp2 (mkConst ``BitVec.ofNat) wExpr nExpr
    let res ← mkAppM ``Neg.neg #[bvLit]
    return .visit { expr := res, proof? := some prf }

/-- Evaluate a closed simple `Nat` constant expression (literals, `1 <<< k`, `2 ^ k`, basic ops)
    without unfolding symbolic terms in WHNF. -/
private partial def evalSimpleNatConst? (e : Expr) : MetaM (Option Nat) := do
  let cur := e.cleanupAnnotations
  if cur.hasFVar || cur.hasMVar then return none
  if let some n ← getNatValue? cur then
    return some n
  if cur.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
    let some a ← evalSimpleNatConst? (cur.getArg! 4) | return none
    let some b ← evalSimpleNatConst? (cur.getArg! 5) | return none
    if b ≤ 256 then return some (a <<< b) else return none
  if cur.isAppOfArity ``Nat.shiftLeft 2 then
    let some a ← evalSimpleNatConst? (cur.getArg! 0) | return none
    let some b ← evalSimpleNatConst? (cur.getArg! 1) | return none
    if b ≤ 256 then return some (a <<< b) else return none
  if cur.isAppOfArity ``HPow.hPow 6 then
    let some a ← evalSimpleNatConst? (cur.getArg! 4) | return none
    let some b ← evalSimpleNatConst? (cur.getArg! 5) | return none
    if a ≤ 16 && b ≤ 256 then return some (a ^ b) else return none
  if cur.isAppOfArity ``Nat.pow 2 then
    let some a ← evalSimpleNatConst? (cur.getArg! 0) | return none
    let some b ← evalSimpleNatConst? (cur.getArg! 1) | return none
    if a ≤ 16 && b ≤ 256 then return some (a ^ b) else return none
  return none

/-- Evaluate a concrete `BitVec` constant operand (including `BitVec.ofNat w (1 <<< k)`,
    `BitVec.twoPow w k`, `BitVec.zero w`, and standard numerals) to `(width, value mod 2^w)`. -/
private def evalBvMulConst? (e : Expr) : MetaM (Option (Nat × Nat)) := do
  if let some ⟨w, bv⟩ ← evalConcreteBV? e then
    if w > 0 && w ≤ 256 then
      return some (w, bv.toNat)
    return none
  let cur := e.cleanupAnnotations
  if cur.isAppOfArity ``BitVec.ofNat 2 then
    let some w ← getNatValue? (cur.getArg! 0) | return none
    if w == 0 || w > 256 then return none
    let some n ← evalSimpleNatConst? (cur.getArg! 1) | return none
    return some (w, n % (1 <<< w))
  if cur.isAppOfArity ``BitVec.twoPow 2 then
    let some w ← getNatValue? (cur.getArg! 0) | return none
    let some k ← getNatValue? (cur.getArg! 1) | return none
    if w == 0 || w > 256 then return none
    return some (w, if k < w then (1 <<< k) else 0)
  if cur.isAppOfArity ``BitVec.zero 1 then
    let some w ← getNatValue? (cur.getArg! 0) | return none
    if w == 0 || w > 256 then return none
    return some (w, 0)
  return none

/-- Core implementation of `bvMulPow2Simproc`: rewrite `BitVec` multiplication by `0`, `1`,
    or `2 ^ k` (`0 < k < w`) on either side to `0#w`, `x`, or `x <<< k`. -/
private def reduceBvMulPow2 (e a b : Expr) : MetaM Simp.Step := do
  let trySide (x c : Expr) (constOnRight : Bool) : MetaM (Option Simp.Step) := do
    let some (w, val) ← evalBvMulConst? c | return none
    let wExpr := mkNatLit w
    let bvTy := mkApp (mkConst ``BitVec) wExpr
    if val == 0 then
      let zeroExpr ← mkNumeral bvTy 0
      let hc ← mkKernelDecideProof (← mkEq c zeroExpr)
      let thm := if constOnRight then ``bv_mul_zero_eq else ``bv_zero_mul_eq
      let args := if constOnRight then #[wExpr, x, c, hc] else #[wExpr, c, x, hc]
      let prf ← mkExpectedTypeHint (mkAppN (mkConst thm) args) (← mkEq e zeroExpr)
      return some (.done { expr := zeroExpr, proof? := some prf })
    if val == 1 then
      let oneExpr ← mkNumeral bvTy 1
      let hc ← mkKernelDecideProof (← mkEq c oneExpr)
      let thm := if constOnRight then ``bv_mul_one_eq else ``bv_one_mul_eq
      let args := if constOnRight then #[wExpr, x, c, hc] else #[wExpr, c, x, hc]
      let prf ← mkExpectedTypeHint (mkAppN (mkConst thm) args) (← mkEq e x)
      return some (.visit { expr := x, proof? := some prf })
    if let some k := isSingleBit? w val then
      let kExpr := mkNatLit k
      let powExpr ← mkAppM ``HShiftLeft.hShiftLeft #[mkNatLit 1, kExpr]
      let targetC := mkApp2 (mkConst ``BitVec.ofNat) wExpr powExpr
      let hc ← mkKernelDecideProof (← mkEq c targetC)
      let thm := if constOnRight then ``bv_mul_pow2_eq_shiftLeft else ``bv_pow2_mul_eq_shiftLeft
      let args := if constOnRight then #[wExpr, kExpr, x, c, hc] else #[wExpr, kExpr, c, x, hc]
      let res ← mkAppM ``HShiftLeft.hShiftLeft #[x, kExpr]
      let prf ← mkExpectedTypeHint (mkAppN (mkConst thm) args) (← mkEq e res)
      return some (.visit { expr := res, proof? := some prf })
    return none
  if let some step ← trySide a b true then
    return step
  if let some step ← trySide b a false then
    return step
  return .continue

/-- Simproc: normalize constant power-of-two, `1`, and `0` `BitVec` multiplications (`*`) to
    left shifts, identity, or zero in `bv_norm` with fast kernel proofs. -/
simproc_decl bvMulPow2Simproc (_ * _) := fun e => do
  unless e.isAppOfArity ``HMul.hMul 6 do return .continue
  let ty0 := (e.getArg! 0).cleanupAnnotations
  unless ty0.isAppOfArity ``BitVec 1 do return .continue
  reduceBvMulPow2 e (e.getArg! 4) (e.getArg! 5)

/-- Simproc: normalize raw `BitVec.mul` with power-of-two, `1`, or `0` constant operands. -/
simproc_decl bvMulPow2RawSimproc (BitVec.mul _ _) := fun e => do
  unless e.isAppOfArity ``BitVec.mul 3 do return .continue
  reduceBvMulPow2 e (e.getArg! 1) (e.getArg! 2)

/-- Match `BitVec.setWidth`, `BitVec.zeroExtend`, or `BitVec.truncate`, returning
    `(tag, wExpr, vExpr, x)` where `tag = 0` (`setWidth`), `1` (`zeroExtend`), `2` (`truncate`). -/
private def matchWidthCast? (e : Expr) : Option (Nat × Expr × Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``BitVec.setWidth 3 then
    some (0, c.getArg! 0, c.getArg! 1, c.getArg! 2)
  else if c.isAppOfArity ``BitVec.zeroExtend 3 then
    some (1, c.getArg! 0, c.getArg! 1, c.getArg! 2)
  else if c.isAppOfArity ``BitVec.truncate 3 then
    some (2, c.getArg! 0, c.getArg! 1, c.getArg! 2)
  else
    none

/-- Build a proof `e = x.setWidth vExpr` for a width cast expression `e`. -/
private def mkWidthCastToSetWidthProof (tag : Nat) (wExpr vExpr x : Expr) : MetaM Expr :=
  match tag with
  | 0 => mkEqRefl (mkApp3 (mkConst ``BitVec.setWidth) wExpr vExpr x)
  | 1 => pure (mkAppN (mkConst ``BitVec.zeroExtend_eq_setWidth) #[wExpr, vExpr, x])
  | _ => pure (mkAppN (mkConst ``BitVec.truncate_eq_setWidth) #[wExpr, vExpr, x])

/-- Match `a >>> k` (`HShiftRight.hShiftRight` or `BitVec.ushiftRight`). -/
private def matchBvShiftRightLocal? (e : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HShiftRight.hShiftRight 6 then some (c.getArg! 4, c.getArg! 5)
  else if c.isAppOfArity ``BitVec.ushiftRight 3 then some (c.getArg! 1, c.getArg! 2)
  else none

/-- Parse a `BitVec 8` byte slice of `v : BitVec w` (`w ∈ {16, 32}`) at byte index `idx`
    (`off = 8 * idx`), returning `(w, v, idx, prf : e = v.extractLsb' (8 * idx) 8)`. -/
private def parseByteSlice8? (e : Expr) : MetaM (Option (Nat × Expr × Nat × Expr)) := do
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``BitVec.extractLsb' 4 then
    let wExpr := c.getArg! 0
    let offExpr := c.getArg! 1
    let lenExpr := c.getArg! 2
    let v := c.getArg! 3
    let some len ← getNatValue? lenExpr | return none
    unless len == 8 do return none
    let some w ← getNatValue? wExpr | return none
    unless w == 16 || w == 32 do return none
    let some off ← getNatValue? offExpr | return none
    unless off % 8 == 0 && off < w do return none
    let rhs := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit w) (mkNatLit off) (mkNatLit 8) v
    let prf ←
      if c == rhs then mkEqRefl rhs
      else
        unless ← withReducible (isDefEq c rhs) do return none
        mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq c rhs)
    return some (w, v, off / 8, prf)
  if let some (tag, wExpr, lenExpr, inner) := matchWidthCast? c then
    let some len ← getNatValue? lenExpr | return none
    unless len == 8 do return none
    let some w ← getNatValue? wExpr | return none
    unless w == 16 || w == 32 do return none
    let wLit := mkNatLit w
    let lenLit := mkNatLit 8
    let hCast ← mkWidthCastToSetWidthProof tag wExpr lenExpr inner
    if let some (v, offExpr) := matchBvShiftRightLocal? inner then
      let some off ← getNatValue? offExpr | return none
      unless off % 8 == 0 && off < w do return none
      let offLit := mkNatLit off
      let hStep := mkAppN (mkConst ``bv_setWidth_ushiftRight_eq_extractLsb') #[wExpr, lenExpr, v, offExpr]
      let h0 ← mkEqTrans hCast hStep
      let rhs := mkApp4 (mkConst ``BitVec.extractLsb') wLit offLit lenLit v
      let prf ← mkExpectedTypeHint h0 (← mkEq c rhs)
      return some (w, v, off / 8, prf)
    else
      let hStep := mkAppN (mkConst ``bv_setWidth_eq_extractLsb'_zero) #[wExpr, lenExpr, inner]
      let h0 ← mkEqTrans hCast hStep
      let rhs := mkApp4 (mkConst ``BitVec.extractLsb') wLit (mkNatLit 0) lenLit inner
      let prf ← mkExpectedTypeHint h0 (← mkEq c rhs)
      return some (w, inner, 0, prf)
  return none

/-- Canonical shifted byte slice term `(v.extractLsb' (8 * idx) 8).setWidth w [<<< (8 * idx)]`. -/
private def canonByteTerm (w : Nat) (v : Expr) (idx : Nat) : MetaM Expr := do
  let wLit := mkNatLit w
  let offLit := mkNatLit (8 * idx)
  let slice := mkApp4 (mkConst ``BitVec.extractLsb') wLit offLit (mkNatLit 8) v
  let ext := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit 8) wLit slice
  if idx == 0 then
    return ext
  else
    mkAppM ``HShiftLeft.hShiftLeft #[ext, offLit]

/-- Parse a shifted extended byte leaf of width `w ∈ {16, 32}`, returning
    `(w, v, byteIdx, canonTerm, prf : e = canonTerm)`. -/
private def parseShiftedByteLeaf? (e : Expr) : MetaM (Option (Nat × Expr × Nat × Expr × Expr)) := do
  let c := e.cleanupAnnotations
  if let some (inner, shExpr) := matchBvShiftLeft? c then
    let some sh ← getNatValue? shExpr | return none
    unless sh % 8 == 0 && sh < 32 do return none
    let some (tag, bwExpr, outWExpr, byteExpr) := matchWidthCast? inner | return none
    let some bw ← getNatValue? bwExpr | return none
    unless bw == 8 do return none
    let some outW ← getNatValue? outWExpr | return none
    unless outW == 16 || outW == 32 do return none
    unless sh < outW do return none
    let some (vw, v, idx, hByte) ← parseByteSlice8? byteExpr | return none
    unless vw == outW && sh == 8 * idx do return none
    let hCast ← mkWidthCastToSetWidthProof tag bwExpr outWExpr byteExpr
    let shLit := mkNatLit sh
    let canon ← canonByteTerm outW v idx
    let slice := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit outW) shLit (mkNatLit 8) v
    let hShiftCast ← mkCongrArg (← mkLambdaFVars #[] (← withLocalDeclD `x (mkApp (mkConst ``BitVec) outWExpr) fun x => do
      mkLambdaFVars #[x] (← mkAppM ``HShiftLeft.hShiftLeft #[x, shExpr]))) hCast
    let hStep :=
      if idx == 0 then
        mkAppN (mkConst ``bv_setWidth_shiftLeft_zero_congr)
          #[mkNatLit 8, mkNatLit outW, byteExpr, slice, hByte]
      else
        mkAppN (mkConst ``bv_setWidth_shiftLeft_congr)
          #[mkNatLit 8, mkNatLit outW, shLit, byteExpr, slice, hByte]
    let prf ← mkExpectedTypeHint (← mkEqTrans hShiftCast hStep) (← mkEq c canon)
    return some (outW, v, idx, canon, prf)
  if let some (tag, bwExpr, outWExpr, byteExpr) := matchWidthCast? c then
    let some bw ← getNatValue? bwExpr | return none
    unless bw == 8 do return none
    let some outW ← getNatValue? outWExpr | return none
    unless outW == 16 || outW == 32 do return none
    let some (vw, v, idx, hByte) ← parseByteSlice8? byteExpr | return none
    unless vw == outW && idx == 0 do return none
    let hCast ← mkWidthCastToSetWidthProof tag bwExpr outWExpr byteExpr
    let canon ← canonByteTerm outW v 0
    let slice := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit outW) (mkNatLit 0) (mkNatLit 8) v
    let hStep := mkAppN (mkConst ``bv_setWidth_congr)
      #[mkNatLit 8, mkNatLit outW, byteExpr, slice, hByte]
    let prf ← mkExpectedTypeHint (← mkEqTrans hCast hStep) (← mkEq c canon)
    return some (outW, v, 0, canon, prf)
  return none

private inductive ByteOrTree
  | leaf (idx : Nat) (canon : Expr)
  | node (l r : ByteOrTree) (expr : Expr)

private def ByteOrTree.getExpr : ByteOrTree → Expr
  | .leaf _ c => c
  | .node _ _ e => e

private def mkBvOrExpr (a b : Expr) : MetaM Expr :=
  mkAppM ``HOr.hOr #[a, b]

private def mkBvBinOpExpr (isAdd : Bool) (a b : Expr) : MetaM Expr :=
  if isAdd then mkAppM ``HAdd.hAdd #[a, b] else mkAppM ``HOr.hOr #[a, b]

private def matchBvBinOp? (isAdd : Bool) (e : Expr) : Option (Expr × Expr) :=
  if isAdd then matchBvAdd? e else matchBvOr? e

/-- Canonical shifted byte expression `b.setWidth w [<<< (8 * idx)]` for any `b : BitVec 8`. -/
private def canonPackedByteTerm (w : Nat) (b : Expr) (idx : Nat) : MetaM Expr := do
  let wLit := mkNatLit w
  let ext := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit 8) wLit b
  if idx == 0 then
    return ext
  else
    mkAppM ``HShiftLeft.hShiftLeft #[ext, mkNatLit (8 * idx)]

/-- Parse an arbitrary shifted extended byte leaf `b.setWidth w [<<< (8 * idx)]` (or `zeroExtend`)
    where `b : BitVec 8` and `w ∈ {16, 32, 64}`, returning `(w, idx, b, canonTerm, prf : e = canonTerm)`. -/
private def parsePackedByteLeaf? (e : Expr) : MetaM (Option (Nat × Nat × Expr × Expr × Expr)) := do
  let c := e.cleanupAnnotations
  if let some (inner, shExpr) := matchBvShiftLeft? c then
    let some sh ← getNatValue? shExpr | return none
    unless sh % 8 == 0 && sh < 64 do return none
    let some (tag, bwExpr, outWExpr, byteExpr) := matchWidthCast? inner | return none
    let some bw ← getNatValue? bwExpr | return none
    unless bw == 8 do return none
    let some outW ← getNatValue? outWExpr | return none
    unless outW == 16 || outW == 32 || outW == 64 do return none
    unless sh < outW do return none
    let idx := sh / 8
    let hCast ← mkWidthCastToSetWidthProof tag bwExpr outWExpr byteExpr
    let canon ← canonPackedByteTerm outW byteExpr idx
    let hShiftCast ← mkCongrArg (← withLocalDeclD `x (mkApp (mkConst ``BitVec) outWExpr) fun x => do
      mkLambdaFVars #[x] (← mkAppM ``HShiftLeft.hShiftLeft #[x, shExpr])) hCast
    let prf ←
      if idx == 0 then
        let hZero := mkAppN (mkConst ``bv_setWidth_shiftLeft_zero_congr)
          #[mkNatLit 8, mkNatLit outW, byteExpr, byteExpr, ← mkEqRefl byteExpr]
        mkExpectedTypeHint (← mkEqTrans hShiftCast hZero) (← mkEq c canon)
      else
        mkExpectedTypeHint hShiftCast (← mkEq c canon)
    return some (outW, idx, byteExpr, canon, prf)
  if let some (tag, bwExpr, outWExpr, byteExpr) := matchWidthCast? c then
    let some bw ← getNatValue? bwExpr | return none
    unless bw == 8 do return none
    let some outW ← getNatValue? outWExpr | return none
    unless outW == 16 || outW == 32 || outW == 64 do return none
    let hCast ← mkWidthCastToSetWidthProof tag bwExpr outWExpr byteExpr
    let canon ← canonPackedByteTerm outW byteExpr 0
    let prf ← mkExpectedTypeHint hCast (← mkEq c canon)
    return some (outW, 0, byteExpr, canon, prf)
  return none

private inductive PackedByteTree
  | leaf (idx : Nat) (byteExpr : Expr) (canon : Expr)
  | node (l r : PackedByteTree) (expr : Expr)

private def PackedByteTree.getExpr : PackedByteTree → Expr
  | .leaf _ _ c => c
  | .node _ _ e => e

/-- Parse a `+` or `|||` tree of shifted `BitVec 8` leaves of uniform width `w ∈ {16, 32, 64}`. -/
private partial def parsePackedByteTree? (isAdd : Bool) (e : Expr) (budget : Nat) :
    MetaM (Option (Nat × Array (Nat × Expr) × PackedByteTree × Expr)) := do
  if budget == 0 then return none
  if let some (l, r) := matchBvBinOp? isAdd e then
    let some (wl, lanesL, tl, hL) ← parsePackedByteTree? isAdd l (budget - 1) | return none
    if lanesL.size ≥ wl / 8 then return none
    let some (wr, lanesR, tr, hR) ← parsePackedByteTree? isAdd r (budget - 1) | return none
    unless wl == wr && lanesL.size + lanesR.size ≤ wl / 8 do return none
    let normE ← mkBvBinOpExpr isAdd tl.getExpr tr.getExpr
    let congrNm := if isAdd then ``bv_add_congr else ``bv_or_congr
    let h := mkAppN (mkConst congrNm) #[mkNatLit wl, l, tl.getExpr, r, tr.getExpr, hL, hR]
    let h ← mkExpectedTypeHint h (← mkEq e normE)
    return some (wl, lanesL ++ lanesR, .node tl tr normE, h)
  else
    let some (w, idx, byteExpr, canon, prf) ← parsePackedByteLeaf? e | return none
    return some (w, #[(idx, byteExpr)], .leaf idx byteExpr canon, prf)

private partial def appendPackedByteLeft (isAdd : Bool) (wExpr lhsExpr : Expr)
    (lhsLeaves : Array (Nat × Expr × Expr)) (rhs : PackedByteTree) :
    MetaM (Expr × Array (Nat × Expr × Expr) × Expr) := do
  let congrNm := if isAdd then ``bv_add_congr else ``bv_or_congr
  let assocNm := if isAdd then ``bv_add_assoc_left else ``bv_or_assoc_left
  match rhs with
  | .leaf idx b c =>
    let res ← mkBvBinOpExpr isAdd lhsExpr c
    return (res, lhsLeaves.push (idx, b, c), ← mkEqRefl res)
  | .node rl rr _ =>
    let rlE := rl.getExpr
    let rrE := rr.getExpr
    let hAssoc := mkAppN (mkConst assocNm) #[wExpr, lhsExpr, rlE, rrE]
    let (midE, midLeaves, hMid) ← appendPackedByteLeft isAdd wExpr lhsExpr lhsLeaves rl
    let lhsRl ← mkBvBinOpExpr isAdd lhsExpr rlE
    let hLift := mkAppN (mkConst congrNm) #[wExpr, lhsRl, midE, rrE, rrE, hMid, ← mkEqRefl rrE]
    let (finE, finLeaves, hFin) ← appendPackedByteLeft isAdd wExpr midE midLeaves rr
    let prf ← mkEqTrans hAssoc (← mkEqTrans hLift hFin)
    return (finE, finLeaves, prf)

private partial def flattenPackedByteLeft (isAdd : Bool) (wExpr : Expr) (t : PackedByteTree) :
    MetaM (Expr × Array (Nat × Expr × Expr) × Expr) := do
  let congrNm := if isAdd then ``bv_add_congr else ``bv_or_congr
  match t with
  | .leaf idx b c => return (c, #[(idx, b, c)], ← mkEqRefl c)
  | .node l r _ =>
    let (lE, lLeaves, hL) ← flattenPackedByteLeft isAdd wExpr l
    let rE := r.getExpr
    let hLift := mkAppN (mkConst congrNm) #[wExpr, l.getExpr, lE, rE, rE, hL, ← mkEqRefl rE]
    let (finE, finLeaves, hApp) ← appendPackedByteLeft isAdd wExpr lE lLeaves r
    return (finE, finLeaves, ← mkEqTrans hLift hApp)

private def mkLeftBinOpChain (isAdd : Bool) (leaves : Array (Nat × Expr × Expr)) : MetaM Expr := do
  let mut acc := leaves[0]!.2.2
  for i in [1:leaves.size] do
    acc ← mkBvBinOpExpr isAdd acc leaves[i]!.2.2
  return acc

private def swapLeftBinOpAdjacent (isAdd : Bool) (wExpr : Expr)
    (leaves : Array (Nat × Expr × Expr)) (j : Nat) :
    MetaM (Array (Nat × Expr × Expr) × Expr) := do
  let a := leaves[j]!
  let b := leaves[j + 1]!
  let commNm := if isAdd then ``BitVec.add_comm else ``BitVec.or_comm
  let swapNm := if isAdd then ``bv_add_swap_right else ``bv_or_swap_right
  let congrNm := if isAdd then ``bv_add_congr else ``bv_or_congr
  let mut h ←
    if j == 0 then
      pure (mkAppN (mkConst commNm) #[wExpr, a.2.2, b.2.2])
    else
      let pref ← mkLeftBinOpChain isAdd (leaves.extract 0 j)
      pure (mkAppN (mkConst swapNm) #[wExpr, pref, a.2.2, b.2.2])
  let mut lhsCur ←
    if j == 0 then mkBvBinOpExpr isAdd a.2.2 b.2.2
    else
      let pref ← mkLeftBinOpChain isAdd (leaves.extract 0 j)
      mkBvBinOpExpr isAdd (← mkBvBinOpExpr isAdd pref a.2.2) b.2.2
  let mut rhsCur ←
    if j == 0 then mkBvBinOpExpr isAdd b.2.2 a.2.2
    else
      let pref ← mkLeftBinOpChain isAdd (leaves.extract 0 j)
      mkBvBinOpExpr isAdd (← mkBvBinOpExpr isAdd pref b.2.2) a.2.2
  for k in [j + 2 : leaves.size] do
    let leafK := leaves[k]!.2.2
    h := mkAppN (mkConst congrNm) #[wExpr, lhsCur, rhsCur, leafK, leafK, h, ← mkEqRefl leafK]
    lhsCur ← mkBvBinOpExpr isAdd lhsCur leafK
    rhsCur ← mkBvBinOpExpr isAdd rhsCur leafK
  let swapped := (leaves.set! j b).set! (j + 1) a
  return (swapped, h)

/-- Canonicalize a `+` or `|||` byte-packing tree `packed : BitVec w` (`w ∈ {16, 32, 64}`) with
    distinct byte lanes into the full sorted left-associated `w / 8`-lane form (padding absent
    lanes with `0#8`), returning `(isAdd, bytes, prf : packed = canonFull)`. -/
private def canonicalizePackedByteWord? (w : Nat) (packed : Expr) :
    MetaM (Option (Bool × Array Expr × Expr)) := do
  let isAdd ←
    if (matchBvAdd? packed).isSome then pure true
    else if (matchBvOr? packed).isSome then pure false
    else return none
  let numLanes := w / 8
  let some (pw, lanes, tree, hNorm) ← parsePackedByteTree? isAdd packed (2 * numLanes) | return none
  unless pw == w && lanes.size ≥ 2 do return none
  let mut seen : Array Bool := Array.replicate numLanes false
  for (idx, _) in lanes do
    if idx ≥ numLanes || seen[idx]! then return none
    seen := seen.set! idx true
  let wExpr := mkNatLit w
  let (flatE0, leaves0, hFlat) ← flattenPackedByteLeft isAdd wExpr tree
  -- Pad any missing byte lanes with `0#8` so the canonical form always has all `numLanes` lanes.
  let mut curE := flatE0
  let mut leaves := leaves0
  let mut hPad ← mkEqRefl flatE0
  let zeroByte := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0)
  for idx in [:numLanes] do
    if !seen[idx]! then
      let cTerm ← canonPackedByteTerm w zeroByte idx
      let hStep :=
        if idx == 0 then
          let nm := if isAdd then ``bv_add_zero_byte_lane0 else ``bv_or_zero_byte_lane0
          mkAppN (mkConst nm) #[wExpr, curE]
        else
          let nm := if isAdd then ``bv_add_zero_byte_lane else ``bv_or_zero_byte_lane
          mkAppN (mkConst nm) #[wExpr, curE, mkNatLit (8 * idx)]
      curE ← mkBvBinOpExpr isAdd curE cTerm
      leaves := leaves.push (idx, zeroByte, cTerm)
      hPad ← mkEqTrans hPad hStep
  let mut hSort ← mkEqRefl curE
  for _ in [:numLanes] do
    for j in [:numLanes - 1] do
      if leaves[j]!.1 > leaves[j + 1]!.1 then
        let (leaves', hSwap) ← swapLeftBinOpAdjacent isAdd wExpr leaves j
        leaves := leaves'
        hSort ← mkEqTrans hSort hSwap
  let bytes := leaves.map (·.2.1)
  let prf ← mkEqTrans hNorm (← mkEqTrans hFlat (← mkEqTrans hPad hSort))
  return some (isAdd, bytes, prf)

private def extractPackThmName? (isAdd : Bool) (w lane : Nat) : Option Name :=
  match isAdd, w, lane with
  | false, 16, 0 => some ``bv_extract_pack2_or_0
  | false, 16, 1 => some ``bv_extract_pack2_or_1
  | true,  16, 0 => some ``bv_extract_pack2_add_0
  | true,  16, 1 => some ``bv_extract_pack2_add_1
  | false, 32, 0 => some ``bv_extract_pack4_or_0
  | false, 32, 1 => some ``bv_extract_pack4_or_1
  | false, 32, 2 => some ``bv_extract_pack4_or_2
  | false, 32, 3 => some ``bv_extract_pack4_or_3
  | true,  32, 0 => some ``bv_extract_pack4_add_0
  | true,  32, 1 => some ``bv_extract_pack4_add_1
  | true,  32, 2 => some ``bv_extract_pack4_add_2
  | true,  32, 3 => some ``bv_extract_pack4_add_3
  | false, 64, 0 => some ``bv_extract_pack8_or_0
  | false, 64, 1 => some ``bv_extract_pack8_or_1
  | false, 64, 2 => some ``bv_extract_pack8_or_2
  | false, 64, 3 => some ``bv_extract_pack8_or_3
  | false, 64, 4 => some ``bv_extract_pack8_or_4
  | false, 64, 5 => some ``bv_extract_pack8_or_5
  | false, 64, 6 => some ``bv_extract_pack8_or_6
  | false, 64, 7 => some ``bv_extract_pack8_or_7
  | true,  64, 0 => some ``bv_extract_pack8_add_0
  | true,  64, 1 => some ``bv_extract_pack8_add_1
  | true,  64, 2 => some ``bv_extract_pack8_add_2
  | true,  64, 3 => some ``bv_extract_pack8_add_3
  | true,  64, 4 => some ``bv_extract_pack8_add_4
  | true,  64, 5 => some ``bv_extract_pack8_add_5
  | true,  64, 6 => some ``bv_extract_pack8_add_6
  | true,  64, 7 => some ``bv_extract_pack8_add_7
  | _, _, _ => none

/-- Core byte extraction from a packed `+` or `|||` word `packed : BitVec w` (`w ∈ {16, 32, 64}`)
    at byte offset `off = 8 * lane`, proving `packed.extractLsb' off 8 = bytes[lane]`. -/
private def reduceExtractPackedByteCore (w off : Nat) (packed : Expr) :
    MetaM (Option (Expr × Expr)) := do
  unless (w == 16 || w == 32 || w == 64) && off % 8 == 0 && off < w do return none
  let some (isAdd, bytes, hPack) ← canonicalizePackedByteWord? w packed | return none
  let lane := off / 8
  let some thmNm := extractPackThmName? isAdd w lane | return none
  let wLit := mkNatLit w
  let offLit := mkNatLit off
  let lenLit := mkNatLit 8
  let canonPack := (← inferType hPack).getArg! 2
  let hCongr := mkAppN (mkConst ``bv_extractLsb'_congr) #[wLit, offLit, lenLit, packed, canonPack, hPack]
  let hExt := mkAppN (mkConst thmNm) bytes
  let resByte := bytes[lane]!
  let lhs := mkApp4 (mkConst ``BitVec.extractLsb') wLit offLit lenLit packed
  let prf ← mkExpectedTypeHint (← mkEqTrans hCongr hExt) (← mkEq lhs resByte)
  return some (resByte, prf)

/-- Parse an OR-tree of up to 4 shifted byte leaves from a single `v : BitVec w` (`w ∈ {16, 32}`),
    building `(tree, normProof : e = tree.getExpr)` and recording the shared `(w, v)` and leaf indices. -/
private partial def parseByteOrTree? (e : Expr) (budget : Nat) :
    MetaM (Option (Nat × Expr × Array Nat × ByteOrTree × Expr)) := do
  if budget == 0 then return none
  if let some (l, r) := matchBvOr? e then
    let some (wl, vl, idxsL, tl, hL) ← parseByteOrTree? l (budget - 1) | return none
    if idxsL.size ≥ 4 then return none
    let some (wr, vr, idxsR, tr, hR) ← parseByteOrTree? r (budget - 1) | return none
    unless wl == wr && vl == vr && idxsL.size + idxsR.size ≤ 4 do return none
    let normE ← mkBvOrExpr tl.getExpr tr.getExpr
    let h := mkAppN (mkConst ``bv_or_congr) #[mkNatLit wl, l, tl.getExpr, r, tr.getExpr, hL, hR]
    let h ← mkExpectedTypeHint h (← mkEq e normE)
    return some (wl, vl, idxsL ++ idxsR, .node tl tr normE, h)
  else
    let some (w, v, idx, canon, prf) ← parseShiftedByteLeaf? e | return none
    return some (w, v, #[idx], .leaf idx canon, prf)

/-- Append `rhs` onto a left-associated `|||` chain `lhsExpr`, returning
    `(newExpr, newLeaves, prf : lhsExpr ||| rhs.getExpr = newExpr)`. -/
private partial def appendByteOrLeft (wExpr lhsExpr : Expr) (lhsLeaves : Array (Nat × Expr))
    (rhs : ByteOrTree) : MetaM (Expr × Array (Nat × Expr) × Expr) := do
  match rhs with
  | .leaf idx c =>
    let res ← mkBvOrExpr lhsExpr c
    return (res, lhsLeaves.push (idx, c), ← mkEqRefl res)
  | .node rl rr _ =>
    let rlE := rl.getExpr
    let rrE := rr.getExpr
    let hAssoc := mkAppN (mkConst ``bv_or_assoc_left) #[wExpr, lhsExpr, rlE, rrE]
    let (midE, midLeaves, hMid) ← appendByteOrLeft wExpr lhsExpr lhsLeaves rl
    let lhsRl ← mkBvOrExpr lhsExpr rlE
    let hLift := mkAppN (mkConst ``bv_or_congr) #[wExpr, lhsRl, midE, rrE, rrE, hMid, ← mkEqRefl rrE]
    let (finE, finLeaves, hFin) ← appendByteOrLeft wExpr midE midLeaves rr
    let prf ← mkEqTrans hAssoc (← mkEqTrans hLift hFin)
    return (finE, finLeaves, prf)

/-- Flatten a `ByteOrTree` into a left-associated `|||` chain. -/
private partial def flattenByteOrLeft (wExpr : Expr) (t : ByteOrTree) :
    MetaM (Expr × Array (Nat × Expr) × Expr) := do
  match t with
  | .leaf idx c => return (c, #[(idx, c)], ← mkEqRefl c)
  | .node l r _ =>
    let (lE, lLeaves, hL) ← flattenByteOrLeft wExpr l
    let rE := r.getExpr
    let hLift := mkAppN (mkConst ``bv_or_congr) #[wExpr, l.getExpr, lE, rE, rE, hL, ← mkEqRefl rE]
    let (finE, finLeaves, hApp) ← appendByteOrLeft wExpr lE lLeaves r
    return (finE, finLeaves, ← mkEqTrans hLift hApp)

/-- Build the left-associated `|||` expression for a non-empty array of terms. -/
private def mkLeftOrChain (leaves : Array (Nat × Expr)) : MetaM Expr := do
  let mut acc := leaves[0]!.2
  for i in [1:leaves.size] do
    acc ← mkBvOrExpr acc leaves[i]!.2
  return acc

/-- Swap adjacent positions `j` and `j + 1` in a left-associated `|||` chain. -/
private def swapLeftOrAdjacent (wExpr : Expr) (leaves : Array (Nat × Expr)) (j : Nat) :
    MetaM (Array (Nat × Expr) × Expr) := do
  let a := leaves[j]!
  let b := leaves[j + 1]!
  let mut h ←
    if j == 0 then
      pure (mkAppN (mkConst ``BitVec.or_comm) #[wExpr, a.2, b.2])
    else
      let pref ← mkLeftOrChain (leaves.extract 0 j)
      pure (mkAppN (mkConst ``bv_or_swap_right) #[wExpr, pref, a.2, b.2])
  let mut lhsCur ←
    if j == 0 then mkBvOrExpr a.2 b.2
    else
      let pref ← mkLeftOrChain (leaves.extract 0 j)
      mkBvOrExpr (← mkBvOrExpr pref a.2) b.2
  let mut rhsCur ←
    if j == 0 then mkBvOrExpr b.2 a.2
    else
      let pref ← mkLeftOrChain (leaves.extract 0 j)
      mkBvOrExpr (← mkBvOrExpr pref b.2) a.2
  for k in [j + 2 : leaves.size] do
    let leafK := leaves[k]!.2
    h := mkAppN (mkConst ``bv_or_congr) #[wExpr, lhsCur, rhsCur, leafK, leafK, h, ← mkEqRefl leafK]
    lhsCur ← mkBvOrExpr lhsCur leafK
    rhsCur ← mkBvOrExpr rhsCur leafK
  let swapped := (leaves.set! j b).set! (j + 1) a
  return (swapped, h)

/-- Simproc: collapse 2-byte (`BitVec 16`) and 4-byte (`BitVec 32`) little-endian shift-OR byte
    reassembly trees (arbitrary associativity and byte order, `extractLsb'` or `truncate`/`setWidth`
    of `v >>> k`) directly to `v` in Tier 1 `bv_norm`. -/
simproc_decl bvByteReassembleOrSimproc (_ ||| _) := fun e => do
  unless (matchBvOr? e).isSome do return .continue
  let some (w, v, idxs, tree, hNorm) ← parseByteOrTree? e 8 | return .continue
  let expected := w / 8
  unless idxs.size == expected do return .continue
  let mut seen : Array Bool := Array.replicate expected false
  for idx in idxs do
    if idx ≥ expected || seen[idx]! then return .continue
    seen := seen.set! idx true
  let wExpr := mkNatLit w
  let (flatE, leaves0, hFlat) ← flattenByteOrLeft wExpr tree
  let mut leaves := leaves0
  let mut hSort ← mkEqRefl flatE
  for _ in [:expected] do
    for j in [:expected - 1] do
      if leaves[j]!.1 > leaves[j + 1]!.1 then
        let (leaves', hSwap) ← swapLeftOrAdjacent wExpr leaves j
        leaves := leaves'
        hSort ← mkEqTrans hSort hSwap
  let hReasm :=
    if w == 16 then mkApp (mkConst ``bv_reassemble_u16_le) v
    else mkApp (mkConst ``bv_reassemble_u32_le) v
  let prf ← mkEqTrans hNorm (← mkEqTrans hFlat (← mkEqTrans hSort hReasm))
  let prf ← mkExpectedTypeHint prf (← mkEq e v)
  return .visit { expr := v, proof? := some prf }

/-- Parse an ADD-tree of up to 4 shifted byte slices of a single `v : BitVec w` (`w ∈ {16, 32}`). -/
private partial def parseByteAddReassembleTree? (cur : Expr) (budget : Nat) :
    MetaM (Option (Nat × Expr × Array Nat × PackedByteTree × Expr)) := do
  if budget == 0 then return none
  if let some (l, r) := matchBvAdd? cur then
    let some (wl, vl, idxsL, tl, hL) ← parseByteAddReassembleTree? l (budget - 1) | return none
    if idxsL.size ≥ 4 then return none
    let some (wr, vr, idxsR, tr, hR) ← parseByteAddReassembleTree? r (budget - 1) | return none
    unless wl == wr && vl == vr && idxsL.size + idxsR.size ≤ 4 do return none
    let normE ← mkBvBinOpExpr true tl.getExpr tr.getExpr
    let h := mkAppN (mkConst ``bv_add_congr) #[mkNatLit wl, l, tl.getExpr, r, tr.getExpr, hL, hR]
    let h ← mkExpectedTypeHint h (← mkEq cur normE)
    return some (wl, vl, idxsL ++ idxsR, .node tl tr normE, h)
  else
    let some (w, v, idx, canon, prf) ← parseShiftedByteLeaf? cur | return none
    return some (w, v, #[idx], .leaf idx v canon, prf)

/-- Simproc: collapse 2-byte (`BitVec 16`) and 4-byte (`BitVec 32`) BE/LE shift-ADD (`+`) byte
    reassembly trees (arbitrary associativity and byte order, `extractLsb'` or `truncate`/`setWidth`
    of `v >>> k`) directly to `v` in Tier 1 `bv_norm`. -/
simproc_decl bvByteReassembleAddSimproc (_ + _) := fun e => do
  unless (matchBvAdd? e).isSome do return .continue
  let some (w, v, idxs, tree, hNorm) ← parseByteAddReassembleTree? e 8 | return .continue
  let expected := w / 8
  unless idxs.size == expected do return .continue
  let mut seen : Array Bool := Array.replicate expected false
  for idx in idxs do
    if idx ≥ expected || seen[idx]! then return .continue
    seen := seen.set! idx true
  let wExpr := mkNatLit w
  let (flatE, leaves0, hFlat) ← flattenPackedByteLeft true wExpr tree
  let mut leaves := leaves0
  let mut hSort ← mkEqRefl flatE
  for _ in [:expected] do
    for j in [:expected - 1] do
      if leaves[j]!.1 > leaves[j + 1]!.1 then
        let (leaves', hSwap) ← swapLeftBinOpAdjacent true wExpr leaves j
        leaves := leaves'
        hSort ← mkEqTrans hSort hSwap
  let hReasm :=
    if w == 16 then mkApp (mkConst ``bv_reassemble_u16_le_add) v
    else mkApp (mkConst ``bv_reassemble_u32_le_add) v
  let prf ← mkEqTrans hNorm (← mkEqTrans hFlat (← mkEqTrans hSort hReasm))
  let prf ← mkExpectedTypeHint prf (← mkEq e v)
  return .visit { expr := v, proof? := some prf }

/-- Simproc: extract a single byte `b_k` from a 2-, 4-, or 8-byte BE/LE shift-ADD (`+`) or
    shift-OR (`|||`) packed word via `packed.extractLsb' (8 * k) 8` in Tier 1 `bv_norm`. -/
simproc_decl bvExtractLsbPackedByteSimproc (BitVec.extractLsb' _ _ _) := fun e => do
  unless e.isAppOfArity ``BitVec.extractLsb' 4 do return .continue
  let some w ← getNatValue? (e.getArg! 0) | return .continue
  let some off ← getNatValue? (e.getArg! 1) | return .continue
  let some len ← getNatValue? (e.getArg! 2) | return .continue
  unless len == 8 do return .continue
  let packed := e.getArg! 3
  let some (resByte, prf0) ← reduceExtractPackedByteCore w off packed | return .continue
  let prf ← mkExpectedTypeHint prf0 (← mkEq e resByte)
  return .visit { expr := resByte, proof? := some prf }

/-- Simproc: extract a single byte `b_k` from a 2-, 4-, or 8-byte BE/LE shift-ADD (`+`) or
    shift-OR (`|||`) packed word via `(packed >>> (8 * k)).setWidth 8` or `packed.setWidth 8`
    (after `truncate`/`zeroExtend` → `setWidth` normalization) in Tier 1 `bv_norm`. -/
simproc_decl bvSetWidthPackedByteSimproc (BitVec.setWidth _ _) := fun e => do
  unless e.isAppOfArity ``BitVec.setWidth 3 do return .continue
  let wExpr := e.getArg! 0
  let vExpr := e.getArg! 1
  let inner := e.getArg! 2
  let some w ← getNatValue? wExpr | return .continue
  let some v ← getNatValue? vExpr | return .continue
  unless v == 8 && (w == 16 || w == 32 || w == 64) do return .continue
  if let some (packed, offExpr) := matchBvShiftRightLocal? inner then
    let some off ← getNatValue? offExpr | return .continue
    let some (resByte, hExt) ← reduceExtractPackedByteCore w off packed | return .continue
    let hToExt := mkAppN (mkConst ``bv_setWidth_ushiftRight_eq_extractLsb') #[wExpr, vExpr, packed, offExpr]
    let prf ← mkExpectedTypeHint (← mkEqTrans hToExt hExt) (← mkEq e resByte)
    return .visit { expr := resByte, proof? := some prf }
  else
    let some (resByte, hExt) ← reduceExtractPackedByteCore w 0 inner | return .continue
    let hToExt := mkAppN (mkConst ``bv_setWidth_eq_extractLsb'_zero) #[wExpr, vExpr, inner]
    let prf ← mkExpectedTypeHint (← mkEqTrans hToExt hExt) (← mkEq e resByte)
    return .visit { expr := resByte, proof? := some prf }

/-- Match `a ++ b` (`HAppend.hAppend` or `BitVec.append`). -/
private def matchBvAppend? (e : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HAppend.hAppend 6 then some (c.getArg! 4, c.getArg! 5)
  else if c.isAppOfArity ``BitVec.append 4 then some (c.getArg! 2, c.getArg! 3)
  else none

/-- Simproc: collapse 4-byte (`BitVec 32`) little-endian `++` byte reassembly chains
    (`((b3 ++ b2) ++ b1) ++ b0`, right-associated, or balanced) directly to `v` in Tier 1 `bv_norm`. -/
simproc_decl bvByteReassembleAppendSimproc (_ ++ _) := fun e => do
  let some (l, r) := matchBvAppend? e | return .continue
  let checkFour (b3 b2 b1 b0 : Expr) (thm : Name) : MetaM (Option Simp.Step) := do
    let some (32, v3, 3, h3) ← parseByteSlice8? b3 | return none
    let some (32, v2, 2, h2) ← parseByteSlice8? b2 | return none
    let some (32, v1, 1, h1) ← parseByteSlice8? b1 | return none
    let some (32, v0, 0, h0) ← parseByteSlice8? b0 | return none
    unless v3 == v2 && v2 == v1 && v1 == v0 do return none
    let prf := mkAppN (mkConst thm) #[v0, b3, b2, b1, b0, h3, h2, h1, h0]
    let prf ← mkExpectedTypeHint prf (← mkEq e v0)
    return some (.visit { expr := v0, proof? := some prf })
  -- Left-associated: `((b3 ++ b2) ++ b1) ++ b0`
  if let some (ll, b1) := matchBvAppend? l then
    if let some (b3, b2) := matchBvAppend? ll then
      if let some step ← checkFour b3 b2 b1 r ``bv_append_u32_le_of_eq then
        return step
  -- Right-associated: `b3 ++ (b2 ++ (b1 ++ b0))`
  if let some (b2, rr) := matchBvAppend? r then
    if let some (b1, b0) := matchBvAppend? rr then
      if let some step ← checkFour l b2 b1 b0 ``bv_append_u32_le_rassoc_of_eq then
        return step
  -- Balanced: `(b3 ++ b2) ++ (b1 ++ b0)`
  if let some (b3, b2) := matchBvAppend? l then
    if let some (b1, b0) := matchBvAppend? r then
      if let some step ← checkFour b3 b2 b1 b0 ``bv_append_u32_le_bal_of_eq then
        return step
  return .continue

attribute [bv_norm]
  bvSetWidthLitSimproc
  bvSetWidthToNatSimproc
  bvSetWidthSetWidthSimproc
  bvOfIntLitSimproc
  bvMulPow2Simproc
  bvMulPow2RawSimproc
  bvByteReassembleOrSimproc
  bvByteReassembleAddSimproc
  bvByteReassembleAppendSimproc
  bvExtractLsbPackedByteSimproc
  bvSetWidthPackedByteSimproc

/-- When `true`, `bv_solve` logs which tier closed the goal and its elapsed wall time. -/
register_option proofLib.bv.trace : Bool := {
  defValue := false
  descr := "Log which tier of `bv_solve` closed each goal and elapsed wall time in milliseconds."
}

/-- When `true`, `bv_solve` falls back to Tier 5 (`bv_kernel`, direct proof-term AIG + trimmed LRAT)
    if Tiers 0–4 do not close the goal. -/
register_option proofLib.bv.useKernelSat : Bool := {
  defValue := true
  descr := "Enable Tier 5 (`bv_kernel` direct proof-term AIG + trimmed LRAT) fallback in `bv_solve`."
}

/-- When `true`, `bv_solve` falls back to Tier 6 (`bv_smt`, custom proof-producing `QF_UFBVLIA`
    solver + zero-TCB Lean proof importer) if Tiers 0–5 do not close the goal. -/
register_option proofLib.bv.useSmt : Bool := {
  defValue := true
  descr := "Enable Tier 6 (`bv_smt` proof-producing BV+LIA+EUF SMT solver + zero-TCB Lean importer) fallback in `bv_solve`."
}

/-! ## 1. `bv_norm` Tactic -/

/-- Normalize `BitVec` width casts, AArch64 `AddWithCarry` flags, Hacker's Delight identities,
    widening multiplies, and concrete power-of-two masks across target and hypotheses. -/
def bvNormCore : TacticM Unit := do
  evalTactic (← `(tactic|
    try simp only [bv_norm] at *))
  if (← getGoals).isEmpty then return
  evalTactic (← `(tactic|
    try simp (discharger := with_reducible assumption) only [
      AtomSep.BV.toNat_and_two_pow_sub_one,
      AtomSep.BV.toNat_two_pow_sub_one_and,
      AtomSep.BV.bv_toNat_setWidth_of_le] at *))

elab "bv_norm" : tactic => bvNormCore

/-! ## 2. Power-of-Two & Product Bound Saturation for `bv_arith` -/

/-- Collect non-literal exponent expressions `e` appearing in `2 ^ e` inside `expr`. -/
private partial def collectPow2Exps (expr : Expr) : MetaM (Array Expr) := do
  let rec visit (cur : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    let mut out := acc
    if !cur.hasLooseBVars then
      if cur.isAppOfArity ``HPow.hPow 6 then
        let base := cur.getArg! 4
        let exp := cur.getArg! 5
        if (← getNatValue? base) == some 2 then
          if (← getNatValue? exp).isNone then
            if !out.any (· == exp) then
              out := out.push exp
    match cur with
    | .app f x =>
      out ← visit f out
      visit x out
    | .lam _ d b _ =>
      out ← visit d out
      visit b out
    | .forallE _ d b _ =>
      out ← visit d out
      visit b out
    | .letE _ t v b _ =>
      out ← visit t out
      out ← visit v out
      visit b out
    | .mdata _ inner => visit inner out
    | .proj _ _ inner => visit inner out
    | _ => return out
  visit expr #[]

/-- Collect non-literal product pairs `(a, b)` appearing in `a * b : Nat` inside `expr`. -/
private partial def collectNatMuls (expr : Expr) : MetaM (Array (Expr × Expr)) := do
  let rec visit (cur : Expr) (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
    let mut out := acc
    if !cur.hasLooseBVars then
      if cur.isAppOfArity ``HMul.hMul 6 then
        let a := cur.getArg! 4
        let b := cur.getArg! 5
        let ty ← whnf (← inferType cur)
        if ty.isConstOf ``Nat then
          if (← getNatValue? a).isNone && (← getNatValue? b).isNone then
            if !out.any (fun (a', b') => a == a' && b == b') then
              out := out.push (a, b)
    match cur with
    | .app f x =>
      out ← visit f out
      visit x out
    | .lam _ d b _ =>
      out ← visit d out
      visit b out
    | .forallE _ d b _ =>
      out ← visit d out
      visit b out
    | .letE _ t v b _ =>
      out ← visit t out
      out ← visit v out
      visit b out
    | .mdata _ inner => visit inner out
    | .proj _ _ inner => visit inner out
    | _ => return out
  visit expr #[]

/-- Scan local hypotheses for simple concrete `Nat` upper bounds `e ≤ c` or `e < c` (returning `c` or `c - 1`). -/
private def findConcreteUpperBound (lctx : LocalContext) (e : Expr) : MetaM (Option Nat) := do
  let mut best : Option Nat := none
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``LT.lt 4 then
      let lhs := ty.getArg! 2
      let rhs := ty.getArg! 3
      if lhs == e then
        if let some c ← getNatValue? rhs then
          if c > 0 then
            let ub := c - 1
            best := some (match best with | some b => min b ub | none => ub)
    else if ty.isAppOfArity ``LE.le 4 then
      let lhs := ty.getArg! 2
      let rhs := ty.getArg! 3
      if lhs == e then
        if let some c ← getNatValue? rhs then
          best := some (match best with | some b => min b c | none => c)
  return best

/-- If `e` is `2 ^ exp` (for non-literal `exp : Nat`), return `some exp`. -/
private def matchPow2? (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity ``HPow.hPow 6 then
    let base := e.getArg! 4
    let exp := e.getArg! 5
    if (← getNatValue? base) == some 2 then
      if (← getNatValue? exp).isNone then
        return some exp
  return none

/-- Scan local hypotheses for symbolic upper bounds `x < 2 ^ e` or `x ≤ 2 ^ e` where exponent `e`
    has a known concrete `2 ^ e ≤ ub` entry in `powBounds`. -/
private def findDerivedUpperBound (lctx : LocalContext) (x : Expr)
    (powBounds : Array (Expr × Nat)) : MetaM (Option Nat) := do
  if let some c ← findConcreteUpperBound lctx x then
    return some c
  -- Direct check if `x` itself is `2 ^ exp` with `exp` in `powBounds` (e.g. `2 ^ bitsIn`).
  if let some exp ← matchPow2? x then
    for (pe, pub) in powBounds do
      if pe == exp then
        return some pub
  let mut best : Option Nat := none
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity ``LT.lt 4 then
      let lhs := ty.getArg! 2
      let rhs := ty.getArg! 3
      if lhs == x then
        if let some exp ← matchPow2? rhs then
          for (pe, pub) in powBounds do
            if exp == pe && pub > 0 then
              let ub := pub - 1
              best := some (match best with | some b => min b ub | none => ub)
    else if ty.isAppOfArity ``LE.le 4 then
      let lhs := ty.getArg! 2
      let rhs := ty.getArg! 3
      if lhs == x then
        if let some exp ← matchPow2? rhs then
          for (pe, pub) in powBounds do
            if exp == pe then
              best := some (match best with | some b => min b pub | none => pub)
  return best

/-- Assert concrete `2 ^ e ≤ 2 ^ C` and `a * b ≤ A * B` bounds into the local context so
    linear solvers (`omega`) can discharge no-overflow `% 2^w` side conditions on symbolic shifts. -/
private def saturatePowAndMulBounds : TacticM Unit := do
  let mut mvar ← getMainGoal
  let mut powBounds : Array (Expr × Nat) := #[]
  -- Collect exponents across target and hypotheses.
  let exps ← mvar.withContext do
    let mut acc ← collectPow2Exps (← instantiateMVars (← mvar.getType))
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      for e in ← collectPow2Exps (← instantiateMVars ldecl.type) do
        if !acc.any (· == e) then acc := acc.push e
    return acc
  -- For each exponent `e` with a concrete upper bound `c ≤ 64`, assert `2 ^ e ≤ 2 ^ c`.
  for e in exps do
    let ub? ← mvar.withContext do findConcreteUpperBound (← getLCtx) e
    let some c := ub? | continue
    if c > 64 then continue
    let s ← saveState
    try
      let prf ← mvar.withContext do
        let twoExpr ← mkNumeral (mkConst ``Nat) 2
        let powE ← mkAppM ``HPow.hPow #[twoExpr, e]
        let valC := 1 <<< c
        let boundC ← mkNumeral (mkConst ``Nat) valC
        let leTy ← mkAppM ``LE.le #[powE, boundC]
        let cExpr ← mkNumeral (mkConst ``Nat) c
        let hLe ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[e, cExpr])
        let gs ← Tactic.run hLe.mvarId! (evalTactic (← `(tactic| omega)))
        unless gs.isEmpty do throwError "failed"
        let hLePrf ← instantiateMVars hLe
        let hPos ← mkKernelDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit 2])
        let hPow := mkAppN (mkConst ``Nat.pow_le_pow_right) #[mkNatLit 2, hPos, e, cExpr, hLePrf]
        mkExpectedTypeHint hPow leTy
      let (_, mvar') ← (← mvar.assert (← mkFreshBinderNameForTactic `hpow) (← mvar.withContext (inferType prf)) prf).intro1P
      mvar := mvar'
      powBounds := powBounds.push (e, 1 <<< c)
    catch _ =>
      restoreState s
  -- Collect symbolic `Nat` multiplications and derive `a * b ≤ A * B` when both factors are bounded.
  let muls ← mvar.withContext do
    let mut acc ← collectNatMuls (← instantiateMVars (← mvar.getType))
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      for p in ← collectNatMuls (← instantiateMVars ldecl.type) do
        if !acc.any (fun (a', b') => p.1 == a' && p.2 == b') then acc := acc.push p
    return acc
  for (a, b) in muls do
    let bounds? ← mvar.withContext do
      let lctx ← getLCtx
      let some ubA ← findDerivedUpperBound lctx a powBounds | return none
      let some ubB ← findDerivedUpperBound lctx b powBounds | return none
      return some (ubA, ubB)
    let some (ubA, ubB) := bounds? | continue
    let s ← saveState
    try
      let prf ← mvar.withContext do
        let ubAExpr ← mkNumeral (mkConst ``Nat) ubA
        let ubBExpr ← mkNumeral (mkConst ``Nat) ubB
        let leA ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[a, ubAExpr])
        let gsA ← Tactic.run leA.mvarId! (evalTactic (← `(tactic| omega)))
        unless gsA.isEmpty do throwError "failed"
        let leB ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[b, ubBExpr])
        let gsB ← Tactic.run leB.mvarId! (evalTactic (← `(tactic| omega)))
        unless gsB.isEmpty do throwError "failed"
        let prfA ← instantiateMVars leA
        let prfB ← instantiateMVars leB
        let prod ← mkAppM ``HMul.hMul #[a, b]
        let leTy ← mkAppM ``LE.le #[prod, ← mkNumeral (mkConst ``Nat) (ubA * ubB)]
        let hMul ← mkAppM ``Nat.mul_le_mul #[prfA, prfB]
        mkExpectedTypeHint hMul leTy
      let (_, mvar') ← (← mvar.assert (← mkFreshBinderNameForTactic `hmul) (← mvar.withContext (inferType prf)) prf).intro1P
      mvar := mvar'
    catch _ =>
      restoreState s
  replaceMainGoal [mvar]

/-! ## 3. Heartbeat Caps, Goal Predicates, & `bv_arith` Tactic -/

/-- Default tight heartbeat cap (in Lean `maxHeartbeats` units) for `grind` calls inside
    `bv_solve` Tiers 3b–4b so failing `grind` searches fall through promptly to `bv_kernel`. -/
private def bvSolveGrindMaxHB : Nat := 15000

/-- Heartbeat cap for `grind` on goals containing non-linear bitwise operations (`&&&`, `|||`,
    `^^^`, etc.): large enough for congruence and wrapper-projection reduction (e.g. `match`/
    `List.getElem?` around `0#64 ||| x`) while still failing over promptly to `bv_kernel`. -/
private def bvSolveBitwiseGrindMaxHB : Nat := 15000

/-- Tight heartbeat cap for a quick Tier 3b congruence `grind` probe on bitwise goals that also
    contain wrapper/projection constructs (`match`, `ite`, `List.getElem?`, `Option.getD`) when
    `bv_kernel` is enabled. Pure bitwise goals skip Tier 3b `grind` altogether. -/
private def bvSolveBitwiseProbeMaxHB : Nat := 2500

/-- Return `true` if `e` contains wrapper/projection/branching constructs (`match`, `ite`/`dite`,
    `cond`, `List`/`Array` indexing, `Option` projections) where a brief Tier 3b congruence probe
    can close a goal before deferring to `bv_kernel`. -/
private partial def hasWrapperProjOp (e : Expr) : Bool :=
  let isWrapperConst (nm : Name) : Bool :=
    nm == ``ite || nm == ``dite || nm == ``cond ||
    nm == ``GetElem?.getElem? || nm == ``GetElem.getElem ||
    nm == ``List.getD || nm == ``Array.getD ||
    nm == ``Option.getD || nm == ``Option.map || nm == ``Option.bind ||
    let s := nm.toString
    s.endsWith ".casesOn" || s.endsWith ".recOn" || (s.splitOn ".match_").length > 1
  let rec go (cur : Expr) : Bool :=
    match cur with
    | .const nm _ => isWrapperConst nm
    | .app f x => go f || go x
    | .lam _ d b _ => go d || go b
    | .forallE _ d b _ => go d || go b
    | .letE _ t v b _ => go t || go v || go b
    | .mdata _ inner => go inner
    | .proj _ _ inner => go inner
    | _ => false
  go e

/-- Return `true` if `e` contains non-linear bitwise operations (`&&&`, `|||`, `^^^`,
    `extractLsb'`, `sshiftRight`, `rotateLeft`, `rotateRight`) where linear solvers are unproductive. -/
private partial def hasNonLinearBitwiseOp (e : Expr) : Bool :=
  let rec go (cur : Expr) : Bool :=
    if cur.isAppOf ``HAnd.hAnd || cur.isAppOf ``BitVec.and ||
       cur.isAppOf ``HOr.hOr || cur.isAppOf ``BitVec.or ||
       cur.isAppOf ``HXor.hXor || cur.isAppOf ``BitVec.xor ||
       cur.isAppOf ``BitVec.extractLsb' || cur.isAppOf ``BitVec.sshiftRight ||
       cur.isAppOf ``BitVec.rotateLeft || cur.isAppOf ``BitVec.rotateRight then
      true
    else
      match cur with
      | .app f x => go f || go x
      | .lam _ d b _ => go d || go b
      | .forallE _ d b _ => go d || go b
      | .letE _ t v b _ => go t || go v || go b
      | .mdata _ inner => go inner
      | .proj _ _ inner => go inner
      | _ => false
  go e

/-- Return `true` if the main goal's target or any non-implementation-detail hypothesis
    contains a non-linear bitwise operation. -/
private def goalHasNonLinearBitwiseOp : TacticM Bool := do
  let mvar ← getMainGoal
  mvar.withContext do
    if hasNonLinearBitwiseOp (← instantiateMVars (← mvar.getType)) then
      return true
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      if hasNonLinearBitwiseOp (← instantiateMVars ldecl.type) then
        return true
    return false

/-- Return `true` if `e` is a closed `BitVec` constant literal whose value is `0`, `1`,
    a power of two (`2^k`), or `allOnes`, where multiplication lowers to a shift/negation/zero
    and does not require nonlinear multiplier circuits. Wide non-power-of-two constants (such as
    modular multiplicative inverses) return `false` so `hasBitVecMulOp` still guards against
    deferring them to SAT bitblasting. -/
private partial def isBvPow2OrZeroConst (e : Expr) : Bool :=
  let isBvTy (ty : Expr) : Bool :=
    ty.cleanupAnnotations.getAppFn.isConstOf ``BitVec
  let isPow2OrZero (n : Nat) : Bool :=
    n == 0 || (n &&& (n - 1)) == 0
  let rec evalNatLit? (cur : Expr) : Option Nat :=
    let c := cur.cleanupAnnotations
    match c with
    | .lit (.natVal n) => some n
    | _ =>
      if c.isConstOf ``Nat.zero then some 0
      else if c.isAppOfArity ``Nat.succ 1 then
        (evalNatLit? c.appArg!).map (· + 1)
      else if c.isAppOfArity ``OfNat.ofNat 3 && c.getArg! 0 == mkConst ``Nat then
        evalNatLit? (c.getArg! 1)
      else if c.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
        match evalNatLit? (c.getArg! 4), evalNatLit? (c.getArg! 5) with
        | some a, some b => if b ≤ 256 then some (a <<< b) else none
        | _, _ => none
      else if c.isAppOfArity ``Nat.shiftLeft 2 then
        match evalNatLit? (c.getArg! 0), evalNatLit? (c.getArg! 1) with
        | some a, some b => if b ≤ 256 then some (a <<< b) else none
        | _, _ => none
      else if c.isAppOfArity ``HPow.hPow 6 then
        match evalNatLit? (c.getArg! 4), evalNatLit? (c.getArg! 5) with
        | some a, some b => if a ≤ 16 && b ≤ 256 then some (a ^ b) else none
        | _, _ => none
      else if c.isAppOfArity ``Nat.pow 2 then
        match evalNatLit? (c.getArg! 0), evalNatLit? (c.getArg! 1) with
        | some a, some b => if a ≤ 16 && b ≤ 256 then some (a ^ b) else none
        | _, _ => none
      else none
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``BitVec.zero 1 || c.isAppOfArity ``BitVec.allOnes 1 then
    true
  else if c.isAppOfArity ``BitVec.twoPow 2 then
    (evalNatLit? (c.getArg! 1)).isSome
  else if c.isAppOfArity ``BitVec.ofNat 2 then
    ((evalNatLit? (c.getArg! 1)).map isPow2OrZero).getD false
  else if c.isAppOfArity ``OfNat.ofNat 3 && isBvTy (c.getArg! 0) then
    ((evalNatLit? (c.getArg! 1)).map isPow2OrZero).getD false
  else if c.isAppOfArity ``BitVec.ofInt 2 then
    let i := (c.getArg! 1).cleanupAnnotations
    if i.isAppOfArity ``Int.ofNat 1 then
      ((evalNatLit? i.appArg!).map isPow2OrZero).getD false
    else if i.isAppOfArity ``OfNat.ofNat 3 && i.getArg! 0 == mkConst ``Int then
      ((evalNatLit? (i.getArg! 1)).map isPow2OrZero).getD false
    else false
  else
    false

/-- Return `true` if `e` contains nonlinear or non-power-of-two `BitVec` multiplication
    (`BitVec.mul`, `BitVec.instMul`, or `HMul.hMul` / `Mul.mul` at `BitVec` type).
    SAT bitblasting struggles on wide `BitVec` multiplication (such as variable products and
    modular multiplicative inverses), so those goals must not skip Tier 3b `grind` / Tier 4
    to jump straight into `bv_kernel`. Constant power-of-two / zero / one / allOnes
    multiplications are ignored (recursing only into the two value operands, never into the
    `instHMul` / `BitVec.instMul` instance argument). -/
partial def hasBitVecMulOp (e : Expr) : Bool :=
  let isBvTy (ty : Expr) : Bool :=
    ty.cleanupAnnotations.getAppFn.isConstOf ``BitVec
  let rec go (cur : Expr) : Bool :=
    if cur.isAppOfArity ``BitVec.mul 3 then
      let a := cur.getArg! 1
      let b := cur.getArg! 2
      if isBvPow2OrZeroConst a || isBvPow2OrZeroConst b then
        go a || go b
      else
        true
    else if cur.isAppOf ``BitVec.mul || cur.isAppOf ``BitVec.instMul then
      true
    else if cur.isAppOf ``HMul.hMul then
      let args := cur.getAppArgs
      if (args[0]?.map isBvTy).getD false || (args[2]?.map isBvTy).getD false then
        if args.size == 6 then
          let a := args[4]!
          let b := args[5]!
          if isBvPow2OrZeroConst a || isBvPow2OrZeroConst b then
            go a || go b
          else
            true
        else
          true
      else
        args.any go
    else if cur.isAppOf ``Mul.mul then
      let args := cur.getAppArgs
      if (args[0]?.map isBvTy).getD false then
        if args.size == 4 then
          let a := args[2]!
          let b := args[3]!
          if isBvPow2OrZeroConst a || isBvPow2OrZeroConst b then
            go a || go b
          else
            true
        else
          true
      else
        args.any go
    else
      match cur with
      | .app f x => go f || go x
      | .lam _ d b _ => go d || go b
      | .forallE _ d b _ => go d || go b
      | .letE _ t v b _ => go t || go v || go b
      | .mdata _ inner => go inner
      | .proj _ _ inner => go inner
      | _ => false
  go e

/-- Return `true` if the main goal's target or any non-implementation-detail hypothesis
    contains a `BitVec` multiplication. -/
private def goalHasBitVecMulOp : TacticM Bool := do
  let mvar ← getMainGoal
  mvar.withContext do
    if hasBitVecMulOp (← instantiateMVars (← mvar.getType)) then
      return true
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      if hasBitVecMulOp (← instantiateMVars ldecl.type) then
        return true
    return false

/-- Return `true` if `e` contains bitwise OR (`|||` / `BitVec.or`). -/
private partial def hasOrOp (e : Expr) : Bool :=
  let rec go (cur : Expr) : Bool :=
    if cur.isAppOf ``HOr.hOr || cur.isAppOf ``BitVec.or then
      true
    else
      match cur with
      | .app f x => go f || go x
      | .lam _ d b _ => go d || go b
      | .forallE _ d b _ => go d || go b
      | .letE _ t v b _ => go t || go v || go b
      | .mdata _ inner => go inner
      | .proj _ _ inner => go inner
      | _ => false
  go e

/-- Run `grind` under a tight local heartbeat cap so failing searches fall through quickly. -/
private def tryGrindCapped (maxHB : Nat := bvSolveGrindMaxHB) : TacticM Bool := do
  tryWithHeartbeats maxHB (evalTactic (← `(tactic| grind)))

/-- Snapshot the main goal's `(mvarId, target, non-impl hypothesis types)` to detect no-op passes. -/
private def snapshotMainGoal : TacticM (MVarId × Expr × Array Expr) := do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let mut hyps : Array Expr := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      hyps := hyps.push (← instantiateMVars ldecl.type)
    return (g, tgt, hyps)

/-- Return `true` iff the goal list or the single main goal's target/hypotheses changed since `snap`. -/
private def mainGoalChangedFrom (snap : MVarId × Expr × Array Expr) : TacticM Bool := do
  let gs ← getGoals
  if gs.length != 1 then return true
  let (g0, tgt0, hyps0) := snap
  let g1 := gs.head!
  if g1 == g0 then return false
  g1.withContext do
    let tgt1 ← instantiateMVars (← g1.getType)
    if tgt1 != tgt0 then return true
    let mut hyps1 : Array Expr := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      hyps1 := hyps1.push (← instantiateMVars ldecl.type)
    return hyps1 != hyps0

/-- Lower `BitVec` equalities, signed/unsigned comparisons, shifts, and concrete masks to
    `Nat`/`Int` linear arithmetic and close via `omega` / `grind`. When `grindCap?` is set,
    each internal `grind` call runs under that heartbeat cap. -/
def bvArithCore (grindCap? : Option Nat := none) : TacticM Unit := do
  evalTactic (← `(tactic| intros))
  evalTactic (← `(tactic| try simp only [bv_norm] at *))
  if (← getGoals).isEmpty then return
  let _ ← bvDisjointOrCore
  evalTactic (← `(tactic| try simp only [bv_norm] at *))
  if (← getGoals).isEmpty then return
  saturatePowAndMulBounds
  -- Lower signed/unsigned comparisons across target and hypotheses.
  evalTactic (← `(tactic|
    try simp only [
      BitVec.slt_eq_decide, BitVec.sle_eq_decide, BitVec.le_def, BitVec.lt_def,
      BitVec.saddOverflow_eq, BitVec.msb_eq_toInt,
      decide_eq_true_iff, decide_eq_false_iff_not,
      bv_norm] at *))
  if (← getGoals).isEmpty then return
  -- Helper: finish after lowering `.toNat` / `.toInt`.
  let finishArith : TacticM Unit := do
    evalTactic (← `(tactic|
      try simp only [
        bv_norm,
        AtomSep.BV.bv_toNat_add, AtomSep.BV.bv_toNat_sub,
        AtomSep.BV.bv_toNat_mul, AtomSep.BV.bv_toNat_ofNat,
        BitVec.toNat_ofInt, BitVec.toNat_neg,
        BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
        BitVec.toNat_not, BitVec.toInt_ofNat, BitVec.toInt_ofInt, Int.bmod_def,
        BitVec.toInt_eq_toNat_cond,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
        AtomSep.BV.nat_div_mod_eq_mod_div] at *))
    if (← getGoals).isEmpty then return
    -- 1. Try cheap `omega` before splitting or invoking `grind`.
    let sOm ← saveState
    try
      evalTactic (← `(tactic| omega))
      if (← getGoals).isEmpty then return
      restoreState sOm
    catch _ =>
      restoreState sOm
    -- 2. If `split` applies (e.g. `BitVec.toInt_eq_toNat_cond` `if`s), split all subgoals and
    --    try `omega` across all branches first; only invoke tightly-capped `grind` when at most
    --    4 branches remain unclosed so one `bv_solve` never burns sequential `grind` explosions.
    let sSplit ← saveState
    let didSplit ←
      try
        evalTactic (← `(tactic| (first | split at * | split)))
        evalTactic (← `(tactic| repeat (any_goals (first | split at * | split))))
        pure true
      catch _ =>
        restoreState sSplit
        pure false
    if didSplit then
      let gs ← getGoals
      let mut rem : List MVarId := []
      for g in gs do
        setGoals [g]
        let sOmB ← saveState
        try
          evalTactic (← `(tactic| omega))
          if !(← getGoals).isEmpty then
            restoreState sOmB
            rem := rem ++ [g]
        catch _ =>
          restoreState sOmB
          rem := rem ++ [g]
      if rem.isEmpty then
        setGoals []
        return
      if rem.length ≤ 4 then
        let branchCap := match grindCap? with
          | some cap => Nat.min cap 6000
          | none => 8000
        let mut allClosed := true
        for g in rem do
          setGoals [g]
          if !(← tryGrindCapped branchCap) then
            allClosed := false
            break
        if allClosed then
          setGoals []
          return
      restoreState sSplit
    -- 3. No `split` applied (or split failed): run `grind` at most once (never twice).
    match grindCap? with
    | some cap =>
      unless ← tryGrindCapped cap do
        throwError "bv_arith: capped grind failed"
    | none =>
      evalTactic (← `(tactic| grind))
  -- If goal is `a = b` on `BitVec w`, try `BitVec.eq_of_toNat_eq` first, then `BitVec.eq_of_toInt_eq`.
  let mvar ← getMainGoal
  let target ← mvar.withContext do whnf (← mvar.getType)
  if let some (ty, _, _) := target.eq? then
    let tyW ← mvar.withContext (whnf ty)
    if tyW.isAppOfArity ``BitVec 1 then
      let s ← saveState
      try
        evalTactic (← `(tactic| apply BitVec.eq_of_toNat_eq))
        finishArith
        if (← getGoals).isEmpty then return
        restoreState s
      catch _ =>
        restoreState s
      let s2 ← saveState
      try
        evalTactic (← `(tactic| apply BitVec.eq_of_toInt_eq))
        finishArith
        if (← getGoals).isEmpty then return
        restoreState s2
      catch _ =>
        restoreState s2
  finishArith

elab "bv_arith" : tactic => bvArithCore

/-! ## 4. Tiered Kernel Solver (`bv_solve`) -/

/-- Return `true` if `e` contains `Arm64.evalBitfield` or `Arm64.ConditionHolds`. -/
private partial def hasEvalBitfieldOrFlags (e : Expr) : Bool :=
  let rec go (cur : Expr) : Bool :=
    if cur.isConstOf ``Arm64.evalBitfield || cur.isConstOf ``Arm64.ConditionHolds then
      true
    else
      match cur with
      | .app f x => go f || go x
      | .lam _ d b _ => go d || go b
      | .forallE _ d b _ => go d || go b
      | .letE _ t v b _ => go t || go v || go b
      | .mdata _ inner => go inner
      | .proj _ _ inner => go inner
      | _ => false
  go e

/-- Return `true` if the main goal's target or any local hypothesis contains
    `Arm64.evalBitfield` or `Arm64.ConditionHolds`. -/
private def goalHasEvalBitfieldOrFlags : TacticM Bool := do
  let mvar ← getMainGoal
  mvar.withContext do
    if hasEvalBitfieldOrFlags (← instantiateMVars (← mvar.getType)) then
      return true
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      if hasEvalBitfieldOrFlags (← instantiateMVars ldecl.type) then
        return true
    return false

/-- Run `tac` with a dedicated heartbeat cap (in Lean `maxHeartbeats` units), optionally
    logging the winning tier and elapsed wall time when `proofLib.bv.trace` is enabled. -/
private def tryTier (tierName : String) (maxHB : Nat) (tac : TacticM Unit) : TacticM Bool := do
  let startNs ← IO.monoNanosNow
  if ← tryWithHeartbeats maxHB tac then
    if proofLib.bv.trace.get (← getOptions) then
      let elapsedMs := (← IO.monoNanosNow) - startNs
      let ms := elapsedMs / 1000000
      let tenths := (elapsedMs % 1000000) / 100000
      logInfo m!"[bv_solve] closed by {tierName} in {ms}.{tenths} ms"
    return true
  return false

/-- Collect all free variable IDs occurring in `e`. -/
private def collectExprFVars (e : Expr) : Array FVarId :=
  (Lean.collectFVars {} e).fvarIds

/-- Introduce leading universal binders, `let` bindings, and non-negation implications without
    unpacking `¬P` into `P ⊢ False`. -/
private partial def introSafeForBv8Decide : TacticM Unit := do
  let mvar ← getMainGoal
  let tgt ← mvar.withContext do instantiateMVars (← mvar.getType)
  if tgt.isLet ||
      (tgt.isForall && !(tgt.isArrow && tgt.bindingBody!.isConstOf ``False) && !tgt.isAppOf ``Not) then
    let (_, mvar') ← mvar.intro1
    replaceMainGoal [mvar']
    introSafeForBv8Decide

/-- Zeta-unfold `let`-bound local declarations whose types are NOT `BitVec w` (`w ≤ 8`), leaving
    small-width `let`-bound `BitVec w` FVars abstracted. -/
private def zetaNonSmallBitVecLets (lctx : LocalContext) (e : Expr) : MetaM Expr := do
  let mut cur := e
  for _ in [:4] do
    let fvs := collectExprFVars cur
    let mut changed := false
    for fv in fvs do
      let some ldecl := lctx.find? fv | continue
      let some val := ldecl.value? | continue
      let isSmallBv ← match ← isConcreteBitVecType? ldecl.type with
        | some w => pure (decide (w ≤ 8))
        | none => pure false
      if !isSmallBv then
        let next := cur.replaceFVarId fv val
        if next != cur then
          cur := next
          changed := true
    if !changed then break
  return cur

/-- Replace a target small-`BitVec` FVar (if present) and/or its defining expression (if present)
    with `freshB`. -/
private def abstractBv8Target (e : Expr) (bFVar? : Option FVarId) (bVal? : Option Expr)
    (freshB : Expr) : Expr :=
  let e1 := match bFVar? with
    | some fv => e.replaceFVarId fv freshB
    | none => e
  match bVal? with
  | some val =>
    if val.isFVar then e1
    else e1.replace fun sub => if sub == val then some freshB else none
  | none => e1

/-- True if `nm` is an algebraic/bitwise `BitVec` operator rather than a leaf byte-producing term
    (such as `GetElem.getElem`, `List.getD`, or a user function). -/
private def isPureBvOpHead (nm : Name) : Bool :=
  nm == ``HAdd.hAdd || nm == ``HSub.hSub || nm == ``HMul.hMul || nm == ``HDiv.hDiv ||
  nm == ``HMod.hMod || nm == ``HAnd.hAnd || nm == ``HOr.hOr || nm == ``HXor.hXor ||
  nm == ``HShiftLeft.hShiftLeft || nm == ``HShiftRight.hShiftRight ||
  nm == ``Complement.complement || nm == ``Neg.neg ||
  nm == ``BitVec.add || nm == ``BitVec.sub || nm == ``BitVec.mul || nm == ``BitVec.udiv ||
  nm == ``BitVec.umod || nm == ``BitVec.and || nm == ``BitVec.or || nm == ``BitVec.xor ||
  nm == ``BitVec.not || nm == ``BitVec.neg || nm == ``BitVec.ofNat || nm == ``BitVec.ofInt ||
  nm == ``OfNat.ofNat || nm == ``BitVec.setWidth || nm == ``BitVec.zeroExtend ||
  nm == ``BitVec.signExtend || nm == ``BitVec.truncate || nm == ``BitVec.extractLsb'

/-- Collect candidate non-FVar small-`BitVec` (`w ≤ 8`) leaf subterms containing FVars (e.g.
    `inBytes[h0.pos + 1]`) so `tryBv8DecideCore` can abstract a single byte expression directly. -/
private partial def findBv8SubtermCandidates (e : Expr) : MetaM (Array (Expr × Expr)) := do
  let mut out : Array (Expr × Expr) := #[]
  let rec go (cur : Expr) (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
    if acc.size ≥ 4 then return acc
    let c := cur.cleanupAnnotations
    if !c.hasFVar || c.hasLooseBVars then return acc
    if !c.isFVar then
      let headPure := match c.getAppFn.constName? with
        | some nm => isPureBvOpHead nm
        | none => false
      if !headPure then
        try
          let ty ← inferType c
          if let some w ← isConcreteBitVecType? ty then
            if w ≤ 8 then
              if acc.any (fun (prev, _) => prev == c) then
                return acc
              return acc.push (c, ty)
        catch _ => Pure.pure ()
    match c with
    | .app f a =>
      let acc ← go f acc
      go a acc
    | .proj _ _ b => go b acc
    | _ => return acc
  go e out

/-- Attempt to close `mvar` (with target `tgt` and zeta-expanded target `tgtZ`) by abstracting
    `(bExpr, bTy, bFVar?, bVal?)` into a fresh `BitVec w` (`w ≤ 8`) variable in an empty local
    context and running `decide +kernel`. -/
private def tryCloseSingleBv8Candidate (mvar : MVarId) (tgt tgtZ : Expr)
    (bExpr bTy : Expr) (bFVar? : Option FVarId) (bVal? : Option Expr) : TacticM Bool := do
  let lctx ← getLCtx
  let closedAndHyps? ← withLocalDeclD `b bTy fun freshB => do
    let tgtA := abstractBv8Target tgtZ bFVar? bVal? freshB
    let tgtAFVs := collectExprFVars tgtA
    if tgtAFVs.any (· != freshB.fvarId!) then
      return none
    if (← synthInstance? (← mkAppM ``Decidable #[tgtA])).isNone then
      return none
    let mut hypFVars : Array FVarId := #[]
    let mut hypTypesA : Array Expr := #[]
    for ldecl in lctx do
      if ldecl.isImplementationDetail || ldecl.isLet then continue
      if bFVar? == some ldecl.fvarId then continue
      if hypFVars.size ≥ 16 then break
      let hty ← instantiateMVars ldecl.type
      if hty.hasMVar then continue
      if !(← Meta.isProp hty) then continue
      let htyZ ← zetaNonSmallBitVecLets lctx hty
      let htyA := abstractBv8Target htyZ bFVar? bVal? freshB
      let hfvs := collectExprFVars htyA
      if !hfvs.isEmpty && hfvs.all (· == freshB.fvarId!) then
        if (← synthInstance? (← mkAppM ``Decidable #[htyA])).isSome then
          hypFVars := hypFVars.push ldecl.fvarId
          hypTypesA := hypTypesA.push htyA
    let mut body := tgtA
    for i in [0:hypTypesA.size] do
      let idx := hypTypesA.size - 1 - i
      body := mkForall `_ .default hypTypesA[idx]! body
    let closedProp ← mkForallFVars #[freshB] body
    if closedProp.hasFVar || closedProp.hasMVar then
      return none
    return some (closedProp, hypFVars)
  let some (closedProp, hypFVars) := closedAndHyps? | return false
  let s ← saveState
  try
    let auxPrf ← Meta.withLCtx {} {} do
      let auxMv ← mkFreshExprSyntheticOpaqueMVar closedProp
      let rem ← Tactic.run auxMv.mvarId! do
        evalTactic (← `(tactic| simp only [AtomSep.BV.forall_bitVec_iff_fin]))
        evalTactic (← `(tactic| decide +kernel))
      unless rem.isEmpty do throwError "bv8_decide: decide +kernel failed"
      instantiateMVars auxMv
    let prf := mkAppN auxPrf (#[bExpr] ++ hypFVars.map mkFVar)
    unless ← isDefEq (← inferType prf) tgt do
      restoreState s
      return false
    mvar.assign prf
    return true
  catch _ =>
    restoreState s
    return false

/-- Fast 1-variable `BitVec w` (`w ≤ 8`, ≤ 256 states) exhaustive `decide +kernel` closer.
    Works inside arbitrary crowded proof contexts (including spatial hypotheses and `let`-bound
    `BitVec w` declarations such as `let b := bs[i]`, or direct byte-indexing subterms) by
    proving `∀ b : BitVec w, H₁ b → ... → target b` in an empty local context over ONLY the
    decidable pure hypotheses whose free variables reduce to `{b}`. -/
private def tryBv8DecideCore : TacticM Unit := do
  introSafeForBv8Decide
  if (← getGoals).isEmpty then return
  let mvar ← getMainGoal
  let closed ← mvar.withContext do
    let lctx ← getLCtx
    let tgt ← instantiateMVars (← mvar.getType)
    if tgt.hasMVar then throwError "bv8_decide: target has metavariables"
    let tgtZ ← zetaNonSmallBitVecLets lctx tgt
    let tgtFVars := collectExprFVars tgtZ
    let mut bvVar? : Option (FVarId × Expr × Option Expr) := none
    let mut hasOtherVar := false
    for fv in tgtFVars do
      let some ldecl := lctx.find? fv | hasOtherVar := true; break
      if ← Meta.isProp ldecl.type then
        hasOtherVar := true; break
      if let some w ← isConcreteBitVecType? ldecl.type then
        if w ≤ 8 then
          match bvVar? with
          | none => bvVar? := some (fv, ldecl.type, ldecl.value?)
          | some _ => hasOtherVar := true; break
        else
          hasOtherVar := true; break
      else
        hasOtherVar := true; break
    -- Path 1: single `BitVec w` (`w ≤ 8`) FVar (plain or `let`-bound) in target.
    if !hasOtherVar then
      if let some (bFVar, bTy, bVal?) := bvVar? then
        if ← tryCloseSingleBv8Candidate mvar tgt tgtZ (mkFVar bFVar) bTy (some bFVar) bVal? then
          return true
        throwError "bv8_decide: decide +kernel failed"
      else
        -- Zero-FVar target (e.g. `False`): try small `BitVec` variables (including `let`s) in `lctx`.
        let mut cands : Array (FVarId × Expr × Option Expr) := #[]
        for ldecl in lctx do
          if ldecl.isImplementationDetail then continue
          if let some w ← isConcreteBitVecType? ldecl.type then
            if w ≤ 8 then cands := cands.push (ldecl.fvarId, ldecl.type, ldecl.value?)
        for (bFVar, bTy, bVal?) in cands.reverse.extract 0 4 do
          if ← tryCloseSingleBv8Candidate mvar tgt tgtZ (mkFVar bFVar) bTy (some bFVar) bVal? then
            return true
        throwError "bv8_decide: no small BitVec variable closed target"
    -- Path 2: target mentions the RHS of a `let`-bound `BitVec w` (`w ≤ 8`) decl, or directly
    -- mentions a unique byte-valued subterm (e.g. `bs[i]`).
    let mut triedExprs : Array Expr := #[]
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let some val := ldecl.value? | continue
      if val.isFVar then continue
      if let some w ← isConcreteBitVecType? ldecl.type then
        if w ≤ 8 then
          if (tgtZ.find? (· == val)).isSome then
            triedExprs := triedExprs.push val
            if ← tryCloseSingleBv8Candidate mvar tgt tgtZ (mkFVar ldecl.fvarId) ldecl.type
                (some ldecl.fvarId) (some val) then
              return true
    let subCands ← findBv8SubtermCandidates tgtZ
    for (subExpr, subTy) in subCands do
      if triedExprs.any (· == subExpr) then continue
      if ← tryCloseSingleBv8Candidate mvar tgt tgtZ subExpr subTy none (some subExpr) then
        return true
    return false
  unless closed do
    throwError "bv8_decide: could not abstract target to a single small BitVec variable"
  setGoals []

/-- Prune the main goal's local context to FVars reachable from the goal and relevant compact
    non-spatial `Prop` hypotheses, recording whether any `Prop` hypothesis was dropped. -/
private def pruneMainGoalForBvSolve (didPruneRef : IO.Ref Bool) (maxHyps : Nat := 32) :
    TacticM Unit := do
  let g ← getMainGoal
  let (g', didDropProp) ← Addr.pruneRelevantBvContext g (maxHyps := maxHyps)
  if didDropProp then
    didPruneRef.set true
  if g' != g then
    replaceMainGoal [g']

/-- Strip spatial/program/VDec hypotheses from the main goal while keeping ALL pure `Prop`
    hypotheses (no 32-hyp cap), used by the full-context fallback tiers. -/
private def pruneSpatialOnlyMainGoal : TacticM Unit := do
  let g ← getMainGoal
  let g' ← Addr.pruneSpatialOnlyContext g
  if g' != g then
    replaceMainGoal [g']

/-- Parse `(a == b) = true/false`, `(a != b) = true/false`, or its symmetric orientation
    `true/false = (a == b)` / `true/false = (a != b)` without unfolding `BitVec` terms.
    Returns `(isBeq, isTrue, flipped, a, b)`. -/
private def parseBoolCmpEq? (e : Expr) : Option (Bool × Bool × Bool × Expr × Expr) := do
  let (ty, lhs, rhs) ← e.eq?
  guard (ty.isConstOf ``Bool)
  let (cmpExpr, wantTrue, flipped) ←
    if rhs.isConstOf ``Bool.true then some (lhs, true, false)
    else if lhs.isConstOf ``Bool.true then some (rhs, true, true)
    else if rhs.isConstOf ``Bool.false then some (lhs, false, false)
    else if lhs.isConstOf ``Bool.false then some (rhs, false, true)
    else none
  if cmpExpr.isAppOfArity ``BEq.beq 4 then
    some (true, wantTrue, flipped, cmpExpr.getArg! 2, cmpExpr.getArg! 3)
  else if cmpExpr.isAppOfArity ``bne 4 then
    some (false, wantTrue, flipped, cmpExpr.getArg! 2, cmpExpr.getArg! 3)
  else
    none

/-- Match `(a, b)` against `(lhs, rhs)` (returning `some false`) or `(rhs, lhs)` (returning
    `some true`) at reducible transparency without unifying outer metavariables. -/
private def matchPairReducible (a b lhs rhs : Expr) : MetaM (Option Bool) := do
  let s1 ← saveState
  if ← withNewMCtxDepth (withReducible (isDefEq a lhs <&&> isDefEq b rhs)) then
    restoreState s1
    return some false
  restoreState s1
  let s2 ← saveState
  if ← withNewMCtxDepth (withReducible (isDefEq a rhs <&&> isDefEq b lhs)) then
    restoreState s2
    return some true
  restoreState s2
  return none

/-- Attempt to assign `mvar` with a proof built by `build`, checking reducible type agreement
    without unifying outer metavariables and rolling back cleanly on failure. -/
private def tryAssignMetaProof (mvar : MVarId) (tgt : Expr) (build : MetaM Expr) :
    TacticM Bool := do
  let s ← saveState
  try
    let ok ← mvar.withContext do
      let prf ← build
      let prfTy ← inferType prf
      if ← withNewMCtxDepth (withReducible (isDefEq prfTy tgt)) then
        mvar.assign prf
        return true
      return false
    if ok then
      replaceMainGoal []
      return true
    restoreState s
    return false
  catch _ =>
    restoreState s
    return false

/-- Match `a ≠ b` (either `@Ne α a b` or `Not (Eq α a b)`). -/
private def matchNe? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Ne 3 then
    some (e.getArg! 1, e.getArg! 2)
  else if let some inner := e.not? then
    if let some (_, a, b) := inner.eq? then
      some (a, b)
    else none
  else none

/-- Close direct `=` / `≠` / `==` / `!=` goals (and `False` goals after `intros` unfolds `≠`)
    from matching hypotheses in the (pruned) local context via `beq_iff_eq` / `bne_iff_ne` /
    `Eq.symm` / `Ne.symm` at reducible transparency, avoiding `bv_bits` and `grind`. -/
private def tryCloseBeqBneFromHyp? : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  let mvar ← getMainGoal
  let tgt ← mvar.withContext do instantiateMVars (← mvar.getType)
  let hyps ← mvar.withContext do
    let lctx ← getLCtx
    let mut arr : Array (FVarId × Expr) := #[]
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      arr := arr.push (ldecl.fvarId, ← instantiateMVars ldecl.type)
    return arr
  -- Case 1: target is `(tA == tB) = true/false` or `(tA != tB) = true/false` (or flipped).
  if let some (tIsBeq, tIsTrue, tFlipped, tA, tB) := parseBoolCmpEq? tgt then
    let tMeansEq := (tIsBeq == tIsTrue)
    for (fid, hty) in hyps do
      let hFVar := mkFVar fid
      if tMeansEq then
        if let some (_, a, b) := hty.eq? then
          if let some needSymm ← mvar.withContext (matchPairReducible a b tA tB) then
            if ← tryAssignMetaProof mvar tgt (do
                let hEq ← if needSymm then mkAppM ``Eq.symm #[hFVar] else pure hFVar
                let p0 ← mkAppM (if tIsBeq then ``bv_beq_true_of_eq else ``bv_bne_false_of_eq) #[hEq]
                if tFlipped then mkAppM ``Eq.symm #[p0] else pure p0) then
              return true
      else
        if let some (a, b) := matchNe? hty then
          if let some needSymm ← mvar.withContext (matchPairReducible a b tA tB) then
            if ← tryAssignMetaProof mvar tgt (do
                let hNe ← if needSymm then mkAppM ``Ne.symm #[hFVar] else pure hFVar
                let p0 ← mkAppM (if tIsBeq then ``bv_beq_false_of_ne else ``bv_bne_true_of_ne) #[hNe]
                if tFlipped then mkAppM ``Eq.symm #[p0] else pure p0) then
              return true
      if let some (hIsBeq, hIsTrue, hFlipped, a, b) := parseBoolCmpEq? hty then
        if (hIsBeq == hIsTrue) == tMeansEq then
          if let some needSymm ← mvar.withContext (matchPairReducible a b tA tB) then
            if ← tryAssignMetaProof mvar tgt (do
                let h' ← if hFlipped then mkAppM ``Eq.symm #[hFVar] else pure hFVar
                if tMeansEq then
                  let hEq0 ← mkAppM (if hIsBeq then ``bv_eq_of_beq_true else ``bv_eq_of_bne_false) #[h']
                  let hEq ← if needSymm then mkAppM ``Eq.symm #[hEq0] else pure hEq0
                  let p0 ← mkAppM (if tIsBeq then ``bv_beq_true_of_eq else ``bv_bne_false_of_eq) #[hEq]
                  if tFlipped then mkAppM ``Eq.symm #[p0] else pure p0
                else
                  let hNe0 ← mkAppM (if hIsBeq then ``bv_ne_of_beq_false else ``bv_ne_of_bne_true) #[h']
                  let hNe ← if needSymm then mkAppM ``Ne.symm #[hNe0] else pure hNe0
                  let p0 ← mkAppM (if tIsBeq then ``bv_beq_false_of_ne else ``bv_bne_true_of_ne) #[hNe]
                  if tFlipped then mkAppM ``Eq.symm #[p0] else pure p0) then
              return true
    return false
  -- Case 2: target is `lhs = rhs`.
  if let some (_, lhs, rhs) := tgt.eq? then
    for (fid, hty) in hyps do
      let hFVar := mkFVar fid
      if let some (hIsBeq, hIsTrue, hFlipped, a, b) := parseBoolCmpEq? hty then
        if hIsBeq == hIsTrue then
          if let some needSymm ← mvar.withContext (matchPairReducible a b lhs rhs) then
            if ← tryAssignMetaProof mvar tgt (do
                let h' ← if hFlipped then mkAppM ``Eq.symm #[hFVar] else pure hFVar
                let p0 ← mkAppM (if hIsBeq then ``bv_eq_of_beq_true else ``bv_eq_of_bne_false) #[h']
                if needSymm then mkAppM ``Eq.symm #[p0] else pure p0) then
              return true
      else if let some (_, a, b) := hty.eq? then
        let symmMatch ← mvar.withContext do
          let s ← saveState
          let ok ← withNewMCtxDepth (withReducible (isDefEq a rhs <&&> isDefEq b lhs))
          restoreState s
          return ok
        if symmMatch then
          if ← tryAssignMetaProof mvar tgt (mkAppM ``Eq.symm #[hFVar]) then
            return true
    return false
  -- Case 3: target is `lhs ≠ rhs`.
  if let some (lhs, rhs) := matchNe? tgt then
    for (fid, hty) in hyps do
      let hFVar := mkFVar fid
      if let some (hIsBeq, hIsTrue, hFlipped, a, b) := parseBoolCmpEq? hty then
        if hIsBeq != hIsTrue then
          if let some needSymm ← mvar.withContext (matchPairReducible a b lhs rhs) then
            if ← tryAssignMetaProof mvar tgt (do
                let h' ← if hFlipped then mkAppM ``Eq.symm #[hFVar] else pure hFVar
                let p0 ← mkAppM (if hIsBeq then ``bv_ne_of_beq_false else ``bv_ne_of_bne_true) #[h']
                if needSymm then mkAppM ``Ne.symm #[p0] else pure p0) then
              return true
      else if let some (a, b) := matchNe? hty then
        let symmMatch ← mvar.withContext do
          let s ← saveState
          let ok ← withNewMCtxDepth (withReducible (isDefEq a rhs <&&> isDefEq b lhs))
          restoreState s
          return ok
        if symmMatch then
          if ← tryAssignMetaProof mvar tgt (mkAppM ``Ne.symm #[hFVar]) then
            return true
    return false
  -- Case 4: target is `False` (e.g. `intros` unfolded `lhs ≠ rhs` into `hEq : lhs = rhs ⊢ False`).
  if tgt.isConstOf ``False then
    let mut eqHyps : Array (FVarId × Option (Bool × Bool) × Expr × Expr) := #[]
    for (fid, hty) in hyps do
      if let some (hIsBeq, hIsTrue, hFlipped, a, b) := parseBoolCmpEq? hty then
        if hIsBeq == hIsTrue then
          eqHyps := eqHyps.push (fid, some (hIsBeq, hFlipped), a, b)
      else if let some (_, a, b) := hty.eq? then
        eqHyps := eqHyps.push (fid, none, a, b)
    if eqHyps.isEmpty then return false
    for (neFid, hty) in hyps do
      let neInfo? : Option (Option (Bool × Bool) × Expr × Expr) :=
        match parseBoolCmpEq? hty with
        | some (hIsBeq, hIsTrue, hFlipped, c, d) =>
          if hIsBeq != hIsTrue then some (some (hIsBeq, hFlipped), c, d) else none
        | none =>
          match matchNe? hty with
          | some (c, d) => some (none, c, d)
          | none => none
      let some (neTag, c, d) := neInfo? | continue
      for (eqFid, eqTag, a, b) in eqHyps do
        if let some needSymm ← mvar.withContext (matchPairReducible a b c d) then
          if ← tryAssignMetaProof mvar tgt (do
              let hEq0 ← match eqTag with
                | none => pure (mkFVar eqFid)
                | some (isBeq, flipped) =>
                  let h' ← if flipped then mkAppM ``Eq.symm #[mkFVar eqFid] else pure (mkFVar eqFid)
                  mkAppM (if isBeq then ``bv_eq_of_beq_true else ``bv_eq_of_bne_false) #[h']
              let hEq ← if needSymm then mkAppM ``Eq.symm #[hEq0] else pure hEq0
              let hNe ← match neTag with
                | none => pure (mkFVar neFid)
                | some (isBeq, flipped) =>
                  let h' ← if flipped then mkAppM ``Eq.symm #[mkFVar neFid] else pure (mkFVar neFid)
                  mkAppM (if isBeq then ``bv_ne_of_beq_false else ``bv_ne_of_bne_true) #[h']
              withNewMCtxDepth (mkAppM' hNe #[hEq])) then
            return true
  return false

/-- Fast `BitVec`-safe replacement for `first | rfl | trivial | assumption`:
    checks `tryFastRflGoal?`, `tryCloseBvAffineEq?`, `True.intro`, `with_reducible assumption`,
    and direct `BEq`/`BNe` hypothesis closing without ever invoking default-transparency `rfl`. -/
private def tryFastTrivialMain? : TacticM Bool := do
  if (← getGoals).isEmpty then return true
  if ← Addr.tryFastRflGoal? then return true
  let g ← getMainGoal
  if ← Addr.tryCloseBvAffineEq? g then
    replaceMainGoal []
    return true
  let s ← saveState
  try
    evalTactic (← `(tactic| first | apply True.intro | (with_reducible assumption)))
    if (← getGoals).isEmpty then return true
    restoreState s
  catch _ =>
    restoreState s
  if ← tryCloseBeqBneFromHyp? then return true
  return false

/-- Return `true` if `tgt` (after peeling leading universal/arrow binders) is an equality on
    `BitVec w` for a concrete numeric width `w`. Width-parametric `BitVec w` goals return `false`
    so Tier 2 (`bv_bits`) keeps its full budget when `bv_kernel` cannot bitblast symbolic widths. -/
private def isConcreteWidthBvEqTarget (tgt : Expr) : MetaM Bool := do
  let mut cur := tgt.cleanupAnnotations
  while cur.isForall do
    cur := cur.bindingBody!.cleanupAnnotations
  if let some (ty, _, _) := cur.eq? then
    let tyC := ty.cleanupAnnotations
    if tyC.isAppOfArity ``BitVec 1 then
      return (← getNatValue? tyC.appArg!).isSome
  return false

/-- Tiered purely-kernel `BitVec` solver (`[propext, Classical.choice, Quot.sound]` only):
    - **Tier 0** (10k hb): `BitVec`-safe `rfl` (`tryFastRfl?`) / closed ground `decide +kernel`.
    - **Tier 0b** (10k hb): `< 1 ms` zero-`LCtx` reflective affine `BitVec w` equality
      (`Addr.tryCloseBvAffineEq?`).
    - **Tier 1** (30k hb): domain normalizer (`bv_norm`) and direct `BEq`/`BNe` hypothesis closing
      on pruned context.
    - **Tier 2** (40k hb): context-pruned width-independent bitwise extensionality (`bv_bits`,
      skips arithmetic, capped internal `grind`).
    - **Tier 3a** (20k hb): context-pruned `bv_addr` (skipping raw bitwise goals; isolated so
      exhausting its local cap always falls through cleanly to Tier 3b).
    - **Tier 3b** (60k hb): context-pruned `bv_omega` / `grind` (skipping `bv_omega` on raw
      bitwise goals), with full-context fallback only when pruning dropped hypotheses.
    - **Tier 4** (80k hb): context-pruned hybrid `bv_norm` + `bv_disjoint_or` + `bv_arith` /
      `bv_normalize` / `grind`, with full-context fallback only when pruning dropped hypotheses.
      When `useSat := true` and `proofLib.bv.useKernelSat := true`, non-linear bitwise goals
      defer `bv_arith` / `grind` / `bv_bits` past Tier 5 (`bv_kernel`) and Tier 6 (`bv_smt`).
    - **Tier 5** (250k hb, when `useSat := true` and `proofLib.bv.useKernelSat := true`):
      direct proof-term AIG + trimmed-LRAT kernel reconstructor (`bv_kernel`).
    - **Tier 6** (250k hb, when `useSat := true` and `proofLib.bv.useSmt := true`):
      proof-producing `QF_UFBVLIA` SMT solver + zero-TCB importer (`bv_smt`).
    - **Post-Tier-6 fallback**: entered only when Tier 4 deferred a bitwise goal to `bv_kernel`
      and both Tier 5 and Tier 6 failed; runs the deferred Tier 4 `bv_arith | grind | bv_bits`
      passes (pruned, then full-pure if pruning dropped hypotheses). -/
def bvSolveCore (useSat : Bool := true) : TacticM Unit := do
  -- Tier 0: `BitVec`-safe `rfl`, or `decide +kernel` only when truly closed ground
  if ← tryTier "Tier 0 (ground)" 10000 (do
      if ← Addr.tryFastRflGoal? then return
      let mvar ← getMainGoal
      let tgt ← mvar.withContext do instantiateMVars (← mvar.getType)
      if !tgt.isForall && !tgt.hasFVar then
        evalTactic (← `(tactic| decide +kernel))
      else
        throwError "not ground/rfl") then
    return
  -- Tier 0b: `< 1 ms` zero-`LCtx` reflective affine `BitVec w` equality (`b + c1 + c2 = b + c3`)
  if ← tryTier "Tier 0b (bv_affine)" 10000 (do
      let mvar ← getMainGoal
      let tgt ← mvar.withContext do instantiateMVars (← mvar.getType)
      if tgt.isForall then
        evalTactic (← `(tactic| intros))
        if (← getGoals).isEmpty then return
        if ← Addr.tryFastRflGoal? then return
      let g ← getMainGoal
      if ← Addr.tryCloseBvAffineEq? g then
        setGoals []
      else
        throwError "not affine") then
    return
  let didPruneRef ← IO.mkRef false
  -- Tier 1: curated domain normalization & direct `BEq`/`BNe` hypothesis closing on pruned goal
  if ← tryTier "Tier 1 (bv_norm)" 30000 (do
      evalTactic (← `(tactic| intros))
      if (← getGoals).isEmpty then return
      pruneMainGoalForBvSolve didPruneRef
      if ← tryCloseBeqBneFromHyp? then return
      bvNormCore
      if (← getGoals).isEmpty then return
      if ← tryFastTrivialMain? then return
      throwError "Tier 1 did not close goal") then
    return
  -- Tier 1b: fast 1-variable `BitVec w` (`w ≤ 8`, ≤ 256 states) exhaustive `decide +kernel`
  if ← tryTier "Tier 1b (bv8 decide)" 30000 tryBv8DecideCore then
    return
  -- Tier 1c: fast disjoint-OR (`|||` → `+` via `omega`-only probe) + `with_reducible bv_omega`
  -- before `bv_bits` / `grind`, so shifted-tag goals never burn time in failing `grind`.
  if ← tryTier "Tier 1c (disjoint-OR bv_omega)" 20000 (do
      evalTactic (← `(tactic| intros))
      if (← getGoals).isEmpty then return
      pruneMainGoalForBvSolve didPruneRef
      let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      unless hasOrOp tgt do
        throwError "no bitwise OR"
      let disjChanged ← bvDisjointOrCore (fastOnly := true)
      unless disjChanged do
        throwError "no fast disjoint OR"
      evalTactic (← `(tactic| try simp only [bv_norm] at *))
      if (← getGoals).isEmpty then return
      if ← Addr.tryFastRflGoal? then return
      if ← Addr.tryCloseBvAffineEq? (← getMainGoal) then
        setGoals []
        return
      let tgtAfter ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      if !hasNonLinearBitwiseOp tgtAfter then
        evalTactic (← `(tactic| with_reducible bv_omega))
      else
        evalTactic (← `(tactic| try apply BitVec.eq_of_toNat_eq))
        evalTactic (← `(tactic|
          try simp only [
            bv_norm, BitVec.lt_def, BitVec.le_def,
            AtomSep.BV.bv_toNat_add, AtomSep.BV.bv_toNat_sub,
            AtomSep.BV.bv_toNat_mul, AtomSep.BV.bv_toNat_ofNat,
            BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
            Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at *))
        if (← getGoals).isEmpty then return
        let tgtLowered ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
        if hasNonLinearBitwiseOp tgtLowered then
          throwError "still bitwise after concrete-mask toNat lowering"
        evalTactic (← `(tactic| omega))) then
    return
  let canUseKernelSat := useSat && proofLib.bv.useKernelSat.get (← getOptions)
  -- Tier 2: context-pruned width-independent bitwise extensionality & small-width kernel decide.
  -- When `bv_kernel` is enabled on a concrete-width `BitVec` equality, tighten Tier 2's overall
  -- budget and internal `simp`/`grind` caps so heavy bit-level trees fall through promptly to
  -- Tier 5 while preserving the full budget for width-parametric goals and `bv_solve_fast`.
  let isConcreteBvEq ← do
    let mvar ← getMainGoal
    mvar.withContext do
      isConcreteWidthBvEqTarget (← instantiateMVars (← mvar.getType))
  let tier2MaxHB :=
    if !canUseKernelSat then 80000
    else if isConcreteBvEq then 10000
    else 30000
  let tier2GrindHB :=
    if !canUseKernelSat then bvBitsFastGrindMaxHB
    else if isConcreteBvEq then 3500
    else bvBitsGrindMaxHB
  let tier2SimpHB? : Option Nat :=
    if canUseKernelSat && isConcreteBvEq then some 5000 else none
  if ← tryTier "Tier 2 (bv_bits)" tier2MaxHB (do
      if ← trySmallWidthDecide then return
      evalTactic (← `(tactic| intros))
      if (← getGoals).isEmpty then return
      pruneMainGoalForBvSolve didPruneRef
      bvBitsCore (skipSmallDecide := true) (alreadyPruned := true)
        (grindMaxHB := tier2GrindHB) (simpMaxHB? := tier2SimpHB?)) then
    return
  -- Tier 3a: context-pruned `bv_addr` (isolated cap so local cap hit falls through to Tier 3b)
  if ← tryTier "Tier 3a (bv_addr)" 20000 (do
      evalTactic (← `(tactic| intros))
      if (← getGoals).isEmpty then return
      if ← goalHasEvalBitfieldOrFlags then
        evalTactic (← `(tactic| try simp only [AtomSep.BV.bvEvalBitfieldSimproc, bv_norm] at *))
        if (← getGoals).isEmpty then return
      let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      if hasNonLinearBitwiseOp tgt then
        throwError "skip bv_addr on bitwise goal"
      else
        evalTactic (← `(tactic| bv_addr))) then
    return
  let tier4DeferredRef ← IO.mkRef false
  -- Tier 3b (pruned): fast `bv_omega` / tightly-capped `grind` over pruned goal
  -- (disjoint-OR + `bv_omega` already ran in Tier 1c with `fastOnly := true`).
  if ← tryTier "Tier 3b (pruned bv_omega/grind)" 60000 (do
      evalTactic (← `(tactic| intros))
      if (← getGoals).isEmpty then return
      pruneMainGoalForBvSolve didPruneRef
      if ← goalHasEvalBitfieldOrFlags then
        evalTactic (← `(tactic| try simp only [AtomSep.BV.bvEvalBitfieldSimproc, bv_norm] at *))
        if (← getGoals).isEmpty then return
      let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      if hasNonLinearBitwiseOp tgt then
        if canUseKernelSat && !(← goalHasBitVecMulOp) then
          tier4DeferredRef.set true
          if hasWrapperProjOp tgt then
            unless ← tryGrindCapped bvSolveBitwiseProbeMaxHB do
              throwError "Tier 3b bitwise wrapper probe failed"
          else
            throwError "Tier 3b deferred bitwise goal to bv_kernel"
        else
          unless ← tryGrindCapped bvSolveBitwiseGrindMaxHB do
            throwError "Tier 3b capped grind failed"
      else
        let sOm ← saveState
        try
          evalTactic (← `(tactic| bv_omega))
          if (← getGoals).isEmpty then return
          restoreState sOm
        catch _ =>
          restoreState sOm
        unless ← tryGrindCapped do
          throwError "Tier 3b capped grind failed") then
    return
  -- Tier 4a (pruned): hybrid normalization + disjoint-OR + bv_arith / capped grind / bv_bits
  if ← tryTier "Tier 4 (pruned hybrid)" 80000 (do
      evalTactic (← `(tactic| intros))
      if (← getGoals).isEmpty then return
      pruneMainGoalForBvSolve didPruneRef
      let snap0 ← snapshotMainGoal
      evalTactic (← `(tactic| try simp only [bv_norm] at *))
      if (← getGoals).isEmpty then return
      let disjChanged ← bvDisjointOrCore (fastOnly := canUseKernelSat)
      evalTactic (← `(tactic| try simp only [bv_norm] at *))
      if (← getGoals).isEmpty then return
      if ← Addr.tryFastRflGoal? then return
      let changed ← mainGoalChangedFrom snap0
      let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      let isBitwise := hasNonLinearBitwiseOp tgt
      let deferBitwise := isBitwise && canUseKernelSat && !(← goalHasBitVecMulOp)
      if deferBitwise then
        tier4DeferredRef.set true
      if disjChanged && !isBitwise then
        if ← tryWithHeartbeats 25000 (evalTactic (← `(tactic| with_reducible bv_omega))) then
          return
      if !isBitwise then
        if ← tryWithHeartbeats 50000 (bvArithCore (grindCap? := some bvSolveGrindMaxHB)) then
          return
      if changed && !deferBitwise then
        if ← tryGrindCapped (if isBitwise then bvSolveBitwiseGrindMaxHB else bvSolveGrindMaxHB) then
          return
        unless ← tryWithHeartbeats 5000 (bvBitsCore (alreadyPruned := true)) do
          throwError "Tier 4a bv_bits failed"
      else
        throwError "Tier 4a did not close goal") then
    return
  -- Tier 4b (pruned): fallback with built-in `bv_normalize` pre-pass (purely kernel, zero `ofReduceBool`)
  if ← tryTier "Tier 4b (pruned bv_normalize+hybrid)" 40000 (do
      evalTactic (← `(tactic| intros))
      if (← getGoals).isEmpty then return
      pruneMainGoalForBvSolve didPruneRef
      let snap0 ← snapshotMainGoal
      evalTactic (← `(tactic| try bv_normalize))
      if (← getGoals).isEmpty then return
      if ← Addr.tryFastRflGoal? then return
      unless ← mainGoalChangedFrom snap0 do
        throwError "Tier 4b bv_normalize no-op"
      let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
      let isBitwise ← do
        if hasNonLinearBitwiseOp snap0.2.1 || hasNonLinearBitwiseOp tgt then
          pure true
        else if snap0.2.1.isConstOf ``False then
          goalHasNonLinearBitwiseOp
        else
          pure false
      let deferBitwise :=
        isBitwise && canUseKernelSat && !(hasBitVecMulOp snap0.2.1 || (← goalHasBitVecMulOp))
      if deferBitwise then
        tier4DeferredRef.set true
      if !isBitwise then
        if ← tryWithHeartbeats 25000 (bvArithCore (grindCap? := some bvSolveGrindMaxHB)) then
          return
      if !deferBitwise then
        if ← tryGrindCapped (if isBitwise then bvSolveBitwiseGrindMaxHB else bvSolveGrindMaxHB) then
          return
        unless ← tryWithHeartbeats 5000 (bvBitsCore (alreadyPruned := true)) do
          throwError "Tier 4b bv_bits failed"
      else
        throwError "Tier 4b deferred bitwise goal to bv_kernel") then
    return
  -- Full-pure-context fallbacks when pruning dropped at least one non-spatial `Prop` hypothesis
  -- (still strips spatial/program/VDec hypotheses so `bv_omega` and `grind` never walk them).
  if ← didPruneRef.get then
    if ← tryTier "Tier 3b (full pure grind/bv_omega)" 60000 (do
        evalTactic (← `(tactic| intros))
        if (← getGoals).isEmpty then return
        pruneSpatialOnlyMainGoal
        if ← goalHasEvalBitfieldOrFlags then
          evalTactic (← `(tactic| try simp only [AtomSep.BV.bvEvalBitfieldSimproc, bv_norm] at *))
          if (← getGoals).isEmpty then return
        let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
        if hasOrOp tgt then
          let sDisj ← saveState
          let disjChanged ← bvDisjointOrCore (fastOnly := true)
          if disjChanged then
            evalTactic (← `(tactic| try simp only [bv_norm] at *))
            if (← getGoals).isEmpty then return
            if ← Addr.tryFastRflGoal? then return
            let tgtAfter ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
            if !hasNonLinearBitwiseOp tgtAfter then
              if ← tryWithHeartbeats 25000 (evalTactic (← `(tactic| with_reducible bv_omega))) then
                return
          restoreState sDisj
        if hasNonLinearBitwiseOp tgt then
          if canUseKernelSat && !(← goalHasBitVecMulOp) then
            tier4DeferredRef.set true
            if hasWrapperProjOp tgt then
              unless ← tryGrindCapped bvSolveBitwiseProbeMaxHB do
                throwError "Tier 3b full-pure bitwise wrapper probe failed"
            else
              throwError "Tier 3b full-pure deferred bitwise goal to bv_kernel"
          else
            unless ← tryGrindCapped bvSolveBitwiseGrindMaxHB do
              throwError "Tier 3b full-pure capped grind failed"
        else
          if ← tryGrindCapped then
            return
          evalTactic (← `(tactic| bv_omega))) then
      return
    if ← tryTier "Tier 4 (full pure hybrid)" 80000 (do
        evalTactic (← `(tactic| intros))
        if (← getGoals).isEmpty then return
        pruneSpatialOnlyMainGoal
        let snap0 ← snapshotMainGoal
        evalTactic (← `(tactic| try simp only [bv_norm] at *))
        if (← getGoals).isEmpty then return
        let disjChanged ← bvDisjointOrCore (fastOnly := canUseKernelSat)
        evalTactic (← `(tactic| try simp only [bv_norm] at *))
        if (← getGoals).isEmpty then return
        if ← tryFastTrivialMain? then return
        let changed ← mainGoalChangedFrom snap0
        let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
        let isBitwise := hasNonLinearBitwiseOp tgt
        let deferBitwise := isBitwise && canUseKernelSat && !(← goalHasBitVecMulOp)
        if deferBitwise then
          tier4DeferredRef.set true
        if disjChanged && !isBitwise then
          if ← tryWithHeartbeats 25000 (evalTactic (← `(tactic| with_reducible bv_omega))) then
            return
        if !isBitwise then
          if ← tryWithHeartbeats 50000 (bvArithCore (grindCap? := some bvSolveGrindMaxHB)) then
            return
        if changed && !deferBitwise then
          if ← tryGrindCapped (if isBitwise then bvSolveBitwiseGrindMaxHB else bvSolveGrindMaxHB) then
            return
          unless ← tryWithHeartbeats 5000 (bvBitsCore (alreadyPruned := true)) do
            throwError "Tier 4a full-pure bv_bits failed"
        else
          throwError "Tier 4a full-pure did not close goal") then
      return
    if ← tryTier "Tier 4b (full pure bv_normalize+hybrid)" 40000 (do
        evalTactic (← `(tactic| intros))
        if (← getGoals).isEmpty then return
        pruneSpatialOnlyMainGoal
        let snap0 ← snapshotMainGoal
        evalTactic (← `(tactic| try bv_normalize))
        if (← getGoals).isEmpty then return
        if ← Addr.tryFastRflGoal? then return
        unless ← mainGoalChangedFrom snap0 do
          throwError "Tier 4b full-pure bv_normalize no-op"
        let tgt ← (← getMainGoal).withContext do instantiateMVars (← (← getMainGoal).getType)
        let isBitwise ← do
          if hasNonLinearBitwiseOp snap0.2.1 || hasNonLinearBitwiseOp tgt then
            pure true
          else if snap0.2.1.isConstOf ``False then
            goalHasNonLinearBitwiseOp
          else
            pure false
        let deferBitwise :=
          isBitwise && canUseKernelSat && !(hasBitVecMulOp snap0.2.1 || (← goalHasBitVecMulOp))
        if deferBitwise then
          tier4DeferredRef.set true
        if !isBitwise then
          if ← tryWithHeartbeats 25000 (bvArithCore (grindCap? := some bvSolveGrindMaxHB)) then
            return
        if !deferBitwise then
          if ← tryGrindCapped (if isBitwise then bvSolveBitwiseGrindMaxHB else bvSolveGrindMaxHB) then
            return
          unless ← tryWithHeartbeats 5000 (bvBitsCore (alreadyPruned := true)) do
            throwError "Tier 4b full-pure bv_bits failed"
        else
          throwError "Tier 4b full-pure deferred bitwise goal to bv_kernel") then
      return
  -- Tier 5: direct proof-term AIG + trimmed-LRAT kernel reconstructor (`bv_kernel`)
  if canUseKernelSat then
    if ← tryTier "Tier 5 (bv_kernel)" 250000 (do
        let g ← getMainGoal
        ProofLib.BV.KernelSat.Meta.bvKernelGoal g (useNormalize := true)
          (timeoutMsOverride? := some 5000)
        setGoals []) then
      return
  -- Tier 6: proof-producing custom BV+LIA+EUF SMT solver + zero-TCB importer (`bv_smt`)
  let useSmtOpt := useSat && proofLib.bv.useSmt.get (← getOptions)
  if useSmtOpt then
    if ← tryTier "Tier 6 (bv_smt)" 250000 (do
        let g ← getMainGoal
        ProofLib.BV.BvSmt.bvSmtGoal g (timeoutMsOverride? := some 2000)
        setGoals []) then
      return
  -- Post-Tier-6 fallback: entered only when Tier 4a/4b deferred a bitwise goal to `bv_kernel`
  -- (`isBitwise && canUseKernelSat`) and both Tier 5 (`bv_kernel`) and Tier 6 (`bv_smt`)
  -- failed (e.g. mixed `Nat`/`BitVec`/`ConditionHolds`/non-bitblastable goals).
  if ← tier4DeferredRef.get then
    let runDeferredTier4 (fullPure : Bool) : TacticM Bool := do
      let mode := if fullPure then "full pure" else "pruned"
      let prepContext : TacticM Unit :=
        if fullPure then pruneSpatialOnlyMainGoal else pruneMainGoalForBvSolve didPruneRef
      if ← tryTier s!"Tier 4 (post-SAT {mode} hybrid)" 120000 (do
          evalTactic (← `(tactic| intros))
          if (← getGoals).isEmpty then return
          prepContext
          evalTactic (← `(tactic| try simp only [bv_norm] at *))
          if (← getGoals).isEmpty then return
          let disjChanged ← bvDisjointOrCore
          evalTactic (← `(tactic| try simp only [bv_norm] at *))
          if (← getGoals).isEmpty then return
          if ← tryFastTrivialMain? then return
          if disjChanged then
            if ← tryWithHeartbeats 25000 (evalTactic (← `(tactic| with_reducible bv_omega))) then
              return
          if ← tryWithHeartbeats 45000 (bvArithCore (grindCap? := some 30000)) then
            return
          if ← tryWithHeartbeats 50000 (evalTactic (← `(tactic| grind))) then
            return
          unless ← tryWithHeartbeats 15000 (bvBitsCore (alreadyPruned := true)) do
            throwError "Tier 4a post-SAT deferred hybrid failed") then
        return true
      if ← tryTier s!"Tier 4b (post-SAT {mode} bv_normalize+hybrid)" 90000 (do
          evalTactic (← `(tactic| intros))
          if (← getGoals).isEmpty then return
          prepContext
          let snap0 ← snapshotMainGoal
          evalTactic (← `(tactic| try bv_normalize))
          if (← getGoals).isEmpty then return
          if ← Addr.tryFastRflGoal? then return
          unless ← mainGoalChangedFrom snap0 do
            throwError "Tier 4b post-SAT bv_normalize no-op"
          if ← tryWithHeartbeats 30000 (bvArithCore (grindCap? := some 20000)) then
            return
          if ← tryWithHeartbeats 40000 (evalTactic (← `(tactic| grind))) then
            return
          unless ← tryWithHeartbeats 15000 (bvBitsCore (alreadyPruned := true)) do
            throwError "Tier 4b post-SAT deferred hybrid failed") then
        return true
      if ← tryTier s!"Tier 3b (post-SAT {mode} grind)" 20000 (do
          evalTactic (← `(tactic| intros))
          if (← getGoals).isEmpty then return
          prepContext
          if ← goalHasEvalBitfieldOrFlags then
            evalTactic (← `(tactic| try simp only [AtomSep.BV.bvEvalBitfieldSimproc, bv_norm] at *))
            if (← getGoals).isEmpty then return
          unless ← tryGrindCapped bvSolveBitwiseGrindMaxHB do
            throwError "Tier 3b post-SAT deferred grind failed") then
        return true
      return false
    if ← runDeferredTier4 (fullPure := false) then
      return
    if ← didPruneRef.get then
      if ← runDeferredTier4 (fullPure := true) then
        return
  if useSmtOpt then
    throwError "bv_solve: all kernel tiers (0–6) failed to close the goal"
  throwError "bv_solve: all kernel tiers (0–5) failed to close the goal"

/-- Tiered purely-kernel `BitVec` solver (`[propext, Classical.choice, Quot.sound]` only). -/
elab "bv_solve" : tactic => bvSolveCore (useSat := true)

/-- Fast purely-in-Lean variant of `bv_solve` (Tiers 0–4 only, never invokes `bv_kernel`). -/
elab "bv_solve_fast" : tactic => bvSolveCore (useSat := false)

end AtomSep.BV

end
