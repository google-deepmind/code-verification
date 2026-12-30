/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.D2DModel

/-!
# `ryu::pretty::format64` Step 3: exponent certificates (`CaseStudies.Ryu.Proofs.Format64.Step3Cert`)

- **Role**: `Role::Proof` (untrusted). Pure facts about the 32-bit exponent arithmetic of the
  Step 3 branches of `ryu::pretty::format64`, in the `BitVec` shape symbolic execution produces:
  the decimal exponent `q`, the table index, the shift `j` of `mul_shift_64` (`64 ≤ j < 128`) and
  the table bounds.
- **Key Exports**: `pos_q_bv`, `pos_j_bv`, `pos_bounds`, `shl4_ofNat`, `ule_ofNat32`,
  `pow5InvSplit_lt`, `pow5Split_lt`, `mp_toNat`, `mm_toNat`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu

/-! ## Generic -/

theorem truncate32_ofNat64 (x : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide)]

theorem shl4_ofNat (q : Nat) (hq : q < 2 ^ 28) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 q) <<< 4 = BitVec.ofNat 64 (16 * q) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : q < 2 ^ 32), Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]
  omega

theorem ule_ofNat32 (c q : Nat) (hc : c < 2 ^ 32) (hq : q < 2 ^ 32) :
    (BitVec.ofNat 32 c).ule (BitVec.ofNat 32 q) = decide (c ≤ q) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hq]

/-! ## `e2 ≥ 0` -/

/-- `q = log10_pow2(e2) - (e2 > 3)` from `w9 = ((e2 * 78913) >> 18) - (e2 > 3)`. -/
theorem pos_q_bv (e2 : Nat) (he2 : e2 < 970) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64
        (0#32 + BitVec.truncate 32 (BitVec.ofNat 64 e2) * 78913#32) >>> 18) -
      if (BitVec.truncate 32 (BitVec.ofNat 64 e2)).ule 3#32 = true then 0#32 else 1#32) =
      BitVec.ofNat 32 (log10Pow2 e2 - if 3 < e2 then 1 else 0) := by
  rw [truncate32_ofNat64]
  have hule : (BitVec.ofNat 32 e2).ule 3#32 = decide (e2 ≤ 3) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : e2 < 2 ^ 32)]
  rw [hule]
  unfold log10Pow2
  apply BitVec.eq_of_toNat_eq
  by_cases h3 : e2 ≤ 3
  · simp only [h3, decide_true, ite_true, show ¬(3 < e2) by omega, ite_false,
      BitVec.toNat_sub, BitVec.truncate_eq_setWidth,
      BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.zero_mod, Nat.zero_add, Nat.reducePow,
      Nat.reduceMod, Nat.mod_eq_of_lt (show e2 < 4294967296 by omega),
      Nat.mod_eq_of_lt (show e2 * 78913 < 4294967296 by omega),
      Nat.mod_eq_of_lt (show e2 * 78913 < 18446744073709551616 by omega)]
    rw [Nat.mul_comm e2 78913]
    omega
  · simp only [h3, decide_false, Bool.false_eq_true, ite_false, show 3 < e2 by omega, ite_true,
      BitVec.toNat_sub, BitVec.truncate_eq_setWidth,
      BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.zero_mod, Nat.zero_add, Nat.reducePow,
      Nat.reduceMod, Nat.mod_eq_of_lt (show e2 < 4294967296 by omega),
      Nat.mod_eq_of_lt (show e2 * 78913 < 4294967296 by omega),
      Nat.mod_eq_of_lt (show e2 * 78913 < 18446744073709551616 by omega)]
    rw [Nat.mul_comm e2 78913]
    omega

/-- `q` of the `e2 ≥ 0` branch. -/
abbrev f64PosQ (e2 : Nat) : Nat := log10Pow2 e2 - if 3 < e2 then 1 else 0

/-- `j = 125 + pow5bits q - 1 + q - e2` of the `e2 ≥ 0` branch. -/
abbrev f64PosJ (e2 : Nat) : Nat := 125 + pow5bits (f64PosQ e2) - 1 + f64PosQ e2 - e2

/-- Per-exponent check of the `e2 ≥ 0` ranges and of the 32-bit shift computation. -/
@[expose] def posExpOk (e2 : Nat) : Bool :=
  decide (f64PosQ e2 < 292) && decide (64 ≤ f64PosJ e2) && decide (f64PosJ e2 < 128) &&
    (BitVec.ofNat 32 (f64PosQ e2) - BitVec.ofNat 32 e2 +
        (0#32 + BitVec.ofNat 32 (f64PosQ e2) * 1217359#32) >>> 19 + 125#32 ==
      BitVec.ofNat 32 (f64PosJ e2))

theorem posExpOk_all : ∀ e2 < 970, posExpOk e2 = true := by decide +kernel

/-- Ranges of `q` and `j` for `e2 < 970`. -/
theorem pos_bounds (e2 : Nat) (he2 : e2 < 970) :
    f64PosQ e2 < 292 ∧ 64 ≤ f64PosJ e2 ∧ f64PosJ e2 < 128 := by
  have h := posExpOk_all e2 he2
  simp only [posExpOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-- The shift `w10 = q - e2 + (q * 1217359 >> 19) + 125` of `mul_shift_64`. -/
theorem pos_j_bv (e2 : Nat) (he2 : e2 < 970) :
    BitVec.ofNat 32 (f64PosQ e2) - BitVec.truncate 32 (BitVec.ofNat 64 e2) +
        (0#32 + BitVec.ofNat 32 (f64PosQ e2) * 1217359#32) >>> 19 + 125#32 =
      BitVec.ofNat 32 (f64PosJ e2) := by
  have h := posExpOk_all e2 he2
  simp only [posExpOk, Bool.and_eq_true, beq_iff_eq] at h
  rw [truncate32_ofNat64]
  exact h.2

/-! ## Table entries and multipliers -/

private def checkAllLt (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p n && checkAllLt p n

private theorem checkAllLt_spec {p : Nat → Bool} {n : Nat}
    (h : checkAllLt p n = true) {k : Nat} (hk : k < n) : p k = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [checkAllLt, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

private theorem pow5InvSplit_hi_lt_all :
    checkAllLt (fun q => decide ((pow5InvSplit q).2 < 2 ^ 64)) 342 = true := by
  decide +kernel

private theorem pow5Split_hi_lt_all :
    checkAllLt (fun i => decide ((pow5Split i).2 < 2 ^ 64)) 326 = true := by
  decide +kernel

theorem pow5InvSplit_lt (q : Nat) (hq : q < 342) :
    (pow5InvSplit q).1 < 2 ^ 64 ∧ (pow5InvSplit q).2 < 2 ^ 64 :=
  ⟨Nat.mod_lt _ (by decide), of_decide_eq_true (checkAllLt_spec pow5InvSplit_hi_lt_all hq)⟩

theorem pow5Split_lt (i : Nat) (hi : i < 326) :
    (pow5Split i).1 < 2 ^ 64 ∧ (pow5Split i).2 < 2 ^ 64 :=
  ⟨Nat.mod_lt _ (by decide), of_decide_eq_true (checkAllLt_spec pow5Split_hi_lt_all hi)⟩

/-- `mp = mv | 2 = 4 * m2 + 2`. -/
theorem mp_toNat (m2 : Nat) (hm : m2 < 2 ^ 60) :
    (BitVec.ofNat 64 (4 * m2) ||| 2#64).toNat = 4 * m2 + 2 := by
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    show 2 % 2 ^ 64 = 2 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  match i with
  | 0 =>
    simp only [Nat.testBit_zero]
    have h1 : (4 * m2) % 2 = 0 := by omega
    have h2 : (4 * m2 + 2) % 2 = 0 := by omega
    simp [h1, h2]
  | 1 =>
    simp only [Nat.testBit_succ, Nat.testBit_zero]
    have h1 : (4 * m2) / 2 % 2 = 0 := by omega
    simp [h1]
    omega
  | j + 2 =>
    simp only [Nat.testBit_succ]
    rw [show (4 * m2 + 2) / 2 / 2 = (4 * m2) / 2 / 2 by omega]
    simp

/-- `mm = mv + sxtw(!mm_shift) = 4 * m2 - 1 - mm_shift` (`mm_shift ≤ 1`, `m2 ≥ 1`). -/
theorem mm_toNat (m2 mms : Nat) (hm : m2 < 2 ^ 60) (hm1 : 1 ≤ m2) (hs : mms ≤ 1) :
    (BitVec.ofNat 64 (4 * m2) + BitVec.signExtend 64 (BitVec.truncate 32
      (~~~BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 mms))))).toNat =
      4 * m2 - 1 - mms := by
  rcases (by omega : mms = 0 ∨ mms = 1) with h | h <;> subst h
  · have h : (BitVec.signExtend 64 (BitVec.truncate 32 (~~~BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 0))))).toNat = 2 ^ 64 - 1 := by decide
    rw [BitVec.toNat_add, h, BitVec.toNat_ofNat]
    omega
  · have h : (BitVec.signExtend 64 (BitVec.truncate 32 (~~~BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 1))))).toNat = 2 ^ 64 - 2 := by decide
    rw [BitVec.toNat_add, h, BitVec.toNat_ofNat]
    omega

end CaseStudies.Ryu
