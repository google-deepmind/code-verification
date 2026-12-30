/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.D2DModel

/-!
# `ryu::pretty::format64` Step 3, `e2 < 0`: exponent certificates (`CaseStudies.Ryu.Proofs.Format64.Step3NegCert`)

- **Role**: `Role::Proof` (untrusted). Pure facts about the 32-bit exponent arithmetic of the
  `e2 < 0` branch of `ryu::pretty::format64` (`me2 = -e2`, `1 ≤ me2 ≤ 1076`), in the `BitVec`
  shape symbolic execution produces: `q = log10_pow5(me2) - (me2 > 1)`, the table index
  `i = me2 - q`, the shift `j = q + 125 - pow5bits(i)` of `mul_shift_64` (`64 ≤ j < 128`) and
  `e10 = q - me2`.
- **Key Exports**: `f64s3NegQ`, `negI`, `f64s3NegJ`, `negExpOk_all`, `neg_q_bv`, `neg_i_bv`,
  `neg_bounds`, `d2dStep3Neg_eq`, `neg_bics`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu

/-- `q` of the `e2 < 0` branch. -/
abbrev f64s3NegQ (me2 : Nat) : Nat := log10Pow5 me2 - if 1 < me2 then 1 else 0

/-- The table index `i = -e2 - q` of the `e2 < 0` branch. -/
abbrev negI (me2 : Nat) : Nat := me2 - f64s3NegQ me2

/-- The shift `j = q - (pow5bits(i) - 125)` of the `e2 < 0` branch. -/
abbrev f64s3NegJ (me2 : Nat) : Nat := f64s3NegQ me2 + 125 - pow5bits (negI me2)

/-- `w9 = ((e2 * -732923) >> 20) - (e2 != -1)` (the 32-bit `q` of the `e2 < 0` branch). -/
abbrev negQ32 (me2 : Nat) : BitVec 32 :=
  BitVec.truncate 32 (BitVec.zeroExtend 64
      (0#32 + BitVec.ofInt 32 (-(me2 : Int)) * 4294234373#32) >>> 20) -
    if (BitVec.ofInt 32 (-(me2 : Int)) + 1#32 == 0#32) = true then 0#32 else 1#32

/-- Per-exponent check of the `e2 < 0` ranges and of the 32-bit exponent computations. -/
@[expose] def negExpOk (me2 : Nat) : Bool :=
  decide (negI me2 < 326) && decide (64 ≤ f64s3NegJ me2) && decide (f64s3NegJ me2 < 128) &&
    decide (f64s3NegQ me2 < 2 ^ 28) &&
    (negQ32 me2 == BitVec.ofNat 32 (f64s3NegQ me2)) &&
    (0#32 - (BitVec.ofNat 32 (f64s3NegQ me2) + BitVec.ofInt 32 (-(me2 : Int))) ==
      BitVec.ofNat 32 (negI me2)) &&
    ((BitVec.zeroExtend 64 (BitVec.ofNat 32 (f64s3NegQ me2) + BitVec.ofInt 32 (-(me2 : Int)))).setWidth
        32 == BitVec.ofInt 32 ((f64s3NegQ me2 : Int) - (me2 : Int)))

theorem negExpOk_all : ∀ me2 < 1077, 1 ≤ me2 → negExpOk me2 = true := by decide +kernel

private theorem negExpOk_of (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076) :
    (negI me2 < 326 ∧ 64 ≤ f64s3NegJ me2 ∧ f64s3NegJ me2 < 128 ∧ f64s3NegQ me2 < 2 ^ 28) ∧
    negQ32 me2 = BitVec.ofNat 32 (f64s3NegQ me2) ∧
    0#32 - (BitVec.ofNat 32 (f64s3NegQ me2) + BitVec.ofInt 32 (-(me2 : Int))) =
      BitVec.ofNat 32 (negI me2) ∧
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 (f64s3NegQ me2) + BitVec.ofInt 32 (-(me2 : Int)))).setWidth
        32 = BitVec.ofInt 32 ((f64s3NegQ me2 : Int) - (me2 : Int)) := by
  have h := negExpOk_all me2 (by omega) h1
  simp only [negExpOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2⟩, h.1.1.2, h.1.2, h.2⟩

/-- Ranges of `i`, `j` and `q` for `1 ≤ me2 ≤ 1076`. -/
theorem neg_bounds (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076) :
    negI me2 < 326 ∧ 64 ≤ f64s3NegJ me2 ∧ f64s3NegJ me2 < 128 ∧ f64s3NegQ me2 < 2 ^ 28 :=
  (negExpOk_of me2 h1 h2).1

theorem neg_q_bv (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64
        (0#32 + BitVec.ofInt 32 (-(me2 : Int)) * 4294234373#32) >>> 20) -
      if (BitVec.ofInt 32 (-(me2 : Int)) + 1#32 == 0#32) = true then 0#32 else 1#32) =
      BitVec.ofNat 32 (f64s3NegQ me2) :=
  (negExpOk_of me2 h1 h2).2.1

theorem neg_i_bv (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076) :
    0#32 - (BitVec.ofNat 32 (f64s3NegQ me2) + BitVec.ofInt 32 (-(me2 : Int))) =
      BitVec.ofNat 32 (negI me2) :=
  (negExpOk_of me2 h1 h2).2.2.1

theorem neg_e10_bv (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 (f64s3NegQ me2) + BitVec.ofInt 32 (-(me2 : Int)))).setWidth
        32 = BitVec.ofInt 32 ((f64s3NegQ me2 : Int) - (me2 : Int)) :=
  (negExpOk_of me2 h1 h2).2.2.2

theorem neg_addr (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 (negI me2)) <<< 4 = BitVec.ofNat 64 (16 * negI me2) := by
  have hi : negI me2 < 326 := (neg_bounds me2 h1 h2).1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : negI me2 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : negI me2 < 2 ^ 64)]
  omega

theorem add_ofNat_add8 (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 k + 8#64 = a + BitVec.ofNat 64 (k + 8) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-- The 32-bit shift `w3 = q - ((q + e2) * 65891505 >>> 19) + 124` of the `e2 < 0` branch. It
    agrees with `j` modulo `128` (only the low 7 bits are used). -/
abbrev negJ32 (me2 : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (f64s3NegQ me2) -
      (0#32 + (BitVec.ofNat 32 (f64s3NegQ me2) + BitVec.ofInt 32 (-(me2 : Int))) * 65891505#32) >>>
        19 + 124#32

/-- Per-exponent check of the shift `w3 ≡ j (mod 128)`. -/
@[expose] def negJOk (me2 : Nat) : Bool := (negJ32 me2).toNat % 128 == f64s3NegJ me2

theorem negJOk_all : ∀ me2 < 1077, 1 ≤ me2 → negJOk me2 = true := by decide +kernel

theorem neg_j_mod (me2 : Nat) (h1 : 1 ≤ me2) (h2 : me2 ≤ 1076) :
    (negJ32 me2).toNat % 128 = f64s3NegJ me2 := by
  have h := negJOk_all me2 (by omega) h1
  simpa only [negJOk, beq_iff_eq] using h

/-! ## The model -/

/-- One `mul_shift_64` lane of the `e2 < 0` branch. -/
abbrev negV (m me2 : Nat) : Nat := mulShift64 m (pow5Split (negI me2)) (f64s3NegJ me2)

theorem d2dStep3Neg_eq (me2 m2 mms : Nat) (ab : Bool) :
    d2dStep3Neg me2 m2 mms ab =
      if f64s3NegQ me2 ≤ 1 then
        if ab then
          ⟨negV (4 * m2) me2, negV (4 * m2 + 2) me2, negV (4 * m2 - 1 - mms) me2,
            (f64s3NegQ me2 : Int) - (me2 : Int), mms == 1, true⟩
        else
          ⟨negV (4 * m2) me2, wsub64 (negV (4 * m2 + 2) me2) 1, negV (4 * m2 - 1 - mms) me2,
            (f64s3NegQ me2 : Int) - (me2 : Int), false, true⟩
      else if f64s3NegQ me2 < 63 then
        ⟨negV (4 * m2) me2, negV (4 * m2 + 2) me2, negV (4 * m2 - 1 - mms) me2,
          (f64s3NegQ me2 : Int) - (me2 : Int), false, multipleOfPowerOf2 (4 * m2) (f64s3NegQ me2)⟩
      else
        ⟨negV (4 * m2) me2, negV (4 * m2 + 2) me2, negV (4 * m2 - 1 - mms) me2,
          (f64s3NegQ me2 : Int) - (me2 : Int), false, false⟩ := rfl

/-! ## Bits -/

theorem neg_ofNat_sub_wsub (a c : Nat) (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 c = BitVec.ofNat 64 (wsub64 a c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, wsub64, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hc]
  omega

theorem ofNat_and1 (m : Nat) (hm : m < 2 ^ 64) :
    BitVec.ofNat 64 m &&& 1#64 = BitVec.ofNat 64 (m % 2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1#64).toNat = 1 := rfl
  rw [BitVec.toNat_and, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    Nat.mod_eq_of_lt (by omega : m % 2 < 2 ^ 64), Nat.and_one_is_mod]

theorem not_allOnes_shl (q : Nat) (hq : q < 64) :
    ~~~(BitVec.allOnes 64 <<< q) = BitVec.ofNat 64 (2 ^ q - 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : k < q <;> simp [h, hk] <;> omega

/-- `bics xzr, x12, x13` with `x13 = -1 << q` tests `multiple_of_power_of_2(x12, q)`. -/
theorem neg_bics {c : BitVec 64} (v q : Nat) (hv : v < 2 ^ 64) (hq : q < 64)
    (hc : c = BitVec.allOnes 64) :
    (BitVec.ofNat 64 v &&& ~~~(c <<<
        ((BitVec.zeroExtend 64 (BitVec.ofNat 32 q)).toNat % 64)) == 0#64) =
      multipleOfPowerOf2 v q := by
  have hqn : (BitVec.zeroExtend 64 (BitVec.ofNat 32 q)).toNat % 64 = q := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hp : 2 ^ q ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [hqn, hc, not_allOnes_shl q hq, multipleOfPowerOf2]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega : 2 ^ q - 1 < 2 ^ 64),
    Nat.and_two_pow_sub_one_eq_mod]

end CaseStudies.Ryu
