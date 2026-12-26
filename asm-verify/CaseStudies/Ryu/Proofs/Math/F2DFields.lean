/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.F2DEquivStep4
public import CaseStudies.Ryu.Proofs.Math.Declarative
public import CaseStudies.Ryu.Proofs.Math.ChooseDecimalBounds

/-!
# `binary32` fields for the `f2d` bridge (`CaseStudies.Ryu.Proofs.F2DFields`)

- **Role**: `Role::Proof` (untrusted). Relates the spec's parameters of `chooseDecimal32` (`mOf`,
  `eOf`, `shOf` on `fpFormat32`) to the raw fields `mant = x.toNat % 2^23`,
  `exp = x.toNat / 2^23 % 2^8` used by `f2d32`, and rewrites `chooseDecimal32 x` as the spec tail
  `specFinal (shrinkInterval10 …)` of the scaled interval (`chooseDecimal32_eq_tail`).
- **Key Exports**: `fin32_iff`, `F2DFields.f2dExOf`, `F2DFields.m2_bounds`,
  `F2DFields.chooseDecimal32_eq_tail`, `F2DFields.chooseDecimal32_bounds_fields`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu
namespace F2DFields

open AsmCore RyuMath

/-- `max(exp, 1)`. -/
@[expose] def f2dExOf (exp : Nat) : Nat := if exp = 0 then 1 else exp

theorem f2dStep3_eq (mant exp : Nat) : f2dStep3 mant exp =
    if 152 ≤ f2dExOf exp then
      f2dStep3Pos (f2dExOf exp - 152) (f2dM2 mant exp) (f2dMmShift mant exp)
        (f2dM2 mant exp % 2 == 0)
    else
      f2dStep3Neg (152 - f2dExOf exp) (f2dM2 mant exp) (f2dMmShift mant exp)
        (f2dM2 mant exp % 2 == 0) := rfl

theorem m2_bounds (mant exp : Nat) (hm : mant < 2 ^ 23) (_he : exp < 255)
    (hnz : mant ≠ 0 ∨ exp ≠ 0) :
    1 ≤ f2dM2 mant exp ∧ f2dM2 mant exp < 2 ^ 24 ∧ f2dMmShift mant exp ≤ 1 ∧
      (f2dMmShift mant exp = 0 → f2dM2 mant exp = 2 ^ 23) := by
  have h23 : (2 : Nat) ^ 23 = 8388608 := by decide
  have h24 : (2 : Nat) ^ 24 = 16777216 := by decide
  rw [h23] at hm ⊢; rw [h24]
  unfold f2dM2 f2dMmShift
  split <;> split <;> omega

theorem exOf_bounds (exp : Nat) (he : exp < 255) : 1 ≤ f2dExOf exp ∧ f2dExOf exp < 255 := by
  unfold f2dExOf; split <;> omega

/-! ## 1. Bit fields -/

theorem absRaw32 (x : BitVec 32) : absRaw fpFormat32 x.toNat = x.toNat % 2 ^ 31 := by
  rw [absRaw_eq_mod]; rfl

theorem div_mod31 (r : Nat) : r % 2 ^ 31 / 2 ^ 23 = r / 2 ^ 23 % 2 ^ 8 := by
  rw [show (2 : Nat) ^ 31 = 2 ^ 23 * 2 ^ 8 by rw [← Nat.pow_add], Nat.mod_mul_right_div_self]

theorem mod_mod31 (r : Nat) : r % 2 ^ 31 % 2 ^ 23 = r % 2 ^ 23 :=
  Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 2 (by omega))

theorem mOf32 (x : BitVec 32) :
    mOf fpFormat32 x.toNat = f2dM2 (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8) := by
  unfold mOf gridSig f2dM2
  rw [absRaw32]
  show (if x.toNat % 2 ^ 31 / 2 ^ 23 = 0 then x.toNat % 2 ^ 31 % 2 ^ 23
    else 2 ^ 23 + x.toNat % 2 ^ 31 % 2 ^ 23) = _
  rw [div_mod31, mod_mod31]

theorem eOf32 (x : BitVec 32) :
    eOf fpFormat32 x.toNat - 2 = (f2dExOf (x.toNat / 2 ^ 23 % 2 ^ 8) : Int) - 152 := by
  have hμ : fpFormat32.minExp2 = -149 := by decide
  unfold eOf gridExp f2dExOf
  rw [absRaw32, hμ]
  show (if x.toNat % 2 ^ 31 / 2 ^ 23 = 0 then (-149 : Int)
    else -149 + ((x.toNat % 2 ^ 31 / 2 ^ 23 : Nat) : Int) - 1) - 2 = _
  rw [div_mod31]
  split <;> omega

theorem shOf32 (x : BitVec 32) :
    shOf fpFormat32 x.toNat = f2dMmShift (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8) := by
  unfold shOf f2dMmShift
  rw [absRaw32]
  show (if x.toNat % 2 ^ 31 % 2 ^ 23 = 0 ∧ x.toNat % 2 ^ 31 / 2 ^ 23 > 1 then 0 else 1) = _
  rw [div_mod31, mod_mod31]
  split <;> split <;> omega

theorem unpack32_snd (x : BitVec 32) :
    (fpFormat32.unpackRaw x.toNat).2 = (x.toNat / 2 ^ 23 % 2 ^ 8, x.toNat % 2 ^ 23) := by
  rw [← unpackRaw_absRaw_snd, unpackRaw_eq_of_lt fpFormat32 (absRaw_lt _ _), absRaw32]
  show (x.toNat % 2 ^ 31 / 2 ^ 23, x.toNat % 2 ^ 31 % 2 ^ 23) = _
  rw [div_mod31, mod_mod31]

/-! ## 2. `chooseDecimal32` as the spec tail -/

theorem chooseFin_eq_specFinal (wl vc wh : Nat) (k0 : Int) :
    chooseFin wl vc wh k0 = specFinal (shrinkInterval10 1200 wl vc wh k0 0 true) := rfl

/-- `chooseDecimal32 x` is the spec tail of the scaled interval of the raw fields. -/
theorem chooseDecimal32_eq_tail (x : BitVec 32) :
    chooseDecimal32 x =
      specFinal (shrinkInterval10 1200
        (wlOf (f2dM2 (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8))
          (f2dMmShift (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8))
          ((f2dExOf (x.toNat / 2 ^ 23 % 2 ^ 8) : Int) - 152))
        (4 * f2dM2 (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8) *
          scaleNat ((f2dExOf (x.toNat / 2 ^ 23 % 2 ^ 8) : Int) - 152))
        (whOf (f2dM2 (x.toNat % 2 ^ 23) (x.toNat / 2 ^ 23 % 2 ^ 8))
          ((f2dExOf (x.toNat / 2 ^ 23 % 2 ^ 8) : Int) - 152))
        (scaleExp ((f2dExOf (x.toNat / 2 ^ 23 % 2 ^ 8) : Int) - 152)) 0 true) := by
  unfold chooseDecimal32
  rw [chooseDecimal_eq, mOf32, eOf32, shOf32, chooseFin_eq_specFinal]

/-- `scaleNat` / `scaleExp` for `e2 = ex - 152 ≥ 0`. -/
theorem scale_pos (ex : Nat) (h : 152 ≤ ex) :
    scaleNat ((ex : Int) - 152) = 2 ^ (ex - 152) ∧ scaleExp ((ex : Int) - 152) = 0 := by
  have hE : (ex : Int) - 152 = ((ex - 152 : Nat) : Int) := by omega
  rw [hE]
  unfold scaleNat scaleExp
  constructor
  · split
    · simp
    · omega
  · split <;> omega

/-- `scaleNat` / `scaleExp` for `e2 = ex - 152 < 0`. -/
theorem scale_neg (ex : Nat) (h : ex < 152) :
    scaleNat ((ex : Int) - 152) = 5 ^ (152 - ex) ∧
      scaleExp ((ex : Int) - 152) = -((152 - ex : Nat) : Int) := by
  have hE : (ex : Int) - 152 = -((152 - ex : Nat) : Int) := by omega
  rw [hE, scaleNat_neg]
  refine ⟨rfl, ?_⟩
  unfold scaleExp; split <;> omega

/-! ## 3. Raw fields of an `f32` built from `(mant, exp)` -/

theorem exists_fields (mant exp : Nat) (hm : mant < 2 ^ 23) (he : exp < 255) :
    ∃ x : BitVec 32, x.toNat % 2 ^ 23 = mant ∧ x.toNat / 2 ^ 23 % 2 ^ 8 = exp := by
  have h23 : (2 : Nat) ^ 23 = 8388608 := by decide
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have h8 : (2 : Nat) ^ 8 = 256 := by decide
  have hlt : exp * 2 ^ 23 + mant < 2 ^ 32 := by
    rw [h23, h32]; rw [h23] at hm; omega
  obtain ⟨x, hx⟩ : ∃ x : BitVec 32, x.toNat = exp * 2 ^ 23 + mant :=
    ⟨BitVec.ofNat 32 (exp * 2 ^ 23 + mant), by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]⟩
  refine ⟨x, ?_, ?_⟩ <;> rw [hx]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hm,
      Nat.zero_add, Nat.mod_eq_of_lt (by rw [h8]; omega)]

end F2DFields

open AsmCore F2DFields RyuMath

/-- The `fpFormat32` finite non-zero predicates on `x` are exactly the raw-field conditions
    `exp < 255` and `(mant, exp) ≠ (0, 0)` used by `f2d`. -/
theorem fin32_iff (x : BitVec 32) :
    ((!fpFormat32.isNaNRaw x.toNat) = true ∧ (!fpFormat32.isInfRaw x.toNat) = true ∧
        (!fpFormat32.isZeroRaw x.toNat) = true) ↔
      (x.toNat / 2 ^ 23 % 2 ^ 8 < 255 ∧
        (x.toNat % 2 ^ 23 ≠ 0 ∨ x.toNat / 2 ^ 23 % 2 ^ 8 ≠ 0)) := by
  have h := unpack32_snd x
  have hmax : fpFormat32.maxExp = 255 := by decide
  have hlt : x.toNat / 2 ^ 23 % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide)
  unfold FpFormat.isNaNRaw FpFormat.isInfRaw FpFormat.isZeroRaw
  rcases hu : fpFormat32.unpackRaw x.toNat with ⟨s, ex, fr⟩
  rw [hu] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hex, hfr⟩ := h
  subst hex hfr
  rw [hmax]
  generalize x.toNat / 2 ^ 23 % 2 ^ 8 = E at *
  generalize x.toNat % 2 ^ 23 = Fr at *
  by_cases hE : E = 255 <;> by_cases hF : Fr = 0 <;> by_cases h0 : E = 0 <;>
    simp [hE, hF, h0] <;> omega

namespace F2DFields

/-- W1's range of `chooseDecimal32`, stated on raw fields. -/
theorem chooseDecimal32_bounds_fields (x : BitVec 32) (he : x.toNat / 2 ^ 23 % 2 ^ 8 < 255)
    (hnz : x.toNat % 2 ^ 23 ≠ 0 ∨ x.toNat / 2 ^ 23 % 2 ^ 8 ≠ 0) :
    1 ≤ (chooseDecimal32 x).1 ∧ (chooseDecimal32 x).1 < 10 ^ 9 ∧
      -45 ≤ (chooseDecimal32 x).2 ∧ (chooseDecimal32 x).2 ≤ 38 := by
  obtain ⟨hnan, hinf, hzero⟩ := (fin32_iff x).mpr ⟨he, hnz⟩
  exact chooseDecimal32_bounds x hnan hinf hzero

end F2DFields
end CaseStudies.Ryu
