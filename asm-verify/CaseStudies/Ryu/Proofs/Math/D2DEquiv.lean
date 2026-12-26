/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.D2DEquivNeg
public import CaseStudies.Ryu.Proofs.Math.D2DEquivStep4B
public import CaseStudies.Ryu.Proofs.Math.D2DTablePosA
public import CaseStudies.Ryu.Proofs.Math.D2DTablePosB
public import CaseStudies.Ryu.Proofs.Math.D2DTableNegA
public import CaseStudies.Ryu.Proofs.Math.D2DTableNegB
public import CaseStudies.Ryu.Proofs.Math.Declarative
public import CaseStudies.Ryu.Proofs.Math.ChooseDecimalBounds

/-!
# `d2d` computes `chooseDecimal64` (`CaseStudies.Ryu.Proofs.D2DEquiv`)

- **Role**: `Role::Proof` (untrusted). Bridges the executable model `d2d` of `ryu::d2s::d2d`
  (`D2DModel`) to the spec selector `chooseDecimal64` (`Spec/Model.lean`).
- **Key Exports**:
  - `fin64_iff`: the `fpFormat64` finiteness / non-zero predicates on `x` in terms of the raw
    fields `x.toNat % 2^52` and `x.toNat / 2^52 % 2^11`.
  - `d2d_eq_chooseDecimal64`: `d2d64 x = chooseDecimal64 x` for finite non-zero `x`.
  - `d2dStep3_sane`: `(d2dStep3 mant exp).Sane` for finite non-zero fields.
  - `d2d_bounds`: `1 ≤ d < 10^17` and `-324 ≤ k ≤ 308` for `(d, k) = d2d mant exp`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu
namespace D2DEquiv

open AsmCore RyuMath

/-! ## 1. The certificate tables -/

theorem posFacts_of (e2 : Nat) (h : e2 < 970) : posFacts e2 = true := by
  rcases Nat.lt_or_ge e2 485 with h1 | h1
  · exact checkRange_spec d2DTablePosA_ok (Nat.zero_le _) (by omega)
  · exact checkRange_spec d2DTablePosB_ok h1 (by omega)

theorem negFacts_of (me2 : Nat) (h1 : 1 ≤ me2) (h : me2 < 1077) : negFacts me2 = true := by
  rcases Nat.lt_or_ge me2 539 with h2 | h2
  · exact checkRange_spec d2DTableNegA_ok h1 (by omega)
  · exact checkRange_spec d2DTableNegB_ok h2 (by omega)

/-! ## 2. The model's parameters -/

/-- `max(exp, 1)`. -/
@[expose] def exOf (exp : Nat) : Nat := if exp = 0 then 1 else exp

theorem d2dStep3_eq (mant exp : Nat) : d2dStep3 mant exp =
    if 1077 ≤ exOf exp then
      d2dStep3Pos (exOf exp - 1077) (d2dM2 mant exp) (d2dMmShift mant exp)
        (d2dM2 mant exp % 2 == 0)
    else
      d2dStep3Neg (1077 - exOf exp) (d2dM2 mant exp) (d2dMmShift mant exp)
        (d2dM2 mant exp % 2 == 0) := rfl

theorem m2_bounds (mant exp : Nat) (hm : mant < 2 ^ 52) (_he : exp < 2047)
    (hnz : mant ≠ 0 ∨ exp ≠ 0) :
    1 ≤ d2dM2 mant exp ∧ d2dM2 mant exp < 2 ^ 53 ∧ d2dMmShift mant exp ≤ 1 ∧
      (d2dMmShift mant exp = 0 → d2dM2 mant exp = 2 ^ 52) := by
  have h52 : (2 : Nat) ^ 52 = 4503599627370496 := by decide
  have h53 : (2 : Nat) ^ 53 = 9007199254740992 := by decide
  rw [h52] at hm ⊢; rw [h53]
  unfold d2dM2 d2dMmShift
  split <;> split <;> omega

theorem chooseFin_eq_specTail (wl vc wh : Nat) (k0 : Int) :
    chooseFin wl vc wh k0 = D2DStep4.specTail wl vc wh k0 := rfl

theorem wlOf_eq (m sh : Nat) (e2 : Int) :
    wlOf m sh e2 = D2DStep3.ivWl m sh (scaleNat e2) := by
  unfold wlOf D2DStep3.ivWl D2DStep3.ivL
  by_cases h : m % 2 = 0 <;> simp [h]

theorem whOf_eq (m : Nat) (e2 : Int) : whOf m e2 = D2DStep3.ivWh m (scaleNat e2) := by
  unfold whOf D2DStep3.ivWh D2DStep3.ivH
  by_cases h : m % 2 = 0 <;> simp [h]

/-! ## 3. `d2d` on the raw fields -/

/-- `d2d mant exp` is the format-generic `chooseFin` of the spec interval. -/
theorem d2d_eq_fin (mant exp : Nat) (hm : mant < 2 ^ 52) (he : exp < 2047)
    (hnz : mant ≠ 0 ∨ exp ≠ 0) :
    d2d mant exp =
      chooseFin (wlOf (d2dM2 mant exp) (d2dMmShift mant exp) ((exOf exp : Int) - 1077))
        (4 * d2dM2 mant exp * scaleNat ((exOf exp : Int) - 1077))
        (whOf (d2dM2 mant exp) ((exOf exp : Int) - 1077))
        (scaleExp ((exOf exp : Int) - 1077)) := by
  unfold d2d
  rw [d2dStep3_eq]
  obtain ⟨hM1, hM, hsh, hsh0⟩ := m2_bounds mant exp hm he hnz
  have hex1 : 1 ≤ exOf exp := by unfold exOf; split <;> omega
  have hex2 : exOf exp < 2047 := by unfold exOf; split <;> omega
  generalize d2dM2 mant exp = M at *
  generalize d2dMmShift mant exp = sh at *
  generalize exOf exp = ex at *
  rw [chooseFin_eq_specTail, wlOf_eq, whOf_eq]
  split
  · rename_i hpos
    have hE : (ex : Int) - 1077 = ((ex - 1077 : Nat) : Int) := by omega
    have hsN : scaleNat ((ex - 1077 : Nat) : Int) = 2 ^ (ex - 1077) := by
      unfold scaleNat; split
      · simp
      · omega
    have heN : scaleExp ((ex - 1077 : Nat) : Int) = 0 := by
      unfold scaleExp; split <;> omega
    rw [hE, hsN, heN]
    have H := D2DStep3.pos_hyp M sh (ex - 1077) hM1 hM hsh hsh0 (posFacts_of _ (by omega))
    obtain ⟨N, d0, h4, ht, -⟩ := D2DStep4.step4_eq H
    rw [h4]; exact ht.symm
  · rename_i hneg
    have hE : (ex : Int) - 1077 = -((1077 - ex : Nat) : Int) := by omega
    have heN : scaleExp (-((1077 - ex : Nat) : Int)) = -((1077 - ex : Nat) : Int) := by
      unfold scaleExp; split <;> omega
    rw [hE, scaleNat_neg, heN]
    have H := D2DStep3.neg_hyp M sh (1077 - ex) hM1 hM hsh
      (negFacts_of _ (by omega) (by omega))
    obtain ⟨N, d0, h4, ht, -⟩ := D2DStep4.step4_eq H
    rw [h4]; exact ht.symm

/-- Step 3 satisfies the Step-4 hypotheses for some spec interval. -/
theorem step3_hyp (mant exp : Nat) (hm : mant < 2 ^ 52) (he : exp < 2047)
    (hnz : mant ≠ 0 ∨ exp ≠ 0) :
    ∃ (L C wl wh q : Nat) (k0 : Int),
      D2DStep4.Hyp (d2dStep3 mant exp) (d2dM2 mant exp % 2 == 0) L C wl wh q k0 := by
  rw [d2dStep3_eq]
  obtain ⟨hM1, hM, hsh, hsh0⟩ := m2_bounds mant exp hm he hnz
  have hex1 : 1 ≤ exOf exp := by unfold exOf; split <;> omega
  have hex2 : exOf exp < 2047 := by unfold exOf; split <;> omega
  generalize d2dM2 mant exp = M at *
  generalize d2dMmShift mant exp = sh at *
  generalize exOf exp = ex at *
  split
  · exact ⟨_, _, _, _, _, _,
      D2DStep3.pos_hyp M sh (ex - 1077) hM1 hM hsh hsh0 (posFacts_of _ (by omega))⟩
  · exact ⟨_, _, _, _, _, _,
      D2DStep3.neg_hyp M sh (1077 - ex) hM1 hM hsh (negFacts_of _ (by omega) (by omega))⟩

/-! ## 4. The spec's parameters on `x : BitVec 64` -/

theorem absRaw64 (x : BitVec 64) : absRaw fpFormat64 x.toNat = x.toNat % 2 ^ 63 := by
  rw [absRaw_eq_mod]; rfl

theorem div_mod63 (r : Nat) : r % 2 ^ 63 / 2 ^ 52 = r / 2 ^ 52 % 2 ^ 11 := by
  rw [show (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 by rw [← Nat.pow_add], Nat.mod_mul_right_div_self]

theorem mod_mod63 (r : Nat) : r % 2 ^ 63 % 2 ^ 52 = r % 2 ^ 52 :=
  Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 2 (by omega))

theorem mOf64 (x : BitVec 64) :
    mOf fpFormat64 x.toNat = d2dM2 (x.toNat % 2 ^ 52) (x.toNat / 2 ^ 52 % 2 ^ 11) := by
  unfold mOf gridSig d2dM2
  rw [absRaw64]
  show (if x.toNat % 2 ^ 63 / 2 ^ 52 = 0 then x.toNat % 2 ^ 63 % 2 ^ 52
    else 2 ^ 52 + x.toNat % 2 ^ 63 % 2 ^ 52) = _
  rw [div_mod63, mod_mod63]

theorem eOf64 (x : BitVec 64) :
    eOf fpFormat64 x.toNat - 2 = (exOf (x.toNat / 2 ^ 52 % 2 ^ 11) : Int) - 1077 := by
  have hμ : fpFormat64.minExp2 = -1074 := by decide
  unfold eOf gridExp exOf
  rw [absRaw64, hμ]
  show (if x.toNat % 2 ^ 63 / 2 ^ 52 = 0 then (-1074 : Int)
    else -1074 + ((x.toNat % 2 ^ 63 / 2 ^ 52 : Nat) : Int) - 1) - 2 = _
  rw [div_mod63]
  split <;> omega

theorem shOf64 (x : BitVec 64) :
    shOf fpFormat64 x.toNat = d2dMmShift (x.toNat % 2 ^ 52) (x.toNat / 2 ^ 52 % 2 ^ 11) := by
  unfold shOf d2dMmShift
  rw [absRaw64]
  show (if x.toNat % 2 ^ 63 % 2 ^ 52 = 0 ∧ x.toNat % 2 ^ 63 / 2 ^ 52 > 1 then 0 else 1) = _
  rw [div_mod63, mod_mod63]
  split <;> split <;> omega

theorem unpack64_snd (x : BitVec 64) :
    (fpFormat64.unpackRaw x.toNat).2 = (x.toNat / 2 ^ 52 % 2 ^ 11, x.toNat % 2 ^ 52) := by
  rw [← unpackRaw_absRaw_snd, unpackRaw_eq_of_lt fpFormat64 (absRaw_lt _ _), absRaw64]
  show (x.toNat % 2 ^ 63 / 2 ^ 52, x.toNat % 2 ^ 63 % 2 ^ 52) = _
  rw [div_mod63, mod_mod63]

end D2DEquiv

open AsmCore D2DEquiv RyuMath

/-! ## 5. Exports -/

/-- The `fpFormat64` finite non-zero predicates on `x` are exactly the raw-field conditions
    `exp < 2047` and `(mant, exp) ≠ (0, 0)` used by `d2d`. -/
theorem fin64_iff (x : BitVec 64) :
    ((!fpFormat64.isNaNRaw x.toNat) = true ∧ (!fpFormat64.isInfRaw x.toNat) = true ∧
        (!fpFormat64.isZeroRaw x.toNat) = true) ↔
      (x.toNat / 2 ^ 52 % 2 ^ 11 < 2047 ∧
        (x.toNat % 2 ^ 52 ≠ 0 ∨ x.toNat / 2 ^ 52 % 2 ^ 11 ≠ 0)) := by
  have h := unpack64_snd x
  have hmax : fpFormat64.maxExp = 2047 := by decide
  have hlt : x.toNat / 2 ^ 52 % 2 ^ 11 < 2048 := Nat.mod_lt _ (by decide)
  unfold FpFormat.isNaNRaw FpFormat.isInfRaw FpFormat.isZeroRaw
  rcases hu : fpFormat64.unpackRaw x.toNat with ⟨s, ex, fr⟩
  rw [hu] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hex, hfr⟩ := h
  subst hex hfr
  rw [hmax]
  generalize x.toNat / 2 ^ 52 % 2 ^ 11 = E at *
  generalize x.toNat % 2 ^ 52 = Fr at *
  by_cases hE : E = 2047 <;> by_cases hF : Fr = 0 <;> by_cases h0 : E = 0 <;>
    simp [hE, hF, h0] <;> omega

/-- **`d2d` computes `chooseDecimal64`** on finite non-zero inputs. -/
theorem d2d_eq_chooseDecimal64 (x : BitVec 64)
    (hnan : !fpFormat64.isNaNRaw x.toNat) (hinf : !fpFormat64.isInfRaw x.toNat)
    (hzero : !fpFormat64.isZeroRaw x.toNat) : d2d64 x = chooseDecimal64 x := by
  obtain ⟨he, hnz⟩ := (fin64_iff x).mp ⟨hnan, hinf, hzero⟩
  have hm : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold d2d64 chooseDecimal64
  rw [chooseDecimal_eq, mOf64, eOf64, shOf64, d2d_eq_fin _ _ hm he hnz]

/-- Step 3 of `d2d` is sane (`vmTz → 1 ≤ vm`) on finite non-zero fields. -/
theorem d2dStep3_sane (mant exp : Nat) (hm : mant < 2 ^ 52) (he : exp < 2047)
    (hnz : mant ≠ 0 ∨ exp ≠ 0) : (d2dStep3 mant exp).Sane := by
  obtain ⟨L, C, wl, wh, q, k0, H⟩ := step3_hyp mant exp hm he hnz
  unfold D2DStep3.Sane
  intro hv
  obtain ⟨_, hL⟩ := H.hvmS hv
  rw [H.hvm]
  have hL1 := H.hL1
  exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hL))
    (D2DStep4.ten_pow_pos q)

/-- Range of `d2d` on finite non-zero fields. -/
theorem d2d_bounds (mant exp : Nat) (hm : mant < 2 ^ 52) (he : exp < 2047)
    (hnz : mant ≠ 0 ∨ exp ≠ 0) :
    1 ≤ (d2d mant exp).1 ∧ (d2d mant exp).1 < 10 ^ 17 ∧
      -324 ≤ (d2d mant exp).2 ∧ (d2d mant exp).2 ≤ 308 := by
  have h52 : (2 : Nat) ^ 52 = 4503599627370496 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have h11 : (2 : Nat) ^ 11 = 2048 := by decide
  obtain ⟨x, hx⟩ : ∃ x : BitVec 64, x.toNat = exp * 2 ^ 52 + mant :=
    ⟨BitVec.ofNat 64 (exp * 2 ^ 52 + mant), by
      rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; rw [h52, h64]; rw [h52] at hm; omega⟩
  have hmant : x.toNat % 2 ^ 52 = mant := by
    rw [hx, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  have hexp : x.toNat / 2 ^ 52 % 2 ^ 11 = exp := by
    rw [hx, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hm,
      Nat.zero_add, Nat.mod_eq_of_lt (by rw [h11]; omega)]
  obtain ⟨hnan, hinf, hzero⟩ := (fin64_iff x).mpr ⟨by rw [hexp]; exact he, by
    rw [hmant, hexp]; exact hnz⟩
  have hd := d2d_eq_chooseDecimal64 x hnan hinf hzero
  unfold d2d64 at hd
  rw [hmant, hexp] at hd
  rw [hd]
  exact chooseDecimal64_bounds x hnan hinf hzero

end CaseStudies.Ryu
