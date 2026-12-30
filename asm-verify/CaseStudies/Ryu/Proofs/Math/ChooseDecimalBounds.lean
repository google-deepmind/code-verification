/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Math.Render32Length

/-!
# Range of `chooseDecimal32` / `chooseDecimal64` (`CaseStudies.Ryu.Proofs.ChooseDecimalBounds`)

- **Role**: untrusted proof. Pure mathematics, no machine code.
- **Key exports**:
  - `RyuMath.chooseDecimal32_bounds`: for finite non-zero `x : BitVec 32`,
    `chooseDecimal32 x = (d, k)` has `1 ≤ d < 10^9` and `-45 ≤ k ≤ 38`.
  - `RyuMath.chooseDecimal64_bounds`: for finite non-zero `x : BitVec 64`,
    `chooseDecimal64 x = (d, k)` has `1 ≤ d < 10^17` and `-324 ≤ k ≤ 308`.
- **Proof idea**: `gap_bound` / `in_bound` (from `Render32Length`) give
  `(3 + sh) · S ≤ 10^s` and `d · 10^s ≤ 10 · (4m+2) · S` with `k + 1 = k0 + s`, where
  `S · 2^k0 = 2^(e-2)`. Hence `d · (3 + sh) ≤ 10 · (4m + 2)` (digit count), and the exponent range
  follows from comparing `10^s` with the extreme scales `2^Emax` and `5^Tmax` (`core_bounds`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu.RyuMath

open AsmCore

/-- Generic range of the core decimal `(d0, k1)` for a format with `4m + 2 ≤ M`,
    `-Tmax ≤ e - 2 ≤ Emax`. -/
theorem core_bounds {R : Nat → Int → Prop} {v : Rat} {m sh d0 : Nat} {e k1 : Int}
    (H : CoreHyps R (ryuI m sh (e - 2)) v d0 k1) (hm : 1 ≤ m) (hsh : sh ≤ 1)
    (M Emax Tmax c U L : Nat) (hM : 4 * m + 2 ≤ M) (heU : e - 2 ≤ Emax) (heL : -(Tmax : Int) ≤ e - 2)
    (hEU : 10 * M * 2 ^ Emax < 10 ^ (U + 2)) (hc : 10 * M < 10 ^ c) (hcU : c ≤ U + 1)
    (hTL : 2 ^ Tmax < 3 * 10 ^ L) (hL : 1 ≤ L) :
    1 ≤ d0 ∧ 3 * d0 ≤ 10 * (4 * m + 2) ∧ (sh = 1 → 4 * d0 ≤ 10 * (4 * m + 2)) ∧
      -(L : Int) ≤ k1 ∧ k1 ≤ U := by
  obtain ⟨s, hk, hgs⟩ := gap_bound hm hsh H.hgap
  have hd := in_bound H.hin hk
  have hd0 := H.hd0
  clear H
  have hS := scaleNat_pos (e - 2)
  have h10s : 10 * ((4 * m + 2) * scaleNat (e - 2)) ≤ 10 * M * scaleNat (e - 2) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
  have hds : 10 ^ s ≤ d0 * 10 ^ s := Nat.le_mul_of_pos_left _ hd0
  -- digit count
  have hdig : d0 * (3 + sh) ≤ 10 * (4 * m + 2) := by
    refine Nat.le_of_mul_le_mul_right (c := scaleNat (e - 2)) ?_ hS
    have h1 : d0 * ((3 + sh) * scaleNat (e - 2)) ≤ d0 * 10 ^ s := Nat.mul_le_mul_left _ hgs
    calc d0 * (3 + sh) * scaleNat (e - 2) = d0 * ((3 + sh) * scaleNat (e - 2)) := Nat.mul_assoc _ _ _
      _ ≤ d0 * 10 ^ s := h1
      _ ≤ 10 * ((4 * m + 2) * scaleNat (e - 2)) := hd
      _ = 10 * (4 * m + 2) * scaleNat (e - 2) := (Nat.mul_assoc _ _ _).symm
  have h34 : 3 * d0 ≤ 10 * (4 * m + 2) ∧ (sh = 1 → 4 * d0 ≤ 10 * (4 * m + 2)) := by
    rcases (show sh = 0 ∨ sh = 1 by omega) with rfl | rfl
    · rw [Nat.add_zero] at hdig
      exact ⟨by omega, by omega⟩
    · rw [show (3 : Nat) + 1 = 4 from rfl] at hdig
      exact ⟨by omega, fun _ => by omega⟩
  refine ⟨hd0, h34.1, h34.2, ?_⟩
  clear h34 hdig
  have h3 : 3 * scaleNat (e - 2) ≤ (3 + sh) * scaleNat (e - 2) := Nat.mul_le_mul_right _ (by omega)
  by_cases he : e - 2 ≥ 0
  · have hk0 : scaleExp (e - 2) = 0 := by unfold scaleExp; split <;> omega
    have hSv : scaleNat (e - 2) ≤ 2 ^ Emax := by
      unfold scaleNat; simp only [he, ↓reduceIte]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hQ : 10 * M * scaleNat (e - 2) ≤ 10 * M * 2 ^ Emax := Nat.mul_le_mul_left _ hSv
    have hs : s < U + 2 := by
      refine Nat.not_le.mp fun hle => ?_
      have := Nat.pow_le_pow_right (show 0 < 10 by decide) hle
      omega
    omega
  · obtain ⟨T, hT⟩ : ∃ T : Nat, e - 2 = -(T : Int) := ⟨(2 - e).toNat, by omega⟩
    have hk0 : scaleExp (e - 2) = -(T : Int) := by unfold scaleExp; split <;> omega
    have hSv : scaleNat (e - 2) = 5 ^ T := by rw [hT, scaleNat_neg]
    rw [hk0] at hk
    rw [hSv] at hgs hd h3 h10s hS
    have hTm : T ≤ Tmax := by omega
    have hF0 : 0 < 5 ^ T := Nat.pow_pos (by decide)
    -- lower bound on `k1`
    have hlo : T < s + L := by
      refine Nat.not_le.mp fun hle => ?_
      have hc' : 3 * 10 ^ L * 5 ^ T ≤ 2 ^ Tmax * 5 ^ T :=
        calc 3 * 10 ^ L * 5 ^ T = 3 * 5 ^ T * 10 ^ L := Nat.mul_right_comm _ _ _
          _ ≤ (3 + sh) * 5 ^ T * 10 ^ L := Nat.mul_le_mul_right _ h3
          _ ≤ 10 ^ s * 10 ^ L := Nat.mul_le_mul_right _ hgs
          _ = 10 ^ (s + L) := (Nat.pow_add _ _ _).symm
          _ ≤ 10 ^ T := Nat.pow_le_pow_right (by decide) hle
          _ = 2 ^ T * 5 ^ T := ten_pow_eq T
          _ ≤ 2 ^ Tmax * 5 ^ T := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hTm)
      have := Nat.le_of_mul_le_mul_right hc' hF0
      omega
    -- upper bound on `k1`
    have hhi : s < T + c := by
      refine Nat.not_le.mp fun hle => ?_
      have hc' : 10 ^ c * 5 ^ T ≤ 10 * M * 5 ^ T :=
        calc 10 ^ c * 5 ^ T ≤ 10 ^ c * (2 ^ T * 5 ^ T) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos T))
          _ = 10 ^ (T + c) := by rw [← ten_pow_eq, Nat.pow_add, Nat.mul_comm]
          _ ≤ 10 ^ s := Nat.pow_le_pow_right (by decide) hle
          _ ≤ 10 * M * 5 ^ T := Nat.le_trans hds (Nat.le_trans hd h10s)
      have := Nat.le_of_mul_le_mul_right hc' hF0
      omega
    omega

/-- Range of `chooseDecimal32` on finite non-zero inputs. -/
theorem chooseDecimal32_bounds (x : BitVec 32) (hnan : !fpFormat32.isNaNRaw x.toNat)
    (hinf : !fpFormat32.isInfRaw x.toNat) (hzero : !fpFormat32.isZeroRaw x.toNat) :
    1 ≤ (chooseDecimal32 x).1 ∧ (chooseDecimal32 x).1 < 10 ^ 9 ∧
      -45 ≤ (chooseDecimal32 x).2 ∧ (chooseDecimal32 x).2 ≤ 38 := by
  show 1 ≤ (chooseDecimal fpFormat32 x.toNat).1 ∧ (chooseDecimal fpFormat32 x.toNat).1 < 10 ^ 9 ∧
      -45 ≤ (chooseDecimal fpFormat32 x.toNat).2 ∧ (chooseDecimal fpFormat32 x.toNat).2 ≤ 38
  obtain ⟨hm, he1, he2, hsub⟩ := params_bounds fpFormat32 hnan hinf hzero
  have hF : fpFormat32.fracBits = 23 := rfl
  have hE : fpFormat32.expBits = 8 := rfl
  have hμ : fpFormat32.minExp2 = -149 := by decide
  have hQ : ((2 ^ 8 - 3 : Nat) : Int) = 253 := by decide
  rw [hF] at hm hsub
  rw [hE, hμ, hQ] at he2
  rw [hμ] at he1 hsub
  have h23 : (2 : Nat) ^ 23 = 8388608 := by decide
  rw [h23] at hm hsub
  have hm1 : 1 ≤ mOf fpFormat32 x.toNat :=
    gridSig_pos (Nat.two_pow_pos _) (finiteNonzero_facts fpFormat32 hnan hinf hzero).1
  have hsh : shOf fpFormat32 x.toNat ≤ 1 := by unfold shOf; split <;> omega
  have hsmall : mOf fpFormat32 x.toNat < 10 → ∀ s : Nat,
      ¬ (80 * mOf fpFormat32 x.toNat * scaleNat (eOf fpFormat32 x.toNat - 2) ≤ 19 * 10 ^ s ∧
        10 ^ s ≤ (4 * mOf fpFormat32 x.toNat + 2) * scaleNat (eOf fpFormat32 x.toNat - 2)) := by
    intro hm10 s
    have he : eOf fpFormat32 x.toNat - 2 = -((151 : Nat) : Int) := by
      have := hsub (by omega); omega
    rw [he, scaleNat_neg]
    by_cases h1 : mOf fpFormat32 x.toNat ≤ 6
    · exact small_of 106 1 6 hm1 h1 (by decide +kernel) (by decide +kernel) s
    · exact small_of 107 7 9 (by omega) (by omega) (by decide +kernel) (by decide +kernel) s
  have H := core_of_params (R := RoundsTo fpFormat32 x.toNat) (v := floatVal fpFormat32 x.toNat)
    (roundsTo_iff_ryuI fpFormat32 hnan hinf hzero) (floatVal_eq_m fpFormat32 x.toNat) hm1 hsh
    (fuel_of (F := 23) (by rw [h23]; exact hm)
      (scaleNat_le 102 151 (by omega) (by omega) (by decide)) (by decide +kernel))
    hsmall
  rw [chooseDecimal_eq]
  obtain ⟨hd0, hdig3, -, hlo, hhi⟩ := core_bounds H hm1 hsh 67108866 102 151 9 38 45
    (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide)
  have h109 : (10 : Nat) ^ 9 = 1000000000 := by decide
  rw [h109]
  exact ⟨hd0, by omega, hlo, hhi⟩

/-- Range of `chooseDecimal64` on finite non-zero inputs. -/
theorem chooseDecimal64_bounds (x : BitVec 64) (hnan : !fpFormat64.isNaNRaw x.toNat)
    (hinf : !fpFormat64.isInfRaw x.toNat) (hzero : !fpFormat64.isZeroRaw x.toNat) :
    1 ≤ (chooseDecimal64 x).1 ∧ (chooseDecimal64 x).1 < 10 ^ 17 ∧
      -324 ≤ (chooseDecimal64 x).2 ∧ (chooseDecimal64 x).2 ≤ 308 := by
  show 1 ≤ (chooseDecimal fpFormat64 x.toNat).1 ∧ (chooseDecimal fpFormat64 x.toNat).1 < 10 ^ 17 ∧
      -324 ≤ (chooseDecimal fpFormat64 x.toNat).2 ∧ (chooseDecimal fpFormat64 x.toNat).2 ≤ 308
  obtain ⟨hm, he1, he2, hsub⟩ := params_bounds fpFormat64 hnan hinf hzero
  have hF : fpFormat64.fracBits = 52 := rfl
  have hE : fpFormat64.expBits = 11 := rfl
  have hμ : fpFormat64.minExp2 = -1074 := by decide
  have hQ : ((2 ^ 11 - 3 : Nat) : Int) = 2045 := by decide
  rw [hF] at hm hsub
  rw [hE, hμ, hQ] at he2
  rw [hμ] at he1 hsub
  have h52 : (2 : Nat) ^ 52 = 4503599627370496 := by decide
  rw [h52] at hm hsub
  have hm1 : 1 ≤ mOf fpFormat64 x.toNat :=
    gridSig_pos (Nat.two_pow_pos _) (finiteNonzero_facts fpFormat64 hnan hinf hzero).1
  have hsh : shOf fpFormat64 x.toNat ≤ 1 := by unfold shOf; split <;> omega
  have hsmall : mOf fpFormat64 x.toNat < 10 → ∀ s : Nat,
      ¬ (80 * mOf fpFormat64 x.toNat * scaleNat (eOf fpFormat64 x.toNat - 2) ≤ 19 * 10 ^ s ∧
        10 ^ s ≤ (4 * mOf fpFormat64 x.toNat + 2) * scaleNat (eOf fpFormat64 x.toNat - 2)) := by
    intro hm10 s
    have he : eOf fpFormat64 x.toNat - 2 = -((1076 : Nat) : Int) := by
      have := hsub (by omega); omega
    rw [he, scaleNat_neg]
    by_cases h1 : mOf fpFormat64 x.toNat ≤ 1
    · exact small_of 752 1 1 hm1 h1 (by decide +kernel) (by decide +kernel) s
    · exact small_of 753 2 9 (by omega) (by omega) (by decide +kernel) (by decide +kernel) s
  have H := core_of_params (R := RoundsTo fpFormat64 x.toNat) (v := floatVal fpFormat64 x.toNat)
    (roundsTo_iff_ryuI fpFormat64 hnan hinf hzero) (floatVal_eq_m fpFormat64 x.toNat) hm1 hsh
    (fuel_of (F := 52) (by rw [h52]; exact hm)
      (scaleNat_le 969 1076 (by omega) (by omega) (by decide)) (by decide +kernel))
    hsmall
  -- `mmShift = 0` only at the bottom of a binade: `m = 2^52`.
  have hsh0 : shOf fpFormat64 x.toNat = 0 → mOf fpFormat64 x.toNat = 4503599627370496 := by
    unfold shOf mOf gridSig
    rw [hF, h52]
    intro h
    split at h
    · rename_i hc
      have hq : absRaw fpFormat64 x.toNat / 4503599627370496 ≠ 0 := by omega
      simp only [hq, ↓reduceIte]; omega
    · omega
  rw [chooseDecimal_eq]
  obtain ⟨hd0, hdig3, hdig4, hlo, hhi⟩ :=
    core_bounds H hm1 hsh 36028797018963970 969 1076 18 308 324
      (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide)
  have h1017 : (10 : Nat) ^ 17 = 100000000000000000 := by decide
  rw [h1017]
  refine ⟨hd0, ?_, hlo, hhi⟩
  rcases Nat.lt_or_ge (shOf fpFormat64 x.toNat) 1 with h0 | h1
  · have hmq := hsh0 (by omega)
    omega
  · have := hdig4 (by omega)
    omega

end CaseStudies.Ryu.RyuMath
