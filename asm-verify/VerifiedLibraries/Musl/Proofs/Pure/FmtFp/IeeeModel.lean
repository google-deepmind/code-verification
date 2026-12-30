/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.FloatFormat
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeFormat
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9

/-!
# IEEE-754 Exact Decimal Normalization & RNE Rounding (`VerifiedLibraries.Musl.Pure.FmtFp`)

Pure mathematical foundation for IEEE-754 decimal normalization (`normalizeDecimal`),
round-to-nearest-even digit extraction (`roundDecimalDigits`), and `binary64`/`binary128`
format parameters (`AsmCore.FpFormat`):

1. Exact formatting and round-trip predicates (`fpFormat128`, `fmtIeeeAtPrec`,
   `ieeeRoundtripsAtPrec`, `f64ToF128`).
2. Exact specification and uniqueness of `normalizeDecimal` (`1 ≤ m < 2^113`, `-16494 ≤ e ≤ 16271`).
3. Exact closed-form specification and rational congruence of `roundDecimalDigits`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

/-! ## 1. IEEE-754 Formats & Core Definitions -/

/-- IEEE-754 quadruple-precision (`binary128`: 15 exponent bits, 112 fraction bits). -/
@[expose] def fpFormat128 : AsmCore.FpFormat := { expBits := 15, fracBits := 112 }

/-- Exact `%.*g` formatting of IEEE-754 `bits` (in format `fmt`) at precision `prec`. -/
@[expose] def fmtIeeeAtPrec (bits : Nat) (fmt : IeeeFormat) (prec : Nat) : List (BitVec 8) :=
  let totalBits := 1 + fmt.expBits + fmt.sigBits
  let sign := ((bits >>> (totalBits - 1)) &&& 1) != 0
  let expMask := (1 <<< fmt.expBits) - 1
  let sigMask := (1 <<< fmt.sigBits) - 1
  let rawExp := (bits >>> fmt.sigBits) &&& expMask
  let rawSig := bits &&& sigMask
  if rawExp == expMask then
    if rawSig != 0 then bytesOfAscii (if sign then "-nan" else "nan")
    else bytesOfAscii (if sign then "-inf" else "inf")
  else if rawExp == 0 && rawSig == 0 then
    bytesOfAscii (if sign then "-0" else "0")
  else
    let isSubnormal := rawExp == 0
    let (m, e) : Nat × Int :=
      if isSubnormal then (rawSig, 1 - fmt.bias - Int.ofNat fmt.sigBits)
      else ((1 <<< fmt.sigBits) ||| rawSig, Int.ofNat rawExp - fmt.bias - Int.ofNat fmt.sigBits)
    let (num, den, exp10Base) := normalizeDecimal m e
    let (digits, exp10) := roundDecimalDigits num den exp10Base prec
    formatG sign digits exp10 prec

/-- Whether parsing `fmtIeeeAtPrec bits fmt prec` back into IEEE format `fmt` compares equal to
    `bits`. -/
@[expose] def ieeeRoundtripsAtPrec (bits : Nat) (fmt : IeeeFormat) (prec : Nat) : Bool :=
  let expMask := (1 <<< fmt.expBits) - 1
  let sigMask := (1 <<< fmt.sigBits) - 1
  let rawExp := (bits >>> fmt.sigBits) &&& expMask
  let rawSig := bits &&& sigMask
  if rawExp == expMask then
    rawSig == 0
  else if rawExp == 0 && rawSig == 0 then
    true
  else
    let isSubnormal := rawExp == 0
    let (m, e) : Nat × Int :=
      if isSubnormal then (rawSig, 1 - fmt.bias - Int.ofNat fmt.sigBits)
      else ((1 <<< fmt.sigBits) ||| rawSig, Int.ofNat rawExp - fmt.bias - Int.ofNat fmt.sigBits)
    let (num, den, exp10Base) := normalizeDecimal m e
    let (digits, exp10) := roundDecimalDigits num den exp10Base prec
    decimalRoundtripsToIeee digits exp10 rawExp m e fmt

/-- Exact conversion from IEEE-754 `binary64` (`double`) to IEEE-754 `binary128` (`long double`). -/
@[expose] def f64ToF128 (d : BitVec 64) : BitVec 128 :=
  let sign128 : BitVec 128 := if d.msb then (1#128 <<< 127) else 0#128
  let exp := (d.extractLsb' 52 11).toNat
  let mant := (d.extractLsb' 0 52).toNat
  if exp == 0 then
    if mant == 0 then sign128
    else
      let k := Nat.log2 mant
      sign128 ||| BitVec.ofNat 128 ((15309 + k) * 2 ^ 112 + (mant - 2 ^ k) * 2 ^ (112 - k))
  else if exp == 2047 then
    sign128 ||| BitVec.ofNat 128 (0x7fff * 2 ^ 112 + mant * 2 ^ 60)
  else
    sign128 ||| BitVec.ofNat 128 ((exp + 15360) * 2 ^ 112 + mant * 2 ^ 60)

/-! ## 2. Exact Rational Equality & `normalizeDecimal` Specification -/

/-- Exact equality of positive dyadic `m * 2^e` with decimal rational `(num / den) * 10^exp10`,
    expressed purely in `Nat` arithmetic. -/
@[expose] def DyadicEqDecimal (m : Nat) (e : Int) (num den : Nat) (exp10 : Int) : Prop :=
  (if e ≥ 0 then m * 2 ^ e.toNat else m) * den * (if exp10 < 0 then 10 ^ (-exp10).toNat else 1) =
  (if e ≥ 0 then 1 else 2 ^ (-e).toNat) * num * (if exp10 ≥ 0 then 10 ^ exp10.toNat else 1)

/-- Exact equality of two decimal rationals `(num1 / den1) * 10^exp10_1 = (num2 / den2) * 10^exp10_2`. -/
@[expose] def DecimalRatEq (num1 den1 : Nat) (exp10_1 : Int) (num2 den2 : Nat) (exp10_2 : Int) : Prop :=
  num1 * den2 * (if exp10_1 ≥ exp10_2 then 10 ^ (exp10_1 - exp10_2).toNat else 1) =
  num2 * den1 * (if exp10_1 ≥ exp10_2 then 1 else 10 ^ (exp10_2 - exp10_1).toNat)

private theorem ten43_lt_two143 : 10 ^ 43 < 2 ^ 143 := by decide
private theorem two93_lt_ten28 : 2 ^ 93 < 10 ^ 28 := by decide

private theorem int_fdiv_eq_ediv_pos (a : Int) (b : Nat) :
    Int.fdiv a (Int.ofNat b) = a / (b : Int) := by
  exact Int.fdiv_eq_ediv_of_nonneg a (Int.natCast_nonneg b)

private theorem pow2_bounds_pow10 (k : Nat) :
    10 ^ ((43 * k) / 143) ≤ 2 ^ k ∧ 2 ^ k ≤ 10 ^ ((28 * k + 92) / 93) := by
  constructor
  · have h1 : (10 ^ 43) ^ k ≤ (2 ^ 143) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt ten43_lt_two143) k
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
    have hle : ((43 * k) / 143) * 143 ≤ 43 * k := Nat.div_mul_le_self (43 * k) 143
    have h2 : (10 ^ ((43 * k) / 143)) ^ 143 ≤ (2 ^ k) ^ 143 := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k 143]
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hle) h1
    by_cases hlt : 10 ^ ((43 * k) / 143) ≤ 2 ^ k
    · exact hlt
    · have hgt : 2 ^ k < 10 ^ ((43 * k) / 143) := by omega
      have hpow_lt : (2 ^ k) ^ 143 < (10 ^ ((43 * k) / 143)) ^ 143 :=
        Nat.pow_lt_pow_left hgt (by omega)
      omega
  · have h1 : (2 ^ 93) ^ k ≤ (10 ^ 28) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt two93_lt_ten28) k
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
    have hle : 28 * k ≤ ((28 * k + 92) / 93) * 93 := by omega
    have h2 : (2 ^ k) ^ 93 ≤ (10 ^ ((28 * k + 92) / 93)) ^ 93 := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k 93]
      exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) hle)
    by_cases hlt : 2 ^ k ≤ 10 ^ ((28 * k + 92) / 93)
    · exact hlt
    · have hgt : 10 ^ ((28 * k + 92) / 93) < 2 ^ k := by omega
      have hpow_lt : (10 ^ ((28 * k + 92) / 93)) ^ 93 < (2 ^ k) ^ 93 :=
        Nat.pow_lt_pow_left hgt (by omega)
      omega

private theorem scaleUp_spec :
    ∀ (fuel num den : Nat) (exp10 : Int),
      0 < den →
      den ≤ num * 10 ^ fuel →
      let res := normalizeDecimal.scaleUp fuel num den exp10
      res.2.1 = den ∧
      den ≤ res.1 ∧
      res.2.2 ≤ exp10 ∧
      res.1 = num * 10 ^ (exp10 - res.2.2).toNat ∧
      (num < 10 * den → res.1 < 10 * den) := by
  intro fuel
  induction fuel with
  | zero =>
    intro num den exp10 _ hreach
    simp only [normalizeDecimal.scaleUp, Nat.pow_zero, Nat.mul_one, Int.sub_self] at hreach ⊢
    exact ⟨trivial, hreach, Int.le_refl _, by simp, fun h => h⟩
  | succ f ih =>
    intro num den exp10 hden hreach
    unfold normalizeDecimal.scaleUp
    split
    · rename_i hlt
      have hreach' : den ≤ (num * 10) * 10 ^ f := by
        simpa [Nat.pow_succ', Nat.mul_assoc] using hreach
      have hrec := ih (num * 10) den (exp10 - 1) hden hreach'
      rcases hrec with ⟨hden', hlo', hexp', hval', hhi'⟩
      refine ⟨hden', hlo', by omega, ?_, fun _ => hhi' (by omega)⟩
      have hdiff : (exp10 - (normalizeDecimal.scaleUp f (num * 10) den (exp10 - 1)).2.2).toNat =
          1 + ((exp10 - 1) - (normalizeDecimal.scaleUp f (num * 10) den (exp10 - 1)).2.2).toNat := by
        omega
      rw [hval', hdiff, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
    · rename_i hge
      exact ⟨rfl, by omega, Int.le_refl _, by simp, fun h => h⟩

private theorem scaleDown_spec :
    ∀ (fuel num den : Nat) (exp10 : Int),
      0 < den →
      den ≤ num →
      num < 10 * den * 10 ^ fuel →
      let res := normalizeDecimal.scaleDown fuel num den exp10
      0 < res.2.1 ∧
      res.1 = num ∧
      res.2.1 ≤ res.1 ∧
      res.1 < 10 * res.2.1 ∧
      exp10 ≤ res.2.2 ∧
      res.2.1 = den * 10 ^ (res.2.2 - exp10).toNat := by
  intro fuel
  induction fuel with
  | zero =>
    intro num den exp10 hden hlo hhi
    simp only [normalizeDecimal.scaleDown, Nat.pow_zero, Nat.mul_one, Int.sub_self] at hhi ⊢
    exact ⟨hden, trivial, hlo, hhi, Int.le_refl _, by simp⟩
  | succ f ih =>
    intro num den exp10 hden hlo hhi
    unfold normalizeDecimal.scaleDown
    split
    · rename_i hge
      have hhi' : num < 10 * (den * 10) * 10 ^ f := by
        have : 10 * (den * 10) * 10 ^ f = 10 * den * 10 ^ (f + 1) := by
          rw [Nat.pow_succ']; ac_rfl
        omega
      have hrec := ih num (den * 10) (exp10 + 1) (by omega) (by omega) hhi'
      rcases hrec with ⟨hden', hnum', hlo', hhi'', hexp', hval'⟩
      refine ⟨hden', hnum', hlo', hhi'', by omega, ?_⟩
      have hdiff : ((normalizeDecimal.scaleDown f num (den * 10) (exp10 + 1)).2.2 - exp10).toNat =
          1 + ((normalizeDecimal.scaleDown f num (den * 10) (exp10 + 1)).2.2 - (exp10 + 1)).toNat := by
        omega
      rw [hval', hdiff, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
    · rename_i hlt
      dsimp only
      exact ⟨hden, rfl, hlo, by omega, Int.le_refl _, by simp⟩

private theorem dyadic_scale_step (m : Nat) (e : Int) (num den : Nat) (exp10 : Int) :
    DyadicEqDecimal m e num den exp10 →
    DyadicEqDecimal m e (num * 10) den (exp10 - 1) ∧
    DyadicEqDecimal m e num (den * 10) (exp10 + 1) := by
  intro h
  unfold DyadicEqDecimal at h ⊢
  constructor
  · by_cases hneg : exp10 < 0
    · have hneg1 : exp10 - 1 < 0 := by omega
      have hnn : ¬ (exp10 ≥ 0) := by omega
      have hnn1 : ¬ (exp10 - 1 ≥ 0) := by omega
      simp only [hneg, hnn, ↓reduceIte] at h
      simp only [hneg1, hnn1, ↓reduceIte]
      have hpow : (-(exp10 - 1)).toNat = (-exp10).toNat + 1 := by omega
      rw [hpow, Nat.pow_succ]
      calc (if e ≥ 0 then m * 2 ^ e.toNat else m) * den * (10 ^ (-exp10).toNat * 10)
        _ = (if e ≥ 0 then m * 2 ^ e.toNat else m) * den * 10 ^ (-exp10).toNat * 10 := by ac_rfl
        _ = (if e ≥ 0 then 1 else 2 ^ (-e).toNat) * num * 1 * 10 := by rw [h]
        _ = (if e ≥ 0 then 1 else 2 ^ (-e).toNat) * (num * 10) * 1 := by ac_rfl
    · by_cases hzero : exp10 = 0
      · subst hzero
        simp only [show ¬ ((0 : Int) < 0) by omega, show (0 : Int) ≥ 0 by omega,
          show ((0 : Int) - 1 < 0) by omega, show ¬ ((0 : Int) - 1 ≥ 0) by omega,
          ↓reduceIte, Int.toNat_zero, Nat.pow_zero, Nat.mul_one] at h ⊢
        have h1 : (-((0 : Int) - 1)).toNat = 1 := by decide
        rw [h1, Nat.pow_one]
        calc (if e ≥ 0 then m * 2 ^ e.toNat else m) * den * 10
          _ = (if e ≥ 0 then 1 else 2 ^ (-e).toNat) * num * 10 := by rw [h]
          _ = (if e ≥ 0 then 1 else 2 ^ (-e).toNat) * (num * 10) := by ac_rfl
      · have hpos : exp10 ≥ 0 := by omega
        have hpos1 : exp10 - 1 ≥ 0 := by omega
        have hnn1 : ¬ (exp10 - 1 < 0) := by omega
        simp only [hneg, hpos, ↓reduceIte] at h
        simp only [hnn1, hpos1, ↓reduceIte]
        have hpow : exp10.toNat = (exp10 - 1).toNat + 1 := by omega
        rw [hpow, Nat.pow_succ] at h
        calc (if e ≥ 0 then m * 2 ^ e.toNat else m) * den * 1
          _ = (if e ≥ 0 then 1 else 2 ^ (-e).toNat) * num * (10 ^ (exp10 - 1).toNat * 10) := h
          _ = (if e ≥ 0 then 1 else 2 ^ (-e).toNat) * (num * 10) * 10 ^ (exp10 - 1).toNat := by ac_rfl
  · by_cases hpos : exp10 ≥ 0
    · have hpos1 : exp10 + 1 ≥ 0 := by omega
      have hnn : ¬ (exp10 < 0) := by omega
      have hnn1 : ¬ (exp10 + 1 < 0) := by omega
      simp only [hnn, hpos, ↓reduceIte] at h
      simp only [hnn1, hpos1, ↓reduceIte]
      have hpow : (exp10 + 1).toNat = exp10.toNat + 1 := by omega
      rw [hpow, Nat.pow_succ]
      calc (if e ≥ 0 then m * 2 ^ e.toNat else m) * (den * 10) * 1
        _ = (if e ≥ 0 then m * 2 ^ e.toNat else m) * den * 1 * 10 := by ac_rfl
        _ = (if e ≥ 0 then 1 else 2 ^ (-e).toNat) * num * 10 ^ exp10.toNat * 10 := by rw [h]
        _ = (if e ≥ 0 then 1 else 2 ^ (-e).toNat) * num * (10 ^ exp10.toNat * 10) := by ac_rfl
    · by_cases hm1 : exp10 = -1
      · subst hm1
        simp only [show ((-1 : Int) < 0) by omega, show ¬ ((-1 : Int) ≥ 0) by omega,
          show ¬ ((-1 : Int) + 1 < 0) by omega, show ((-1 : Int) + 1 ≥ 0) by omega,
          ↓reduceIte, Int.neg_neg, Int.toNat_one, Nat.pow_one, Nat.mul_one] at h ⊢
        have h0 : ((-1 : Int) + 1).toNat = 0 := by decide
        rw [h0, Nat.pow_zero, Nat.mul_one]
        simpa [Nat.mul_assoc] using h
      · have hneg : exp10 < 0 := by omega
        have hneg1 : exp10 + 1 < 0 := by omega
        have hnn1 : ¬ (exp10 + 1 ≥ 0) := by omega
        simp only [hneg, hpos, ↓reduceIte] at h
        simp only [hneg1, hnn1, ↓reduceIte]
        have hpow : (-exp10).toNat = (-(exp10 + 1)).toNat + 1 := by omega
        rw [hpow, Nat.pow_succ] at h
        calc (if e ≥ 0 then m * 2 ^ e.toNat else m) * (den * 10) * 10 ^ (-(exp10 + 1)).toNat
          _ = (if e ≥ 0 then m * 2 ^ e.toNat else m) * den * (10 ^ (-(exp10 + 1)).toNat * 10) := by ac_rfl
          _ = (if e ≥ 0 then 1 else 2 ^ (-e).toNat) * num * 1 := h

/-- Exact correctness of `normalizeDecimal` across the entire IEEE-754 `f32`/`f64`/`f128`
    domain (`1 ≤ m < 2^113`, `-16494 ≤ e ≤ 16271`). -/
theorem normalizeDecimal_spec (m : Nat) (e : Int)
    (hm1 : 1 ≤ m) (hmHi : m < 2 ^ 113) (heLo : -16494 ≤ e) (heHi : e ≤ 16271) :
    let res := normalizeDecimal m e
    0 < res.2.1 ∧
    res.2.1 ≤ res.1 ∧
    res.1 < 10 * res.2.1 ∧
    DyadicEqDecimal m e res.1 res.2.1 res.2.2 := by
  let num0 := if e ≥ 0 then m * 2 ^ e.toNat else m
  let den0 := if e ≥ 0 then 1 else 2 ^ (-e).toNat
  let log2Floor : Int := (Nat.log2 m : Int) + e
  let exp10_0 : Int := (log2Floor * 78913) / 262144
  have hfdiv_eq : Int.fdiv ((Int.ofNat (Nat.log2 m) + e) * 78913) 262144 = exp10_0 := by
    dsimp only [exp10_0, log2Floor]
    exact int_fdiv_eq_ediv_pos _ 262144
  let num1 := if exp10_0 > 0 then num0 else if exp10_0 < 0 then num0 * 10 ^ (-exp10_0).toNat else num0
  let den1 := if exp10_0 > 0 then den0 * 10 ^ exp10_0.toNat else den0
  have hden0_pos : 0 < den0 := by
    dsimp only [den0]; split
    · omega
    · exact Nat.pow_pos (by omega)
  have hden1_pos : 0 < den1 := by
    dsimp only [den1]; split
    · exact Nat.mul_pos hden0_pos (Nat.pow_pos (by omega))
    · exact hden0_pos
  have hlog2_lo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le (by omega)
  have hlog2_hi : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
  have hlog2_le : Nat.log2 m ≤ 112 := by
    by_cases h : Nat.log2 m ≤ 112
    · exact h
    · have : 2 ^ 113 ≤ 2 ^ Nat.log2 m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hlf_lo : -16494 ≤ log2Floor := by dsimp only [log2Floor]; omega
  have hlf_hi : log2Floor ≤ 16383 := by dsimp only [log2Floor]; omega
  have hreach_up : den1 ≤ num1 * 10 ^ 16 := by
    by_cases hlf : log2Floor ≥ 0
    · have hexp0_nn : 0 ≤ exp10_0 := by dsimp only [exp10_0]; omega
      have hpow2_le : 2 ^ log2Floor.toNat * den0 ≤ num0 := by
        dsimp only [num0, den0]
        by_cases he : e ≥ 0
        · simp only [he, ↓reduceIte, Nat.mul_one]
          have hadd : log2Floor.toNat = Nat.log2 m + e.toNat := by dsimp only [log2Floor]; omega
          rw [hadd, Nat.pow_add]
          exact Nat.mul_le_mul_right _ hlog2_lo
        · simp only [he, ↓reduceIte]
          have hadd : log2Floor.toNat + (-e).toNat = Nat.log2 m := by dsimp only [log2Floor]; omega
          rw [← Nat.pow_add, hadd]
          exact hlog2_lo
      have h10_le_2 : 10 ^ ((43 * log2Floor.toNat) / 143) ≤ 2 ^ log2Floor.toNat :=
        (pow2_bounds_pow10 log2Floor.toNat).1
      have hbound : exp10_0.toNat ≤ (43 * log2Floor.toNat) / 143 + 16 := by
        dsimp only [exp10_0] at hexp0_nn ⊢; omega
      have h10_exp : 10 ^ exp10_0.toNat ≤ 2 ^ log2Floor.toNat * 10 ^ 16 := by
        calc 10 ^ exp10_0.toNat
          _ ≤ 10 ^ ((43 * log2Floor.toNat) / 143 + 16) := Nat.pow_le_pow_right (by omega) hbound
          _ = 10 ^ ((43 * log2Floor.toNat) / 143) * 10 ^ 16 := Nat.pow_add _ _ _
          _ ≤ 2 ^ log2Floor.toNat * 10 ^ 16 := Nat.mul_le_mul_right _ h10_le_2
      dsimp only [num1, den1]
      by_cases hp : exp10_0 > 0
      · simp only [hp, ↓reduceIte]
        calc den0 * 10 ^ exp10_0.toNat
          _ ≤ den0 * (2 ^ log2Floor.toNat * 10 ^ 16) := Nat.mul_le_mul_left _ h10_exp
          _ = (2 ^ log2Floor.toNat * den0) * 10 ^ 16 := by ac_rfl
          _ ≤ num0 * 10 ^ 16 := Nat.mul_le_mul_right _ hpow2_le
      · simp only [hp, show ¬ (exp10_0 < 0) by omega, ↓reduceIte]
        calc den0 = 1 * den0 := (Nat.one_mul _).symm
          _ ≤ 2 ^ log2Floor.toNat * den0 := Nat.mul_le_mul_right _ (Nat.pow_pos (by omega))
          _ ≤ num0 := hpow2_le
          _ ≤ num0 * 10 ^ 16 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    · have hexp0_neg : exp10_0 < 0 := by dsimp only [exp10_0]; omega
      have hexp0_np : ¬ (exp10_0 > 0) := by omega
      have hpow2_le : den0 ≤ num0 * 2 ^ (-log2Floor).toNat := by
        dsimp only [num0, den0]
        have he_neg : ¬ (e ≥ 0) := by dsimp only [log2Floor] at hlf; omega
        simp only [he_neg, ↓reduceIte]
        have hadd : (-e).toNat = Nat.log2 m + (-log2Floor).toNat := by dsimp only [log2Floor]; omega
        rw [hadd, Nat.pow_add]
        exact Nat.mul_le_mul_right _ hlog2_lo
      have h2_le_10 : 2 ^ (-log2Floor).toNat ≤ 10 ^ ((28 * (-log2Floor).toNat + 92) / 93) :=
        (pow2_bounds_pow10 (-log2Floor).toNat).2
      have hbound : (28 * (-log2Floor).toNat + 92) / 93 ≤ (-exp10_0).toNat + 16 := by
        dsimp only [exp10_0] at hexp0_neg ⊢; omega
      dsimp only [num1, den1]
      simp only [hexp0_np, hexp0_neg, ↓reduceIte]
      calc den0
        _ ≤ num0 * 2 ^ (-log2Floor).toNat := hpow2_le
        _ ≤ num0 * 10 ^ ((28 * (-log2Floor).toNat + 92) / 93) := Nat.mul_le_mul_left _ h2_le_10
        _ ≤ num0 * 10 ^ ((-exp10_0).toNat + 16) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hbound)
        _ = num0 * 10 ^ (-exp10_0).toNat * 10 ^ 16 := by rw [Nat.pow_add, Nat.mul_assoc]
  have hreach_dn : num1 < 10 * den1 * 10 ^ 16 := by
    by_cases hlf : log2Floor ≥ 0
    · have hexp0_nn : 0 ≤ exp10_0 := by dsimp only [exp10_0]; omega
      have hnum0_lt : num0 < 2 ^ (log2Floor.toNat + 1) * den0 := by
        dsimp only [num0, den0]
        by_cases he : e ≥ 0
        · simp only [he, ↓reduceIte, Nat.mul_one]
          have hadd : log2Floor.toNat + 1 = (Nat.log2 m + 1) + e.toNat := by dsimp only [log2Floor]; omega
          rw [hadd, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right hlog2_hi (Nat.pow_pos (by omega))
        · simp only [he, ↓reduceIte]
          have hadd : log2Floor.toNat + 1 + (-e).toNat = Nat.log2 m + 1 := by dsimp only [log2Floor]; omega
          rw [← Nat.pow_add, hadd]
          exact hlog2_hi
      have h2_le_10 : 2 ^ (log2Floor.toNat + 1) ≤ 10 ^ ((28 * (log2Floor.toNat + 1) + 92) / 93) :=
        (pow2_bounds_pow10 (log2Floor.toNat + 1)).2
      have hbound : (28 * (log2Floor.toNat + 1) + 92) / 93 ≤ exp10_0.toNat + 17 := by
        dsimp only [exp10_0] at hexp0_nn ⊢; omega
      have h2_exp : 2 ^ (log2Floor.toNat + 1) ≤ 10 * 10 ^ exp10_0.toNat * 10 ^ 16 := by
        have hpow : 10 * 10 ^ exp10_0.toNat * 10 ^ 16 = 10 ^ (exp10_0.toNat + 17) := by
          have : 10 ^ (exp10_0.toNat + 17) = 10 ^ exp10_0.toNat * (10 * 10 ^ 16) := by
            rw [Nat.pow_add]
          rw [this]; ac_rfl
        rw [hpow]
        exact Nat.le_trans h2_le_10 (Nat.pow_le_pow_right (by omega) hbound)
      dsimp only [num1, den1]
      by_cases hp : exp10_0 > 0
      · simp only [hp, ↓reduceIte]
        calc num0
          _ < 2 ^ (log2Floor.toNat + 1) * den0 := hnum0_lt
          _ ≤ (10 * 10 ^ exp10_0.toNat * 10 ^ 16) * den0 := Nat.mul_le_mul_right _ h2_exp
          _ = 10 * (den0 * 10 ^ exp10_0.toNat) * 10 ^ 16 := by ac_rfl
      · have hz : exp10_0 = 0 := by omega
        simp only [hp, show ¬ (exp10_0 < 0) by omega, ↓reduceIte]
        rw [hz, Int.toNat_zero, Nat.pow_zero, Nat.mul_one] at h2_exp
        calc num0
          _ < 2 ^ (log2Floor.toNat + 1) * den0 := hnum0_lt
          _ ≤ (10 * 10 ^ 16) * den0 := Nat.mul_le_mul_right _ h2_exp
          _ = 10 * den0 * 10 ^ 16 := by ac_rfl
    · have hexp0_neg : exp10_0 < 0 := by dsimp only [exp10_0]; omega
      have hexp0_np : ¬ (exp10_0 > 0) := by omega
      let k := (-log2Floor).toNat - 1
      have hnum0_lt : num0 * 2 ^ k < den0 := by
        dsimp only [num0, den0, k]
        have he_neg : ¬ (e ≥ 0) := by dsimp only [log2Floor] at hlf; omega
        simp only [he_neg, ↓reduceIte]
        have hadd : (-e).toNat = (Nat.log2 m + 1) + ((-log2Floor).toNat - 1) := by dsimp only [log2Floor]; omega
        rw [hadd, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right hlog2_hi (Nat.pow_pos (by omega))
      have h10_le_2 : 10 ^ ((43 * k) / 143) ≤ 2 ^ k := (pow2_bounds_pow10 k).1
      have hbound : (-exp10_0).toNat ≤ (43 * k) / 143 + 17 := by
        dsimp only [exp10_0, k] at hexp0_neg ⊢; omega
      have h10_exp : 10 ^ (-exp10_0).toNat ≤ 2 ^ k * (10 * 10 ^ 16) := by
        calc 10 ^ (-exp10_0).toNat
          _ ≤ 10 ^ ((43 * k) / 143 + 17) := Nat.pow_le_pow_right (by omega) hbound
          _ = 10 ^ ((43 * k) / 143) * (10 * 10 ^ 16) := by rw [Nat.pow_add]
          _ ≤ 2 ^ k * (10 * 10 ^ 16) := Nat.mul_le_mul_right _ h10_le_2
      dsimp only [num1, den1]
      simp only [hexp0_np, hexp0_neg, ↓reduceIte]
      calc num0 * 10 ^ (-exp10_0).toNat
        _ ≤ num0 * (2 ^ k * (10 * 10 ^ 16)) := Nat.mul_le_mul_left _ h10_exp
        _ = (num0 * 2 ^ k) * (10 * 10 ^ 16) := by ac_rfl
        _ < den0 * (10 * 10 ^ 16) := Nat.mul_lt_mul_of_pos_right hnum0_lt (by decide)
        _ = 10 * den0 * 10 ^ 16 := by ac_rfl
  have hdyad1 : DyadicEqDecimal m e num1 den1 exp10_0 := by
    unfold DyadicEqDecimal
    dsimp only [num1, den1, num0, den0]
    by_cases hp : exp10_0 > 0
    · have hnn : ¬ (exp10_0 < 0) := by omega
      have hge : exp10_0 ≥ 0 := by omega
      simp only [hp, hnn, hge, ↓reduceIte, Nat.mul_one]; ac_rfl
    · by_cases hn : exp10_0 < 0
      · have hnge : ¬ (exp10_0 ≥ 0) := by omega
        simp only [hp, hn, hnge, ↓reduceIte, Nat.mul_one]; ac_rfl
      · have hz : exp10_0 = 0 := by omega
        simp only [hz, show ¬ ((0 : Int) > 0) by omega,
          show (0 : Int) ≥ 0 by omega, ↓reduceIte, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
        ac_rfl
  have hup := scaleUp_spec 16 num1 den1 exp10_0 hden1_pos hreach_up
  let up := normalizeDecimal.scaleUp 16 num1 den1 exp10_0
  rcases hup with ⟨hden2, hlo2, _, _, hhi2⟩
  have hnum2_lt : up.1 < 10 * up.2.1 * 10 ^ 16 := by
    rw [hden2]
    by_cases hlt10 : num1 < 10 * den1
    · exact Nat.lt_of_lt_of_le (hhi2 hlt10) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    · have hge1 : ¬ (num1 < den1) := by omega
      have hup_eq : up = (num1, den1, exp10_0) := by
        dsimp only [up]; unfold normalizeDecimal.scaleUp; simp [hge1]
      rw [hup_eq]; exact hreach_dn
  have hdn := scaleDown_spec 16 up.1 up.2.1 up.2.2 (by rw [hden2]; exact hden1_pos)
    (by rw [hden2]; exact hlo2) hnum2_lt
  rcases hdn with ⟨hden3_pos, _, hlo3, hhi3, _, _⟩
  have hdyad_up : ∀ f a b c, DyadicEqDecimal m e a b c →
      DyadicEqDecimal m e (normalizeDecimal.scaleUp f a b c).1
        (normalizeDecimal.scaleUp f a b c).2.1 (normalizeDecimal.scaleUp f a b c).2.2 := by
    intro f; induction f with
    | zero => intro a b c h; exact h
    | succ f ih =>
      intro a b c h; unfold normalizeDecimal.scaleUp; split
      · exact ih _ _ _ (dyadic_scale_step m e a b c h).1
      · exact h
  have hdyad_dn : ∀ f a b c, DyadicEqDecimal m e a b c →
      DyadicEqDecimal m e (normalizeDecimal.scaleDown f a b c).1
        (normalizeDecimal.scaleDown f a b c).2.1 (normalizeDecimal.scaleDown f a b c).2.2 := by
    intro f; induction f with
    | zero => intro a b c h; exact h
    | succ f ih =>
      intro a b c h; unfold normalizeDecimal.scaleDown; split
      · exact ih _ _ _ (dyadic_scale_step m e a b c h).2
      · exact h
  have hdyad_final := hdyad_dn 16 up.1 up.2.1 up.2.2 (hdyad_up 16 num1 den1 exp10_0 hdyad1)
  have hpair1 : (if exp10_0 > 0 then (num0, den0 * 10 ^ exp10_0.toNat)
      else if exp10_0 < 0 then (num0 * 10 ^ (-exp10_0).toNat, den0)
      else (num0, den0)) = (num1, den1) := by
    dsimp only [num1, den1]; split
    · rfl
    · split <;> rfl
  have hnorm_eq : normalizeDecimal m e = normalizeDecimal.scaleDown 16 up.1 up.2.1 up.2.2 := by
    unfold normalizeDecimal
    dsimp only
    rw [hfdiv_eq]
    have hpair1' : (if exp10_0 > 0 then (if e ≥ 0 then m * 2 ^ e.toNat else m, (if e ≥ 0 then 1 else 2 ^ (-e).toNat) * 10 ^ exp10_0.toNat)
      else if exp10_0 < 0 then ((if e ≥ 0 then m * 2 ^ e.toNat else m) * 10 ^ (-exp10_0).toNat, if e ≥ 0 then 1 else 2 ^ (-e).toNat)
      else (if e ≥ 0 then m * 2 ^ e.toNat else m, if e ≥ 0 then 1 else 2 ^ (-e).toNat)) = (num1, den1) := hpair1
    rw [hpair1']
  change 0 < (normalizeDecimal m e).2.1 ∧ (normalizeDecimal m e).2.1 ≤ (normalizeDecimal m e).1 ∧
    (normalizeDecimal m e).1 < 10 * (normalizeDecimal m e).2.1 ∧
    DyadicEqDecimal m e (normalizeDecimal m e).1 (normalizeDecimal m e).2.1 (normalizeDecimal m e).2.2
  rw [hnorm_eq]
  exact ⟨hden3_pos, hlo3, hhi3, hdyad_final⟩

/-- Uniqueness of normalized decimal representation. -/
theorem normalized_decimal_unique {num1 den1 num2 den2 : Nat} {exp1 exp2 : Int}
    (hd1 : 0 < den1) (hlo1 : den1 ≤ num1) (hhi1 : num1 < 10 * den1)
    (hd2 : 0 < den2) (hlo2 : den2 ≤ num2) (hhi2 : num2 < 10 * den2)
    (heq : DecimalRatEq num1 den1 exp1 num2 den2 exp2) :
    exp1 = exp2 ∧ num1 * den2 = num2 * den1 := by
  unfold DecimalRatEq at heq
  by_cases hge : exp1 ≥ exp2
  · simp only [hge, ↓reduceIte, Nat.mul_one] at heq
    by_cases he : exp1 = exp2
    · subst he; simp at heq; exact ⟨rfl, heq⟩
    · exfalso
      have hpos : 1 ≤ (exp1 - exp2).toNat := by omega
      have h10 : 10 ≤ 10 ^ (exp1 - exp2).toNat :=
        Nat.le_trans (by decide : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by omega) hpos)
      have h1 : num2 * den1 < (10 * den2) * den1 := Nat.mul_lt_mul_of_pos_right hhi2 hd1
      have h2 : den1 * den2 * 10 ≤ num1 * den2 * 10 ^ (exp1 - exp2).toNat :=
        Nat.mul_le_mul (Nat.mul_le_mul_right den2 hlo1) h10
      have h3 : (10 * den2) * den1 = den1 * den2 * 10 := by ac_rfl
      omega
  · simp only [hge, ↓reduceIte, Nat.mul_one] at heq
    exfalso
    have hpos : 1 ≤ (exp2 - exp1).toNat := by omega
    have h10 : 10 ≤ 10 ^ (exp2 - exp1).toNat :=
      Nat.le_trans (by decide : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by omega) hpos)
    have h1 : num1 * den2 < (10 * den1) * den2 := Nat.mul_lt_mul_of_pos_right hhi1 hd2
    have h2 : den2 * den1 * 10 ≤ num2 * den1 * 10 ^ (exp2 - exp1).toNat :=
      Nat.mul_le_mul (Nat.mul_le_mul_right den1 hlo2) h10
    have h3 : (10 * den1) * den2 = den2 * den1 * 10 := by ac_rfl
    omega

/-- Two equal dyadic values `m1 * 2^e1 = m2 * 2^e2` produce equal `DecimalRatEq` triples. -/
theorem dyadicEqDecimal_to_ratEq {m1 m2 : Nat} {e1 e2 : Int}
    {num1 den1 num2 den2 : Nat} {exp1 exp2 : Int}
    (heqD : (if e1 ≥ e2 then m1 * 2 ^ (e1 - e2).toNat else m1) =
            (if e1 ≥ e2 then m2 else m2 * 2 ^ (e2 - e1).toNat))
    (h1 : DyadicEqDecimal m1 e1 num1 den1 exp1)
    (h2 : DyadicEqDecimal m2 e2 num2 den2 exp2) :
    DecimalRatEq num1 den1 exp1 num2 den2 exp2 := by
  unfold DyadicEqDecimal at h1 h2
  unfold DecimalRatEq
  let eMin : Int := min (min e1 e2) 0
  let pMin : Int := min (min exp1 exp2) 0
  have h2_1 : (if e1 ≥ 0 then m1 * 2 ^ e1.toNat else m1) * 2 ^ (0 - eMin).toNat =
      m1 * 2 ^ (e1 - eMin).toNat * (if e1 ≥ 0 then 1 else 2 ^ (-e1).toNat) := by
    by_cases h : e1 ≥ 0
    · simp only [h, ↓reduceIte, Nat.mul_one, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    · simp only [h, ↓reduceIte, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have h2_2 : (if e2 ≥ 0 then m2 * 2 ^ e2.toNat else m2) * 2 ^ (0 - eMin).toNat =
      m2 * 2 ^ (e2 - eMin).toNat * (if e2 ≥ 0 then 1 else 2 ^ (-e2).toNat) := by
    by_cases h : e2 ≥ 0
    · simp only [h, ↓reduceIte, Nat.mul_one, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
    · simp only [h, ↓reduceIte, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hm_eq : m1 * 2 ^ (e1 - eMin).toNat = m2 * 2 ^ (e2 - eMin).toNat := by
    by_cases hge : e1 ≥ e2
    · simp only [hge, ↓reduceIte] at heqD
      have hexp : (e1 - eMin).toNat = (e1 - e2).toNat + (e2 - eMin).toNat := by omega
      rw [hexp, Nat.pow_add, ← Nat.mul_assoc, heqD]
    · simp only [hge, ↓reduceIte] at heqD
      have hexp : (e2 - eMin).toNat = (e2 - e1).toNat + (e1 - eMin).toNat := by omega
      rw [hexp, Nat.pow_add, ← Nat.mul_assoc, ← heqD]
  have h10_1 : (if exp1 ≥ 0 then 10 ^ exp1.toNat else 1) * 10 ^ (0 - pMin).toNat =
      10 ^ (exp1 - pMin).toNat * (if exp1 < 0 then 10 ^ (-exp1).toNat else 1) := by
    by_cases h : exp1 ≥ 0
    · have hnn : ¬ (exp1 < 0) := by omega
      simp only [h, hnn, ↓reduceIte, Nat.mul_one, ← Nat.pow_add]; congr 1; omega
    · have hlt : exp1 < 0 := by omega
      simp only [h, hlt, ↓reduceIte, Nat.one_mul, ← Nat.pow_add]; congr 1; omega
  have h10_2 : (if exp2 ≥ 0 then 10 ^ exp2.toNat else 1) * 10 ^ (0 - pMin).toNat =
      10 ^ (exp2 - pMin).toNat * (if exp2 < 0 then 10 ^ (-exp2).toNat else 1) := by
    by_cases h : exp2 ≥ 0
    · have hnn : ¬ (exp2 < 0) := by omega
      simp only [h, hnn, ↓reduceIte, Nat.mul_one, ← Nat.pow_add]; congr 1; omega
    · have hlt : exp2 < 0 := by omega
      simp only [h, hlt, ↓reduceIte, Nat.one_mul, ← Nat.pow_add]; congr 1; omega
  have h1_clean : m1 * 2 ^ (e1 - eMin).toNat * den1 * 10 ^ (0 - pMin).toNat =
      num1 * 10 ^ (exp1 - pMin).toNat * 2 ^ (0 - eMin).toNat := by
    have hmul := congrArg (fun x => x * 2 ^ (0 - eMin).toNat * 10 ^ (0 - pMin).toNat) h1
    have hlhs :
        (if e1 ≥ 0 then m1 * 2 ^ e1.toNat else m1) * den1 * (if exp1 < 0 then 10 ^ (-exp1).toNat else 1) *
          2 ^ (0 - eMin).toNat * 10 ^ (0 - pMin).toNat =
        (m1 * 2 ^ (e1 - eMin).toNat * den1 * 10 ^ (0 - pMin).toNat) *
          ((if e1 ≥ 0 then 1 else 2 ^ (-e1).toNat) * (if exp1 < 0 then 10 ^ (-exp1).toNat else 1)) := by
      calc _ = ((if e1 ≥ 0 then m1 * 2 ^ e1.toNat else m1) * 2 ^ (0 - eMin).toNat) *
                den1 * (if exp1 < 0 then 10 ^ (-exp1).toNat else 1) * 10 ^ (0 - pMin).toNat := by ac_rfl
        _ = (m1 * 2 ^ (e1 - eMin).toNat * (if e1 ≥ 0 then 1 else 2 ^ (-e1).toNat)) *
                den1 * (if exp1 < 0 then 10 ^ (-exp1).toNat else 1) * 10 ^ (0 - pMin).toNat := by rw [h2_1]
        _ = _ := by ac_rfl
    have hrhs :
        (if e1 ≥ 0 then 1 else 2 ^ (-e1).toNat) * num1 * (if exp1 ≥ 0 then 10 ^ exp1.toNat else 1) *
          2 ^ (0 - eMin).toNat * 10 ^ (0 - pMin).toNat =
        (num1 * 10 ^ (exp1 - pMin).toNat * 2 ^ (0 - eMin).toNat) *
          ((if e1 ≥ 0 then 1 else 2 ^ (-e1).toNat) * (if exp1 < 0 then 10 ^ (-exp1).toNat else 1)) := by
      calc _ = num1 * 2 ^ (0 - eMin).toNat * (if e1 ≥ 0 then 1 else 2 ^ (-e1).toNat) *
                ((if exp1 ≥ 0 then 10 ^ exp1.toNat else 1) * 10 ^ (0 - pMin).toNat) := by ac_rfl
        _ = num1 * 2 ^ (0 - eMin).toNat * (if e1 ≥ 0 then 1 else 2 ^ (-e1).toNat) *
                (10 ^ (exp1 - pMin).toNat * (if exp1 < 0 then 10 ^ (-exp1).toNat else 1)) := by rw [h10_1]
        _ = _ := by ac_rfl
    rw [hlhs, hrhs] at hmul
    have hpos : 0 < (if e1 ≥ 0 then 1 else 2 ^ (-e1).toNat) * (if exp1 < 0 then 10 ^ (-exp1).toNat else 1) := by
      apply Nat.mul_pos
      · split
        · omega
        · exact Nat.pow_pos (by omega)
      · split
        · exact Nat.pow_pos (by omega)
        · omega
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have h2_clean : m2 * 2 ^ (e2 - eMin).toNat * den2 * 10 ^ (0 - pMin).toNat =
      num2 * 10 ^ (exp2 - pMin).toNat * 2 ^ (0 - eMin).toNat := by
    have hmul := congrArg (fun x => x * 2 ^ (0 - eMin).toNat * 10 ^ (0 - pMin).toNat) h2
    have hlhs :
        (if e2 ≥ 0 then m2 * 2 ^ e2.toNat else m2) * den2 * (if exp2 < 0 then 10 ^ (-exp2).toNat else 1) *
          2 ^ (0 - eMin).toNat * 10 ^ (0 - pMin).toNat =
        (m2 * 2 ^ (e2 - eMin).toNat * den2 * 10 ^ (0 - pMin).toNat) *
          ((if e2 ≥ 0 then 1 else 2 ^ (-e2).toNat) * (if exp2 < 0 then 10 ^ (-exp2).toNat else 1)) := by
      calc _ = ((if e2 ≥ 0 then m2 * 2 ^ e2.toNat else m2) * 2 ^ (0 - eMin).toNat) *
                den2 * (if exp2 < 0 then 10 ^ (-exp2).toNat else 1) * 10 ^ (0 - pMin).toNat := by ac_rfl
        _ = (m2 * 2 ^ (e2 - eMin).toNat * (if e2 ≥ 0 then 1 else 2 ^ (-e2).toNat)) *
                den2 * (if exp2 < 0 then 10 ^ (-exp2).toNat else 1) * 10 ^ (0 - pMin).toNat := by rw [h2_2]
        _ = _ := by ac_rfl
    have hrhs :
        (if e2 ≥ 0 then 1 else 2 ^ (-e2).toNat) * num2 * (if exp2 ≥ 0 then 10 ^ exp2.toNat else 1) *
          2 ^ (0 - eMin).toNat * 10 ^ (0 - pMin).toNat =
        (num2 * 10 ^ (exp2 - pMin).toNat * 2 ^ (0 - eMin).toNat) *
          ((if e2 ≥ 0 then 1 else 2 ^ (-e2).toNat) * (if exp2 < 0 then 10 ^ (-exp2).toNat else 1)) := by
      calc _ = num2 * 2 ^ (0 - eMin).toNat * (if e2 ≥ 0 then 1 else 2 ^ (-e2).toNat) *
                ((if exp2 ≥ 0 then 10 ^ exp2.toNat else 1) * 10 ^ (0 - pMin).toNat) := by ac_rfl
        _ = num2 * 2 ^ (0 - eMin).toNat * (if e2 ≥ 0 then 1 else 2 ^ (-e2).toNat) *
                (10 ^ (exp2 - pMin).toNat * (if exp2 < 0 then 10 ^ (-exp2).toNat else 1)) := by rw [h10_2]
        _ = _ := by ac_rfl
    rw [hlhs, hrhs] at hmul
    have hpos : 0 < (if e2 ≥ 0 then 1 else 2 ^ (-e2).toNat) * (if exp2 < 0 then 10 ^ (-exp2).toNat else 1) := by
      apply Nat.mul_pos
      · split
        · omega
        · exact Nat.pow_pos (by omega)
      · split
        · exact Nat.pow_pos (by omega)
        · omega
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have hcross :
      (num1 * den2 * 10 ^ (exp1 - pMin).toNat) * 2 ^ (0 - eMin).toNat =
      (num2 * den1 * 10 ^ (exp2 - pMin).toNat) * 2 ^ (0 - eMin).toNat := by
    calc (num1 * den2 * 10 ^ (exp1 - pMin).toNat) * 2 ^ (0 - eMin).toNat
      _ = (num1 * 10 ^ (exp1 - pMin).toNat * 2 ^ (0 - eMin).toNat) * den2 := by ac_rfl
      _ = (m1 * 2 ^ (e1 - eMin).toNat * den1 * 10 ^ (0 - pMin).toNat) * den2 := by rw [← h1_clean]
      _ = (m2 * 2 ^ (e2 - eMin).toNat * den2 * 10 ^ (0 - pMin).toNat) * den1 := by rw [hm_eq]; ac_rfl
      _ = (num2 * 10 ^ (exp2 - pMin).toNat * 2 ^ (0 - eMin).toNat) * den1 := by rw [h2_clean]
      _ = (num2 * den1 * 10 ^ (exp2 - pMin).toNat) * 2 ^ (0 - eMin).toNat := by ac_rfl
  have hcancel2 := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega) : 0 < 2 ^ (0 - eMin).toNat) hcross
  by_cases hge : exp1 ≥ exp2
  · simp only [hge, ↓reduceIte, Nat.mul_one]
    have hpow : (exp1 - pMin).toNat = (exp1 - exp2).toNat + (exp2 - pMin).toNat := by omega
    rw [hpow, Nat.pow_add, ← Nat.mul_assoc] at hcancel2
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) hcancel2
  · simp only [hge, ↓reduceIte, Nat.mul_one]
    have hpow : (exp2 - pMin).toNat = (exp2 - exp1).toNat + (exp1 - pMin).toNat := by omega
    rw [hpow, Nat.pow_add, ← Nat.mul_assoc] at hcancel2
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) hcancel2

/-! ## 3. Exact Closed-Form Specification of `roundDecimalDigits` -/

private theorem decDigitsVal_lt_pow (xs : List Nat) (hlt : ∀ x ∈ xs, x < 10) :
    decDigitsVal xs < 10 ^ xs.length := by
  induction xs with
  | nil => simp [decDigitsVal]
  | cons x xs ih =>
    rw [decDigitsVal_cons, List.length_cons, Nat.pow_succ']
    have hx : x < 10 := hlt x (by simp)
    have hih := ih (fun y hy => hlt y (by simp [hy]))
    have hle : (x + 1) * 10 ^ xs.length ≤ 10 * 10 ^ xs.length := Nat.mul_le_mul_right _ hx
    rw [Nat.add_mul, Nat.one_mul] at hle; omega

private theorem extract_spec (den : Nat) (hden : 0 < den) :
    ∀ (k num : Nat) (acc : List Nat),
      num < 10 * den →
      let res := roundDecimalDigits.extract den k num acc
      res.1.length = k + acc.length ∧
      (∀ d ∈ res.1, d < 10 ∨ d ∈ acc) ∧
      res.2 < 10 * den ∧
      (k = 0 ∨ res.1.headD 0 = ((num * 10 ^ (k - 1)) / den) % 10) ∧
      decDigitsVal res.1.reverse =
        decDigitsVal acc.reverse * 10 ^ k + (num * 10 ^ k) / (10 * den) ∧
      res.2 = ((num * 10 ^ k) % (10 * den)) := by
  intro k
  induction k with
  | zero =>
    intro num acc hlt
    simp only [roundDecimalDigits.extract, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
    refine ⟨by simp, fun _ hd => Or.inr hd, hlt, by simp, ?_, ?_⟩
    · rw [Nat.div_eq_of_lt hlt, Nat.add_zero]
    · exact (Nat.mod_eq_of_lt hlt).symm
  | succ k' ih =>
    intro num acc hlt
    unfold roundDecimalDigits.extract
    have hd_lt : num / den < 10 := by rw [Nat.div_lt_iff_lt_mul hden]; omega
    have hrem_lt : (num % den) * 10 < 10 * den := by
      have : num % den < den := Nat.mod_lt _ hden
      omega
    have hrec := ih ((num % den) * 10) ((num / den) :: acc) hrem_lt
    rcases hrec with ⟨hlen, hmem, hrem2, hhead, hval, hmod⟩
    have hnum_split : num * 10 ^ (k' + 1) =
        (num / den) * 10 ^ k' * (10 * den) + ((num % den) * 10) * 10 ^ k' := by
      have hdm : num = (num / den) * den + num % den := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod num den).symm
      calc num * 10 ^ (k' + 1)
        _ = ((num / den) * den + num % den) * (10 * 10 ^ k') := by rw [← hdm, Nat.pow_succ']
        _ = (num / den) * 10 ^ k' * (10 * den) + ((num % den) * 10) * 10 ^ k' := by
            rw [Nat.add_mul]
            have ha : (num / den) * den * (10 * 10 ^ k') = (num / den) * 10 ^ k' * (10 * den) := by ac_rfl
            have hb : num % den * (10 * 10 ^ k') = num % den * 10 * 10 ^ k' := by ac_rfl
            rw [ha, hb]
    have hdiv_step : (num * 10 ^ (k' + 1)) / (10 * den) =
        (num / den) * 10 ^ k' + (((num % den) * 10) * 10 ^ k') / (10 * den) := by
      rw [hnum_split, Nat.mul_comm ((num / den) * 10 ^ k') (10 * den),
          Nat.mul_add_div (by omega : 0 < 10 * den)]
    have hmod_step : (num * 10 ^ (k' + 1)) % (10 * den) =
        (((num % den) * 10) * 10 ^ k') % (10 * den) := by
      rw [hnum_split, Nat.mul_comm ((num / den) * 10 ^ k') (10 * den), Nat.mul_add_mod]
    refine ⟨by simp at hlen ⊢; omega, ?_, hrem2, Or.inr ?_, ?_, ?_⟩
    · intro d hd
      rcases hmem d hd with h10 | hm
      · exact Or.inl h10
      · simp only [List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact Or.inl hd_lt
        · exact Or.inr hm'
    · cases k' with
      | zero =>
        simp only [roundDecimalDigits.extract, List.headD_cons, Nat.add_sub_cancel, Nat.pow_zero,
          Nat.mul_one, Nat.mod_eq_of_lt hd_lt]
      | succ k'' =>
        rcases hhead with h0 | hhd
        · simp at h0
        · rw [hhd]
          have h10k : (num * 10 ^ (k'' + 1)) / den =
              (num / den) * 10 ^ (k'' + 1) + ((num % den) * 10 * 10 ^ k'') / den := by
            have hsp : num * 10 ^ (k'' + 1) =
                den * ((num / den) * 10 ^ (k'' + 1)) + ((num % den) * 10) * 10 ^ k'' := by
              have hdm : num = (num / den) * den + num % den := by
                rw [Nat.mul_comm]; exact (Nat.div_add_mod num den).symm
              calc num * 10 ^ (k'' + 1)
                _ = ((num / den) * den + num % den) * 10 ^ (k'' + 1) := by rw [← hdm]
                _ = (num / den) * den * 10 ^ (k'' + 1) + num % den * (10 * 10 ^ k'') := by
                    rw [Nat.add_mul, Nat.pow_succ']
                _ = _ := by
                    have ha : (num / den) * den * 10 ^ (k'' + 1) = den * ((num / den) * 10 ^ (k'' + 1)) := by ac_rfl
                    have hb : num % den * (10 * 10 ^ k'') = num % den * 10 * 10 ^ k'' := by ac_rfl
                    rw [ha, hb]
            rw [hsp, Nat.mul_add_div hden]
          have hsub : k'' + 1 + 1 - 1 = k'' + 1 := by omega
          have hsub2 : k'' + 1 - 1 = k'' := by omega
          rw [hsub, h10k]
          rw [hsub2] at hhd ⊢
          have hpow10 : (num / den) * 10 ^ (k'' + 1) = 10 * ((num / den) * 10 ^ k'') := by
            rw [Nat.pow_succ']; ac_rfl
          rw [hpow10, Nat.mul_add_mod]
    · rw [hval, List.reverse_cons, decDigitsVal_snoc, hdiv_step]
      rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ', Nat.add_assoc]
    · rw [hmod, hmod_step]

private theorem addCarry_spec :
    ∀ (revDs : List Nat),
      (∀ d ∈ revDs, d < 10) →
      let res := roundDecimalDigits.addCarry true revDs
      res.2.length = revDs.length ∧
      (∀ d ∈ res.2, d < 10) ∧
      (if res.1 then 10 ^ revDs.length else 0) + decDigitsVal res.2.reverse =
        decDigitsVal revDs.reverse + 1 := by
  intro revDs
  induction revDs with
  | nil => intro _; simp [roundDecimalDigits.addCarry, decDigitsVal]
  | cons d rest ih =>
    intro hlt
    have hd : d < 10 := hlt d (by simp)
    have hrest : ∀ x ∈ rest, x < 10 := fun x hx => hlt x (by simp [hx])
    unfold roundDecimalDigits.addCarry
    simp only [↓reduceIte]
    by_cases hd9 : d = 9
    · subst hd9
      simp only [beq_self_eq_true, ↓reduceIte]
      have ⟨hlen, hlt', hval⟩ := ih hrest
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hlt' x hx
      · simp only [List.reverse_cons, decDigitsVal_snoc, List.length_cons, Nat.add_zero]
        cases hc : (roundDecimalDigits.addCarry true rest).1
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hval ⊢
          rw [hval]; omega
        · simp only [hc, ↓reduceIte] at hval ⊢
          have hpow : 10 ^ (rest.length + 1) = 10 ^ rest.length * 10 := Nat.pow_succ _ _
          rw [hpow]
          have h10 := congrArg (· * 10) hval
          rw [Nat.add_mul, Nat.add_mul] at h10
          omega
    · have hneq : (d == 9) = false := beq_false_of_ne hd9
      simp only [hneq, Bool.false_eq_true, ↓reduceIte]
      have hfalse : ∀ xs : List Nat, roundDecimalDigits.addCarry false xs = (false, xs) := by
        intro xs; cases xs <;> rfl
      rw [hfalse]
      refine ⟨by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hrest x hx
      · simp [List.reverse_cons, decDigitsVal_snoc]; omega

/-- Exact closed-form specification of `roundDecimalDigits`. -/
theorem roundDecimalDigits_spec (num den : Nat) (exp10 : Int) (prec : Nat)
    (hden : 0 < den) (hlo : den ≤ num) (hhi : num < 10 * den) (hp : 1 ≤ prec) :
    let res := roundDecimalDigits num den exp10 prec
    let q := (num * 10 ^ (prec - 1)) / den
    let r := (num * 10 ^ (prec - 1)) % den
    let ru : Bool := decide (2 * r > den) || (decide (2 * r = den) && decide (q % 2 = 1))
    let q' := q + if ru then 1 else 0
    res.1.length = prec ∧
    (∀ d ∈ res.1, d < 10) ∧
    1 ≤ res.1.headD 0 ∧
    (if q' < 10 ^ prec then decDigitsVal res.1 = q' ∧ res.2 = exp10
     else res.1 = 1 :: List.replicate (prec - 1) 0 ∧ decDigitsVal res.1 = 10 ^ (prec - 1) ∧ res.2 = exp10 + 1) := by
  have hext := extract_spec den hden prec num [] hhi
  rcases hext with ⟨hlen, hmem, _, hhead, hval, hmod⟩
  simp only [List.length_nil, Nat.add_zero, List.reverse_nil, decDigitsVal_nil, Nat.zero_mul,
    Nat.zero_add] at hlen hval
  have hmem10 : ∀ d ∈ (roundDecimalDigits.extract den prec num []).1, d < 10 := fun d hd => by
    rcases hmem d hd with h10 | hm
    · exact h10
    · simp at hm
  have hpow : num * 10 ^ prec = (num * 10 ^ (prec - 1)) * 10 := by
    cases prec with | zero => omega | succ p' => simp [Nat.pow_succ, Nat.mul_assoc]
  have hq_eq : (num * 10 ^ prec) / (10 * den) = (num * 10 ^ (prec - 1)) / den := by
    rw [hpow, Nat.mul_comm 10 den]; exact Nat.mul_div_mul_right _ _ (by omega)
  have hrem_eq : (num * 10 ^ prec) % (10 * den) = ((num * 10 ^ (prec - 1)) % den) * 10 := by
    rw [hpow, Nat.mul_comm 10 den]; exact Nat.mul_mod_mul_right _ _ _
  let q := (num * 10 ^ (prec - 1)) / den
  let r := (num * 10 ^ (prec - 1)) % den
  have hq_lo : 10 ^ (prec - 1) ≤ q := by
    dsimp only [q]; rw [Nat.le_div_iff_mul_le hden, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hlo
  have hq_hi : q < 10 ^ prec := by
    dsimp only [q]; rw [Nat.div_lt_iff_lt_mul hden]
    have h1 : num * 10 ^ (prec - 1) < (10 * den) * 10 ^ (prec - 1) :=
      Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by omega))
    have h2 : (10 * den) * 10 ^ (prec - 1) = 10 ^ prec * den := by
      cases prec with | zero => omega | succ p' => rw [Nat.pow_succ']; ac_rfl
    omega
  have hhead_eq : (roundDecimalDigits.extract den prec num []).1.headD 0 = q % 10 := by
    rcases hhead with h0 | hh
    · omega
    · exact hh
  have hru_eq :
      (let rem10 := (roundDecimalDigits.extract den prec num []).2
       let lastDig := (roundDecimalDigits.extract den prec num []).1.headD 0
       if rem10 > 5 * den then true else if rem10 < 5 * den then false else (lastDig % 2) == 1) =
      (decide (2 * r > den) || (decide (2 * r = den) && decide (q % 2 = 1))) := by
    dsimp only
    rw [hmod, hrem_eq, hhead_eq]
    have hmod2 : (q % 10) % 2 = q % 2 := by omega
    rw [hmod2]
    change (if r * 10 > 5 * den then true else if r * 10 < 5 * den then false else (q % 2 == 1)) =
      (decide (2 * r > den) || (decide (2 * r = den) && decide (q % 2 = 1)))
    by_cases hgt : 2 * r > den
    · have hgt5 : r * 10 > 5 * den := by omega
      simp [hgt, hgt5]
    · by_cases hlt : 2 * r < den
      · have hlt5 : r * 10 < 5 * den := by omega
        have hng : ¬ (r * 10 > 5 * den) := by omega
        have hne2 : 2 * r ≠ den := by omega
        simp [hgt, hng, hlt5, hne2]
      · have heq : 2 * r = den := by omega
        have hng : ¬ (r * 10 > 5 * den) := by omega
        have hnl : ¬ (r * 10 < 5 * den) := by omega
        simp only [hng, hnl, heq, ↓reduceIte, decide_true, Bool.true_and]
        cases Nat.mod_two_eq_zero_or_one q with
        | inl h0 => simp [h0]
        | inr h1 => simp [h1]
  have hval_q : decDigitsVal (roundDecimalDigits.extract den prec num []).1.reverse = q := by
    rw [hval, hq_eq]
  have hhead_pos_of_ge : ∀ ds : List Nat, ds.length = prec → (∀ d ∈ ds, d < 10) →
      10 ^ (prec - 1) ≤ decDigitsVal ds → 1 ≤ ds.headD 0 := by
    intro ds hds_len hds_lt hds_ge
    cases ds with
    | nil => simp at hds_len; omega
    | cons d0 tl =>
      simp only [List.headD_cons]
      have htl_len : tl.length = prec - 1 := by simp at hds_len; omega
      have htl_lt : decDigitsVal tl < 10 ^ tl.length :=
        decDigitsVal_lt_pow tl (fun y hy => hds_lt y (by simp [hy]))
      rw [decDigitsVal_cons, htl_len] at hds_ge
      rw [htl_len] at htl_lt
      by_cases hz : d0 = 0
      · rw [hz, Nat.zero_mul, Nat.zero_add] at hds_ge; omega
      · omega
  have hrep_val : decDigitsVal (1 :: List.replicate (prec - 1) 0) = 10 ^ (prec - 1) := by
    rw [decDigitsVal_cons, List.length_replicate, Nat.one_mul]
    have hz : ∀ n, decDigitsVal (List.replicate n 0) = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ihn => rw [List.replicate_succ, decDigitsVal_cons, ihn]; simp
    rw [hz, Nat.add_zero]
  dsimp only
  unfold roundDecimalDigits
  dsimp only
  rw [hru_eq]
  change (let ru := decide (2 * r > den) || (decide (2 * r = den) && decide (q % 2 = 1))
    let res := if !ru then ((roundDecimalDigits.extract den prec num []).1.reverse, exp10)
      else
        let c := roundDecimalDigits.addCarry true (roundDecimalDigits.extract den prec num []).1
        if c.1 then (1 :: List.replicate (prec - 1) 0, exp10 + 1) else (c.2.reverse, exp10)
    res.1.length = prec ∧ (∀ d ∈ res.1, d < 10) ∧ 1 ≤ res.1.headD 0 ∧
    (if q + (if ru then 1 else 0) < 10 ^ prec then decDigitsVal res.1 = q + (if ru then 1 else 0) ∧ res.2 = exp10
     else res.1 = 1 :: List.replicate (prec - 1) 0 ∧ decDigitsVal res.1 = 10 ^ (prec - 1) ∧ res.2 = exp10 + 1))
  cases hru : (decide (2 * r > den) || (decide (2 * r = den) && decide (q % 2 = 1)))
  · dsimp only
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hq_hi]
    have hrev_lt : ∀ d ∈ (roundDecimalDigits.extract den prec num []).1.reverse, d < 10 :=
      fun d hd => hmem10 d (List.mem_reverse.mp hd)
    exact ⟨by simp [hlen], hrev_lt,
      hhead_pos_of_ge _ (by simp [hlen]) hrev_lt (by rw [hval_q]; exact hq_lo), hval_q, trivial⟩
  · dsimp only
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcarry := addCarry_spec (roundDecimalDigits.extract den prec num []).1 hmem10
    rcases hcarry with ⟨hclen, hcmem, hcval⟩
    rw [hlen, hval_q] at hcval
    cases hco : (roundDecimalDigits.addCarry true (roundDecimalDigits.extract den prec num []).1).1
    · simp only [hco, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hcval ⊢
      have hrev_lt : ∀ d ∈ (roundDecimalDigits.addCarry true (roundDecimalDigits.extract den prec num []).1).2.reverse, d < 10 :=
        fun d hd => hcmem d (List.mem_reverse.mp hd)
      have hrev_len : (roundDecimalDigits.addCarry true (roundDecimalDigits.extract den prec num []).1).2.reverse.length = prec := by
        simp [hclen, hlen]
      have hlt_rev : decDigitsVal (roundDecimalDigits.addCarry true (roundDecimalDigits.extract den prec num []).1).2.reverse < 10 ^ prec := by
        have h := decDigitsVal_lt_pow _ hrev_lt
        rwa [hrev_len] at h
      have hq1_lt : q + 1 < 10 ^ prec := by omega
      simp only [hq1_lt, ↓reduceIte]
      exact ⟨hrev_len, hrev_lt, hhead_pos_of_ge _ hrev_len hrev_lt (by rw [hcval]; omega), hcval, trivial⟩
    · simp only [hco, ↓reduceIte] at hcval ⊢
      have hq1_ge : ¬ (q + 1 < 10 ^ prec) := by omega
      simp only [hq1_ge, ↓reduceIte]
      refine ⟨by simp; omega, ?_, by simp, trivial, hrep_val, trivial⟩
      intro d hd
      simp only [List.mem_cons, List.mem_replicate] at hd
      rcases hd with rfl | ⟨_, rfl⟩ <;> omega

/-- Rational congruence for `roundDecimalDigits`. -/
theorem roundDecimalDigits_congr {num1 den1 num2 den2 : Nat} {exp1 exp2 : Int} (prec : Nat)
    (hd1 : 0 < den1) (hlo1 : den1 ≤ num1) (hhi1 : num1 < 10 * den1)
    (hd2 : 0 < den2) (hlo2 : den2 ≤ num2) (hhi2 : num2 < 10 * den2)
    (heq : DecimalRatEq num1 den1 exp1 num2 den2 exp2) (hp : 1 ≤ prec) :
    roundDecimalDigits num1 den1 exp1 prec = roundDecimalDigits num2 den2 exp2 prec := by
  have ⟨hexp, hrat⟩ := normalized_decimal_unique hd1 hlo1 hhi1 hd2 hlo2 hhi2 heq
  subst hexp
  have hs1 := roundDecimalDigits_spec num1 den1 exp1 prec hd1 hlo1 hhi1 hp
  have hs2 := roundDecimalDigits_spec num2 den2 exp1 prec hd2 hlo2 hhi2 hp
  rcases hs1 with ⟨hlen1, hlt1, _, hbody1⟩
  rcases hs2 with ⟨hlen2, hlt2, _, hbody2⟩
  have hscaled : (num1 * 10 ^ (prec - 1)) * den2 = (num2 * 10 ^ (prec - 1)) * den1 := by
    calc (num1 * 10 ^ (prec - 1)) * den2 = (num1 * den2) * 10 ^ (prec - 1) := by ac_rfl
      _ = (num2 * den1) * 10 ^ (prec - 1) := by rw [hrat]
      _ = (num2 * 10 ^ (prec - 1)) * den1 := by ac_rfl
  let q1 := (num1 * 10 ^ (prec - 1)) / den1
  let r1 := (num1 * 10 ^ (prec - 1)) % den1
  let q2 := (num2 * 10 ^ (prec - 1)) / den2
  let r2 := (num2 * 10 ^ (prec - 1)) % den2
  have hdm1 : num1 * 10 ^ (prec - 1) = q1 * den1 + r1 := by
    dsimp only [q1, r1]; rw [Nat.mul_comm _ den1]; exact (Nat.div_add_mod _ _).symm
  have hdm2 : num2 * 10 ^ (prec - 1) = q2 * den2 + r2 := by
    dsimp only [q2, r2]; rw [Nat.mul_comm _ den2]; exact (Nat.div_add_mod _ _).symm
  have hr1_lt : r1 < den1 := Nat.mod_lt _ hd1
  have hr2_lt : r2 < den2 := Nat.mod_lt _ hd2
  have hqr : q1 * (den1 * den2) + r1 * den2 = q2 * (den1 * den2) + r2 * den1 := by
    calc q1 * (den1 * den2) + r1 * den2 = (q1 * den1 + r1) * den2 := by rw [Nat.add_mul, Nat.mul_assoc]
      _ = (num1 * 10 ^ (prec - 1)) * den2 := by rw [← hdm1]
      _ = (num2 * 10 ^ (prec - 1)) * den1 := hscaled
      _ = (q2 * den2 + r2) * den1 := by rw [hdm2]
      _ = q2 * (den1 * den2) + r2 * den1 := by rw [Nat.add_mul]; congr 1; ac_rfl
  have hr1d2_lt : r1 * den2 < den1 * den2 := Nat.mul_lt_mul_of_pos_right hr1_lt hd2
  have hr2d1_lt : r2 * den1 < den1 * den2 := by
    rw [Nat.mul_comm den1 den2]; exact Nat.mul_lt_mul_of_pos_right hr2_lt hd1
  have hq_eq : q1 = q2 := by
    have hdiv1 : (q1 * (den1 * den2) + r1 * den2) / (den1 * den2) = q1 := by
      rw [Nat.mul_comm q1 (den1 * den2), Nat.mul_add_div (Nat.mul_pos hd1 hd2),
          Nat.div_eq_of_lt hr1d2_lt, Nat.add_zero]
    have hdiv2 : (q2 * (den1 * den2) + r2 * den1) / (den1 * den2) = q2 := by
      rw [Nat.mul_comm q2 (den1 * den2), Nat.mul_add_div (Nat.mul_pos hd1 hd2),
          Nat.div_eq_of_lt hr2d1_lt, Nat.add_zero]
    rw [← hdiv1, hqr, hdiv2]
  have hr_cross : r1 * den2 = r2 * den1 := by rw [hq_eq] at hqr; omega
  have hgt_iff : (2 * r1 > den1) ↔ (2 * r2 > den2) := by
    constructor <;> intro h
    · have h1 : den1 * den2 < 2 * r1 * den2 := Nat.mul_lt_mul_of_pos_right h hd2
      have h2 : 2 * r1 * den2 = 2 * r2 * den1 := by
        calc 2 * r1 * den2 = 2 * (r1 * den2) := by ac_rfl
          _ = 2 * (r2 * den1) := by rw [hr_cross]
          _ = 2 * r2 * den1 := by ac_rfl
      rw [h2, Nat.mul_comm den1 den2] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
    · have h1 : den2 * den1 < 2 * r2 * den1 := Nat.mul_lt_mul_of_pos_right h hd1
      have h2 : 2 * r2 * den1 = 2 * r1 * den2 := by
        calc 2 * r2 * den1 = 2 * (r2 * den1) := by ac_rfl
          _ = 2 * (r1 * den2) := by rw [← hr_cross]
          _ = 2 * r1 * den2 := by ac_rfl
      rw [h2, Nat.mul_comm den2 den1] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
  have heq_iff : (2 * r1 = den1) ↔ (2 * r2 = den2) := by
    constructor <;> intro h
    · have h1 : 2 * r2 * den1 = den2 * den1 := by
        calc 2 * r2 * den1 = 2 * (r2 * den1) := by ac_rfl
          _ = 2 * (r1 * den2) := by rw [← hr_cross]
          _ = (2 * r1) * den2 := by ac_rfl
          _ = den1 * den2 := by rw [h]
          _ = den2 * den1 := Nat.mul_comm _ _
      exact Nat.eq_of_mul_eq_mul_right hd1 h1
    · have h1 : 2 * r1 * den2 = den1 * den2 := by
        calc 2 * r1 * den2 = 2 * (r1 * den2) := by ac_rfl
          _ = 2 * (r2 * den1) := by rw [hr_cross]
          _ = (2 * r2) * den1 := by ac_rfl
          _ = den2 * den1 := by rw [h]
          _ = den1 * den2 := Nat.mul_comm _ _
      exact Nat.eq_of_mul_eq_mul_right hd2 h1
  have hru_eq :
      (decide (2 * r1 > den1) || (decide (2 * r1 = den1) && decide (q1 % 2 = 1))) =
      (decide (2 * r2 > den2) || (decide (2 * r2 = den2) && decide (q2 % 2 = 1))) := by
    rw [hq_eq]
    have hd_gt : decide (2 * r1 > den1) = decide (2 * r2 > den2) := by
      by_cases h : 2 * r1 > den1
      · simp [h, hgt_iff.mp h]
      · simp [h, show ¬ (2 * r2 > den2) from fun hc => h (hgt_iff.mpr hc)]
    have hd_eq : decide (2 * r1 = den1) = decide (2 * r2 = den2) := by
      by_cases h : 2 * r1 = den1
      · simp [h, heq_iff.mp h]
      · simp [h, show ¬ (2 * r2 = den2) from fun hc => h (heq_iff.mpr hc)]
    rw [hd_gt, hd_eq]
  change (if q1 + (if decide (2 * r1 > den1) || (decide (2 * r1 = den1) && decide (q1 % 2 = 1)) then 1 else 0) < 10 ^ prec
    then decDigitsVal (roundDecimalDigits num1 den1 exp1 prec).1 =
           q1 + (if decide (2 * r1 > den1) || (decide (2 * r1 = den1) && decide (q1 % 2 = 1)) then 1 else 0) ∧
         (roundDecimalDigits num1 den1 exp1 prec).2 = exp1
    else (roundDecimalDigits num1 den1 exp1 prec).1 = 1 :: List.replicate (prec - 1) 0 ∧
         decDigitsVal (roundDecimalDigits num1 den1 exp1 prec).1 = 10 ^ (prec - 1) ∧
         (roundDecimalDigits num1 den1 exp1 prec).2 = exp1 + 1) at hbody1
  change (if q2 + (if decide (2 * r2 > den2) || (decide (2 * r2 = den2) && decide (q2 % 2 = 1)) then 1 else 0) < 10 ^ prec
    then decDigitsVal (roundDecimalDigits num2 den2 exp1 prec).1 =
           q2 + (if decide (2 * r2 > den2) || (decide (2 * r2 = den2) && decide (q2 % 2 = 1)) then 1 else 0) ∧
         (roundDecimalDigits num2 den2 exp1 prec).2 = exp1
    else (roundDecimalDigits num2 den2 exp1 prec).1 = 1 :: List.replicate (prec - 1) 0 ∧
         decDigitsVal (roundDecimalDigits num2 den2 exp1 prec).1 = 10 ^ (prec - 1) ∧
         (roundDecimalDigits num2 den2 exp1 prec).2 = exp1 + 1) at hbody2
  rw [← hru_eq, ← hq_eq] at hbody2
  apply Prod.ext
  · by_cases hlt_q : q1 + (if decide (2 * r1 > den1) || (decide (2 * r1 = den1) && decide (q1 % 2 = 1)) then 1 else 0) < 10 ^ prec
    · simp only [hlt_q, ↓reduceIte] at hbody1 hbody2
      have hu1 := natToDecDigitsFixed_unique _ hlt1
      have hu2 := natToDecDigitsFixed_unique _ hlt2
      rw [hlen1, hbody1.1] at hu1
      rw [hlen2, hbody2.1] at hu2
      rw [← hu1, hu2]
    · simp only [hlt_q, ↓reduceIte] at hbody1 hbody2
      rw [hbody1.1, hbody2.1]
  · by_cases hlt_q : q1 + (if decide (2 * r1 > den1) || (decide (2 * r1 = den1) && decide (q1 % 2 = 1)) then 1 else 0) < 10 ^ prec
    · simp only [hlt_q, ↓reduceIte] at hbody1 hbody2
      rw [hbody1.2, hbody2.2]
    · simp only [hlt_q, ↓reduceIte] at hbody1 hbody2
      rw [hbody1.2.2, hbody2.2.2]

end

end VerifiedLibraries.Musl.Pure.FmtFp
