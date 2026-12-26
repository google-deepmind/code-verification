/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.Model

/-!
# Pure lemmas for Step 4 of `ryu::pretty::format32` (`CaseStudies.Ryu.Proofs.Format32.Step4Lemmas`)

- **Role**: `Role::Proof` (untrusted). Machine-independent facts used by the J1 → J2 segment
  proofs of `format32`.
- **Key Exports** (namespace `CaseStudies.Ryu.Format32Step4`):
  - `magic10_nat`, `magic10_toNat`: `umull x, w, #3435973837; lsr x, x, #35` is `w / 10`.
  - `cond_ule_iff`, `cond_shr_ule_iff`: the comparison-cascade branch conditions as `Nat` facts.
  - `decimalLength_lt`, `decimalLength_ge`, `decimalLength_cascade`: `decimalLength` by ranges.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Ryu.Format32Step4

open AsmCore

/-! ## 1. Division by 10 via the multiplier `3435973837` -/

theorem magic10_nat (v : Nat) (hv : v < 2 ^ 32) : v * 3435973837 / 2 ^ 35 = v / 10 := by
  have h := Nat.div_add_mod v 10
  have hr := Nat.mod_lt v (show 10 > 0 by decide)
  generalize v / 10 = q at *
  generalize v % 10 = r at *
  subst h
  omega

theorem magic10_toNat (v : Nat) :
    ((BitVec.zeroExtend 64 (BitVec.ofNat 32 v) * 3435973837#64) >>> 35).toNat = v % 2 ^ 32 / 10 := by
  have hv : v % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha : (BitVec.zeroExtend 64 (BitVec.ofNat 32 v)).toNat = v % 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide))
  have hm : (BitVec.zeroExtend 64 (BitVec.ofNat 32 v) * 3435973837#64).toNat =
      v % 2 ^ 32 * 3435973837 := by
    rw [BitVec.toNat_mul, ha]
    have : (3435973837#64).toNat = 3435973837 := rfl
    rw [this]
    apply Nat.mod_eq_of_lt
    have : v % 2 ^ 32 * 3435973837 < 2 ^ 32 * 3435973837 := Nat.mul_lt_mul_of_pos_right hv (by decide)
    exact Nat.lt_trans this (by decide)
  rw [BitVec.toNat_ushiftRight, hm, Nat.shiftRight_eq_div_pow]
  exact magic10_nat _ hv

/-! ## 2. Comparison-cascade branch conditions -/

theorem trunc_ofNat_toNat (d : Nat) : (BitVec.truncate 32 (BitVec.ofNat 64 d)).toNat = d % 2 ^ 32 := by
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd d (by decide)

theorem cond_ule_iff (d c : Nat) :
    (BitVec.truncate 32 (BitVec.ofNat 64 d)).ule (BitVec.ofNat 32 c) = true ↔
      d % 2 ^ 32 ≤ c % 2 ^ 32 := by
  rw [BitVec.ule, decide_eq_true_iff, trunc_ofNat_toNat, BitVec.toNat_ofNat]

theorem cond_shr_ule_iff (d k c : Nat) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) >>> k)).ule
        (BitVec.ofNat 32 c) = true ↔ d % 2 ^ 32 / 2 ^ k ≤ c % 2 ^ 32 := by
  have h1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d))).toNat = d % 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, trunc_ofNat_toNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  have h2 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) >>> k).toNat =
      d % 2 ^ 32 / 2 ^ k := by
    rw [BitVec.toNat_ushiftRight, h1, Nat.shiftRight_eq_div_pow]
  have h3 : (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) >>> k)).toNat =
      d % 2 ^ 32 / 2 ^ k := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, h2]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide)))
  rw [BitVec.ule, decide_eq_true_iff, h3, BitVec.toNat_ofNat]

theorem cond_ule_iff' {d c : Nat} (hd : d < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.truncate 32 (BitVec.ofNat 64 d)).ule (BitVec.ofNat 32 c) = true ↔ d ≤ c := by
  rw [cond_ule_iff, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hc]

theorem cond_shr_ule_iff' {d c : Nat} (k : Nat) (hd : d < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) >>> k)).ule
        (BitVec.ofNat 32 c) = true ↔ d / 2 ^ k ≤ c := by
  rw [cond_shr_ule_iff, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hc]

/-! ## 3. `decimalLength` by ranges -/

theorem natToDigits10Aux_acc (fuel n : Nat) (acc : List Nat) :
    natToDigits10Aux fuel n acc = natToDigits10Aux fuel n [] ++ acc := by
  induction fuel generalizing n acc with
  | zero => simp [natToDigits10Aux]
  | succ fuel ih =>
    unfold natToDigits10Aux
    split
    · simp
    · rw [ih (n / 10) ((n % 10) :: acc), ih (n / 10) [n % 10], List.append_assoc,
        List.singleton_append]

theorem natToDigits10Aux_fuel (f1 f2 n : Nat) (acc : List Nat) (h1 : n < f1) (h2 : n < f2) :
    natToDigits10Aux f1 n acc = natToDigits10Aux f2 n acc := by
  induction f1 generalizing f2 n acc with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold natToDigits10Aux
      split
      · rfl
      · exact ih f2 (n / 10) _ (by omega) (by omega)

theorem natToDigits10_lt {n : Nat} (hn : n < 10) : natToDigits10 n = [n] := by
  unfold natToDigits10 natToDigits10Aux
  simp [hn, Nat.mod_eq_of_lt hn]

theorem natToDigits10_ge {n : Nat} (hn : 10 ≤ n) :
    natToDigits10 n = natToDigits10 (n / 10) ++ [n % 10] := by
  unfold natToDigits10
  conv => lhs; unfold natToDigits10Aux
  simp only [show ¬ n < 10 by omega, ↓reduceIte]
  rw [natToDigits10Aux_fuel n (n / 10 + 1) (n / 10) _ (by omega) (by omega),
    natToDigits10Aux_acc]

theorem decimalLength_lt {n : Nat} (hn : n < 10) : decimalLength n = 1 := by
  simp [decimalLength, natToDigits10_lt hn]

theorem decimalLength_ge {n : Nat} (hn : 10 ≤ n) :
    decimalLength n = decimalLength (n / 10) + 1 := by
  simp [decimalLength, natToDigits10_ge hn]

/-- `decimalLength` on the nine ranges the comparison cascade distinguishes. -/
theorem decimalLength_cascade (n : Nat) (h : n < 1000000000) :
    decimalLength n =
      if n ≤ 9 then 1 else if n ≤ 99 then 2 else if n ≤ 999 then 3 else if n ≤ 9999 then 4
      else if n ≤ 99999 then 5 else if n ≤ 999999 then 6 else if n ≤ 9999999 then 7
      else if n ≤ 99999999 then 8 else 9 := by
  have step : ∀ m, 10 ≤ m → decimalLength m = decimalLength (m / 10) + 1 :=
    fun m hm => decimalLength_ge hm
  by_cases h1 : n ≤ 9
  · simp [h1, decimalLength_lt (show n < 10 by omega)]
  rw [step n (by omega)]
  by_cases h2 : n ≤ 99
  · simp [h1, h2, decimalLength_lt (show n / 10 < 10 by omega)]
  rw [step (n / 10) (by omega)]
  by_cases h3 : n ≤ 999
  · simp [h1, h2, h3, decimalLength_lt (show n / 10 / 10 < 10 by omega)]
  rw [step (n / 10 / 10) (by omega)]
  by_cases h4 : n ≤ 9999
  · simp [h1, h2, h3, h4, decimalLength_lt (show n / 10 / 10 / 10 < 10 by omega)]
  rw [step (n / 10 / 10 / 10) (by omega)]
  by_cases h5 : n ≤ 99999
  · simp [h1, h2, h3, h4, h5, decimalLength_lt (show n / 10 / 10 / 10 / 10 < 10 by omega)]
  rw [step (n / 10 / 10 / 10 / 10) (by omega)]
  by_cases h6 : n ≤ 999999
  · simp [h1, h2, h3, h4, h5, h6,
      decimalLength_lt (show n / 10 / 10 / 10 / 10 / 10 < 10 by omega)]
  rw [step (n / 10 / 10 / 10 / 10 / 10) (by omega)]
  by_cases h7 : n ≤ 9999999
  · simp [h1, h2, h3, h4, h5, h6, h7,
      decimalLength_lt (show n / 10 / 10 / 10 / 10 / 10 / 10 < 10 by omega)]
  rw [step (n / 10 / 10 / 10 / 10 / 10 / 10) (by omega)]
  by_cases h8 : n ≤ 99999999
  · simp [h1, h2, h3, h4, h5, h6, h7, h8,
      decimalLength_lt (show n / 10 / 10 / 10 / 10 / 10 / 10 / 10 < 10 by omega)]
  rw [step (n / 10 / 10 / 10 / 10 / 10 / 10 / 10) (by omega)]
  simp [h1, h2, h3, h4, h5, h6, h7, h8,
    decimalLength_lt (show n / 10 / 10 / 10 / 10 / 10 / 10 / 10 / 10 < 10 by omega)]

end CaseStudies.Ryu.Format32Step4
