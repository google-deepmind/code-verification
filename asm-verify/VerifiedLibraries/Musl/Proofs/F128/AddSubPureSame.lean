/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.F128.AddSubPureBase

/-!
# Pure IEEE-754 `binary128` Same-Sign & Cancellation Addition (`F128.AddSubPureSame`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl.F128

open VerifiedLibraries.Musl.Pure

/-- Hardware same-sign addition equivalence for `0 ≤ align ≤ 127` (`b8`/`b9 → b26 → b28 → {b27, b29, b30}`). -/
theorem hwPackF128_align_le_127_same (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hSame : big.msb = small.msb)
    (hAlignLe : (normF128 big).2 - (normF128 small).2 ≤ 127) :
    let sigB := (normF128 big).1
    let expB := (normF128 big).2
    let sigS := (normF128 small).1
    let expS := (normF128 small).2
    let align := (expB - expS).toNat
    let qS := (sigS * 8) / 2 ^ align
    let remS := (sigS * 8) % 2 ^ align
    let sHw := qS ||| (if remS ≠ 0 then 1 else 0)
    let sum := sigB * 8 + sHw
    (if sum < 2 ^ 116 then
      hwPackF128 big.msb sum expB
    else
      hwPackF128 big.msb ((sum / 2) ||| (sum % 2)) (expB + 1)) = f128Add big small := by
  dsimp only
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨hSigSLo, hSigSHi, hExpSLo, hExpSHi, hS0, hSne⟩
  rcases f128Add_finite_align_le_127 big small hbZ hbI hbN hsZ hsI hsN hle hAlignLe with
    ⟨hExpLe, heSGe, heSEq, _, hDvdS, hDvdB, hAddSame, _, _⟩
  rw [hAddSame hSame]
  let sigB := (normF128 big).1
  let expB := (normF128 big).2
  let sigS := (normF128 small).1
  let expS := (normF128 small).2
  let align := (expB - expS).toNat
  let shiftS := if (f128Exp small).toNat = 0 then (1 - expS).toNat else 0
  let eS : Int := if (f128Exp small).toNat = 0 then -16494 else expS - 16495
  let M := (sigB * 2 ^ align + sigS) / 2 ^ shiftS
  let qS := (sigS * 8) / 2 ^ align
  let remS := (sigS * 8) % 2 ^ align
  let sHw := qS ||| (if remS ≠ 0 then 1 else 0)
  let sum := sigB * 8 + sHw
  change eS = expS - 16495 + Int.ofNat shiftS at heSEq
  change -16494 ≤ eS at heSGe
  have hMScale : M * 2 ^ shiftS = sigB * 2 ^ align + sigS := by
    dsimp only [M]; exact Nat.div_mul_cancel (Nat.dvd_add hDvdB hDvdS)
  have hRemDm : sigS * 8 = qS * 2 ^ align + remS := by
    have := Nat.div_add_mod (sigS * 8) (2 ^ align); rw [Nat.mul_comm] at this; exact this.symm
  have hRemLt : remS < 2 ^ align := Nat.mod_lt _ (Nat.two_pow_pos align)
  have hMScale8 : M * 2 ^ shiftS * 8 = (sigB * 8 + qS) * 2 ^ align + remS := by
    rw [hMScale, Nat.add_mul, Nat.mul_right_comm sigB (2 ^ align) 8, hRemDm, ← Nat.add_assoc, ← Nat.add_mul]
  have hOrProps := nat_or_bit0_props qS (decide (remS ≠ 0))
  have hsHwEq : sHw = qS ||| (if decide (remS ≠ 0) then 1 else 0) := by
    dsimp only [sHw]; by_cases h : remS ≠ 0 <;> simp [h]
  have hsHwDiv8 : sHw / 8 = qS / 8 := by rw [hsHwEq]; exact hOrProps.2.1
  have hsHwMod8 : sHw % 8 = (qS % 8) ||| (if decide (remS ≠ 0) then 1 else 0) := by
    rw [hsHwEq]; exact hOrProps.2.2.1
  have hsHwBounds : qS ≤ sHw ∧ sHw ≤ qS + 1 := by
    rw [hsHwEq]
    by_cases hr : remS ≠ 0
    · have h1 := hOrProps.2.2.2.2 (decide_eq_true hr)
      by_cases he : qS % 2 = 0
      · rw [h1.1 he]; omega
      · rw [h1.2 (by omega)]; omega
    · rw [hOrProps.2.2.2.1 (decide_eq_false hr)]; omega
  have hSumEq8 : sum / 8 = sigB + qS / 8 ∧ sum % 8 = sHw % 8 := by
    dsimp only [sum]; constructor <;> omega
  -- Helper for subnormal inputs (expB ≤ 0): both big and small are subnormal, remS = 0, exact!
  have hSubExact : expB ≤ 0 → remS = 0 ∧ (f128Exp big).toNat = 0 ∧ (f128Exp small).toNat = 0 ∧
      eS = -16494 ∧ shiftS = (1 - expS).toNat ∧
      sum = M * 2 ^ (4 - expB).toNat := by
    intro hExpBLe0
    have heB0 : (f128Exp big).toNat = 0 := by
      apply Classical.byContradiction; intro hne; have := (hBne hne).1; omega
    have heS0 : (f128Exp small).toNat = 0 := by
      apply Classical.byContradiction; intro hne; have := (hSne hne).1; omega
    have heSEq' : eS = -16494 := by simp [eS, heS0]
    have hShS : shiftS = (1 - expS).toNat := by simp [shiftS, heS0]
    have hAlignLeShS : align ≤ shiftS := by dsimp only [align]; rw [hShS]; omega
    have hDvdSAlign : 2 ^ align ∣ sigS := Nat.dvd_trans (Nat.pow_dvd_pow 2 hAlignLeShS) hDvdS
    have hRem0 : remS = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hDvdSAlign 8)
    have hsHwEqQ : sHw = qS := by dsimp only [sHw]; simp [hRem0]
    have hSumMul : sum * 2 ^ align = M * 2 ^ (4 - expB).toNat * 2 ^ align := by
      dsimp only [sum]; rw [hsHwEqQ]
      have h1 : (sigB * 8 + qS) * 2 ^ align = M * 2 ^ shiftS * 8 := by rw [hMScale8, hRem0, Nat.add_zero]
      rw [h1, Nat.mul_assoc M, Nat.mul_assoc M, show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, ← Nat.pow_add]
      congr 2; dsimp only [align]; rw [hShS]; omega
    exact ⟨hRem0, heB0, heS0, heSEq', hShS, Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos align) hSumMul⟩
  have h2115 : (2 : Nat) ^ 115 = 2 ^ 112 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
  have h2116 : (2 : Nat) ^ 116 = 2 ^ 113 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
  have hSumLo : 2 ^ 115 ≤ sum := by dsimp only [sum]; rw [h2115]; omega
  change (if sum < 2 ^ 116 then hwPackF128 big.msb sum expB
    else hwPackF128 big.msb ((sum / 2) ||| (sum % 2)) (expB + 1)) =
    BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 big.msb M eS false)
  -- Split on carry vs no-carry
  by_cases hNoCarry : sum < 2 ^ 116
  · simp only [hNoCarry, ↓reduceIte]
    by_cases hExpBLe0 : expB ≤ 0
    · -- Subnormal output (no carry)
      rcases hSubExact hExpBLe0 with ⟨_, _, _, heSEq', _, hSumM⟩
      have hMEq : M * 2 ^ (eS - -16494).toNat = sum / 2 ^ (4 - expB).toNat := by
        rw [heSEq', Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one, hSumM,
          Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      exact hwPackF128_eq_fpRoundDyadicRN_subnormal big.msb sum expB M eS hSumLo hNoCarry
        hExpBLo hExpBLe0 heSGe hMEq
    · -- Normal output (no carry): expB ≥ 1
      have hExpBGe1 : 1 ≤ expB := by omega
      have heLe : eS ≤ expB - 16495 := by
        dsimp only [eS]; split
        · omega
        · omega
      let d := (expB - 16495 - eS).toNat
      have hdEq : d + shiftS = align := by
        have h1 : eS = expS - 16495 + (shiftS : Int) := by rw [← Int.ofNat_eq_natCast]; exact heSEq
        dsimp only [d, align]; rw [h1]; omega
      have hM8 : M * 2 ^ shiftS * 8 = ((sum / 8) * 8 + qS % 8) * 2 ^ align + remS := by
        rw [hMScale8, hSumEq8.1]
        have hdm := Nat.div_add_mod qS 8
        have : (sigB + qS / 8) * 8 + qS % 8 = sigB * 8 + qS := by omega
        rw [this]
      have hPowSplit : 2 ^ align = 2 ^ d * 2 ^ shiftS := by rw [← Nat.pow_add, hdEq]
      have hM8' : M * 8 * 2 ^ shiftS = (sum / 8) * 2 ^ d * 8 * 2 ^ shiftS + ((qS % 8) * 2 ^ align + remS) := by
        rw [Nat.mul_right_comm M 8 (2 ^ shiftS), hM8, Nat.add_mul, Nat.add_assoc]
        congr 1
        rw [hPowSplit]; ac_rfl
      have hPow8 : 2 ^ d * (8 * 2 ^ shiftS) = 8 * 2 ^ align := by rw [hPowSplit]; ac_rfl
      have hBounds : (sum / 8) * 2 ^ d ≤ M ∧ M < (sum / 8 + 1) * 2 ^ d := by
        have hPosSh : 0 < 2 ^ shiftS := Nat.two_pow_pos shiftS
        have hPos8Sh : 0 < 8 * 2 ^ shiftS := by omega
        have h1 : (sum / 8) * 2 ^ d * (8 * 2 ^ shiftS) ≤ M * (8 * 2 ^ shiftS) := by
          rw [← Nat.mul_assoc M 8, ← Nat.mul_assoc ((sum / 8) * 2 ^ d) 8, hM8']; omega
        have h2 : M * (8 * 2 ^ shiftS) < (sum / 8 + 1) * 2 ^ d * (8 * 2 ^ shiftS) := by
          have hqLt : qS % 8 < 8 := Nat.mod_lt qS (by decide)
          have hremBound : (qS % 8) * 2 ^ align + remS < 8 * 2 ^ align := by
            have hmul : (qS % 8 + 1) * 2 ^ align ≤ 8 * 2 ^ align := Nat.mul_le_mul_right _ hqLt
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega
          rw [← Nat.mul_assoc M 8, hM8', Nat.add_mul (sum / 8) 1, Nat.one_mul, Nat.add_mul,
            hPow8, ← Nat.mul_assoc ((sum / 8) * 2 ^ d) 8]
          omega
        exact ⟨Nat.le_of_mul_le_mul_right h1 hPos8Sh, Nat.lt_of_mul_lt_mul_right h2⟩
      have hZeroD : d = 0 → sum % 8 = 0 := by
        intro hd0
        have haEq : align = shiftS := by omega
        have hDvdAlign : 2 ^ align ∣ sigS := haEq ▸ hDvdS
        have hRem0 : remS = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hDvdAlign 8)
        have hqMod0 : qS % 8 = 0 := by
          rcases hDvdAlign with ⟨k, hk⟩
          have hqEq : qS = k * 8 := by
            dsimp only [qS]; rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos align)]
          rw [hqEq, Nat.mul_mod_left]
        rw [hSumEq8.2, hsHwMod8, hqMod0, decide_eq_false (by omega)]; rfl
      have hHalf : 0 < d →
          (sum % 8 < 4 → 2 * M < (2 * (sum / 8) + 1) * 2 ^ d) ∧
          (sum % 8 = 4 → 2 * M = (2 * (sum / 8) + 1) * 2 ^ d) ∧
          (4 < sum % 8 → (2 * (sum / 8) + 1) * 2 ^ d < 2 * M) := by
        intro _
        have hPos8Sh : 0 < 8 * 2 ^ shiftS := by have := Nat.two_pow_pos shiftS; omega
        have h2M : 2 * M * (8 * 2 ^ shiftS) =
            (2 * (sum / 8)) * 2 ^ d * (8 * 2 ^ shiftS) + 2 * ((qS % 8) * 2 ^ align + remS) := by
          have h1 := congrArg (2 * ·) hM8'
          rw [Nat.mul_add] at h1
          have hL : 2 * (M * 8 * 2 ^ shiftS) = 2 * M * (8 * 2 ^ shiftS) := by ac_rfl
          have hR : 2 * ((sum / 8) * 2 ^ d * 8 * 2 ^ shiftS) =
              2 * (sum / 8) * 2 ^ d * (8 * 2 ^ shiftS) := by ac_rfl
          rw [hL, hR] at h1; exact h1
        have hHalfRHS : (2 * (sum / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS) =
            (2 * (sum / 8)) * 2 ^ d * (8 * 2 ^ shiftS) + 8 * 2 ^ align := by
          rw [Nat.add_mul (2 * (sum / 8)) 1, Nat.one_mul, Nat.add_mul, hPow8]
        have hRgsCase : (sum % 8 < 4 → qS % 8 ≤ 3) ∧
            (sum % 8 = 4 → qS % 8 = 4 ∧ remS = 0) ∧
            (4 < sum % 8 → 5 ≤ qS % 8 ∨ (qS % 8 = 4 ∧ 0 < remS)) := by
          rw [hSumEq8.2, hsHwMod8]
          have hqLt : qS % 8 < 8 := Nat.mod_lt qS (by decide)
          by_cases hr : remS ≠ 0
          · simp only [decide_eq_true hr, ↓reduceIte]
            have hSub : ∀ r < 8, (r ||| 1 < 4 → r ≤ 3) ∧ (r ||| 1 ≠ 4) ∧ (4 < r ||| 1 → 5 ≤ r ∨ r = 4) := by
              intro r hrLt; match r with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
            rcases hSub (qS % 8) hqLt with ⟨h1, h2, h3⟩
            refine ⟨h1, fun h => absurd h h2, fun h => ?_⟩
            rcases h3 h with h5 | h4
            · exact Or.inl h5
            · exact Or.inr ⟨h4, Nat.pos_of_ne_zero hr⟩
          · have hr0 : remS = 0 := Classical.byContradiction hr
            simp only [decide_eq_false hr, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
            exact ⟨fun h => by omega, fun h => ⟨h, hr0⟩, fun h => Or.inl (by omega)⟩
        refine ⟨?_, ?_, ?_⟩
        · intro hlt
          have hqLe := hRgsCase.1 hlt
          have hStrict : 2 * ((qS % 8) * 2 ^ align + remS) < 8 * 2 ^ align := by
            have hmul : (qS % 8) * 2 ^ align ≤ 3 * 2 ^ align := Nat.mul_le_mul_right _ hqLe
            omega
          exact Nat.lt_of_mul_lt_mul_right (by rw [h2M, hHalfRHS]; omega :
            2 * M * (8 * 2 ^ shiftS) < (2 * (sum / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS))
        · intro heq
          rcases hRgsCase.2.1 heq with ⟨hq4, hr0⟩
          have hEqMul : 2 * M * (8 * 2 ^ shiftS) = (2 * (sum / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS) := by
            rw [h2M, hHalfRHS, hq4, hr0, Nat.add_zero]; omega
          exact Nat.eq_of_mul_eq_mul_right hPos8Sh hEqMul
        · intro hgt
          have hStrict : 8 * 2 ^ align < 2 * ((qS % 8) * 2 ^ align + remS) := by
            rcases hRgsCase.2.2 hgt with h5 | ⟨h4, hpos⟩
            · have hmul : 5 * 2 ^ align ≤ (qS % 8) * 2 ^ align := Nat.mul_le_mul_right _ h5
              have hpa := Nat.two_pow_pos align; omega
            · rw [h4]; omega
          exact Nat.lt_of_mul_lt_mul_right (by rw [h2M, hHalfRHS]; omega :
            (2 * (sum / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS) < 2 * M * (8 * 2 ^ shiftS))
      exact hwPackF128_eq_fpRoundDyadicRN_normal big.msb sum expB M eS hSumLo hNoCarry
        hExpBGe1 (by omega) heLe hBounds hZeroD hHalf
  · -- Carry case: 2^116 ≤ sum < 2^117
    simp only [hNoCarry, ↓reduceIte]
    have hSumGe : 2 ^ 116 ≤ sum := by omega
    have hqSLt : qS < 2 ^ 116 := by
      have h1 : sigS * 8 < 2 ^ 116 := by rw [h2116]; omega
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h1
    have hSumLt117 : sum < 2 ^ 117 := by
      have h2117 : (2 : Nat) ^ 117 = 2 ^ 116 + 2 ^ 116 := by rw [Nat.pow_succ, Nat.mul_two]
      have h1 : sigB * 8 < 2 ^ 116 := by rw [h2116]; omega
      have h2 : sHw ≤ 2 ^ 116 := by omega
      dsimp only [sum]; omega
    let resSig := (sum / 2) ||| (sum % 2)
    have hResProps := nat_or_bit0_props (sum / 2) (decide (sum % 2 = 1))
    have hResEq : resSig = (sum / 2) ||| (if decide (sum % 2 = 1) then 1 else 0) := by
      have hmod2 : sum % 2 = if decide (sum % 2 = 1) = true then 1 else 0 := by
        have hlt := Nat.mod_lt sum (by decide : 0 < 2)
        by_cases h : sum % 2 = 1
        · simp [h]
        · simp [h]; omega
      exact congrArg ((sum / 2) ||| ·) hmod2
    have hResLo : 2 ^ 115 ≤ resSig := by
      have h1 : 2 ^ 115 ≤ sum / 2 := by
        refine (Nat.le_div_iff_mul_le (by decide)).mpr ?_
        rwa [show (2 : Nat) ^ 115 * 2 = 2 ^ 116 from (Nat.pow_succ 2 115).symm]
      have h2 : sum / 2 ≤ resSig := by
        rw [hResEq]
        by_cases h : sum % 2 = 1
        · have hp := hResProps.2.2.2.2 (decide_eq_true h)
          by_cases he : (sum / 2) % 2 = 0
          · rw [hp.1 he]; omega
          · rw [hp.2 (by omega)]; omega
        · rw [hResProps.2.2.2.1 (decide_eq_false h)]; exact Nat.le_refl _
      exact Nat.le_trans h1 h2
    have hResHi : resSig < 2 ^ 116 := by
      have h1 : sum / 2 < 2 ^ 116 := by
        refine (Nat.div_lt_iff_lt_mul (by decide)).mpr ?_
        rwa [show (2 : Nat) ^ 116 * 2 = 2 ^ 117 from (Nat.pow_succ 2 116).symm]
      have h2 : sum / 2 % 2 = 0 → sum / 2 + 1 < 2 ^ 116 := by
        intro he
        have hEven : (2 : Nat) ^ 116 % 2 = 0 := by rw [Nat.pow_succ 2 115, Nat.mul_mod_left]
        omega
      rw [hResEq]
      by_cases h : sum % 2 = 1
      · have hp := hResProps.2.2.2.2 (decide_eq_true h)
        by_cases he : (sum / 2) % 2 = 0
        · rw [hp.1 he]; exact h2 he
        · rw [hp.2 (by omega)]; exact h1
      · rw [hResProps.2.2.2.1 (decide_eq_false h)]; exact h1
    by_cases hExpBLeM1 : expB + 1 ≤ 0
    · -- Subnormal output (with carry, expB ≤ -1)
      rcases hSubExact (by omega) with ⟨_, _, _, heSEq', _, hSumM⟩
      have h4sub : 4 - expB = (4 - (expB + 1)) + 1 := by omega
      have hPowSub : 2 ^ (4 - expB).toNat = 2 ^ (4 - (expB + 1)).toNat * 2 := by
        have h1 : (4 - expB).toNat = (4 - (expB + 1)).toNat + 1 := by omega
        rw [h1, Nat.pow_succ]
      have hSumEven : sum % 2 = 0 := by
        rw [hSumM, hPowSub, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
      have hResExact : resSig = M * 2 ^ (4 - (expB + 1)).toNat := by
        dsimp only [resSig]; rw [hSumEven, Nat.or_zero, hSumM, hPowSub, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (by decide)]
      have hMEq : M * 2 ^ (eS - -16494).toNat = resSig / 2 ^ (4 - (expB + 1)).toNat := by
        rw [heSEq', Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one, hResExact,
          Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      exact hwPackF128_eq_fpRoundDyadicRN_subnormal big.msb resSig (expB + 1) M eS hResLo hResHi
        (by omega) hExpBLeM1 heSGe hMEq
    · -- Normal output (with carry, expB + 1 ≥ 1, so expB + 1 ≤ 32767)
      have hExpGe1 : 1 ≤ expB + 1 := by omega
      have heLe : eS ≤ (expB + 1) - 16495 := by
        dsimp only [eS]; split
        · omega
        · omega
      let d := (expB + 1 - 16495 - eS).toNat
      have hdEq : d + shiftS = align + 1 := by
        have h1 : eS = expS - 16495 + (shiftS : Int) := by rw [← Int.ofNat_eq_natCast]; exact heSEq
        dsimp only [d, align]; rw [h1]; omega
      have hResDiv8 : resSig / 8 = (sigB * 8 + qS) / 16 := by
        have h1 : resSig / 8 = (sum / 2) / 8 := by rw [hResEq]; exact hResProps.2.1
        have h2 : (sum / 2) / 8 = sum / 16 := Nat.div_div_eq_div_mul sum 2 8
        have h3 : sum / 16 = (sigB * 8 + qS) / 16 := by
          have : (sigB * 8 + qS) / 8 = sum / 8 := by dsimp only [sum]; omega
          rw [← Nat.div_div_eq_div_mul (sigB * 8 + qS) 8 2, ← Nat.div_div_eq_div_mul sum 8 2, this]
        rw [h1, h2, h3]
      have hPow16 : 2 ^ d * (8 * 2 ^ shiftS) = 16 * 2 ^ align := by
        have hPowSplit : 2 ^ (align + 1) = 2 ^ d * 2 ^ shiftS := by rw [← Nat.pow_add, hdEq]
        calc 2 ^ d * (8 * 2 ^ shiftS)
            = 8 * (2 ^ d * 2 ^ shiftS) := by ac_rfl
          _ = 8 * 2 ^ (align + 1) := by rw [hPowSplit]
          _ = 16 * 2 ^ align := by rw [Nat.pow_succ]; omega
      have hM8 : M * 8 * 2 ^ shiftS =
          (resSig / 8) * 2 ^ d * 8 * 2 ^ shiftS + (((sigB * 8 + qS) % 16) * 2 ^ align + remS) := by
        have hdm16 := Nat.div_add_mod (sigB * 8 + qS) 16
        have hSplit16 : sigB * 8 + qS = (resSig / 8) * 16 + (sigB * 8 + qS) % 16 := by
          rw [hResDiv8]; rw [Nat.mul_comm] at hdm16; exact hdm16.symm
        have hTerm1 : (resSig / 8) * 16 * 2 ^ align = (resSig / 8) * 2 ^ d * 8 * 2 ^ shiftS := by
          calc (resSig / 8) * 16 * 2 ^ align
              = (resSig / 8) * (16 * 2 ^ align) := Nat.mul_assoc _ _ _
            _ = (resSig / 8) * (2 ^ d * (8 * 2 ^ shiftS)) := by rw [← hPow16]
            _ = (resSig / 8) * 2 ^ d * 8 * 2 ^ shiftS := by ac_rfl
        calc M * 8 * 2 ^ shiftS
            = M * 2 ^ shiftS * 8 := Nat.mul_right_comm M 8 (2 ^ shiftS)
          _ = (sigB * 8 + qS) * 2 ^ align + remS := hMScale8
          _ = ((resSig / 8) * 16 + (sigB * 8 + qS) % 16) * 2 ^ align + remS := by rw [← hSplit16]
          _ = (resSig / 8) * 16 * 2 ^ align + (((sigB * 8 + qS) % 16) * 2 ^ align + remS) := by
                rw [Nat.add_mul, Nat.add_assoc]
          _ = (resSig / 8) * 2 ^ d * 8 * 2 ^ shiftS + (((sigB * 8 + qS) % 16) * 2 ^ align + remS) := by
                rw [hTerm1]
      have hBounds : (resSig / 8) * 2 ^ d ≤ M ∧ M < (resSig / 8 + 1) * 2 ^ d := by
        have hPos8Sh : 0 < 8 * 2 ^ shiftS := by have := Nat.two_pow_pos shiftS; omega
        have h1 : (resSig / 8) * 2 ^ d * (8 * 2 ^ shiftS) ≤ M * (8 * 2 ^ shiftS) := by
          rw [← Nat.mul_assoc M 8, ← Nat.mul_assoc ((resSig / 8) * 2 ^ d) 8, hM8]; omega
        have h2 : M * (8 * 2 ^ shiftS) < (resSig / 8 + 1) * 2 ^ d * (8 * 2 ^ shiftS) := by
          have hr16Lt : (sigB * 8 + qS) % 16 < 16 := Nat.mod_lt _ (by decide)
          have hremBound : ((sigB * 8 + qS) % 16) * 2 ^ align + remS < 16 * 2 ^ align := by
            have hmul : ((sigB * 8 + qS) % 16 + 1) * 2 ^ align ≤ 16 * 2 ^ align := Nat.mul_le_mul_right _ hr16Lt
            rw [Nat.add_mul, Nat.one_mul] at hmul; omega
          rw [← Nat.mul_assoc M 8, hM8, Nat.add_mul (resSig / 8) 1, Nat.one_mul, Nat.add_mul,
            hPow16, ← Nat.mul_assoc ((resSig / 8) * 2 ^ d) 8]
          omega
        exact ⟨Nat.le_of_mul_le_mul_right h1 hPos8Sh, Nat.lt_of_mul_lt_mul_right h2⟩
      have hZeroD : d = 0 → resSig % 8 = 0 := by
        intro hd0
        -- d = 0 means shiftS = align + 1, so small is subnormal and 2^(align + 1) ∣ sigS, and also expB = 0 (subnormal)
        have hS0' : (f128Exp small).toNat = 0 := by
          apply Classical.byContradiction; intro hne
          have : shiftS = 0 := by simp [shiftS, hne]
          omega
        have hB0' : (f128Exp big).toNat = 0 := by
          have : expB = 0 := by
            have := (hS0 hS0').1; dsimp only [d, eS] at hd0; simp only [hS0', ↓reduceIte] at hd0; omega
          apply Classical.byContradiction; intro hne; have := (hBne hne).1; omega
        rcases hSubExact (by have := (hB0 hB0').1; omega) with ⟨hRem0, _, _, _, hShS, hSumM⟩
        have hExpB0 : expB = 0 := by
          dsimp only [d, eS] at hd0; simp only [hS0', ↓reduceIte] at hd0; have := (hB0 hB0').1; omega
        have hSumM16 : sum = M * 16 := by rw [hSumM, hExpB0]; rfl
        have hRes8 : resSig = M * 8 := by
          dsimp only [resSig]; rw [hSumM16, show M * 16 = (M * 8) * 2 by omega, Nat.mul_mod_left,
            Nat.or_zero, Nat.mul_div_cancel _ (by decide)]
        rw [hRes8, Nat.mul_mod_left]
      have hHalf : 0 < d →
          (resSig % 8 < 4 → 2 * M < (2 * (resSig / 8) + 1) * 2 ^ d) ∧
          (resSig % 8 = 4 → 2 * M = (2 * (resSig / 8) + 1) * 2 ^ d) ∧
          (4 < resSig % 8 → (2 * (resSig / 8) + 1) * 2 ^ d < 2 * M) := by
        intro _
        have hPos8Sh : 0 < 8 * 2 ^ shiftS := by have := Nat.two_pow_pos shiftS; omega
        have h2M : 2 * M * (8 * 2 ^ shiftS) =
            (2 * (resSig / 8)) * 2 ^ d * (8 * 2 ^ shiftS) + 2 * (((sigB * 8 + qS) % 16) * 2 ^ align + remS) := by
          have h1 := congrArg (2 * ·) hM8
          rw [Nat.mul_add] at h1
          have hL : 2 * (M * 8 * 2 ^ shiftS) = 2 * M * (8 * 2 ^ shiftS) := by ac_rfl
          have hR : 2 * ((resSig / 8) * 2 ^ d * 8 * 2 ^ shiftS) =
              2 * (resSig / 8) * 2 ^ d * (8 * 2 ^ shiftS) := by ac_rfl
          rw [hL, hR] at h1; exact h1
        have hHalfRHS : (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS) =
            (2 * (resSig / 8)) * 2 ^ d * (8 * 2 ^ shiftS) + 16 * 2 ^ align := by
          rw [Nat.add_mul (2 * (resSig / 8)) 1, Nat.one_mul, Nat.add_mul, hPow16]
        -- Relate resSig % 8 to r16 := (sigB * 8 + qS) % 16 and remS
        have hResMod : resSig % 8 = (((sigB * 8 + qS) % 16) / 2) |||
            (if ((sigB * 8 + qS) % 16) % 2 = 1 ∨ remS ≠ 0 then 1 else 0) := by
          have hSumMod16 : sum % 16 = ((sigB * 8 + qS) % 16) ||| (if remS ≠ 0 then 1 else 0) := by
            have h1 : sum / 8 = (sigB * 8 + qS) / 8 := by dsimp only [sum]; omega
            have h2 : sum % 8 = ((sigB * 8 + qS) % 8) ||| (if remS ≠ 0 then 1 else 0) := by
              rw [hSumEq8.2, hsHwMod8]
              have hqM : (sigB * 8 + qS) % 8 = qS % 8 := by omega
              rw [hqM]; by_cases hr : remS ≠ 0 <;> simp [hr]
            have hdmA : sum = (sum / 8) * 8 + sum % 8 := by have := Nat.div_add_mod sum 8; omega
            have hdmB : sigB * 8 + qS = ((sigB * 8 + qS) / 8) * 8 + (sigB * 8 + qS) % 8 := by
              have := Nat.div_add_mod (sigB * 8 + qS) 8; omega
            have h16eq : ∀ k r : Nat, r < 8 → (k * 8 + r) % 16 = (k % 2) * 8 + r := by
              intro k r hr
              have hk := Nat.div_add_mod k 2
              have h1 : k * 8 + r = 16 * (k / 2) + ((k % 2) * 8 + r) := by omega
              rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hdmA, h16eq _ _ (Nat.mod_lt sum (by decide)), h1, h2]
            have hB16 : (sigB * 8 + qS) % 16 = ((sigB * 8 + qS) / 8 % 2) * 8 + (sigB * 8 + qS) % 8 := by
              calc (sigB * 8 + qS) % 16
                  = (((sigB * 8 + qS) / 8) * 8 + (sigB * 8 + qS) % 8) % 16 := by rw [← hdmB]
                _ = ((sigB * 8 + qS) / 8 % 2) * 8 + (sigB * 8 + qS) % 8 := h16eq _ _ (Nat.mod_lt _ (by decide))
            rw [hB16]
            have hbitLt : (sigB * 8 + qS) % 8 < 8 := Nat.mod_lt _ (by decide)
            have hkLt : (sigB * 8 + qS) / 8 % 2 < 2 := Nat.mod_lt _ (by decide)
            by_cases hr : remS ≠ 0
            · simp only [ne_eq, hr, not_false_eq_true, ↓reduceIte]
              revert hbitLt hkLt
              generalize (sigB * 8 + qS) % 8 = r; generalize (sigB * 8 + qS) / 8 % 2 = k
              intro hrLt hkLt
              match k, r with
              | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7
              | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 | 1, 7 => decide
              | _ + 2, _ | _, _ + 8 => omega
            · simp only [hr, ↓reduceIte, Nat.or_zero]
          have hSumDiv2Mod8 : (sum / 2) % 8 = (sum % 16) / 2 := by
            rw [show (16 : Nat) = 2 * 8 from rfl, Nat.mod_mul_right_div_self]
          have hSumMod2 : sum % 2 = (sum % 16) % 2 := (Nat.mod_mod_of_dvd sum (by decide)).symm
          rw [hResEq, hResProps.2.2.1, hSumDiv2Mod8, hSumMod2, hSumMod16]
          have hr16Lt : (sigB * 8 + qS) % 16 < 16 := Nat.mod_lt _ (by decide)
          by_cases hr : remS ≠ 0
          · simp only [ne_eq, hr, not_false_eq_true, ↓reduceIte, or_true]
            revert hr16Lt; generalize (sigB * 8 + qS) % 16 = r16; intro hlt
            match r16 with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
            | _ + 16 => omega
          · simp only [hr, ↓reduceIte, Nat.or_zero, or_false]
            revert hr16Lt; generalize (sigB * 8 + qS) % 16 = r16; intro hlt
            match r16 with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
            | _ + 16 => omega
        have hRgsCase : (resSig % 8 < 4 → (sigB * 8 + qS) % 16 ≤ 7) ∧
            (resSig % 8 = 4 → (sigB * 8 + qS) % 16 = 8 ∧ remS = 0) ∧
            (4 < resSig % 8 → 9 ≤ (sigB * 8 + qS) % 16 ∨ ((sigB * 8 + qS) % 16 = 8 ∧ 0 < remS)) := by
          rw [hResMod]
          have hr16Lt : (sigB * 8 + qS) % 16 < 16 := Nat.mod_lt _ (by decide)
          by_cases hr : remS ≠ 0
          · simp only [ne_eq, hr, not_false_eq_true, or_true, ↓reduceIte]
            have hFin : ∀ r16 < 16, ((r16 / 2) ||| 1 < 4 → r16 ≤ 7) ∧ ((r16 / 2) ||| 1 ≠ 4) ∧
                (4 < (r16 / 2) ||| 1 → 9 ≤ r16 ∨ r16 = 8) := by
              intro r16 hlt
              match r16 with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
              | _ + 16 => omega
            rcases hFin ((sigB * 8 + qS) % 16) hr16Lt with ⟨h1, h2, h3⟩
            refine ⟨h1, fun h => absurd h h2, fun h => ?_⟩
            rcases h3 h with h9 | h8
            · exact Or.inl h9
            · exact Or.inr ⟨h8, Nat.pos_of_ne_zero hr⟩
          · have hr0 : remS = 0 := Classical.byContradiction hr
            simp only [hr, or_false]
            have hFin : ∀ r16 < 16,
                (((r16 / 2) ||| (if r16 % 2 = 1 then 1 else 0)) < 4 → r16 ≤ 7) ∧
                (((r16 / 2) ||| (if r16 % 2 = 1 then 1 else 0)) = 4 → r16 = 8) ∧
                (4 < ((r16 / 2) ||| (if r16 % 2 = 1 then 1 else 0)) → 9 ≤ r16) := by
              intro r16 hlt
              match r16 with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
              | _ + 16 => omega
            rcases hFin ((sigB * 8 + qS) % 16) hr16Lt with ⟨h1, h2, h3⟩
            exact ⟨h1, fun h => ⟨h2 h, hr0⟩, fun h => Or.inl (h3 h)⟩
        refine ⟨?_, ?_, ?_⟩
        · intro hlt
          have hqLe := hRgsCase.1 hlt
          have hStrict : 2 * (((sigB * 8 + qS) % 16) * 2 ^ align + remS) < 16 * 2 ^ align := by
            have hmul : ((sigB * 8 + qS) % 16) * 2 ^ align ≤ 7 * 2 ^ align := Nat.mul_le_mul_right _ hqLe
            omega
          exact Nat.lt_of_mul_lt_mul_right (by rw [h2M, hHalfRHS]; omega :
            2 * M * (8 * 2 ^ shiftS) < (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS))
        · intro heq
          rcases hRgsCase.2.1 heq with ⟨hq8, hr0⟩
          have hEqMul : 2 * M * (8 * 2 ^ shiftS) = (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS) := by
            rw [h2M, hHalfRHS, hq8, hr0, Nat.add_zero]; omega
          exact Nat.eq_of_mul_eq_mul_right hPos8Sh hEqMul
        · intro hgt
          have hStrict : 16 * 2 ^ align < 2 * (((sigB * 8 + qS) % 16) * 2 ^ align + remS) := by
            rcases hRgsCase.2.2 hgt with h9 | ⟨h8, hpos⟩
            · have hmul : 9 * 2 ^ align ≤ ((sigB * 8 + qS) % 16) * 2 ^ align := Nat.mul_le_mul_right _ h9
              have hpa := Nat.two_pow_pos align; omega
            · rw [h8]; omega
          exact Nat.lt_of_mul_lt_mul_right (by rw [h2M, hHalfRHS]; omega :
            (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ shiftS) < 2 * M * (8 * 2 ^ shiftS))
      exact hwPackF128_eq_fpRoundDyadicRN_normal big.msb resSig (expB + 1) M eS hResLo hResHi
        hExpGe1 (by omega) heLe hBounds hZeroD hHalf

/-- Exact opposite-sign cancellation (`b18 → b19`): when `sigB * 8 = sHw`, `f128Add big small = +0`. -/
theorem f128Add_cancel_eq_posZero (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hOpp : big.msb ≠ small.msb)
    (hAlignLe : (normF128 big).2 - (normF128 small).2 ≤ 127)
    (hEqHw : let align := ((normF128 big).2 - (normF128 small).2).toNat
      let qS := ((normF128 small).1 * 8) / 2 ^ align
      let remS := ((normF128 small).1 * 8) % 2 ^ align
      (normF128 big).1 * 8 = qS ||| (if remS ≠ 0 then 1 else 0)) :
    f128Add big small = 0#128 := by
  dsimp only at hEqHw
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, _, _, _, _, _⟩
  rcases normF128_props small hsZ hsI hsN with ⟨_, hSigSHi, _, _, _, _⟩
  rcases f128Add_finite_align_le_127 big small hbZ hbI hbN hsZ hsI hsN hle hAlignLe with
    ⟨_, _, _, _, _, _, _, hCancel, _⟩
  let sigB := (normF128 big).1
  let sigS := (normF128 small).1
  let align := ((normF128 big).2 - (normF128 small).2).toNat
  let qS := (sigS * 8) / 2 ^ align
  let remS := (sigS * 8) % 2 ^ align
  have hAlign0 : align = 0 := by
    apply Classical.byContradiction; intro hne
    have h2 : 2 ≤ 2 ^ align := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ align by omega)
      simpa using this
    have hqLt : qS < 2 ^ 115 := by
      refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos align)).mpr ?_
      have h1 : sigS * 8 < 2 ^ 116 := by
        have : (2 : Nat) ^ 116 = 2 ^ 113 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
        omega
      have h2' : 2 ^ 116 ≤ 2 ^ 115 * 2 ^ align := by
        rw [show (2 : Nat) ^ 116 = 2 ^ 115 * 2 from (Nat.pow_succ 2 115)]
        exact Nat.mul_le_mul_left _ h2
      omega
    have hOr := nat_or_bit0_props qS (decide (remS ≠ 0))
    have hHwLt : qS ||| (if remS ≠ 0 then 1 else 0) < 2 ^ 115 := by
      have hEven : (2 : Nat) ^ 115 % 2 = 0 := by rw [Nat.pow_succ 2 114, Nat.mul_mod_left]
      by_cases hr : remS ≠ 0
      · have h1 : qS ||| (if remS ≠ 0 then 1 else 0) = qS ||| (if decide (remS ≠ 0) then 1 else 0) := by simp [hr]
        rw [h1]
        have hp := hOr.2.2.2.2 (decide_eq_true hr)
        by_cases he : qS % 2 = 0
        · rw [hp.1 he]; omega
        · rw [hp.2 (by omega)]; exact hqLt
      · simp only [hr, ↓reduceIte, Nat.or_zero]; exact hqLt
    have hBGe : 2 ^ 115 ≤ sigB * 8 := by
      rw [show (2 : Nat) ^ 115 = 2 ^ 112 * 8 from by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]]
      omega
    change sigB * 8 = qS ||| (if remS ≠ 0 then 1 else 0) at hEqHw
    omega
  have hSigEq : sigB * 2 ^ align = sigS := by
    have hPow1 : (2 : Nat) ^ align = 1 := by rw [hAlign0]
    have hqEq : qS = sigS * 8 := by dsimp only [qS]; rw [hPow1, Nat.div_one]
    have hrEq : remS = 0 := by dsimp only [remS]; rw [hPow1, Nat.mod_one]
    change sigB * 8 = qS ||| (if remS ≠ 0 then 1 else 0) at hEqHw
    rw [hqEq, hrEq] at hEqHw
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.or_zero] at hEqHw
    rw [hPow1, Nat.mul_one]; omega
  exact hCancel hOpp hSigEq


end VerifiedLibraries.Musl.F128
