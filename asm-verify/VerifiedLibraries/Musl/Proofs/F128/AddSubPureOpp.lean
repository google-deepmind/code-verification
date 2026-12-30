/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.F128.AddSubPureBase

/-!
# Pure IEEE-754 `binary128` Opposite-Sign Addition (`F128.AddSubPureOpp`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl.F128

open VerifiedLibraries.Musl.Pure

/-- Hardware opposite-sign subtraction equivalence for `0 ≤ align ≤ 127` (`b18 → b24 → {b26, b25 → b28}`). -/
theorem hwPackF128_align_le_127_opp (big small : BitVec 128)
    (hbZ : f128IsZero big = false) (hbI : f128IsInf big = false) (hbN : f128IsNaN big = false)
    (hsZ : f128IsZero small = false) (hsI : f128IsInf small = false) (hsN : f128IsNaN small = false)
    (hle : (f128Abs small).toNat ≤ (f128Abs big).toNat)
    (hOpp : big.msb ≠ small.msb)
    (hAlignLe : (normF128 big).2 - (normF128 small).2 ≤ 127)
    (hNeHw : let align := ((normF128 big).2 - (normF128 small).2).toNat
      let qS := ((normF128 small).1 * 8) / 2 ^ align
      let remS := ((normF128 small).1 * 8) % 2 ^ align
      (normF128 big).1 * 8 ≠ qS ||| (if remS ≠ 0 then 1 else 0)) :
    let sigB := (normF128 big).1
    let expB := (normF128 big).2
    let sigS := (normF128 small).1
    let expS := (normF128 small).2
    let align := (expB - expS).toNat
    let qS := (sigS * 8) / 2 ^ align
    let remS := (sigS * 8) % 2 ^ align
    let sHw := qS ||| (if remS ≠ 0 then 1 else 0)
    let diff := sigB * 8 - sHw
    let sh := 115 - Nat.log2 diff
    hwPackF128 big.msb (diff * 2 ^ sh) (expB - Int.ofNat sh) = f128Add big small := by
  dsimp only at hNeHw ⊢
  rcases normF128_props big hbZ hbI hbN with ⟨hSigBLo, hSigBHi, hExpBLo, hExpBHi, hB0, hBne⟩
  rcases normF128_props small hsZ hsI hsN with ⟨hSigSLo, hSigSHi, hExpSLo, hExpSHi, hS0, hSne⟩
  rcases f128Add_finite_align_le_127 big small hbZ hbI hbN hsZ hsI hsN hle hAlignLe with
    ⟨hExpLe, heSGe, heSEq, hSigLe, hDvdS, hDvdB, _, _, hAddOpp⟩
  let sigB := (normF128 big).1
  let expB := (normF128 big).2
  let sigS := (normF128 small).1
  let expS := (normF128 small).2
  let align := (expB - expS).toNat
  let shiftS := if (f128Exp small).toNat = 0 then (1 - expS).toNat else 0
  let eS : Int := if (f128Exp small).toNat = 0 then -16494 else expS - 16495
  let M := (sigB * 2 ^ align - sigS) / 2 ^ shiftS
  let qS := (sigS * 8) / 2 ^ align
  let remS := (sigS * 8) % 2 ^ align
  let sHw := qS ||| (if remS ≠ 0 then 1 else 0)
  let diff := sigB * 8 - sHw
  let sh := 115 - Nat.log2 diff
  let resSig := diff * 2 ^ sh
  let resExp := expB - Int.ofNat sh
  change eS = expS - 16495 + Int.ofNat shiftS at heSEq
  change -16494 ≤ eS at heSGe
  have h2115 : (2 : Nat) ^ 115 = 2 ^ 112 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
  have h2116 : (2 : Nat) ^ 116 = 2 ^ 113 * 8 := by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
  have hRemDm : sigS * 8 = qS * 2 ^ align + remS := by
    have := Nat.div_add_mod (sigS * 8) (2 ^ align); rw [Nat.mul_comm] at this; exact this.symm
  have hRemLt : remS < 2 ^ align := Nat.mod_lt _ (Nat.two_pow_pos align)
  have hOrProps := nat_or_bit0_props qS (decide (remS ≠ 0))
  have hsHwEq : sHw = qS ||| (if decide (remS ≠ 0) then 1 else 0) := by
    dsimp only [sHw]; by_cases h : remS ≠ 0 <;> simp [h]
  -- sHw < sigB * 8 (so diff > 0) and sigS < sigB * 2^align
  have hsHwLeB : sHw ≤ sigB * 8 := by
    by_cases ha0 : align = 0
    · have hPow1 : (2 : Nat) ^ align = 1 := by rw [ha0]
      have h1 : sigS ≤ sigB := by
        have := hSigLe; change sigS ≤ sigB * 2 ^ align at this
        rw [hPow1, Nat.mul_one] at this; exact this
      have hqEq : qS = sigS * 8 := by dsimp only [qS]; rw [hPow1, Nat.div_one]
      have hrEq : remS = 0 := by dsimp only [remS]; rw [hPow1, Nat.mod_one]
      dsimp only [sHw]; rw [hqEq, hrEq]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.or_zero]; omega
    · have h2 : 2 ≤ 2 ^ align := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ align by omega)
        simpa using this
      have hqLt : qS < 2 ^ 115 := by
        refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos align)).mpr ?_
        have h1 : sigS * 8 < 2 ^ 116 := by rw [h2116]; omega
        have h2' : 2 ^ 116 ≤ 2 ^ 115 * 2 ^ align := by
          rw [show (2 : Nat) ^ 116 = 2 ^ 115 * 2 from Nat.pow_succ 2 115]
          exact Nat.mul_le_mul_left _ h2
        omega
      have hEven : (2 : Nat) ^ 115 % 2 = 0 := by rw [Nat.pow_succ 2 114, Nat.mul_mod_left]
      have hHwLt : sHw < 2 ^ 115 := by
        rw [hsHwEq]
        by_cases hr : remS ≠ 0
        · have hp := hOrProps.2.2.2.2 (decide_eq_true hr)
          by_cases he : qS % 2 = 0
          · rw [hp.1 he]; omega
          · rw [hp.2 (by omega)]; exact hqLt
        · rw [hOrProps.2.2.2.1 (decide_eq_false hr)]; exact hqLt
      have hBGe : 2 ^ 115 ≤ sigB * 8 := by rw [h2115]; omega
      omega
  have hDiffPos : 0 < diff := by
    change sigB * 8 ≠ sHw at hNeHw; dsimp only [diff]; omega
  have hDiffNe : diff ≠ 0 := Nat.ne_of_gt hDiffPos
  have hDiffLt116 : diff < 2 ^ 116 := by
    have : sigB * 8 < 2 ^ 116 := by rw [h2116]; omega
    dsimp only [diff]; omega
  have hLogLe115 : Nat.log2 diff ≤ 115 :=
    Nat.lt_succ_iff.mp ((Nat.log2_lt hDiffNe).mpr hDiffLt116)
  have hResLo : 2 ^ 115 ≤ resSig := by
    have hge := Nat.log2_self_le hDiffNe
    have h1 : 2 ^ Nat.log2 diff * 2 ^ sh ≤ diff * 2 ^ sh := Nat.mul_le_mul_right _ hge
    rw [← Nat.pow_add, show Nat.log2 diff + sh = 115 by dsimp only [sh]; omega] at h1
    exact h1
  have hResHi : resSig < 2 ^ 116 := by
    have hlt := Nat.lt_log2_self (n := diff)
    have h1 : diff * 2 ^ sh < 2 ^ (Nat.log2 diff + 1) * 2 ^ sh :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos sh)
    rw [← Nat.pow_add, show Nat.log2 diff + 1 + sh = 116 by dsimp only [sh]; omega] at h1
    exact h1
  have hSigLt : sigS < sigB * 2 ^ align := by
    by_cases ha0 : align = 0
    · have hPow1 : (2 : Nat) ^ align = 1 := by rw [ha0]
      have hqEq : qS = sigS * 8 := by dsimp only [qS]; rw [hPow1, Nat.div_one]
      have hrEq : remS = 0 := by dsimp only [remS]; rw [hPow1, Nat.mod_one]
      change sigB * 8 ≠ sHw at hNeHw
      dsimp only [sHw] at hNeHw; rw [hqEq, hrEq] at hNeHw
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.or_zero] at hNeHw
      have := hSigLe; change sigS ≤ sigB * 2 ^ align at this
      rw [hPow1, Nat.mul_one] at this ⊢; omega
    · have h2 : 2 ≤ 2 ^ align := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ align by omega)
        simpa using this
      have h2113 : (2 : Nat) ^ 113 = 2 ^ 112 * 2 := Nat.pow_succ 2 112
      calc sigS < 2 ^ 113 := hSigSHi
        _ = 2 ^ 112 * 2 := h2113
        _ ≤ sigB * 2 ^ align := Nat.mul_le_mul hSigBLo h2
  rw [hAddOpp hOpp hSigLt]
  change hwPackF128 big.msb resSig resExp = BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 big.msb M eS false)
  have hMScale : M * 2 ^ shiftS = sigB * 2 ^ align - sigS := by
    dsimp only [M]; exact Nat.div_mul_cancel (Nat.dvd_sub hDvdB hDvdS)
  have hMScale8 : M * 2 ^ shiftS * 8 = sigB * 8 * 2 ^ align - sigS * 8 := by
    rw [hMScale, Nat.sub_mul, Nat.mul_right_comm sigB (2 ^ align) 8]
  -- Split on remS = 0 (exact diff) vs remS ≠ 0 (sticky bit active)
  by_cases hRem0 : remS = 0
  · -- Subcase 1: remS = 0 (sHw = qS, exact subtraction)
    have hsHwQ : sHw = qS := by dsimp only [sHw]; simp [hRem0]
    have hDiffMul : diff * 2 ^ align = M * 2 ^ shiftS * 8 := by
      dsimp only [diff]; rw [hsHwQ, Nat.sub_mul, hMScale8, hRemDm, hRem0, Nat.add_zero]
    have hResMul : resSig * 2 ^ align = M * 2 ^ (shiftS + sh) * 8 := by
      dsimp only [resSig]
      calc diff * 2 ^ sh * 2 ^ align
          = diff * 2 ^ align * 2 ^ sh := Nat.mul_right_comm diff (2 ^ sh) (2 ^ align)
        _ = M * 2 ^ shiftS * 8 * 2 ^ sh := by rw [hDiffMul]
        _ = M * (2 ^ shiftS * 2 ^ sh) * 8 := by ac_rfl
        _ = M * 2 ^ (shiftS + sh) * 8 := by rw [← Nat.pow_add]
    have hExpRel : eS - (resExp - 16495) = Int.ofNat (shiftS + sh) - Int.ofNat align := by
      have h1 : eS = expS - 16495 + (shiftS : Int) := by rw [← Int.ofNat_eq_natCast]; exact heSEq
      dsimp only [resExp, align]
      rw [h1, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
    by_cases hResLe0 : resExp ≤ 0
    · -- Subnormal output
      have hExpSum : (eS - -16494).toNat + (4 - resExp).toNat + align = shiftS + sh + 3 := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hExpRel; omega
      have hResExact : resSig = M * 2 ^ (eS - -16494).toNat * 2 ^ (4 - resExp).toNat := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos align)
        rw [hResMul, show (8 : Nat) = 2 ^ 3 from rfl, Nat.mul_assoc M, ← Nat.pow_add,
          Nat.mul_assoc M, Nat.mul_assoc M, ← Nat.pow_add, ← Nat.pow_add, hExpSum]
      have hMNe : M ≠ 0 := by
        intro h0; rw [h0, Nat.zero_mul, Nat.zero_mul] at hResExact
        exact Nat.not_le.mpr (Nat.two_pow_pos 115) (hResExact ▸ hResLo)
      have hExpLo : -111 ≤ resExp := by
        have h1 : 2 ^ (4 - resExp).toNat ≤ resSig := by
          rw [hResExact]
          have hpos : 0 < M * 2 ^ (eS - -16494).toNat :=
            Nat.mul_pos (Nat.pos_of_ne_zero hMNe) (Nat.two_pow_pos _)
          exact Nat.le_mul_of_pos_left _ hpos
        have hlt : 2 ^ (4 - resExp).toNat < 2 ^ 116 := Nat.lt_of_le_of_lt h1 hResHi
        have hle115 : (4 - resExp).toNat < 116 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
        omega
      have hMEq : M * 2 ^ (eS - -16494).toNat = resSig / 2 ^ (4 - resExp).toNat := by
        rw [hResExact, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      exact hwPackF128_eq_fpRoundDyadicRN_subnormal big.msb resSig resExp M eS hResLo hResHi
        hExpLo hResLe0 heSGe hMEq
    · -- Normal output (resExp ≥ 1)
      have hResGe1 : 1 ≤ resExp := by omega
      have hResLeMax : resExp ≤ 32766 := by dsimp only [resExp]; rw [Int.ofNat_eq_natCast]; omega
      by_cases heGe : resExp - 16495 ≤ eS
      · -- Exact left-shift cancellation (resExp - 16495 ≤ eS)
        have hExpSum : (eS - (resExp - 16495)).toNat + align = shiftS + sh := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hExpRel; omega
        have hResExact : resSig = M * 2 ^ (eS - (resExp - 16495)).toNat * 8 := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos align)
          rw [hResMul, Nat.mul_right_comm _ 8 (2 ^ align),
            Nat.mul_assoc M (2 ^ (eS - (resExp - 16495)).toNat), ← Nat.pow_add, hExpSum]
        exact hwPackF128_eq_fpRoundDyadicRN_exact big.msb resSig resExp M eS hResLo hResHi
          hResGe1 hResLeMax heGe hResExact
      · -- Exact right-shift normal (eS < resExp - 16495, so d > 0)
        have heLe : eS ≤ resExp - 16495 := by omega
        let d := (resExp - 16495 - eS).toNat
        have hdPos : 0 < d := by dsimp only [d]; omega
        have hdEq : d + (shiftS + sh) = align := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hExpRel; dsimp only [d]; omega
        have hM8 : M * 8 = resSig * 2 ^ d := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (shiftS + sh))
          rw [Nat.mul_right_comm M 8, ← hResMul, Nat.mul_assoc resSig, ← Nat.pow_add, hdEq]
        have hM8Split : M * 8 = (resSig / 8) * 2 ^ d * 8 + (resSig % 8) * 2 ^ d := by
          have hdm := Nat.div_add_mod resSig 8
          calc M * 8 = resSig * 2 ^ d := hM8
            _ = ((resSig / 8) * 8 + resSig % 8) * 2 ^ d := congrArg (· * 2 ^ d) (by omega)
            _ = (resSig / 8) * 2 ^ d * 8 + (resSig % 8) * 2 ^ d := by
                rw [Nat.add_mul, Nat.mul_right_comm (resSig / 8) 8 (2 ^ d)]
        have hBounds : (resSig / 8) * 2 ^ d ≤ M ∧ M < (resSig / 8 + 1) * 2 ^ d := by
          have hrLt : resSig % 8 < 8 := Nat.mod_lt resSig (by decide)
          have hrMul : (resSig % 8) * 2 ^ d < 8 * 2 ^ d := Nat.mul_lt_mul_of_pos_right hrLt (Nat.two_pow_pos d)
          have h1 : (resSig / 8) * 2 ^ d * 8 ≤ M * 8 := by rw [hM8Split]; omega
          have h2 : M * 8 < (resSig / 8 + 1) * 2 ^ d * 8 := by
            rw [hM8Split, Nat.add_mul (resSig / 8) 1, Nat.one_mul, Nat.add_mul, Nat.mul_comm (2 ^ d) 8]; omega
          exact ⟨by omega, by omega⟩
        have hZeroD : d = 0 → resSig % 8 = 0 := fun h => absurd h (Nat.ne_of_gt hdPos)
        have hHalf : 0 < d →
            (resSig % 8 < 4 → 2 * M < (2 * (resSig / 8) + 1) * 2 ^ d) ∧
            (resSig % 8 = 4 → 2 * M = (2 * (resSig / 8) + 1) * 2 ^ d) ∧
            (4 < resSig % 8 → (2 * (resSig / 8) + 1) * 2 ^ d < 2 * M) := by
          intro _
          have h2M8 : 2 * M * 8 = 2 * (resSig / 8) * 2 ^ d * 8 + 2 * (resSig % 8) * 2 ^ d := by
            have := congrArg (2 * ·) hM8Split
            rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at this
            exact this
          have hRhs8 : (2 * (resSig / 8) + 1) * 2 ^ d * 8 = 2 * (resSig / 8) * 2 ^ d * 8 + 8 * 2 ^ d := by
            rw [Nat.add_mul (2 * (resSig / 8)) 1, Nat.one_mul, Nat.add_mul, Nat.mul_comm (2 ^ d) 8]
          have hPosD := Nat.two_pow_pos d
          refine ⟨?_, ?_, ?_⟩
          · intro hlt
            have h1 : 2 * (resSig % 8) * 2 ^ d < 8 * 2 ^ d := Nat.mul_lt_mul_of_pos_right (by omega) hPosD
            have : 2 * M * 8 < (2 * (resSig / 8) + 1) * 2 ^ d * 8 := by rw [h2M8, hRhs8]; omega
            omega
          · intro heq
            have : 2 * M * 8 = (2 * (resSig / 8) + 1) * 2 ^ d * 8 := by rw [h2M8, hRhs8, heq]
            omega
          · intro hgt
            have h1 : 8 * 2 ^ d < 2 * (resSig % 8) * 2 ^ d := Nat.mul_lt_mul_of_pos_right (by omega) hPosD
            have : (2 * (resSig / 8) + 1) * 2 ^ d * 8 < 2 * M * 8 := by rw [h2M8, hRhs8]; omega
            omega
        exact hwPackF128_eq_fpRoundDyadicRN_normal big.msb resSig resExp M eS hResLo hResHi
          hResGe1 (by omega) heLe hBounds hZeroD hHalf
  · -- Subcase 2: remS ≠ 0 (sticky bit active: shiftS + 4 ≤ align, sh ∈ {0, 1}, resExp ≥ 1, d ≥ 3)
    have hAlignGe4 : shiftS + 4 ≤ align := by
      apply Classical.byContradiction; intro hlt
      have hLe : align ≤ shiftS + 3 := by omega
      have hDvd8 : 2 ^ (shiftS + 3) ∣ sigS * 8 := by
        rw [Nat.pow_add, show (2 : Nat) ^ 3 = 8 from rfl]
        exact Nat.mul_dvd_mul_right hDvdS 8
      have hDvdA : 2 ^ align ∣ sigS * 8 := Nat.dvd_trans (Nat.pow_dvd_pow 2 hLe) hDvd8
      exact hRem0 (Nat.mod_eq_zero_of_dvd hDvdA)
    have hPow16 : 16 ≤ 2 ^ align := by
      rw [show (16 : Nat) = 2 ^ 4 from rfl]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hqSLt112 : qS < 2 ^ 112 := by
      refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos align)).mpr ?_
      have h1 : sigS * 8 < 2 ^ 116 := by rw [h2116]; omega
      have h2 : 2 ^ 116 ≤ 2 ^ 112 * 2 ^ align := by
        rw [show (2 : Nat) ^ 116 = 2 ^ 112 * 16 from by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]]
        exact Nat.mul_le_mul_left _ hPow16
      omega
    have hsHwLt112 : sHw < 2 ^ 112 := by
      have hEven : (2 : Nat) ^ 112 % 2 = 0 := by rw [Nat.pow_succ 2 111, Nat.mul_mod_left]
      rw [hsHwEq]
      have hp := hOrProps.2.2.2.2 (decide_eq_true hRem0)
      by_cases he : qS % 2 = 0
      · rw [hp.1 he]; omega
      · rw [hp.2 (by omega)]; exact hqSLt112
    have hDiffGt114 : 2 ^ 114 < diff := by
      have hBGe : 2 ^ 115 ≤ sigB * 8 := by rw [h2115]; omega
      have h115 : (2 : Nat) ^ 115 = 2 ^ 114 + 2 ^ 114 := by rw [Nat.pow_succ, Nat.mul_two]
      have h114 : (2 : Nat) ^ 114 = 4 * 2 ^ 112 := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
      have hpos := Nat.two_pow_pos 112
      dsimp only [diff]; omega
    have hLogGe114 : 114 ≤ Nat.log2 diff := (Nat.le_log2 hDiffNe).mpr (Nat.le_of_lt hDiffGt114)
    have hShLe1 : sh ≤ 1 := by dsimp only [sh]; omega
    have hExpBGe2 : 2 ≤ expB := by
      by_cases hS0' : (f128Exp small).toNat = 0
      · have hShS : shiftS = (1 - expS).toNat := by simp [shiftS, hS0']
        have hExpSLe0 := (hS0 hS0').1
        dsimp only [align] at hAlignGe4; omega
      · have hExpSGe1 : 1 ≤ expS := by have := (hSne hS0').1; omega
        dsimp only [align] at hAlignGe4; omega
    have hResGe1 : 1 ≤ resExp := by dsimp only [resExp]; rw [Int.ofNat_eq_natCast]; omega
    have hResLeMax : resExp ≤ 32766 := by dsimp only [resExp]; rw [Int.ofNat_eq_natCast]; omega
    have hExpRel : resExp - 16495 - eS = Int.ofNat align - Int.ofNat (shiftS + sh) := by
      have h1 : eS = expS - 16495 + (shiftS : Int) := by rw [← Int.ofNat_eq_natCast]; exact heSEq
      dsimp only [resExp, align]
      rw [h1, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
    have heLe : eS ≤ resExp - 16495 := by
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hExpRel; omega
    let d := (resExp - 16495 - eS).toNat
    have hdGe3 : 3 ≤ d := by
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hExpRel; dsimp only [d]; omega
    have hdEq : d + (shiftS + sh) = align := by
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hExpRel; dsimp only [d]; omega
    have hZeroD : d = 0 → resSig % 8 = 0 := fun h => by omega
    have hPowSplit : 2 ^ d * (8 * 2 ^ (shiftS + sh)) = 8 * 2 ^ align := by
      have h1 : 2 ^ align = 2 ^ d * 2 ^ (shiftS + sh) := by rw [← Nat.pow_add, hdEq]
      rw [h1]; ac_rfl
    have hPos8 : 0 < 8 * 2 ^ (shiftS + sh) := by have := Nat.two_pow_pos (shiftS + sh); omega
    have hPosA : 0 < 2 ^ align := Nat.two_pow_pos align
    have hRemPos : 0 < remS := Nat.pos_of_ne_zero hRem0
    have hDiffOdd : diff % 2 = 1 := by
      have hsHwOdd : sHw % 2 = 1 := by
        rw [hsHwEq]
        have hp := hOrProps.2.2.2.2 (decide_eq_true hRem0)
        by_cases he : qS % 2 = 0
        · rw [hp.1 he]; omega
        · rw [hp.2 (by omega)]; omega
      have hEvenB : (sigB * 8) % 2 = 0 := by omega
      dsimp only [diff]; omega
    -- Split on qS % 2 = 0 (sHw = qS + 1) vs qS % 2 = 1 (sHw = qS)
    have hExactRel :
        (M * (8 * 2 ^ (shiftS + sh)) = resSig * 2 ^ align + 2 ^ sh * (2 ^ align - remS) ∧ qS % 2 = 0) ∨
        (M * (8 * 2 ^ (shiftS + sh)) + 2 ^ sh * remS = resSig * 2 ^ align ∧ qS % 2 = 1) := by
      have hM8A : M * (8 * 2 ^ (shiftS + sh)) = (sigB * 8 * 2 ^ align - (qS * 2 ^ align + remS)) * 2 ^ sh := by
        calc M * (8 * 2 ^ (shiftS + sh))
            = M * 2 ^ shiftS * 8 * 2 ^ sh := by rw [Nat.pow_add]; ac_rfl
          _ = (sigB * 8 * 2 ^ align - sigS * 8) * 2 ^ sh := by rw [hMScale8]
          _ = (sigB * 8 * 2 ^ align - (qS * 2 ^ align + remS)) * 2 ^ sh := by rw [hRemDm]
      have hp := hOrProps.2.2.2.2 (decide_eq_true hRem0)
      by_cases hqEven : qS % 2 = 0
      · left; refine ⟨?_, hqEven⟩
        have hsEq : sHw = qS + 1 := by rw [hsHwEq, hp.1 hqEven]
        have hSub : sigB * 8 * 2 ^ align - (qS * 2 ^ align + remS) =
            diff * 2 ^ align + (2 ^ align - remS) := by
          dsimp only [diff]; rw [hsEq, Nat.sub_mul, Nat.add_mul, Nat.one_mul]
          have hge1 : (qS + 1) * 2 ^ align ≤ sigB * 8 * 2 ^ align := Nat.mul_le_mul_right _ (hsEq ▸ hsHwLeB)
          rw [Nat.add_mul, Nat.one_mul] at hge1; omega
        rw [hM8A, hSub, Nat.add_mul, Nat.mul_right_comm diff (2 ^ align) (2 ^ sh),
          Nat.mul_comm (2 ^ align - remS) (2 ^ sh)]
      · right; have hqOdd : qS % 2 = 1 := by omega
        refine ⟨?_, hqOdd⟩
        have hsEq : sHw = qS := by rw [hsHwEq, hp.2 hqOdd]
        have hSub : sigB * 8 * 2 ^ align - (qS * 2 ^ align + remS) + remS = diff * 2 ^ align := by
          dsimp only [diff]; rw [hsEq, Nat.sub_mul]
          have hge1 : qS * 2 ^ align + remS ≤ sigB * 8 * 2 ^ align := by
            rw [← hRemDm]; have := Nat.mul_le_mul_right 8 hSigLe
            rw [Nat.mul_right_comm sigB (2 ^ align) 8] at this; exact this
          omega
        calc M * (8 * 2 ^ (shiftS + sh)) + 2 ^ sh * remS
            = (sigB * 8 * 2 ^ align - (qS * 2 ^ align + remS) + remS) * 2 ^ sh := by
                rw [hM8A, Nat.add_mul, Nat.mul_comm (2 ^ sh) remS]
          _ = diff * 2 ^ align * 2 ^ sh := by rw [hSub]
          _ = resSig * 2 ^ align := Nat.mul_right_comm diff (2 ^ align) (2 ^ sh)
    -- In all 4 cases (qS even/odd × sh ∈ {0, 1}), prove hBounds and hHalf
    have hResMod : (sh = 0 → resSig % 8 = 1 ∨ resSig % 8 = 3 ∨ resSig % 8 = 5 ∨ resSig % 8 = 7) ∧
        (sh = 1 → resSig % 8 = 2 ∨ resSig % 8 = 6) := by
      constructor
      · intro h0; dsimp only [resSig]; rw [h0, Nat.pow_zero, Nat.mul_one]; omega
      · intro h1; dsimp only [resSig]; rw [h1, Nat.pow_one]; omega
    have hResSplit : resSig * 2 ^ align = (resSig / 8) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) + (resSig % 8) * 2 ^ align := by
      have hdm := Nat.div_add_mod resSig 8
      have h1 : resSig = (resSig / 8) * 8 + resSig % 8 := by omega
      calc resSig * 2 ^ align
          = ((resSig / 8) * 8 + resSig % 8) * 2 ^ align := by rw [← h1]
        _ = (resSig / 8) * (8 * 2 ^ align) + (resSig % 8) * 2 ^ align := by rw [Nat.add_mul, Nat.mul_assoc]
        _ = (resSig / 8) * (2 ^ d * (8 * 2 ^ (shiftS + sh))) + (resSig % 8) * 2 ^ align := by rw [← hPowSplit]
        _ = (resSig / 8) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) + (resSig % 8) * 2 ^ align := by rw [← Nat.mul_assoc]
    have hBounds : (resSig / 8) * 2 ^ d ≤ M ∧ M < (resSig / 8 + 1) * 2 ^ d := by
      have hRhsMul : (resSig / 8 + 1) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) =
          (resSig / 8) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) + 8 * 2 ^ align := by
        rw [Nat.add_mul (resSig / 8) 1, Nat.one_mul, Nat.add_mul, hPowSplit]
      rcases hExactRel with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · rw [hResSplit] at hEq
        have hDeltaLt : (resSig % 8) * 2 ^ align + 2 ^ sh * (2 ^ align - remS) < 8 * 2 ^ align := by
          by_cases h0 : sh = 0
          · rcases hResMod.1 h0 with hm | hm | hm | hm <;> rw [hm, h0, Nat.pow_zero, Nat.one_mul] <;> omega
          · have h1 : sh = 1 := by omega
            rcases hResMod.2 h1 with hm | hm <;> rw [hm, h1, Nat.pow_one] <;> omega
        exact ⟨Nat.le_of_mul_le_mul_right (by rw [hEq]; omega) hPos8,
          Nat.lt_of_mul_lt_mul_right (by rw [hEq, hRhsMul]; omega)⟩
      · rw [hResSplit] at hEq
        have hSubBounds : 2 ^ sh * remS < (resSig % 8) * 2 ^ align ∧ (resSig % 8) * 2 ^ align < 8 * 2 ^ align := by
          by_cases h0 : sh = 0
          · rcases hResMod.1 h0 with hm | hm | hm | hm <;> rw [hm, h0, Nat.pow_zero, Nat.one_mul] <;> omega
          · have h1 : sh = 1 := by omega
            rcases hResMod.2 h1 with hm | hm <;> rw [hm, h1, Nat.pow_one] <;> omega
        exact ⟨Nat.le_of_mul_le_mul_right (by omega) hPos8,
          Nat.lt_of_mul_lt_mul_right (by rw [hRhsMul]; omega)⟩
    have hHalf : 0 < d →
        (resSig % 8 < 4 → 2 * M < (2 * (resSig / 8) + 1) * 2 ^ d) ∧
        (resSig % 8 = 4 → 2 * M = (2 * (resSig / 8) + 1) * 2 ^ d) ∧
        (4 < resSig % 8 → (2 * (resSig / 8) + 1) * 2 ^ d < 2 * M) := by
      intro _
      have hHalfRhs : (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) =
          2 * ((resSig / 8) * 2 ^ d * (8 * 2 ^ (shiftS + sh))) + 8 * 2 ^ align := by
        rw [Nat.add_mul (2 * (resSig / 8)) 1, Nat.one_mul, Nat.add_mul, hPowSplit]; ac_rfl
      have hNe4 : resSig % 8 ≠ 4 := by
        by_cases h0 : sh = 0
        · rcases hResMod.1 h0 with hm | hm | hm | hm <;> omega
        · rcases hResMod.2 (by omega) with hm | hm <;> omega
      refine ⟨?_, fun h => absurd h hNe4, ?_⟩
      · intro hlt
        rcases hExactRel with ⟨hEq, _⟩ | ⟨hEq, _⟩
        · rw [hResSplit] at hEq
          have hStrict : 2 * ((resSig % 8) * 2 ^ align + 2 ^ sh * (2 ^ align - remS)) < 8 * 2 ^ align := by
            by_cases h0 : sh = 0
            · rcases hResMod.1 h0 with hm | hm | hm | hm <;>
                (try omega) <;> rw [hm, h0, Nat.pow_zero, Nat.one_mul] <;> omega
            · have h1 : sh = 1 := by omega
              rcases hResMod.2 h1 with hm | hm <;>
                (try omega) <;> rw [hm, h1, Nat.pow_one] <;> omega
          have hMul : 2 * M * (8 * 2 ^ (shiftS + sh)) < (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) := by
            have h2 := congrArg (2 * ·) hEq
            rw [Nat.mul_add, ← Nat.mul_assoc] at h2; rw [h2, hHalfRhs]; omega
          exact Nat.lt_of_mul_lt_mul_right hMul
        · rw [hResSplit] at hEq
          have hStrict : 2 * ((resSig % 8) * 2 ^ align) < 8 * 2 ^ align + 2 * (2 ^ sh * remS) := by
            by_cases h0 : sh = 0
            · rcases hResMod.1 h0 with hm | hm | hm | hm <;>
                (try omega) <;> rw [hm, h0, Nat.pow_zero, Nat.one_mul] <;> omega
            · have h1 : sh = 1 := by omega
              rcases hResMod.2 h1 with hm | hm <;>
                (try omega) <;> rw [hm, h1, Nat.pow_one] <;> omega
          have hMul : 2 * M * (8 * 2 ^ (shiftS + sh)) < (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) := by
            have h2 := congrArg (2 * ·) hEq
            rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at h2; rw [hHalfRhs]; omega
          exact Nat.lt_of_mul_lt_mul_right hMul
      · intro hgt
        rcases hExactRel with ⟨hEq, _⟩ | ⟨hEq, _⟩
        · rw [hResSplit] at hEq
          have hStrict : 8 * 2 ^ align < 2 * ((resSig % 8) * 2 ^ align + 2 ^ sh * (2 ^ align - remS)) := by
            by_cases h0 : sh = 0
            · rcases hResMod.1 h0 with hm | hm | hm | hm <;>
                (try omega) <;> rw [hm, h0, Nat.pow_zero, Nat.one_mul] <;> omega
            · have h1 : sh = 1 := by omega
              rcases hResMod.2 h1 with hm | hm <;>
                (try omega) <;> rw [hm, h1, Nat.pow_one] <;> omega
          have hMul : (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) < 2 * M * (8 * 2 ^ (shiftS + sh)) := by
            have h2 := congrArg (2 * ·) hEq
            rw [Nat.mul_add, ← Nat.mul_assoc] at h2; rw [h2, hHalfRhs]; omega
          exact Nat.lt_of_mul_lt_mul_right hMul
        · rw [hResSplit] at hEq
          have hStrict : 8 * 2 ^ align + 2 * (2 ^ sh * remS) < 2 * ((resSig % 8) * 2 ^ align) := by
            by_cases h0 : sh = 0
            · rcases hResMod.1 h0 with hm | hm | hm | hm <;>
                (try omega) <;> rw [hm, h0, Nat.pow_zero, Nat.one_mul] <;> omega
            · have h1 : sh = 1 := by omega
              rcases hResMod.2 h1 with hm | hm <;>
                (try omega) <;> rw [hm, h1, Nat.pow_one] <;> omega
          have hMul : (2 * (resSig / 8) + 1) * 2 ^ d * (8 * 2 ^ (shiftS + sh)) < 2 * M * (8 * 2 ^ (shiftS + sh)) := by
            have h2 := congrArg (2 * ·) hEq
            rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at h2; rw [hHalfRhs]; omega
          exact Nat.lt_of_mul_lt_mul_right hMul
    exact hwPackF128_eq_fpRoundDyadicRN_normal big.msb resSig resExp M eS hResLo hResHi
      hResGe1 (by omega) heLe hBounds hZeroD hHalf


end VerifiedLibraries.Musl.F128
