/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.Math
public import VerifiedLibraries.Musl.Proofs.Math.Atoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate

import ProofLib.Arm64.V5
import VerifiedLibraries.Musl.Generated.MathFmodV4
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Tactics

/-!
# Verified `fmod` (`VerifiedLibraries.Musl.Proofs.Math.Fmod`)

Placement-generic `AbiCallOk` proof for the compiled AArch64 `fmod` (`double fmod(double x, double y)`)
function on ProofLib V5, establishing exact IEEE-754 `F64FmodRel` semantics across all inputs
(NaN, infinity, zero, subnormals, normal restoring division, and subnormal/normal repacking).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Math

open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink AsmCore.Process
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.MathFmodV4

public section

/-- Public ABI specification for `double fmod(double x, double y)`. -/
@[expose] def fmodSpec : AbiSpec :=
  { stackNeed := 16
    pre := fun _ => emp
    post := fun rb rb' =>
      ⌜F64FmodRel (rb.simd.v0.truncate 64) (rb.simd.v1.truncate 64) (rb'.simd.v0.truncate 64)⌝ }

#derive_abi_frames fmodSpec

end

/-! ## Pure IEEE-754 `binary64` & Bit-Level Lemmas -/

private theorem nat_or_mul_two_pow_add (a : Nat) {b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_or, Nat.testBit_mul_two_pow, Nat.mul_comm a (2 ^ k),
    Nat.testBit_two_pow_mul_add a hb]
  by_cases hj : j < k
  · simp [hj, show ¬(k ≤ j) by omega]
  · have hb0 : b.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hj, show k ≤ j by omega, hb0]

private theorem bv64_shl1_toNat (x : BitVec 64) :
    (x <<< 1).toNat = (x.toNat % 2 ^ 63) * 2 := by
  simp only [BitVec.toNat_shiftLeft]
  omega

private theorem f64Abs_toNat (x : BitVec 64) :
    (f64Abs x).toNat = x.toNat % 2 ^ 63 := by
  unfold f64Abs
  rw [BitVec.toNat_and]
  have hmask : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]

private theorem f64Sign_eq_div (x : BitVec 64) :
    f64Sign x = decide (2 ^ 63 ≤ x.toNat) := by
  rw [f64Sign_eq_msb, BitVec.msb_eq_toNat]

private theorem f64SignMask_toNat (x : BitVec 64) :
    (x &&& 0x8000_0000_0000_0000#64).toNat = if f64Sign x then 2 ^ 63 else 0 := by
  rw [f64Sign_eq_div, BitVec.toNat_and]
  have hmask : (0x8000_0000_0000_0000#64).toNat = 2 ^ 63 := by decide
  rw [hmask]
  have hlt := x.isLt
  by_cases h : 2 ^ 63 ≤ x.toNat
  · simp only [h, decide_true, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : 63 = i
    · subst hi
      have htb : x.toNat.testBit 63 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : x.toNat / 2 ^ 63 % 2 = 1 := by omega
        simp [this]
      simp [htb]
    · simp [hi]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : 63 = i
    · subst hi
      have htb : x.toNat.testBit 63 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : x.toNat / 2 ^ 63 % 2 = 0 := by omega
        simp [this]
      simp [htb]
    · simp [hi]

private theorem f64IsNaN_iff (x : BitVec 64) :
    f64IsNaN x = true ↔ (x.toNat / 2 ^ 52) % 2048 = 2047 ∧ x.toNat % 2 ^ 52 ≠ 0 := by
  unfold f64IsNaN f64PosInf
  simp only [BitVec.lt_def, f64Abs_toNat, BitVec.toNat_ofNat, decide_eq_true_eq]
  have hlt := x.isLt
  omega

private theorem f64IsZero_iff (x : BitVec 64) :
    f64IsZero x = true ↔ x.toNat % 2 ^ 63 = 0 := by
  unfold f64IsZero
  simp only [beq_iff_eq, BitVec.toNat_eq, f64Abs_toNat, BitVec.toNat_ofNat]

private theorem f64IsZero_iff_shl1 (x : BitVec 64) :
    f64IsZero x = true ↔ x <<< 1 = 0#64 := by
  rw [f64IsZero_iff, BitVec.toNat_eq, bv64_shl1_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem f64IsInf_iff (x : BitVec 64) :
    f64IsInf x = true ↔ (x.toNat / 2 ^ 52) % 2048 = 2047 ∧ x.toNat % 2 ^ 52 = 0 := by
  unfold f64IsInf f64PosInf
  simp only [beq_iff_eq, BitVec.toNat_eq, f64Abs_toNat, BitVec.toNat_ofNat]
  have hlt := x.isLt
  omega

private theorem f64_exp_eq_2047_iff (x : BitVec 64) :
    ((x.toNat / 2 ^ 52) % 2048 = 2047) ↔ (f64IsInf x = true ∨ f64IsNaN x = true) := by
  rw [f64IsInf_iff, f64IsNaN_iff]
  by_cases hf : x.toNat % 2 ^ 52 = 0 <;> simp [hf]

private theorem fpIsNaN_fpFormat64_eq (x : BitVec 64) :
    Arm64.fpIsNaN AsmCore.fpFormat64 x = f64IsNaN x := by
  unfold Arm64.fpIsNaN Arm64.fpAbs f64IsNaN f64Abs f64PosInf
  rfl

private theorem evalFpCmp64_self_v (y : BitVec 64) :
    (Arm64.evalFpCmp64 false y y).v = f64IsNaN y := by
  unfold Arm64.evalFpCmp64 Arm64.fpCmp
  rw [fpIsNaN_fpFormat64_eq]
  cases h : f64IsNaN y
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split <;> rfl
  · simp

private theorem unpackFp64_eq_raw (x : BitVec 64) :
    AsmCore.fpFormat64.unpackFp x =
      let sign : Bool := decide (2 ^ 63 ≤ x.toNat)
      let exp : Nat := (x.toNat / 2 ^ 52) % 2048
      let frac : Nat := x.toNat % 2 ^ 52
      if exp = 2047 then
        if frac = 0 then .inf sign else .nan (((frac / 2 ^ 51) % 2) == 0)
      else if exp = 0 ∧ frac = 0 then
        .zero sign
      else if exp = 0 then
        .finite sign frac (-1074)
      else
        .finite sign (2 ^ 52 + frac) (((exp : Nat) : Int) - 1075) := by
  have hunpack : ∀ raw : Nat, raw < 2 ^ 64 →
      AsmCore.fpFormat64.unpackRaw raw = (decide (2 ^ 63 ≤ raw), (raw / 2 ^ 52) % 2048, raw % 2 ^ 52) := by
    intro raw hlt
    unfold AsmCore.FpFormat.unpackRaw AsmCore.fpFormat64
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      by_cases h : 2 ^ 63 ≤ raw
      · have : raw / 2 ^ (11 + 52) % 2 = 1 := by omega
        simp [h, this]
      · have : raw / 2 ^ (11 + 52) % 2 = 0 := by omega
        simp [h, this]
    · dsimp only
      rw [Nat.shiftRight_eq_div_pow, show (1 <<< 11 : Nat) - 1 = 2 ^ 11 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 11 : Nat) = 2048 by decide]
    · rw [show (1 <<< 52 : Nat) - 1 = 2 ^ 52 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hmax : AsmCore.fpFormat64.maxExp = 2047 := by decide
  have hmin : AsmCore.fpFormat64.minExp2 = -1074 := by decide
  have hbias : AsmCore.fpFormat64.bias = 1023 := by decide
  have hfb : AsmCore.fpFormat64.fracBits = 52 := rfl
  have haux : ∀ raw : Nat, raw < 2 ^ 64 →
      (let (sign, exp, frac) := AsmCore.fpFormat64.unpackRaw raw
       if exp == AsmCore.fpFormat64.maxExp then
         if frac == 0 then AsmCore.UnpackedFp.inf sign
         else AsmCore.UnpackedFp.nan (((frac >>> (AsmCore.fpFormat64.fracBits - 1)) &&& 1) == 0)
       else if exp == 0 && frac == 0 then AsmCore.UnpackedFp.zero sign
       else
         let (s, sig, exp2) := AsmCore.fpFormat64.unpackFinite raw
         AsmCore.UnpackedFp.finite s sig exp2) =
      (let sign : Bool := decide (2 ^ 63 ≤ raw)
       let exp : Nat := (raw / 2 ^ 52) % 2048
       let frac : Nat := raw % 2 ^ 52
       if exp = 2047 then
         if frac = 0 then .inf sign else .nan (((frac / 2 ^ 51) % 2) == 0)
       else if exp = 0 ∧ frac = 0 then .zero sign
       else if exp = 0 then .finite sign frac (-1074)
       else .finite sign (2 ^ 52 + frac) (((exp : Nat) : Int) - 1075)) := by
    intro raw hlt
    unfold AsmCore.FpFormat.unpackFinite
    rw [hunpack raw hlt, hmax, hmin, hbias, hfb]
    dsimp only
    have hor : ((1 <<< 52) ||| (raw % 2 ^ 52)) = 2 ^ 52 + raw % 2 ^ 52 := by
      rw [show (1 <<< 52 : Nat) = 1 * 2 ^ 52 by decide]
      simpa [Nat.one_mul] using
        nat_or_mul_two_pow_add 1 (Nat.mod_lt raw (show 0 < 2 ^ 52 by decide))
    have hqsh : (((raw % 2 ^ 52) >>> (52 - 1)) &&& 1) = (raw % 2 ^ 52 / 2 ^ 51) % 2 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    by_cases h1 : (raw / 2 ^ 52) % 2048 = 2047
    · simp only [beq_iff_eq, h1, ↓reduceIte, hqsh]
    · simp only [beq_iff_eq, h1, ↓reduceIte]
      by_cases h2 : (raw / 2 ^ 52) % 2048 = 0
      · by_cases h3 : raw % 2 ^ 52 = 0 <;> simp [h2, h3]
      · simp only [Bool.and_eq_true, beq_iff_eq, h2, false_and, ↓reduceIte, hor]
        congr 1
        change (((raw / 2 ^ 52) % 2048 : Nat) : Int) - 1023 - 52 = _
        omega
  exact haux x.toNat x.isLt

private theorem f64Unpack_eq_raw (x : BitVec 64) :
    f64Unpack x =
      let sign : Bool := decide (2 ^ 63 ≤ x.toNat)
      let exp : Nat := (x.toNat / 2 ^ 52) % 2048
      let frac : Nat := x.toNat % 2 ^ 52
      if exp = 2047 then
        if frac = 0 then .inf sign else .nan (decide (frac < 2 ^ 51))
      else if exp = 0 then
        if frac = 0 then .zero sign else .finite sign frac (-1074)
      else
        .finite sign (2 ^ 52 + frac) (((exp : Nat) : Int) - 1075) := by
  have hlt := x.isLt
  dsimp only
  unfold f64Unpack
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul, beq_iff_eq]
  have hs : (x.toNat / 2 ^ 63 == 1) = decide (2 ^ 63 ≤ x.toNat) := by
    by_cases h : 2 ^ 63 ≤ x.toNat <;> simp [h] <;> omega
  rw [hs]

private theorem unpackFp64_nan_iff (x : BitVec 64) :
    (∃ s, AsmCore.fpFormat64.unpackFp x = .nan s) ↔ f64IsNaN x = true := by
  rw [unpackFp64_eq_raw, f64IsNaN_iff]
  dsimp only
  by_cases h1 : (x.toNat / 2 ^ 52) % 2048 = 2047
  · by_cases h2 : x.toNat % 2 ^ 52 = 0 <;> simp [h1, h2]
  · by_cases h2 : (x.toNat / 2 ^ 52) % 2048 = 0
    · by_cases h3 : x.toNat % 2 ^ 52 = 0 <;> simp [h2, h3]
    · simp [h1, h2]

private theorem unpackFp64_inf_iff (x : BitVec 64) :
    (∃ s, AsmCore.fpFormat64.unpackFp x = .inf s) ↔ f64IsInf x = true := by
  rw [unpackFp64_eq_raw, f64IsInf_iff]
  dsimp only
  by_cases h1 : (x.toNat / 2 ^ 52) % 2048 = 2047
  · by_cases h2 : x.toNat % 2 ^ 52 = 0 <;> simp [h1, h2]
  · by_cases h2 : (x.toNat / 2 ^ 52) % 2048 = 0
    · by_cases h3 : x.toNat % 2 ^ 52 = 0 <;> simp [h2, h3]
    · simp [h1, h2]

private theorem unpackFp64_zero_iff (x : BitVec 64) :
    (∃ s, AsmCore.fpFormat64.unpackFp x = .zero s) ↔ f64IsZero x = true := by
  rw [unpackFp64_eq_raw, f64IsZero_iff]
  dsimp only
  have hlt := x.isLt
  by_cases h1 : (x.toNat / 2 ^ 52) % 2048 = 2047
  · by_cases h2 : x.toNat % 2 ^ 52 = 0 <;> simp [h1, h2] <;> omega
  · by_cases h2 : (x.toNat / 2 ^ 52) % 2048 = 0
    · by_cases h3 : x.toNat % 2 ^ 52 = 0 <;> simp [h2, h3] <;> omega
    · simp [h1, h2]; omega

private theorem f64IsNaN_or_quietBit {x : BitVec 64} (h : f64IsNaN x = true) :
    f64IsNaN (x ||| 0x0008_0000_0000_0000#64) = true := by
  rw [f64IsNaN_iff] at h ⊢
  have hq : (0x0008_0000_0000_0000#64).toNat = 2 ^ 51 := by decide
  rw [BitVec.toNat_or, hq]
  have h1 : (x.toNat ||| 2 ^ 51) / 2 ^ 52 = x.toNat / 2 ^ 52 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_div_two_pow, Nat.testBit_two_pow]
    have hne : 51 ≠ 52 + i := by omega
    simp []
  have h2 : (x.toNat ||| 2 ^ 51) % 2 ^ 52 ≠ 0 := by
    intro hz
    have htb := congrArg (fun n => n.testBit 51) hz
    simp only [Nat.testBit_mod_two_pow, show (51 < 52) = true by decide, decide_true,
      Bool.true_and, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_true,
      Nat.zero_testBit] at htb
    exact Bool.noConfusion htb
  exact ⟨by rw [h1]; exact h.1, h2⟩

private theorem processNaNs2_64_isNaN {a b r : BitVec 64} {fl : BitVec 32}
    (h : Arm64.processNaNs2 AsmCore.fpFormat64 a b = some (r, fl)) :
    f64IsNaN r = true := by
  unfold Arm64.processNaNs2 at h
  have hq : BitVec.ofNat AsmCore.fpFormat64.width (1 <<< (AsmCore.fpFormat64.fracBits - 1)) =
      0x0008_0000_0000_0000#64 := rfl
  rw [hq] at h
  have hqa : ∀ s, AsmCore.fpFormat64.unpackFp a = .nan s → f64IsNaN a = true :=
    fun s hs => (unpackFp64_nan_iff a).mp ⟨s, hs⟩
  have hqb : ∀ s, AsmCore.fpFormat64.unpackFp b = .nan s → f64IsNaN b = true :=
    fun s hs => (unpackFp64_nan_iff b).mp ⟨s, hs⟩
  cases ha : AsmCore.fpFormat64.unpackFp a <;> cases hb : AsmCore.fpFormat64.unpackFp b <;>
    simp only [ha, hb] at h
  · rename_i s1 s2; cases s1 <;> cases s2 <;> simp only [] at h
    · rcases h with ⟨rfl, _⟩; exact hqa false ha
    · rcases h with ⟨rfl, _⟩; exact f64IsNaN_or_quietBit (hqb true hb)
    · rcases h with ⟨rfl, _⟩; exact f64IsNaN_or_quietBit (hqa true ha)
    · rcases h with ⟨rfl, _⟩; exact f64IsNaN_or_quietBit (hqa true ha)
  · rename_i s1 _; cases s1 <;> simp only [] at h
    · rcases h with ⟨rfl, _⟩; exact hqa false ha
    · rcases h with ⟨rfl, _⟩; exact f64IsNaN_or_quietBit (hqa true ha)
  · rename_i s1 _; cases s1 <;> simp only [] at h
    · rcases h with ⟨rfl, _⟩; exact hqa false ha
    · rcases h with ⟨rfl, _⟩; exact f64IsNaN_or_quietBit (hqa true ha)
  · rename_i s1 _ _ _; cases s1 <;> simp only [] at h
    · rcases h with ⟨rfl, _⟩; exact hqa false ha
    · rcases h with ⟨rfl, _⟩; exact f64IsNaN_or_quietBit (hqa true ha)
  · rename_i _ s2; cases s2 <;> simp only [] at h
    · rcases h with ⟨rfl, _⟩; exact hqb false hb
    · rcases h with ⟨rfl, _⟩; exact f64IsNaN_or_quietBit (hqb true hb)
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · rename_i _ s2; cases s2 <;> simp only [] at h
    · rcases h with ⟨rfl, _⟩; exact hqb false hb
    · rcases h with ⟨rfl, _⟩; exact f64IsNaN_or_quietBit (hqb true hb)
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · rename_i _ _ _ s2; cases s2 <;> simp only [] at h
    · rcases h with ⟨rfl, _⟩; exact hqb false hb
    · rcases h with ⟨rfl, _⟩; exact f64IsNaN_or_quietBit (hqb true hb)
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h

private theorem f64IsNaN_div_self_of_nonfinite {t : BitVec 64}
    (h : f64IsNaN t = true ∨ f64IsInf t = true ∨ f64IsZero t = true) :
    f64IsNaN (Arm64.evalFp2Op64 0b0001#4 t t) = true := by
  have hev : Arm64.evalFp2Op64 0b0001#4 t t = (Arm64.fpDiv AsmCore.fpFormat64 .RNE t t).1 := rfl
  rw [hev]
  unfold Arm64.fpDiv
  cases hp : Arm64.processNaNs2 AsmCore.fpFormat64 t t with
  | some res => exact processNaNs2_64_isNaN hp
  | none =>
      rcases h with hnan | hinf | hzero
      · obtain ⟨s, hs⟩ := (unpackFp64_nan_iff t).mpr hnan
        unfold Arm64.processNaNs2 at hp
        cases s <;> simp [hs] at hp
      · obtain ⟨s, hs⟩ := (unpackFp64_inf_iff t).mpr hinf
        simp only [hs]
        decide
      · obtain ⟨s, hs⟩ := (unpackFp64_zero_iff t).mpr hzero
        simp only [hs]
        decide

private theorem f64Mul_nonfinite_of_special (x y : BitVec 64)
    (h : f64IsZero y = true ∨ f64IsNaN y = true ∨ f64IsInf x = true ∨ f64IsNaN x = true) :
    let t := Arm64.evalFp2Op64 0b0000#4 x y
    f64IsNaN t = true ∨ f64IsInf t = true ∨ f64IsZero t = true := by
  intro t
  have ht : t = (Arm64.fpMul AsmCore.fpFormat64 .RNE x y).1 := rfl
  rw [ht]
  unfold Arm64.fpMul
  cases hp : Arm64.processNaNs2 AsmCore.fpFormat64 x y with
  | some res => exact Or.inl (processNaNs2_64_isNaN hp)
  | none =>
      have hPackInf : ∀ s : Bool, f64IsInf (BitVec.ofNat 64 (AsmCore.fpFormat64.packInf s)) = true := by
        intro s; cases s <;> decide
      have hPackZero : ∀ s : Bool, f64IsZero (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s)) = true := by
        intro s; cases s <;> decide
      have hDefNaN : f64IsNaN (BitVec.ofNat 64 (Arm64.defaultNaN AsmCore.fpFormat64)) = true := by
        decide
      rcases h with hyz | hynan | hxinf | hxnan
      · obtain ⟨sy, hsy⟩ := (unpackFp64_zero_iff y).mpr hyz
        cases hx : AsmCore.fpFormat64.unpackFp x <;> simp only [hsy]
        · exact Or.inl (by unfold Arm64.processNaNs2 at hp; rename_i s; cases s <;> simp [hx, hsy] at hp)
        · exact Or.inl hDefNaN
        · exact Or.inr (Or.inr (hPackZero _))
        · exact Or.inr (Or.inr (hPackZero _))
      · obtain ⟨sy, hsy⟩ := (unpackFp64_nan_iff y).mpr hynan
        unfold Arm64.processNaNs2 at hp
        cases hx : AsmCore.fpFormat64.unpackFp x <;> cases sy <;> simp [hx, hsy] at hp
        all_goals (rename_i sx; cases sx <;> simp at hp)
      · obtain ⟨sx, hsx⟩ := (unpackFp64_inf_iff x).mpr hxinf
        cases hy : AsmCore.fpFormat64.unpackFp y <;> simp only [hsx]
        · exact Or.inl (by unfold Arm64.processNaNs2 at hp; rename_i s; cases s <;> simp [hsx, hy] at hp)
        · exact Or.inr (Or.inl (hPackInf _))
        · exact Or.inl hDefNaN
        · exact Or.inr (Or.inl (hPackInf _))
      · obtain ⟨sx, hsx⟩ := (unpackFp64_nan_iff x).mpr hxnan
        unfold Arm64.processNaNs2 at hp
        cases hy : AsmCore.fpFormat64.unpackFp y <;> cases sx <;> simp [hsx, hy] at hp
        all_goals (rename_i sy; cases sy <;> simp at hp)

private theorem f64Unpack_nan_iff (x : BitVec 64) :
    (∃ s, f64Unpack x = .nan s) ↔ f64IsNaN x = true := by
  rw [f64Unpack_eq_raw, f64IsNaN_iff]
  dsimp only
  by_cases h1 : (x.toNat / 2 ^ 52) % 2048 = 2047
  · by_cases h2 : x.toNat % 2 ^ 52 = 0 <;> simp [h1, h2]
  · by_cases h2 : (x.toNat / 2 ^ 52) % 2048 = 0
    · by_cases h3 : x.toNat % 2 ^ 52 = 0 <;> simp [h2, h3]
    · simp [h1, h2]

private theorem f64FmodRel_nan_mul_div (x y : BitVec 64)
    (h : f64IsZero y = true ∨ f64IsNaN y = true ∨ f64IsInf x = true ∨ f64IsNaN x = true) :
    F64FmodRel x y
      (Arm64.evalFp2Op64 0b0001#4
        (Arm64.evalFp2Op64 0b0000#4 x y)
        (Arm64.evalFp2Op64 0b0000#4 x y)) := by
  have hMod : f64IsNaN (f64Fmod x y) = true := by
    have hnan_x : ∀ s, f64Unpack x = .nan s → f64IsNaN x = true := fun s hs =>
      (f64Unpack_nan_iff x).mp ⟨s, hs⟩
    have hnan_y : ∀ s, f64Unpack y = .nan s → f64IsNaN y = true := fun s hs =>
      (f64Unpack_nan_iff y).mp ⟨s, hs⟩
    unfold f64Fmod
    cases hx : f64Unpack x with
    | nan sx =>
      cases sx
      · cases hy : f64Unpack y with
        | nan sy =>
          cases sy
          · exact hnan_x false hx
          · exact f64IsNaN_or_quietBit (hnan_y true hy)
        | inf _ | zero _ | finite _ _ _ => exact hnan_x false hx
      · exact f64IsNaN_or_quietBit (hnan_x true hx)
    | inf _ =>
      cases hy : f64Unpack y with
      | nan sy =>
        cases sy
        · exact hnan_y false hy
        · exact f64IsNaN_or_quietBit (hnan_y true hy)
      | inf _ | zero _ | finite _ _ _ => exact f64IsNaN_defaultNaN
    | zero _ | finite _ _ _ =>
      cases hy : f64Unpack y with
      | nan sy =>
        cases sy
        · exact hnan_y false hy
        · exact f64IsNaN_or_quietBit (hnan_y true hy)
      | zero _ => exact f64IsNaN_defaultNaN
      | inf _ | finite _ _ _ =>
        rcases h with hyz | hynan | hxinf | hxnan
        · rw [f64IsZero_iff] at hyz; rw [f64Unpack_eq_raw] at hy
          have hly := y.isLt
          have he : (y.toNat / 2 ^ 52) % 2048 = 0 := by omega
          have hf : y.toNat % 2 ^ 52 = 0 := by omega
          simp [he, hf] at hy
        · rw [f64IsNaN_iff] at hynan; rw [f64Unpack_eq_raw] at hy
          simp [hynan.1, hynan.2] at hy
        · rw [f64IsInf_iff] at hxinf; rw [f64Unpack_eq_raw] at hx
          simp [hxinf.1, hxinf.2] at hx
        · rw [f64IsNaN_iff] at hxnan; rw [f64Unpack_eq_raw] at hx
          simp [hxnan.1, hxnan.2] at hx
  unfold F64FmodRel F64ResultEq
  rw [hMod]
  simp only [↓reduceIte]
  exact f64IsNaN_div_self_of_nonfinite (f64Mul_nonfinite_of_special x y h)

private theorem evalFp2Op64_mul_zero (x : BitVec 64)
    (hxInf : f64IsInf x = false) (hxNaN : f64IsNaN x = false) :
    Arm64.evalFp2Op64 0b0000#4 x 0#64 = f64PackZero (f64Sign x) := by
  have hev : Arm64.evalFp2Op64 0b0000#4 x 0#64 = (Arm64.fpMul AsmCore.fpFormat64 .RNE x 0#64).1 := rfl
  rw [hev]
  unfold Arm64.fpMul
  have h0 : AsmCore.fpFormat64.unpackFp 0#64 = .zero false := by decide
  have hxNotNaN : ∀ s, AsmCore.fpFormat64.unpackFp x ≠ .nan s := by
    intro s hs
    have := (unpackFp64_nan_iff x).mp ⟨s, hs⟩
    rw [hxNaN] at this; exact Bool.noConfusion this
  have hxNotInf : ∀ s, AsmCore.fpFormat64.unpackFp x ≠ .inf s := by
    intro s hs
    have := (unpackFp64_inf_iff x).mp ⟨s, hs⟩
    rw [hxInf] at this; exact Bool.noConfusion this
  have hp : Arm64.processNaNs2 AsmCore.fpFormat64 x 0#64 = none := by
    unfold Arm64.processNaNs2
    cases hx : AsmCore.fpFormat64.unpackFp x <;> simp [h0]
    exact absurd hx (hxNotNaN _)
  rw [hp]
  have hpack : ∀ s : Bool, BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s) = f64PackZero s := by
    intro s; cases s <;> decide
  have hsign : (x.msb != (0#64).msb) = f64Sign x := by
    rw [f64Sign_eq_msb]; simp
  cases hx : AsmCore.fpFormat64.unpackFp x with
  | nan s => exact absurd hx (hxNotNaN s)
  | inf s => exact absurd hx (hxNotInf s)
  | zero s =>
      simp only [h0]
      change BitVec.ofNat 64 (AsmCore.fpFormat64.packZero (x.msb != (0#64).msb)) = f64PackZero (f64Sign x)
      rw [hsign, hpack]
  | finite s m e =>
      simp only [h0]
      change BitVec.ofNat 64 (AsmCore.fpFormat64.packZero (x.msb != (0#64).msb)) = f64PackZero (f64Sign x)
      rw [hsign, hpack]

private theorem natBitLen_eq_of_bounds {n k : Nat} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    natBitLen n = k + 1 := by
  have hne : n ≠ 0 := by
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  unfold natBitLen
  simp only [beq_iff_eq, hne, ↓reduceIte]
  have hlog : Nat.log2 n = k := (Nat.log2_eq_iff hne).mpr ⟨hlo, hhi⟩
  rw [hlog]

private theorem natBitLen_mul_two_pow {n k : Nat} (hn : 0 < n) :
    natBitLen (n * 2 ^ k) = natBitLen n + k := by
  have hne : n ≠ 0 := by omega
  have hlo : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hne
  have hhi : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hlo' : 2 ^ (Nat.log2 n + k) ≤ n * 2 ^ k := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hlo
  have hhi' : n * 2 ^ k < 2 ^ (Nat.log2 n + k + 1) := by
    have h1 : Nat.log2 n + k + 1 = (Nat.log2 n + 1) + k := by omega
    rw [h1, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos k)
  rw [natBitLen_eq_of_bounds hlo' hhi', natBitLen_eq_of_bounds hlo hhi]
  omega

private theorem f64Pack_toNat (sign : Bool) (biased frac : Nat)
    (hb : biased < 2048) (hf : frac < 2 ^ 52) :
    (f64Pack sign biased frac).toNat =
      (if sign then 2 ^ 63 else 0) + biased * 2 ^ 52 + frac := by
  unfold f64Pack
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hf]
  have hdisj1 : ((if sign then 2 ^ 63 else 0) ||| (biased * 2 ^ 52)) =
      (if sign then 2 ^ 63 else 0) + biased * 2 ^ 52 := by
    cases sign
    · simp
    · simp only [↓reduceIte]
      have h1 : biased * 2 ^ 52 < 2 ^ 63 := by omega
      simpa [Nat.one_mul] using nat_or_mul_two_pow_add 1 h1
  have hdiv : (if sign then 2 ^ 63 else 0) + biased * 2 ^ 52 =
      ((if sign then 2048 else 0) + biased) * 2 ^ 52 := by
    cases sign <;> simp <;> omega
  have hdisj2 : (((if sign then 2 ^ 63 else 0) + biased * 2 ^ 52) ||| frac) =
      (if sign then 2 ^ 63 else 0) + biased * 2 ^ 52 + frac := by
    rw [hdiv, nat_or_mul_two_pow_add _ hf]
  rw [hdisj1, hdisj2]
  have hlt : (if sign then 2 ^ 63 else 0) + biased * 2 ^ 52 + frac < 2 ^ 64 := by
    cases sign <;> simp <;> omega
  exact Nat.mod_eq_of_lt hlt

private theorem f64RoundRN_of_norm (sx : Bool) (r_spec : Nat) (emin : Int)
    (r_norm : Nat) (e_norm : Int)
    (hspecPos : 0 < r_spec) (hspecLt : r_spec < 2 ^ 53) (heminLo : -1074 ≤ emin)
    (hrLo : 2 ^ 52 ≤ r_norm) (hrHi : r_norm < 2 ^ 53)
    (heLo : -51 ≤ e_norm) (heHi : e_norm ≤ 2046)
    (hEq : r_norm * 2 ^ (e_norm + 51).toNat = r_spec * 2 ^ (emin + 1126).toNat) :
    f64RoundRN sx r_spec emin =
      if 0 < e_norm then
        f64Pack sx e_norm.toNat (r_norm - 2 ^ 52)
      else
        f64Pack sx 0 (r_norm / 2 ^ (1 - e_norm).toNat) := by
  have hblNorm : natBitLen r_norm = 53 := natBitLen_eq_of_bounds hrLo hrHi
  have hblEq : 53 + (e_norm + 51).toNat = natBitLen r_spec + (emin + 1126).toNat := by
    have h1 := congrArg natBitLen hEq
    rw [natBitLen_mul_two_pow (by omega), natBitLen_mul_two_pow hspecPos, hblNorm] at h1
    exact h1
  have hblLe53 : natBitLen r_spec ≤ 53 := by
    have hne : r_spec ≠ 0 := by omega
    unfold natBitLen; simp only [beq_iff_eq, hne, ↓reduceIte]
    have := (Nat.log2_lt hne).mpr hspecLt
    omega
  have htopExp : emin + (natBitLen r_spec : Int) - 1 = e_norm - 1023 := by omega
  have hrNe : (r_spec == 0) = false := beq_false_of_ne (by omega)
  unfold f64RoundRN
  simp only [hrNe, Bool.false_eq_true, ↓reduceIte, htopExp]
  have hNotHi : ¬(e_norm - 1023 > 1023) := by omega
  have hNotLo : ¬(e_norm - 1023 < -1075) := by omega
  simp only [hNotHi, hNotLo, ↓reduceIte]
  by_cases hePos : 0 < e_norm
  · have hNormCond : e_norm - 1023 ≥ -1022 := by omega
    have hTgt : (natBitLen r_spec : Int) - 53 ≤ 0 := by omega
    have h1shl52 : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
    simp only [hePos, hNormCond, hTgt, h1shl52, ↓reduceIte]
    have hBiased : (e_norm - 1023 + 1023).toNat = e_norm.toNat := by omega
    have hShift : (-((natBitLen r_spec : Int) - 53)).toNat + (e_norm + 51).toNat =
        (emin + 1126).toNat := by omega
    have hSig : r_spec <<< (-((natBitLen r_spec : Int) - 53)).toNat = r_norm := by
      rw [Nat.shiftLeft_eq]
      have hmul : (r_spec * 2 ^ (-((natBitLen r_spec : Int) - 53)).toNat) * 2 ^ (e_norm + 51).toNat =
          r_norm * 2 ^ (e_norm + 51).toNat := by
        rw [Nat.mul_assoc, ← Nat.pow_add, hShift, hEq]
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hmul
    rw [hBiased, hSig]
  · have hNormCond : ¬(e_norm - 1023 ≥ -1022) := by omega
    have hTgt : -1074 - emin ≤ 0 := by omega
    simp only [hePos, hNormCond, hTgt, ↓reduceIte]
    have hShift : (-(-1074 - emin)).toNat = (emin + 1074).toNat := by omega
    have hExpSplit : (emin + 1126).toNat = (emin + 1074).toNat + (1 - e_norm).toNat + (e_norm + 51).toNat := by
      omega
    have hRnorm : r_norm = (r_spec * 2 ^ (emin + 1074).toNat) * 2 ^ (1 - e_norm).toNat := by
      have hmul : r_norm * 2 ^ (e_norm + 51).toNat =
          ((r_spec * 2 ^ (emin + 1074).toNat) * 2 ^ (1 - e_norm).toNat) * 2 ^ (e_norm + 51).toNat := by
        rw [hEq, hExpSplit, Nat.pow_add, Nat.pow_add]
        simp only [Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hmul
    rw [Nat.shiftLeft_eq, hShift, hRnorm, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

private theorem f64Unpack_finite_cases {x : BitVec 64} {sx : Bool} {mx : Nat} {ex : Int}
    (hux : f64Unpack x = .finite sx mx ex) :
    sx = f64Sign x ∧ -1074 ≤ ex ∧ 0 < mx ∧ mx < 2 ^ 53 ∧
    (((x.toNat / 2 ^ 52) % 2048 = 0 ∧ x.toNat % 2 ^ 52 ≠ 0 ∧ mx = x.toNat % 2 ^ 52 ∧ ex = -1074) ∨
     (1 ≤ (x.toNat / 2 ^ 52) % 2048 ∧ (x.toNat / 2 ^ 52) % 2048 ≤ 2046 ∧
      mx = 2 ^ 52 + x.toNat % 2 ^ 52 ∧ ex = (((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075)) := by
  have hfLt : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  rw [f64Unpack_eq_raw] at hux
  by_cases h1 : (x.toNat / 2 ^ 52) % 2048 = 2047
  · simp only [h1, ↓reduceIte] at hux
    by_cases h2 : x.toNat % 2 ^ 52 = 0 <;> simp [h2] at hux
  · simp only [h1, ↓reduceIte] at hux
    by_cases h2 : (x.toNat / 2 ^ 52) % 2048 = 0
    · simp only [h2, ↓reduceIte] at hux
      by_cases h3 : x.toNat % 2 ^ 52 = 0
      · simp [h3] at hux
      · simp only [h3, ↓reduceIte, F64Class.finite.injEq] at hux
        rcases hux with ⟨rfl, rfl, rfl⟩
        exact ⟨(f64Sign_eq_div x).symm, by omega, by omega, by omega,
          Or.inl ⟨h2, h3, rfl, rfl⟩⟩
    · simp only [h2, ↓reduceIte, F64Class.finite.injEq] at hux
      rcases hux with ⟨rfl, rfl, rfl⟩
      have hlt2048 : (x.toNat / 2 ^ 52) % 2048 < 2048 := Nat.mod_lt _ (by decide)
      exact ⟨(f64Sign_eq_div x).symm, by omega, by omega, by omega,
        Or.inr ⟨by omega, by omega, rfl, rfl⟩⟩

private theorem f64RoundRN_unpack_self (x : BitVec 64) (sx : Bool) (mx : Nat) (ex : Int)
    (hux : f64Unpack x = .finite sx mx ex) :
    f64RoundRN sx mx ex = x := by
  have hlt := x.isLt
  have hfLt : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  obtain ⟨hsx, _, _, _, hcases⟩ := f64Unpack_finite_cases hux
  rcases hcases with ⟨hE0, hFne, hmx, hex⟩ | ⟨hELo, hEHi, hmx, hex⟩
  · subst hmx; subst hex
    have hbl : natBitLen (x.toNat % 2 ^ 52) ≤ 52 := by
      unfold natBitLen; simp only [beq_iff_eq, hFne, ↓reduceIte]
      have := (Nat.log2_lt hFne).mpr hfLt
      omega
    unfold f64RoundRN
    simp only [beq_iff_eq, hFne, ↓reduceIte]
    have htop1 : ¬((-1074 : Int) + (natBitLen (x.toNat % 2 ^ 52) : Int) - 1 > 1023) := by omega
    have htop2 : ¬((-1074 : Int) + (natBitLen (x.toNat % 2 ^ 52) : Int) - 1 < -1075) := by omega
    have htop3 : ¬((-1074 : Int) + (natBitLen (x.toNat % 2 ^ 52) : Int) - 1 ≥ -1022) := by omega
    simp only [htop1, htop2, htop3, ↓reduceIte]
    have hshift : (-1074 : Int) - (-1074 : Int) = 0 := by omega
    simp only [hshift, Int.le_refl, ↓reduceIte, Int.neg_zero, Int.toNat_zero, Nat.shiftLeft_zero]
    apply BitVec.eq_of_toNat_eq
    rw [f64Pack_toNat _ 0 _ (by omega) hfLt, hsx, f64Sign_eq_div]
    by_cases hs : 2 ^ 63 ≤ x.toNat <;> simp [hs] <;> omega
  · subst hmx; subst hex
    have hbl : natBitLen (2 ^ 52 + x.toNat % 2 ^ 52) = 53 :=
      natBitLen_eq_of_bounds (by omega) (by omega)
    unfold f64RoundRN
    simp only [beq_iff_eq, show 2 ^ 52 + x.toNat % 2 ^ 52 ≠ 0 by omega, ↓reduceIte, hbl]
    have h53 : ((53 : Nat) : Int) = 53 := rfl
    rw [h53]
    have htop1 : ¬((((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 53 - 1 > 1023) := by omega
    have htop2 : ¬((((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 53 - 1 < -1075) := by omega
    have htop3 : (((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 53 - 1 ≥ -1022 := by omega
    simp only [htop1, htop2, htop3, ↓reduceIte]
    have hbi : ((((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 53 - 1 + 1023).toNat =
        (x.toNat / 2 ^ 52) % 2048 := by omega
    have hsh : ((53 : Int) - 53) = 0 := by omega
    have h1shl52 : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
    simp only [hsh, Int.le_refl, ↓reduceIte, Int.neg_zero, Int.toNat_zero, Nat.shiftLeft_zero, hbi,
      h1shl52, Nat.add_sub_cancel_left]
    apply BitVec.eq_of_toNat_eq
    rw [f64Pack_toNat _ _ _ (by omega) hfLt, hsx, f64Sign_eq_div]
    by_cases hs : 2 ^ 63 ≤ x.toNat <;> simp [hs] <;> omega

private theorem f64Fmod_of_abs_le (x y : BitVec 64)
    (hynz : f64IsZero y = false) (hyNaN : f64IsNaN y = false)
    (hxInf : f64IsInf x = false) (hxNaN : f64IsNaN x = false)
    (hle : (x <<< 1) ≤ (y <<< 1)) :
    f64Fmod x y = if (x <<< 1) == (y <<< 1) then f64PackZero (f64Sign x) else x := by
  have hleNat : x.toNat % 2 ^ 63 ≤ y.toNat % 2 ^ 63 := by
    rw [BitVec.le_def, bv64_shl1_toNat, bv64_shl1_toNat] at hle
    omega
  have heqIff : ((x <<< 1) == (y <<< 1)) = decide (x.toNat % 2 ^ 63 = y.toNat % 2 ^ 63) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, BitVec.toNat_eq, bv64_shl1_toNat, decide_eq_true_eq]
    omega
  have hynz' : y.toNat % 2 ^ 63 ≠ 0 := by
    intro h; have := (f64IsZero_iff y).mpr h; rw [hynz] at this; exact Bool.noConfusion this
  have hyNotNaN : ¬((y.toNat / 2 ^ 52) % 2048 = 2047 ∧ y.toNat % 2 ^ 52 ≠ 0) := by
    intro h; have := (f64IsNaN_iff y).mpr h; rw [hyNaN] at this; exact Bool.noConfusion this
  have hxNotInf : ¬((x.toNat / 2 ^ 52) % 2048 = 2047 ∧ x.toNat % 2 ^ 52 = 0) := by
    intro h; have := (f64IsInf_iff x).mpr h; rw [hxInf] at this; exact Bool.noConfusion this
  have hxNotNaN : ¬((x.toNat / 2 ^ 52) % 2048 = 2047 ∧ x.toNat % 2 ^ 52 ≠ 0) := by
    intro h; have := (f64IsNaN_iff x).mpr h; rw [hxNaN] at this; exact Bool.noConfusion this
  have hlx := x.isLt; have hly := y.isLt
  have hxExpLt : (x.toNat / 2 ^ 52) % 2048 < 2047 := by omega
  have hNoNaN_x : ∀ s, f64Unpack x ≠ .nan s := by
    intro s h; rw [f64Unpack_eq_raw] at h
    by_cases h1 : (x.toNat / 2 ^ 52) % 2048 = 2047
    · omega
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : (x.toNat / 2 ^ 52) % 2048 = 0
      · by_cases h3 : x.toNat % 2 ^ 52 = 0 <;> simp [h2, h3] at h
      · simp [h2] at h
  have hNoInf_x : ∀ s, f64Unpack x ≠ .inf s := by
    intro s h; rw [f64Unpack_eq_raw] at h
    by_cases h1 : (x.toNat / 2 ^ 52) % 2048 = 2047
    · omega
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : (x.toNat / 2 ^ 52) % 2048 = 0
      · by_cases h3 : x.toNat % 2 ^ 52 = 0 <;> simp [h2, h3] at h
      · simp [h2] at h
  have hNoNaN_y : ∀ s, f64Unpack y ≠ .nan s := by
    intro s h; rw [f64Unpack_eq_raw] at h
    by_cases h1 : (y.toNat / 2 ^ 52) % 2048 = 2047
    · by_cases h2 : y.toNat % 2 ^ 52 = 0
      · simp [h1, h2] at h
      · exact hyNotNaN ⟨h1, h2⟩
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : (y.toNat / 2 ^ 52) % 2048 = 0
      · by_cases h3 : y.toNat % 2 ^ 52 = 0 <;> simp [h2, h3] at h
      · simp [h2] at h
  have hNoZero_y : ∀ s, f64Unpack y ≠ .zero s := by
    intro s h; rw [f64Unpack_eq_raw] at h
    by_cases h1 : (y.toNat / 2 ^ 52) % 2048 = 2047
    · by_cases h2 : y.toNat % 2 ^ 52 = 0 <;> simp [h1, h2] at h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : (y.toNat / 2 ^ 52) % 2048 = 0
      · by_cases h3 : y.toNat % 2 ^ 52 = 0
        · omega
        · simp [h2, h3] at h
      · simp [h2] at h
  unfold f64Fmod
  cases hux : f64Unpack x with
  | nan s => exact absurd hux (hNoNaN_x s)
  | inf s => exact absurd hux (hNoInf_x s)
  | zero sx =>
      have hx0 : x.toNat % 2 ^ 63 = 0 ∧ sx = f64Sign x := by
        rw [f64Unpack_eq_raw] at hux
        have h1 : (x.toNat / 2 ^ 52) % 2048 ≠ 2047 := by omega
        simp only [h1, ↓reduceIte] at hux
        by_cases h2 : (x.toNat / 2 ^ 52) % 2048 = 0
        · by_cases h3 : x.toNat % 2 ^ 52 = 0
          · simp only [h2, h3, ↓reduceIte, F64Class.zero.injEq] at hux
            exact ⟨by omega, hux.symm.trans (f64Sign_eq_div x).symm⟩
          · simp [h2, h3] at hux
        · simp [h2] at hux
      cases huy : f64Unpack y with
      | nan s => exact absurd huy (hNoNaN_y s)
      | zero s => exact absurd huy (hNoZero_y s)
      | inf _ | finite _ _ _ =>
          rw [heqIff]
          have hne : ¬(x.toNat % 2 ^ 63 = y.toNat % 2 ^ 63) := by omega
          simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, hx0.2]
          apply BitVec.eq_of_toNat_eq
          rw [f64Sign_eq_div]
          by_cases hs : 2 ^ 63 ≤ x.toNat <;> simp [hs, f64PackZero, f64NegZero, f64PosZero] <;> omega
  | finite sx mx ex =>
      cases huy : f64Unpack y with
      | nan s => exact absurd huy (hNoNaN_y s)
      | zero s => exact absurd huy (hNoZero_y s)
      | inf _ =>
          rw [heqIff]
          have hyInf : (y.toNat / 2 ^ 52) % 2048 = 2047 := by
            rw [f64Unpack_eq_raw] at huy
            by_cases h1 : (y.toNat / 2 ^ 52) % 2048 = 2047
            · exact h1
            · simp only [h1, ↓reduceIte] at huy
              by_cases h2 : (y.toNat / 2 ^ 52) % 2048 = 0
              · by_cases h3 : y.toNat % 2 ^ 52 = 0 <;> simp [h2, h3] at huy
              · simp [h2] at huy
          have hne : ¬(x.toNat % 2 ^ 63 = y.toNat % 2 ^ 63) := by omega
          simp [hne]
      | finite sy my ey =>
          rw [heqIff]
          obtain ⟨hsxEq, _, hmxPos, _, hxCases⟩ := f64Unpack_finite_cases hux
          obtain ⟨_, _, _, _, hyCases⟩ := f64Unpack_finite_cases huy
          have hExLeEy : ex ≤ ey := by
            rcases hxCases with ⟨hE0x, _, _, hex⟩ | ⟨_, _, _, hex⟩ <;>
              rcases hyCases with ⟨hE0y, _, _, hey⟩ | ⟨_, _, _, hey⟩ <;> omega
          have hMin : min ex ey = ex := Int.min_eq_left hExLeEy
          have hShift0 : (ex - min ex ey).toNat = 0 := by omega
          by_cases hEqAbs : x.toNat % 2 ^ 63 = y.toNat % 2 ^ 63
          · have hSame : mx = my ∧ ex = ey := by
              rcases hxCases with ⟨_, _, hmx, hex⟩ | ⟨_, _, hmx, hex⟩ <;>
                rcases hyCases with ⟨_, _, hmy, hey⟩ | ⟨_, _, hmy, hey⟩ <;> omega
            simp only [hEqAbs, decide_true, ↓reduceIte, hSame.1, hSame.2,
              Nat.mod_self, beq_self_eq_true, hsxEq]
          · have hLt : mx < my <<< (ey - ex).toNat := by
              rw [Nat.shiftLeft_eq]
              have hf1 : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
              rcases hxCases with ⟨hE0x, _, hmx, hex⟩ | ⟨hELox, _, hmx, hex⟩ <;>
                rcases hyCases with ⟨hE0y, _, hmy, hey⟩ | ⟨hELoy, _, hmy, hey⟩
              · subst hmx; subst hex; subst hmy; subst hey
                simp; omega
              · subst hmx; subst hex; subst hmy; subst hey
                have hp : 1 ≤ 2 ^ ((((y.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 - (-1074)).toNat :=
                  Nat.two_pow_pos _
                have h2 : 2 ^ 52 ≤ (2 ^ 52 + y.toNat % 2 ^ 52) *
                    2 ^ ((((y.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 - (-1074)).toNat :=
                  Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hp)
                omega
              · omega
              · subst hmx; subst hex; subst hmy; subst hey
                by_cases hE : (x.toNat / 2 ^ 52) % 2048 = (y.toNat / 2 ^ 52) % 2048
                · have hsh : ((((y.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 -
                      ((((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075)).toNat = 0 := by omega
                  rw [hsh]; simp; omega
                · have hge1 : 1 ≤ ((((y.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 -
                      ((((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075)).toNat := by omega
                  have hp : 2 ≤ 2 ^ ((((y.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 -
                      ((((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075)).toNat :=
                    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hge1)
                  have h2 : 2 ^ 53 ≤ (2 ^ 52 + y.toNat % 2 ^ 52) *
                      2 ^ ((((y.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 -
                        ((((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075)).toNat :=
                    Nat.le_trans (by decide : 2 ^ 53 ≤ 2 ^ 52 * 2) (Nat.mul_le_mul (by omega) hp)
                  omega
            dsimp only
            simp only [hEqAbs, decide_false, Bool.false_eq_true, ↓reduceIte, hMin,
              Int.sub_self, Int.toNat_zero, Nat.shiftLeft_zero, Nat.mod_eq_of_lt hLt,
              beq_iff_eq, show mx ≠ 0 by omega]
            exact f64RoundRN_unpack_self x sx mx ex hux

/-- Normalized significand-exponent representation of a finite non-zero `binary64` value:
    `2^52 ≤ m < 2^53`, `-51 ≤ e ≤ 2046`, representing `(-1)^sx * m * 2^(e - 1075)`. -/
private def F64NormRep (x : BitVec 64) (m : Nat) (e : Int) : Prop :=
  2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -51 ≤ e ∧ e ≤ 2046 ∧
  ∃ sx mx ex, f64Unpack x = .finite sx mx ex ∧
    sx = f64Sign x ∧ -1074 ≤ ex ∧
    m * 2 ^ (e + 51).toNat = mx * 2 ^ (ex + 1126).toNat

private theorem f64NormRep_normal (x : BitVec 64)
    (hExpLo : 1 ≤ (x.toNat / 2 ^ 52) % 2048) (hExpHi : (x.toNat / 2 ^ 52) % 2048 ≤ 2046) :
    F64NormRep x (2 ^ 52 + x.toNat % 2 ^ 52) ((x.toNat / 2 ^ 52) % 2048 : Nat) := by
  have hfLt : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  refine ⟨by omega, by omega, by omega, by omega, f64Sign x, 2 ^ 52 + x.toNat % 2 ^ 52,
    (((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075, ?_, rfl, by omega, ?_⟩
  · rw [f64Unpack_eq_raw, f64Sign_eq_div]
    have h1 : (x.toNat / 2 ^ 52) % 2048 ≠ 2047 := by omega
    have h2 : (x.toNat / 2 ^ 52) % 2048 ≠ 0 := by omega
    simp [h1, h2]
  · have he : ((((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) + 51).toNat =
        ((((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 1126).toNat := by omega
    rw [he]

private theorem f64NormRep_subnormal (x : BitVec 64) (k : Nat)
    (hExp0 : (x.toNat / 2 ^ 52) % 2048 = 0)
    (hFracPos : x.toNat % 2 ^ 52 ≠ 0)
    (hkLe : k ≤ 51)
    (hLo : 2 ^ 51 ≤ (x.toNat % 2 ^ 52) * 2 ^ k)
    (hHi : (x.toNat % 2 ^ 52) * 2 ^ k < 2 ^ 52) :
    F64NormRep x ((x.toNat % 2 ^ 52) * 2 ^ (k + 1)) (-(k : Int)) := by
  refine ⟨?_, ?_, by omega, by omega, f64Sign x, x.toNat % 2 ^ 52, -1074, ?_, rfl, by omega, ?_⟩
  · rw [Nat.pow_succ 2 k, ← Nat.mul_assoc]; omega
  · rw [Nat.pow_succ 2 k, ← Nat.mul_assoc]; omega
  · rw [f64Unpack_eq_raw, f64Sign_eq_div]
    simp [hExp0, hFracPos]
  · rw [Nat.mul_assoc, ← Nat.pow_add]
    have he : k + 1 + (-(k : Int) + 51).toNat = ((-1074 : Int) + 1126).toNat := by omega
    rw [he]

private theorem f64NormRep_gt_implies_ex_ge_ey {x y : BitVec 64} {nx ny : Nat} {enx eny : Int}
    (hx : F64NormRep x nx enx) (hy : F64NormRep y ny eny)
    (hgt : (y <<< 1) < (x <<< 1)) :
    eny ≤ enx ∧ (enx = eny → ny < nx) := by
  rcases hx with ⟨hxLo, hxHi, hxELo, hxEHi, sx, mx, ex, hux, _, hexLo, hxEq⟩
  rcases hy with ⟨hyLo, hyHi, hyELo, hyEHi, sy, my, ey, huy, _, heyLo, hyEq⟩
  have hAbsGt : y.toNat % 2 ^ 63 < x.toNat % 2 ^ 63 := by
    rw [BitVec.lt_def, bv64_shl1_toNat, bv64_shl1_toNat] at hgt
    omega
  obtain ⟨_, _, _, _, hxCases⟩ := f64Unpack_finite_cases hux
  obtain ⟨_, _, _, _, hyCases⟩ := f64Unpack_finite_cases huy
  have hlx := x.isLt; have hly := y.isLt
  have hValGt : my * 2 ^ (ey + 1126).toNat < mx * 2 ^ (ex + 1126).toNat := by
    rcases hxCases with ⟨hE0x, _, hmx, hex⟩ | ⟨hELox, _, hmx, hex⟩ <;>
      rcases hyCases with ⟨hE0y, _, hmy, hey⟩ | ⟨hELoy, _, hmy, hey⟩
    · subst hmx; subst hex; subst hmy; subst hey
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    · omega
    · subst hmx; subst hex; subst hmy; subst hey
      have hge : 52 ≤ ((((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 1126).toNat := by omega
      have h1 : (y.toNat % 2 ^ 52) * 2 ^ 52 < 2 ^ 52 * 2 ^ 52 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (Nat.two_pow_pos _)
      have h2 : 2 ^ 52 * 2 ^ 52 ≤ (2 ^ 52 + x.toNat % 2 ^ 52) *
          2 ^ ((((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 1126).toNat :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hge)
      have h52 : ((-1074 : Int) + 1126).toNat = 52 := by decide
      rw [h52]
      exact Nat.lt_of_lt_of_le h1 h2
    · subst hmx; subst hex; subst hmy; subst hey
      by_cases hE : (x.toNat / 2 ^ 52) % 2048 = (y.toNat / 2 ^ 52) % 2048
      · simp only [hE]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      · have hELt : (y.toNat / 2 ^ 52) % 2048 < (x.toNat / 2 ^ 52) % 2048 := by omega
        have hstep : ((((y.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 1126).toNat + 1 ≤
            ((((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 1126).toNat := by omega
        have hfyLt : y.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
        have h1 : (2 ^ 52 + y.toNat % 2 ^ 52) *
            2 ^ ((((y.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 1126).toNat <
            2 ^ 53 * 2 ^ ((((y.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 1126).toNat :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
        have h2 : 2 ^ 53 * 2 ^ ((((y.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 1126).toNat =
            2 ^ 52 * 2 ^ (((((y.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 1126).toNat + 1) := by
          rw [show (2 ^ 53 : Nat) = 2 ^ 52 * 2 by decide, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ]
        have h3 : 2 ^ 52 * 2 ^ (((((y.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 1126).toNat + 1) ≤
            (2 ^ 52 + x.toNat % 2 ^ 52) *
              2 ^ ((((x.toNat / 2 ^ 52) % 2048 : Nat) : Int) - 1075 + 1126).toNat :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hstep)
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3
  rw [← hxEq, ← hyEq] at hValGt
  constructor
  · apply Classical.byContradiction; intro hlt
    have hstep : (enx + 51).toNat + 1 ≤ (eny + 51).toNat := by omega
    have h1 : nx * 2 ^ (enx + 51).toNat < 2 ^ 53 * 2 ^ (enx + 51).toNat :=
      Nat.mul_lt_mul_of_pos_right hxHi (Nat.two_pow_pos _)
    have h2 : 2 ^ 53 * 2 ^ (enx + 51).toNat = 2 ^ 52 * 2 ^ ((enx + 51).toNat + 1) := by
      rw [show (2 ^ 53 : Nat) = 2 ^ 52 * 2 by decide, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ]
    have h3 : 2 ^ 52 * 2 ^ ((enx + 51).toNat + 1) ≤ ny * 2 ^ (eny + 51).toNat :=
      Nat.mul_le_mul hyLo (Nat.pow_le_pow_right (by omega) hstep)
    exact Nat.lt_irrefl _ (Nat.lt_trans hValGt (Nat.lt_of_lt_of_le (h2 ▸ h1) h3))
  · intro heq
    rw [heq] at hValGt
    exact Nat.lt_of_mul_lt_mul_right hValGt

private theorem f64Fmod_normRep_rem_eq {x y : BitVec 64} {nx ny : Nat} {enx eny : Int}
    (hx : F64NormRep x nx enx) (hy : F64NormRep y ny eny)
    (hgt : (y <<< 1) < (x <<< 1)) (hge : eny ≤ enx) :
    ∃ sx mx ex my ey,
      f64Unpack x = .finite sx mx ex ∧ f64Unpack y = .finite (f64Sign y) my ey ∧
      sx = f64Sign x ∧ -1074 ≤ ey ∧ ey ≤ ex ∧ 0 < my ∧ my < 2 ^ 53 ∧
      ((nx * 2 ^ (enx - eny).toNat) % ny) * 2 ^ (eny + 51).toNat =
        ((mx <<< (ex - min ex ey).toNat) % (my <<< (ey - min ex ey).toNat)) *
          2 ^ (min ex ey + 1126).toNat := by
  rcases hx with ⟨hxLo, hxHi, hxELo, hxEHi, sx, mx, ex, hux, hsx, hexLo, hxEq⟩
  rcases hy with ⟨hyLo, hyHi, hyELo, hyEHi, sy, my, ey, huy, hsy, heyLo, hyEq⟩
  have hAbsGt : y.toNat % 2 ^ 63 < x.toNat % 2 ^ 63 := by
    rw [BitVec.lt_def, bv64_shl1_toNat, bv64_shl1_toNat] at hgt
    omega
  obtain ⟨_, _, _, _, hxCases⟩ := f64Unpack_finite_cases hux
  obtain ⟨_, _, hmyPos, hmyLt, hyCases⟩ := f64Unpack_finite_cases huy
  have hlx := x.isLt; have hly := y.isLt
  have heyLeEx : ey ≤ ex := by
    rcases hxCases with ⟨_, _, _, hex⟩ | ⟨_, _, _, hex⟩ <;>
      rcases hyCases with ⟨_, _, _, hey⟩ | ⟨_, _, _, hey⟩ <;> omega
  refine ⟨sx, mx, ex, my, ey, hux, hsy ▸ huy, hsx, heyLo, heyLeEx, hmyPos, hmyLt, ?_⟩
  have hMin : min ex ey = ey := Int.min_eq_right heyLeEx
  rw [hMin, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  rw [← Nat.mul_mod_mul_right, ← Nat.mul_mod_mul_right]
  have hL1 : nx * 2 ^ (enx - eny).toNat * 2 ^ (eny + 51).toNat = nx * 2 ^ (enx + 51).toNat := by
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1; omega
  have hR1 : mx * 2 ^ (ex - ey).toNat * 2 ^ (ey + 1126).toNat = mx * 2 ^ (ex + 1126).toNat := by
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1; omega
  have hR2 : my * 2 ^ (ey - ey).toNat * 2 ^ (ey + 1126).toNat = my * 2 ^ (ey + 1126).toNat := by
    simp
  rw [hL1, hR1, hR2, hxEq, hyEq]

private theorem f64Fmod_of_normRep_zero {x y : BitVec 64} {nx ny : Nat} {enx eny : Int}
    (hx : F64NormRep x nx enx) (hy : F64NormRep y ny eny)
    (hgt : (y <<< 1) < (x <<< 1)) (hge : eny ≤ enx)
    (hrem0 : (nx * 2 ^ (enx - eny).toNat) % ny = 0) :
    f64Fmod x y = f64PackZero (f64Sign x) := by
  obtain ⟨sx, mx, ex, my, ey, hux, huy, hsx, _, _, _, _, hEq⟩ :=
    f64Fmod_normRep_rem_eq hx hy hgt hge
  rw [hrem0, Nat.zero_mul] at hEq
  have hr0 : (mx <<< (ex - min ex ey).toNat) % (my <<< (ey - min ex ey).toNat) = 0 := by
    rcases Nat.mul_eq_zero.mp hEq.symm with h | h
    · exact h
    · exact absurd h (Nat.ne_of_gt (Nat.two_pow_pos _))
  unfold f64Fmod
  rw [hux, huy]
  dsimp only
  rw [hr0, hsx]
  rfl

private theorem f64Fmod_renorm_e_ge_neg50 {x y : BitVec 64} {nx ny : Nat} {enx eny : Int}
    {r : Nat} {e : Int}
    (hx : F64NormRep x nx enx) (hy : F64NormRep y ny eny)
    (hgt : (y <<< 1) < (x <<< 1)) (hge : eny ≤ enx)
    (hrPos : 0 < r) (hrLt : r < 2 ^ 52) (heLo : -51 ≤ e)
    (hEq : r * 2 ^ (e + 51).toNat = ((nx * 2 ^ (enx - eny).toNat) % ny) * 2 ^ (eny + 51).toNat) :
    -50 ≤ e := by
  obtain ⟨sx, mx, ex, my, ey, _, _, _, heyLo, heyLeEx, _, _, hSpecEq⟩ :=
    f64Fmod_normRep_rem_eq hx hy hgt hge
  rw [hSpecEq] at hEq
  have hrSpecPos : 0 < (mx <<< (ex - min ex ey).toNat) % (my <<< (ey - min ex ey).toNat) := by
    apply Classical.byContradiction; intro h0
    have h0' : (mx <<< (ex - min ex ey).toNat) % (my <<< (ey - min ex ey).toNat) = 0 := by omega
    rw [h0', Nat.zero_mul] at hEq
    have := Nat.mul_pos hrPos (Nat.two_pow_pos (e + 51).toNat)
    omega
  have hMin : 52 ≤ (min ex ey + 1126).toNat := by omega
  have hRhs : 2 ^ 52 ≤ r * 2 ^ (e + 51).toNat := by
    rw [hEq]
    calc 2 ^ 52 = 1 * 2 ^ 52 := by simp
      _ ≤ _ := Nat.mul_le_mul hrSpecPos (Nat.pow_le_pow_right (by omega) hMin)
  apply Classical.byContradiction; intro hneg51
  have he51 : (e + 51).toNat = 0 := by omega
  rw [he51] at hRhs
  simp at hRhs
  omega

private theorem f64Fmod_of_normRep_pack {x y : BitVec 64} {nx ny : Nat} {enx eny : Int}
    {r_norm : Nat} {e_norm : Int}
    (hx : F64NormRep x nx enx) (hy : F64NormRep y ny eny)
    (hgt : (y <<< 1) < (x <<< 1)) (hge : eny ≤ enx)
    (hrLo : 2 ^ 52 ≤ r_norm) (hrHi : r_norm < 2 ^ 53)
    (heLo : -51 ≤ e_norm) (heHi : e_norm ≤ 2046)
    (hEq : r_norm * 2 ^ (e_norm + 51).toNat =
      ((nx * 2 ^ (enx - eny).toNat) % ny) * 2 ^ (eny + 51).toNat) :
    f64Fmod x y =
      if 0 < e_norm then
        f64Pack (f64Sign x) e_norm.toNat (r_norm - 2 ^ 52)
      else
        f64Pack (f64Sign x) 0 (r_norm / 2 ^ (1 - e_norm).toNat) := by
  obtain ⟨sx, mx, ex, my, ey, hux, huy, hsx, heyLo, heyLeEx, hmyPos, hmyLt, hSpecEq⟩ :=
    f64Fmod_normRep_rem_eq hx hy hgt hge
  rw [hSpecEq] at hEq
  unfold f64Fmod
  rw [hux, huy]
  dsimp only
  generalize hrSpecDef : (mx <<< (ex - min ex ey).toNat) % (my <<< (ey - min ex ey).toNat) = r_spec at hEq ⊢
  have hrSpecPos : 0 < r_spec := by
    apply Classical.byContradiction; intro h0
    have h0' : r_spec = 0 := by omega
    rw [h0', Nat.zero_mul] at hEq
    have := Nat.mul_pos (show 0 < r_norm by omega) (Nat.two_pow_pos (e_norm + 51).toNat)
    omega
  have hrSpecLt : r_spec < 2 ^ 53 := by
    rw [← hrSpecDef]
    have hMin : min ex ey = ey := Int.min_eq_right heyLeEx
    have hsh : (ey - min ex ey).toNat = 0 := by omega
    have hlt := Nat.mod_lt (mx <<< (ex - min ex ey).toNat)
      (show 0 < my <<< (ey - min ex ey).toNat by rw [hsh, Nat.shiftLeft_zero]; exact hmyPos)
    rw [hsh, Nat.shiftLeft_zero] at hlt ⊢
    omega
  simp only [show (r_spec == 0) = false by exact beq_false_of_ne (by omega),
    Bool.false_eq_true, ↓reduceIte, hsx]
  exact f64RoundRN_of_norm (f64Sign x) r_spec (min ex ey) r_norm e_norm
    hrSpecPos hrSpecLt (by omega) hrLo hrHi heLo heHi hEq

private theorem f64Pack_eq_hw_normal (x : BitVec 64) (r_norm : BitVec 64) (e_norm : Int)
    (hrLo : 2 ^ 52 ≤ r_norm.toNat) (hrHi : r_norm.toNat < 2 ^ 53)
    (heLo : 0 < e_norm) (heHi : e_norm ≤ 2046) :
    ((r_norm + 0xfff0_0000_0000_0000#64) ||| (BitVec.ofNat 64 e_norm.toNat <<< 52)) |||
      (x &&& 0x8000_0000_0000_0000#64) =
    f64Pack (f64Sign x) e_norm.toNat (r_norm.toNat - 2 ^ 52) := by
  apply BitVec.eq_of_toNat_eq
  rw [f64Pack_toNat _ _ _ (by omega) (by omega)]
  have hsub : (r_norm + 0xfff0_0000_0000_0000#64).toNat = r_norm.toNat - 2 ^ 52 := by
    rw [BitVec.toNat_add]
    have hc : (0xfff0_0000_0000_0000#64).toNat = 2 ^ 64 - 2 ^ 52 := by decide
    rw [hc]; omega
  have hsh : (BitVec.ofNat 64 e_norm.toNat <<< 52).toNat = e_norm.toNat * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    simp only [Nat.shiftLeft_eq]
    have hlt1 : e_norm.toNat < 2 ^ 64 := by omega
    have hlt2 : e_norm.toNat * 2 ^ 52 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  rw [BitVec.toNat_or, BitVec.toNat_or, hsub, hsh, f64SignMask_toNat]
  have hfracLt : r_norm.toNat - 2 ^ 52 < 2 ^ 52 := by omega
  rw [Nat.or_comm (r_norm.toNat - 2 ^ 52), nat_or_mul_two_pow_add _ hfracLt]
  have hmagLt : e_norm.toNat * 2 ^ 52 + (r_norm.toNat - 2 ^ 52) < 2 ^ 63 := by omega
  cases f64Sign x
  · simp
  · simp only [↓reduceIte]
    rw [Nat.or_comm, Nat.add_assoc]
    simpa [Nat.one_mul] using nat_or_mul_two_pow_add 1 hmagLt

private theorem f64Pack_eq_hw_subnormal (x : BitVec 64) (r_norm : BitVec 64) (e_norm : Int)
    (hrHi : r_norm.toNat < 2 ^ 53) (heLo : -51 ≤ e_norm) (heHi : e_norm ≤ 0) :
    (r_norm >>> (1 - e_norm).toNat) ||| (x &&& 0x8000_0000_0000_0000#64) =
    f64Pack (f64Sign x) 0 (r_norm.toNat / 2 ^ (1 - e_norm).toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hge1 : 1 ≤ (1 - e_norm).toNat := by omega
  have hpowGe2 : 2 ≤ 2 ^ (1 - e_norm).toNat :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hge1)
  have hdivLt : r_norm.toNat / 2 ^ (1 - e_norm).toNat < 2 ^ 52 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hrHi
      (Nat.le_trans (by decide : 2 ^ 53 ≤ 2 * 2 ^ 52) (Nat.mul_le_mul_right (2 ^ 52) hpowGe2)))
  rw [f64Pack_toNat _ 0 _ (by omega) hdivLt]
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, f64SignMask_toNat]
  have hlt63 : r_norm.toNat / 2 ^ (1 - e_norm).toNat < 2 ^ 63 := by omega
  cases f64Sign x
  · simp
  · simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero]
    rw [Nat.or_comm]
    simpa [Nat.one_mul] using nat_or_mul_two_pow_add 1 hlt63

/-! ## ProofLib V5 Machine Proof (`fmod_l2`) -/

private def fmodV4Spec : V4CallSpec SepProp :=
  { cc := fmod_l2.cc
    pre := fun args =>
      match args with
      | [.v128 _, .v128 _] => emp
      | _ => ⌜False⌝
    post := fun args rets =>
      match args, rets with
      | [.v128 v0, .v128 v1], [.v128 r0] =>
          ⌜F64FmodRel (v0.truncate 64) (v1.truncate 64) (r0.truncate 64)⌝
      | _, _ => ⌜False⌝ }

private def fmodPost (v0 v1 : BitVec 128) : List Val → SepProp :=
  fun rets => |==> (emp ∗ fmodV4Spec.post [.v128 v0, .v128 v1] rets)

private abbrev fmodWpBlk (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128) (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fmod_l2 ab
    (fmodPost v0 v1) (fmodPost v0 v1) (fun out _ => onExit out) blk args

private theorem bv64_trunc_zext128 (a : BitVec 64) : (a.zeroExtend 128).truncate 64 = a := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem bv32_trunc_zext64 (a : BitVec 32) : (a.zeroExtend 64).truncate 32 = a := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem bv32_sub_one_toInt (e : BitVec 32) (hLo : -1000 ≤ e.toInt) (hHi : e.toInt ≤ 3000) :
    (e - 1#32).toInt = e.toInt - 1 := by
  have he := BitVec.toInt_eq_toNat_cond e
  have hsub := BitVec.toInt_eq_toNat_cond (e - 1#32)
  have hnat : (e - 1#32).toNat = (2 ^ 32 - 1 + e.toNat) % 2 ^ 32 := BitVec.toNat_sub e 1#32
  have hlt := e.isLt
  split at he <;> split at hsub <;> omega

private theorem bv64_sub_slt_zero_iff {a b : BitVec 64}
    (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    ((a - b).slt 0#64 = true) ↔ a.toNat < b.toNat := by
  rw [BitVec.slt_eq_decide, decide_eq_true_eq]
  have h0 : (0#64).toInt = 0 := by decide
  rw [h0]
  have hs := BitVec.toInt_eq_toNat_cond (a - b)
  have hnat : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  split at hs <;> omega

private theorem bvInsertBits_0_52_2pow52 (x : BitVec 64) :
    (bvInsertBits 0 52 4503599627370496#64 x).toNat = 2 ^ 52 + x.toNat % 2 ^ 52 := by
  have h1 : (2 ^ 52 + x.toNat % 2 ^ 52 : Nat) < 2 ^ 64 := by
    have := Nat.mod_lt x.toNat (show 0 < 2 ^ 52 by decide); omega
  have heq : bvInsertBits 0 52 4503599627370496#64 x = BitVec.ofNat 64 (2 ^ 52 + x.toNat % 2 ^ 52) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [bvInsertBits_getLsbD 0 52 _ _ hi]
    simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    have hmul : 2 ^ 52 + x.toNat % 2 ^ 52 = 2 ^ 52 * 1 + x.toNat % 2 ^ 52 := by omega
    rw [hmul, Nat.testBit_two_pow_mul_add 1 (Nat.mod_lt x.toNat (show 0 < 2 ^ 52 by decide))]
    by_cases h52 : i < 52
    · simp only [Nat.zero_le, h52, and_self, ↓reduceIte, Nat.sub_zero, BitVec.getLsbD]
      rw [Nat.testBit_mod_two_pow]
      simp [h52]
    · simp only [Nat.zero_le, h52, and_false, ↓reduceIte]
      have hdst : (4503599627370496 : Nat).testBit i = decide (i = 52) := by
        rw [show (4503599627370496 : Nat) = 2 ^ 52 by decide, Nat.testBit_two_pow]
        by_cases h52' : i = 52
        · subst h52'; simp
        · simp [h52']; omega
      rw [hdst]
      by_cases h52' : i = 52
      · subst h52'; simp
      · have hgt : 0 < i - 52 := by omega
        have h10 : (1 : Nat).testBit (i - 52) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hgt))
        simp [h52', h10]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]

private theorem bv64_shl12_toNat (x : BitVec 64) :
    (x <<< 12).toNat = (x.toNat % 2 ^ 52) * 2 ^ 12 := by
  rw [BitVec.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq]
  have h1 : x.toNat * 2 ^ 12 % 2 ^ 64 = (x.toNat % 2 ^ 52) * 2 ^ 12 := by
    rw [show (2 ^ 64 : Nat) = 2 ^ 52 * 2 ^ 12 by decide, Nat.mul_mod_mul_right]
  exact h1

private theorem bv64_shl_subnormal_toNat (x : BitVec 64) (k : Nat)
    (hExp0 : (x.toNat / 2 ^ 52) % 2048 = 0)
    (_hkLe : k ≤ 51) (hHi : (x.toNat % 2 ^ 52) * 2 ^ k < 2 ^ 52) :
    (x <<< (k + 1)).toNat = (x.toNat % 2 ^ 52) * 2 ^ (k + 1) := by
  have hlt := x.isLt
  have hdecomp : x.toNat = (x.toNat / 2 ^ 63) * 2 ^ 63 + x.toNat % 2 ^ 52 := by omega
  have hpow : 2 ^ (63 + (k + 1)) = 2 ^ 64 * 2 ^ k := by
    rw [← Nat.pow_add]; congr 1; omega
  have hsmall : (x.toNat % 2 ^ 52) * 2 ^ (k + 1) < 2 ^ 64 := by
    rw [Nat.pow_succ 2 k, ← Nat.mul_assoc]; omega
  calc (x <<< (k + 1)).toNat
      = (x.toNat * 2 ^ (k + 1)) % 2 ^ 64 := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    _ = (((x.toNat / 2 ^ 63) * 2 ^ 63 + x.toNat % 2 ^ 52) * 2 ^ (k + 1)) % 2 ^ 64 := by rw [← hdecomp]
    _ = (2 ^ 64 * ((x.toNat / 2 ^ 63) * 2 ^ k) + (x.toNat % 2 ^ 52) * 2 ^ (k + 1)) % 2 ^ 64 := by
          rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, hpow, ← Nat.mul_assoc,
            Nat.mul_right_comm _ (2 ^ 64), Nat.mul_comm _ (2 ^ 64)]
    _ = ((x.toNat % 2 ^ 52) * 2 ^ (k + 1)) % 2 ^ 64 := Nat.mul_add_mod _ _ _
    _ = (x.toNat % 2 ^ 52) * 2 ^ (k + 1) := Nat.mod_eq_of_lt hsmall

private theorem bv64_bit63_eq_zero_iff (a : BitVec 64) :
    ((a &&& 9223372036854775808#64 == 0#64) = true) ↔ a.toNat < 2 ^ 63 := by
  rw [beq_iff_eq, BitVec.toNat_eq]
  change (a &&& 0x8000_0000_0000_0000#64).toNat = 0 ↔ a.toNat < 2 ^ 63
  rw [f64SignMask_toNat, f64Sign_eq_div]
  by_cases h : 2 ^ 63 ≤ a.toNat <;> simp [h] <;> omega

private theorem bv64_bit63_ne_zero_iff (a : BitVec 64) :
    ((a &&& 9223372036854775808#64 != 0#64) = true) ↔ 2 ^ 63 ≤ a.toNat := by
  rw [bne_iff_ne, ne_eq, BitVec.toNat_eq]
  change (a &&& 0x8000_0000_0000_0000#64).toNat ≠ 0 ↔ 2 ^ 63 ≤ a.toNat
  rw [f64SignMask_toNat, f64Sign_eq_div]
  by_cases h : 2 ^ 63 ≤ a.toNat <;> simp [h]

private theorem bv32_one_sub_neg_toNat_mod64 (e : BitVec 32) (k : Nat)
    (hk : k ≤ 51) (he : e.toInt = -(k : Int)) :
    (BitVec.zeroExtend 64 (1#32 - e)).toNat % 64 = k + 1 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub]
  have htoInt := BitVec.toInt_eq_toNat_cond e
  have hlt32 := e.isLt
  have h1 : (1#32).toNat = 1 := rfl
  rw [h1]
  split at htoInt
  · have : e.toNat = 0 := by omega
    rw [this]; omega
  · have : (2 ^ 32 - e.toNat + 1) % 2 ^ 32 = k + 1 := by omega
    rw [this]; omega

private theorem bv64_zero_sle_sub_iff {a b : BitVec 64}
    (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    ((0#64).sle (a - b) = true) ↔ b.toNat ≤ a.toNat := by
  rw [BitVec.sle_eq_decide, decide_eq_true_eq]
  have h0 : (0#64).toInt = 0 := by decide
  rw [h0]
  have hs := BitVec.toInt_eq_toNat_cond (a - b)
  have hnat : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  split at hs <;> omega

private theorem fmodPost_intro {v0 v1 r0 : BitVec 128}
    (h : F64FmodRel (v0.truncate 64) (v1.truncate 64) (r0.truncate 64)) :
    emp ⊢ fmodPost v0 v1 [.v128 r0] := by
  unfold fmodPost fmodV4Spec
  dsimp only
  refine Entails.trans (pure_intro h) ?_
  exact Entails.trans (by sep_perm) (bupd_intro _)

/-- Block 9 (`0x68`): NaN / Inf / zero-divisor exit `(x * y) / (x * y)`. -/
private theorem fmod_blk9 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    (h : f64IsZero (v1.truncate 64) = true ∨ f64IsNaN (v1.truncate 64) = true ∨
         f64IsInf (v0.truncate 64) = true ∨ f64IsNaN (v0.truncate 64) = true) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 9 [.v128 v0, .v128 v1] := by
  unfold fmodWpBlk
  prog_steps_block
  apply fmodPost_intro
  simp only [bv64_trunc_zext128]
  exact f64FmodRel_nan_mul_div (v0.truncate 64) (v1.truncate 64) h

/-- Block 27 (`0x16c`): exact zero remainder exit `x * (+0.0)`. -/
private theorem fmod_blk27 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (hMod : f64Fmod (v0.truncate 64) (v1.truncate 64) = f64PackZero (f64Sign (v0.truncate 64))) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 27 [.v128 v0] := by
  unfold fmodWpBlk
  prog_steps_block
  apply fmodPost_intro
  have htr0 : (0#128).truncate 64 = 0#64 := rfl
  simp only [bv64_trunc_zext128, htr0]
  apply f64FmodRel_of_eq
  rw [hMod]
  exact evalFp2Op64_mul_zero (v0.truncate 64) hxInf hxNaN

/-- Block 10 (`0x78`): `|x| ≤ |y|` exit (`eq ? x * 0.0 : x`). -/
private theorem fmod_blk10 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128) (eqFlag : Bool)
    (hEq : eqFlag = ((v0.truncate 64 <<< 1) == (v1.truncate 64 <<< 1)))
    (hynz : f64IsZero (v1.truncate 64) = false) (hyNaN : f64IsNaN (v1.truncate 64) = false)
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (hle : (v0.truncate 64 <<< 1) ≤ (v1.truncate 64 <<< 1)) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 10 [.v128 v0, .bool eqFlag] := by
  unfold fmodWpBlk
  prog_steps_block
  apply fmodPost_intro
  have htr0 : (0#128).truncate 64 = 0#64 := rfl
  rw [bv64_trunc_zext128]
  apply f64FmodRel_of_eq
  rw [f64Fmod_of_abs_le (v0.truncate 64) (v1.truncate 64) hynz hyNaN hxInf hxNaN hle, ← hEq]
  cases eqFlag
  · simp
  · simp only [↓reduceIte, bv64_trunc_zext128, htr0]
    exact evalFp2Op64_mul_zero (v0.truncate 64) hxInf hxNaN

/-- Block 26 (`0x138`): pack normalized `(r_norm, e_norm, signMask)` and return. -/
private theorem fmod_blk26 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    {nx ny : Nat} {enx eny : Int}
    (hx : F64NormRep (v0.truncate 64) nx enx) (hy : F64NormRep (v1.truncate 64) ny eny)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1)) (hge : eny ≤ enx)
    (r_norm e_reg signMask : BitVec 64)
    (hSign : signMask = v0.truncate 64 &&& 0x8000_0000_0000_0000#64)
    (hrLo : 2 ^ 52 ≤ r_norm.toNat) (hrHi : r_norm.toNat < 2 ^ 53)
    (heLo : -51 ≤ (e_reg.truncate 32).toInt) (heHi : (e_reg.truncate 32).toInt ≤ 2046)
    (hEq : r_norm.toNat * 2 ^ ((e_reg.truncate 32).toInt + 51).toNat =
      ((nx * 2 ^ (enx - eny).toNat) % ny) * 2 ^ (eny + 51).toNat) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 26 [.int .w64 r_norm, .int .w64 e_reg, .int .w64 signMask] := by
  unfold fmodWpBlk
  prog_steps_block
  apply fmodPost_intro
  rw [bv64_trunc_zext128, hSign]
  apply f64FmodRel_of_eq
  rw [f64Fmod_of_normRep_pack hx hy hgt hge hrLo hrHi heLo heHi hEq]
  have hslt : (0#32).slt (e_reg.truncate 32) = decide (0 < (e_reg.truncate 32).toInt) := by
    rw [BitVec.slt_eq_decide]; simp
  rw [hslt]
  by_cases hePos : 0 < (e_reg.truncate 32).toInt
  · simp only [hePos, decide_true, ↓reduceIte]
    have hzext : BitVec.zeroExtend 64 (e_reg.truncate 32) = BitVec.ofNat 64 (e_reg.truncate 32).toInt.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have htoInt := BitVec.toInt_eq_toNat_cond (e_reg.truncate 32)
      have hlt32 := (e_reg.truncate 32).isLt
      have hnat : (e_reg.truncate 32).toNat = (e_reg.truncate 32).toInt.toNat := by
        split at htoInt <;> omega
      rw [hnat, Nat.mod_eq_of_lt (by omega)]
    rw [hzext]
    exact f64Pack_eq_hw_normal (v0.truncate 64) r_norm (e_reg.truncate 32).toInt hrLo hrHi hePos heHi
  · simp only [hePos, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hsh : (BitVec.zeroExtend 64 (1#32 - e_reg.truncate 32)).toNat % 64 =
        (1 - (e_reg.truncate 32).toInt).toNat := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_sub]
      have htoInt := BitVec.toInt_eq_toNat_cond (e_reg.truncate 32)
      have hlt32 := (e_reg.truncate 32).isLt
      have h32 : (1#32).toNat = 1 := rfl
      rw [h32]
      split at htoInt
      · have : (e_reg.truncate 32).toNat = 0 := by omega
        rw [this]; omega
      · have : (2 ^ 32 - (e_reg.truncate 32).toNat + 1) % 2 ^ 32 = (1 - (e_reg.truncate 32).toInt).toNat := by omega
        rw [this]; omega
    rw [hsh]
    exact f64Pack_eq_hw_subnormal (v0.truncate 64) r_norm (e_reg.truncate 32).toInt hrHi heLo (by omega)

/-- Block 25 (`0x128`, Loop 4): shift remainder left until bit 52 is set. -/
private theorem fmod_blk25 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    {nx ny : Nat} {enx eny : Int}
    (hx : F64NormRep (v0.truncate 64) nx enx) (hy : F64NormRep (v1.truncate 64) ny eny)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1)) (hge : eny ≤ enx)
    (r e_reg signMask : BitVec 64)
    (hSign : signMask = v0.truncate 64 &&& 0x8000_0000_0000_0000#64)
    (hrPos : 0 < r.toNat) (hrHi : r.toNat < 2 ^ 52)
    (heLo : -51 ≤ (e_reg.truncate 32).toInt) (heHi : (e_reg.truncate 32).toInt ≤ 2046)
    (hEq : r.toNat * 2 ^ ((e_reg.truncate 32).toInt + 51).toNat =
      ((nx * 2 ^ (enx - eny).toNat) % ny) * 2 ^ (eny + 51).toNat) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 25 [.int .w64 r, .int .w64 e_reg, .int .w64 signMask] := by
  let inv : Nat → List Val → SepProp := fun m args =>
    ⌜∃ r' e' sm' : BitVec 64,
      args = [.int .w64 r', .int .w64 e', .int .w64 sm'] ∧
      sm' = v0.truncate 64 &&& 0x8000_0000_0000_0000#64 ∧
      0 < r'.toNat ∧ r'.toNat < 2 ^ 52 ∧
      52 - natBitLen r'.toNat = m ∧
      -51 ≤ (e'.truncate 32).toInt ∧ (e'.truncate 32).toInt ≤ 2046 ∧
      r'.toNat * 2 ^ ((e'.truncate 32).toInt + 51).toNat =
        ((nx * 2 ^ (enx - eny).toNat) % ny) * 2 ^ (eny + 51).toNat⌝
  have hMain := wpBlockTerm_loop_gen (A := arm64V4Arch) (lm := .erased)
    (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (fn := fmod_l2) (ab := ab)
    (post := fmodPost v0 v1) (tailPost := fmodPost v0 v1) (onExit := fun out _ => onExit out)
    25 inv (by
      intro m args ih
      dsimp only [inv]
      refine pure_elim fun ⟨r', e', sm', hArgs, hSm, hrP, hrH, hM, heL, heH, hE⟩ => ?_
      subst hArgs
      have heGe50 : -50 ≤ (e'.truncate 32).toInt :=
        f64Fmod_renorm_e_ge_neg50 hx hy hgt hge hrP hrH heL hE
      have hrShl : (r' <<< 1).toNat = r'.toNat * 2 := by
        rw [BitVec.toNat_shiftLeft]; omega
      have heSub : (((BitVec.zeroExtend 64 (e'.truncate 32 - 1#32)).truncate 32).toInt) =
          (e'.truncate 32).toInt - 1 := by
        rw [bv32_trunc_zext64]
        exact bv32_sub_one_toInt (e'.truncate 32) (by omega) (by omega)
      have hEq' : (r' <<< 1).toNat * 2 ^ ((((BitVec.zeroExtend 64 (e'.truncate 32 - 1#32)).truncate 32).toInt) + 51).toNat =
          ((nx * 2 ^ (enx - eny).toNat) % ny) * 2 ^ (eny + 51).toNat := by
        rw [hrShl, heSub, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ, Nat.succ_eq_add_one]
        have hExp : ((e'.truncate 32).toInt - 1 + 51).toNat + 1 = ((e'.truncate 32).toInt + 51).toNat := by omega
        rw [hExp, hE]
      prog_steps_block
      by_cases h51 : (r' >>> 51 == 0#64) = true
      · simp only [h51, ↓reduceIte]
        have hrLt51 : r'.toNat < 2 ^ 51 := by
          rw [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_ushiftRight] at h51
          simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h51
          omega
        have hblStep : natBitLen (r' <<< 1).toNat = natBitLen r'.toNat + 1 := by
          rw [hrShl]; simpa using natBitLen_mul_two_pow (k := 1) hrP
        have hblLt : natBitLen r'.toNat ≤ 51 := by
          unfold natBitLen; simp only [beq_iff_eq, show r'.toNat ≠ 0 by omega, ↓reduceIte]
          have := (Nat.log2_lt (show r'.toNat ≠ 0 by omega)).mpr hrLt51; omega
        exact Entails.trans (pure_intro ⟨r' <<< 1, BitVec.zeroExtend 64 (e'.truncate 32 - 1#32), sm',
          rfl, hSm, by omega, by omega, rfl, by omega, by omega, hEq'⟩)
          (ih (52 - natBitLen (r' <<< 1).toNat) _ (by omega))
      · simp only [h51]
        have hrGe51 : 2 ^ 51 ≤ r'.toNat := by
          have hne : r' >>> 51 ≠ 0#64 := by intro hc; exact h51 (beq_iff_eq.mpr hc)
          rw [ne_eq, BitVec.toNat_eq, BitVec.toNat_ushiftRight] at hne
          simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at hne
          omega
        exact fmod_blk26 onExit envCtx ab v0 v1 hx hy hgt hge
          (r' <<< 1) (BitVec.zeroExtend 64 (e'.truncate 32 - 1#32)) sm'
          hSm (by omega) (by omega) (by omega) (by omega) hEq')
  exact Entails.trans (pure_intro ⟨r, e_reg, signMask, rfl, hSign, hrPos, hrHi, rfl, heLo, heHi, hEq⟩)
    (hMain (52 - natBitLen r.toNat) [.int .w64 r, .int .w64 e_reg, .int .w64 signMask])

/-- Block 24 (`0x11c`): check if bit 52 is set; either pack directly or enter Loop 4. -/
private theorem fmod_blk24 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    {nx ny : Nat} {enx eny : Int}
    (hx : F64NormRep (v0.truncate 64) nx enx) (hy : F64NormRep (v1.truncate 64) ny eny)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1)) (hge : eny ≤ enx)
    (r e_reg x_raw : BitVec 64)
    (hxRaw : x_raw = v0.truncate 64)
    (hrPos : 0 < r.toNat) (hrHi : r.toNat < 2 ^ 53)
    (heLo : -51 ≤ (e_reg.truncate 32).toInt) (heHi : (e_reg.truncate 32).toInt ≤ 2046)
    (hEq : r.toNat * 2 ^ ((e_reg.truncate 32).toInt + 51).toNat =
      ((nx * 2 ^ (enx - eny).toNat) % ny) * 2 ^ (eny + 51).toNat) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 24 [.int .w64 r, .int .w64 e_reg, .int .w64 x_raw] := by
  unfold fmodWpBlk
  prog_steps_block
  by_cases h52 : (r >>> 52 != 0#64) = true
  · simp only [h52, ↓reduceIte]
    have hrLo : 2 ^ 52 ≤ r.toNat := by
      rw [bne_iff_ne, ne_eq, BitVec.toNat_eq, BitVec.toNat_ushiftRight] at h52
      simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at h52
      omega
    exact fmod_blk26 onExit envCtx ab v0 v1 hx hy hgt hge r e_reg _ (by rw [hxRaw]) hrLo hrHi heLo heHi hEq
  · simp only [h52]
    have hrLt52 : r.toNat < 2 ^ 52 := by
      have heq0 : r >>> 52 = 0#64 := by
        apply Classical.byContradiction; intro hne
        exact h52 (bne_iff_ne.mpr hne)
      rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight] at heq0
      simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at heq0
      omega
    exact fmod_blk25 onExit envCtx ab v0 v1 hx hy hgt hge r e_reg _ (by rw [hxRaw]) hrPos hrLt52 heLo heHi hEq

/-- Block 23 (`0x114`): if remainder is zero jump to block 27, else renormalize at block 24. -/
private theorem fmod_blk23 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    {nx ny : Nat} {enx eny : Int}
    (hx : F64NormRep (v0.truncate 64) nx enx) (hy : F64NormRep (v1.truncate 64) ny eny)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1)) (hge : eny ≤ enx)
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (e_reg x_raw r : BitVec 64)
    (hxRaw : x_raw = v0.truncate 64)
    (heEq : (e_reg.truncate 32).toInt = eny)
    (hrEq : r.toNat = (nx * 2 ^ (enx - eny).toNat) % ny) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 23 [.v128 v0, .int .w64 e_reg, .int .w64 x_raw, .int .w64 r] := by
  unfold fmodWpBlk
  prog_steps_block
  by_cases hr0 : (r == 0#64) = true
  · simp only [hr0, ↓reduceIte]
    have hrem0 : (nx * 2 ^ (enx - eny).toNat) % ny = 0 := by
      rw [beq_iff_eq, BitVec.toNat_eq] at hr0
      simp only [BitVec.toNat_ofNat] at hr0
      omega
    exact fmod_blk27 onExit envCtx ab v0 v1 hxInf hxNaN
      (f64Fmod_of_normRep_zero hx hy hgt hge hrem0)
  · simp only [hr0]
    have hrPos : 0 < r.toNat := by
      have hne : r ≠ 0#64 := fun hc => hr0 (beq_iff_eq.mpr hc)
      rw [ne_eq, BitVec.toNat_eq] at hne
      simp only [BitVec.toNat_ofNat] at hne
      omega
    have hrHi : r.toNat < 2 ^ 53 := by
      have hnyPos : 0 < ny := by have := hy.1; omega
      have hlt := Nat.mod_lt (nx * 2 ^ (enx - eny).toNat) hnyPos
      have := hy.2.1; omega
    exact fmod_blk24 onExit envCtx ab v0 v1 hx hy hgt hge r e_reg x_raw hxRaw
      hrPos hrHi (by have := hy.2.2.1; omega) (by have := hy.2.2.2.1; omega)
      (by rw [hrEq, heEq])

/-- Block 22 (`0x108`): final division step when `e = ey`. -/
private theorem fmod_blk22 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    {nx ny : Nat} {enx eny : Int}
    (hx : F64NormRep (v0.truncate 64) nx enx) (hy : F64NormRep (v1.truncate 64) ny eny)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1)) (hge : eny ≤ enx)
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (r x_raw ey_reg my : BitVec 64)
    (hxRaw : x_raw = v0.truncate 64)
    (heyEq : (ey_reg.truncate 32).toInt = eny)
    (hmyEq : my.toNat = ny)
    (hrPos : 0 < r.toNat) (hrHi : r.toNat < 2 * ny)
    (hMod : r.toNat % ny = (nx * 2 ^ (enx - eny).toNat) % ny) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 22
      [.v128 v0, .int .w64 r, .int .w64 x_raw, .int .w64 ey_reg, .int .w64 my] := by
  unfold fmodWpBlk
  prog_steps_block
  have hnyHi : ny < 2 ^ 53 := hy.2.1
  have hrLt63 : r.toNat < 2 ^ 63 := by omega
  have hmyLt63 : my.toNat < 2 ^ 63 := by omega
  by_cases hlt : (r - my).slt 0#64 = true
  · simp only [hlt, ↓reduceIte]
    have hrLtMy : r.toNat < ny := by
      have := (bv64_sub_slt_zero_iff hrLt63 hmyLt63).mp hlt; omega
    have hremEq : r.toNat = (nx * 2 ^ (enx - eny).toNat) % ny := by
      rw [← hMod, Nat.mod_eq_of_lt hrLtMy]
    exact fmod_blk24 onExit envCtx ab v0 v1 hx hy hgt hge r (BitVec.zeroExtend 64 (ey_reg.truncate 32)) x_raw
      hxRaw hrPos (by omega)
      (by rw [bv32_trunc_zext64, heyEq]; exact hy.2.2.1)
      (by rw [bv32_trunc_zext64, heyEq]; exact hy.2.2.2.1)
      (by rw [bv32_trunc_zext64, heyEq, hremEq])
  · simp only [hlt]
    have hGeMy : ny ≤ r.toNat := by
      apply Classical.byContradiction; intro hc
      exact hlt ((bv64_sub_slt_zero_iff hrLt63 hmyLt63).mpr (by omega))
    have hsubNat : (r - my).toNat = r.toNat - ny := by
      rw [BitVec.toNat_sub]; omega
    have hremEq : (r - my).toNat = (nx * 2 ^ (enx - eny).toNat) % ny := by
      rw [hsubNat, ← hMod]
      have h1 : (r.toNat - ny + ny) % ny = (r.toNat - ny) % ny := Nat.add_mod_right _ _
      rw [show r.toNat - ny + ny = r.toNat by omega] at h1
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    exact fmod_blk23 onExit envCtx ab v0 v1 hx hy hgt hge hxInf hxNaN
      (BitVec.zeroExtend 64 (ey_reg.truncate 32)) x_raw (r - my) hxRaw
      (by rw [bv32_trunc_zext64, heyEq]) hremEq

/-- Block 7 (`0x5c`): direct reduction when `ex = ey` (`nx > ny`). -/
private theorem fmod_blk7 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    {nx ny : Nat} {enx eny : Int}
    (hx : F64NormRep (v0.truncate 64) nx enx) (hy : F64NormRep (v1.truncate 64) ny eny)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1)) (heqE : enx = eny)
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (mx ex_reg x_raw my : BitVec 64)
    (hxRaw : x_raw = v0.truncate 64)
    (hmxEq : mx.toNat = nx) (hmyEq : my.toNat = ny)
    (hexEq : (ex_reg.truncate 32).toInt = enx) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 7
      [.v128 v0, .int .w64 mx, .int .w64 ex_reg, .int .w64 x_raw, .int .w64 my] := by
  have hge : eny ≤ enx := by omega
  have hnyLtNx : ny < nx := (f64NormRep_gt_implies_ex_ge_ey hx hy hgt).2 heqE
  have hmxLt63 : mx.toNat < 2 ^ 63 := by have := hx.2.1; omega
  have hmyLt63 : my.toNat < 2 ^ 63 := by have := hy.2.1; omega
  have hGe : (0#64).sle (mx - my) = true := (bv64_zero_sle_sub_iff hmxLt63 hmyLt63).mpr (by omega)
  unfold fmodWpBlk
  prog_steps_block
  simp only [hGe, ↓reduceIte]
  have hsubNat : (mx - my).toNat = nx - ny := by
    rw [BitVec.toNat_sub]; omega
  have hremEq : (mx - my).toNat = (nx * 2 ^ (enx - eny).toNat) % ny := by
    have hsh0 : (enx - eny).toNat = 0 := by omega
    rw [hsubNat, hsh0, Nat.pow_zero, Nat.mul_one]
    have h2ny : nx < 2 * ny := by have := hx.2.1; have := hy.1; omega
    have h1 : (nx - ny + ny) % ny = (nx - ny) % ny := Nat.add_mod_right _ _
    rw [show nx - ny + ny = nx by omega] at h1
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  exact fmod_blk23 onExit envCtx ab v0 v1 hx hy hgt hge hxInf hxNaN
    ex_reg x_raw (mx - my) hxRaw (by omega) hremEq

/-- Block 19 (`0xf4`, Loop 3): restoring binary long division while `e > ey`. -/
private theorem fmod_blk19 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    {nx ny : Nat} {enx eny : Int}
    (hx : F64NormRep (v0.truncate 64) nx enx) (hy : F64NormRep (v1.truncate 64) ny eny)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1)) (hge : eny ≤ enx)
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (r e_reg x_raw ey_reg my : BitVec 64)
    (hxRaw : x_raw = v0.truncate 64)
    (heyEq : (ey_reg.truncate 32).toInt = eny) (hmyEq : my.toNat = ny)
    (heGt : eny < (e_reg.truncate 32).toInt) (heLe : (e_reg.truncate 32).toInt ≤ enx)
    (hrPos : 0 < r.toNat) (hrHi : r.toNat < 2 * ny)
    (hMod : (r.toNat * 2 ^ ((e_reg.truncate 32).toInt - eny).toNat) % ny =
      (nx * 2 ^ (enx - eny).toNat) % ny) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 19
      [.v128 v0, .int .w64 r, .int .w64 e_reg, .int .w64 x_raw, .int .w64 ey_reg, .int .w64 my] := by
  let inv : Nat → List Val → SepProp := fun m args =>
    ⌜∃ r' e' x' ey' my' : BitVec 64,
      args = [.v128 v0, .int .w64 r', .int .w64 e', .int .w64 x', .int .w64 ey', .int .w64 my'] ∧
      x' = v0.truncate 64 ∧ (ey'.truncate 32).toInt = eny ∧ my'.toNat = ny ∧
      eny < (e'.truncate 32).toInt ∧ (e'.truncate 32).toInt ≤ enx ∧
      ((e'.truncate 32).toInt - eny).toNat = m ∧
      0 < r'.toNat ∧ r'.toNat < 2 * ny ∧
      (r'.toNat * 2 ^ ((e'.truncate 32).toInt - eny).toNat) % ny =
        (nx * 2 ^ (enx - eny).toNat) % ny⌝
  have hMain := wpBlockTerm_loop_gen (A := arm64V4Arch) (lm := .erased)
    (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (fn := fmod_l2) (ab := ab)
    (post := fmodPost v0 v1) (tailPost := fmodPost v0 v1) (onExit := fun out _ => onExit out)
    19 inv (by
      intro m args ih
      dsimp only [inv]
      refine pure_elim fun ⟨r', e', x', ey', my', hArgs, hx', hey', hmy', heGt', heLe', hmEq, hrP, hrH, hMod'⟩ => ?_
      subst hArgs
      have hnyHi : ny < 2 ^ 53 := hy.2.1
      have hStep18 : ∀ rStep : BitVec 64,
          0 < rStep.toNat → rStep.toNat < ny →
          (rStep.toNat * 2 ^ ((e'.truncate 32).toInt - eny).toNat) % ny =
            (nx * 2 ^ (enx - eny).toNat) % ny →
          emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 18
            [.v128 v0, .int .w64 rStep, .int .w64 e', .int .w64 x', .int .w64 ey', .int .w64 my'] := by
        intro rStep hrSP hrSH hModS
        unfold fmodWpBlk
        prog_steps_block
        have heSub : ((BitVec.zeroExtend 64 (e'.truncate 32 - 1#32)).truncate 32).toInt =
            (e'.truncate 32).toInt - 1 := by
          rw [bv32_trunc_zext64]
          have := hx.2.2.2.1; have := hy.2.2.1
          exact bv32_sub_one_toInt (e'.truncate 32) (by omega) (by omega)
        have hrShl : (rStep <<< 1).toNat = rStep.toNat * 2 := by
          rw [BitVec.toNat_shiftLeft]; omega
        have hModNext : ((rStep <<< 1).toNat *
            2 ^ (((BitVec.zeroExtend 64 (e'.truncate 32 - 1#32)).truncate 32).toInt - eny).toNat) % ny =
            (nx * 2 ^ (enx - eny).toNat) % ny := by
          rw [hrShl, heSub, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ, Nat.succ_eq_add_one]
          have hExp : ((e'.truncate 32).toInt - 1 - eny).toNat + 1 =
              ((e'.truncate 32).toInt - eny).toNat := by omega
          rw [hExp, hModS]
        have hsle : (e'.truncate 32 - 1#32).sle (ey'.truncate 32) =
            decide ((e'.truncate 32).toInt - 1 ≤ eny) := by
          rw [BitVec.sle_eq_decide]
          have := hx.2.2.2.1; have := hy.2.2.1
          rw [bv32_sub_one_toInt (e'.truncate 32) (by omega) (by omega), hey']
        rw [hsle]
        by_cases hDone : (e'.truncate 32).toInt - 1 ≤ eny
        · simp only [hDone, decide_true, ↓reduceIte]
          have hExp0 : (((BitVec.zeroExtend 64 (e'.truncate 32 - 1#32)).truncate 32).toInt - eny).toNat = 0 := by
            rw [heSub]; omega
          rw [hExp0, Nat.pow_zero, Nat.mul_one] at hModNext
          exact fmod_blk22 onExit envCtx ab v0 v1 hx hy hgt hge hxInf hxNaN
            (rStep <<< 1) x' ey' my' hx' hey' hmy' (by omega) (by omega) hModNext
        · simp only [hDone, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact Entails.trans (pure_intro ⟨rStep <<< 1, BitVec.zeroExtend 64 (e'.truncate 32 - 1#32),
            x', ey', my', rfl, hx', hey', hmy', by omega, by omega, rfl,
            by omega, by omega, hModNext⟩)
            (ih (((BitVec.zeroExtend 64 (e'.truncate 32 - 1#32)).truncate 32).toInt - eny).toNat _
              (by rw [heSub]; omega))
      prog_steps_block
      by_cases hlt : (r' - my').slt 0#64 = true
      · simp only [hlt, ↓reduceIte]
        have hrLtMy : r'.toNat < ny := by
          have := (bv64_sub_slt_zero_iff (by omega) (by omega)).mp hlt; omega
        exact hStep18 r' hrP hrLtMy hMod'
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
        have hGeMy : ny ≤ r'.toNat := by
          apply Classical.byContradiction; intro hc
          exact hlt ((bv64_sub_slt_zero_iff (by omega) (by omega)).mpr (by omega))
        have hsubNat : (r' - my').toNat = r'.toNat - ny := by
          rw [BitVec.toNat_sub]; omega
        have hModSub : ((r' - my').toNat * 2 ^ ((e'.truncate 32).toInt - eny).toNat) % ny =
            (nx * 2 ^ (enx - eny).toNat) % ny := by
          rw [hsubNat, ← hMod']
          have hrSplit : r'.toNat * 2 ^ ((e'.truncate 32).toInt - eny).toNat =
              (r'.toNat - ny) * 2 ^ ((e'.truncate 32).toInt - eny).toNat +
              ny * 2 ^ ((e'.truncate 32).toInt - eny).toNat := by
            rw [← Nat.add_mul]; congr 1; omega
          rw [hrSplit, Nat.add_mul_mod_self_left]
        prog_steps_block
        by_cases hnz : (r' - my' != 0#64) = true
        · simp only [hnz, ↓reduceIte]
          have hrSP : 0 < (r' - my').toNat := by
            rw [bne_iff_ne, ne_eq, BitVec.toNat_eq] at hnz
            simp only [BitVec.toNat_ofNat] at hnz; omega
          exact hStep18 (r' - my') hrSP (by omega) hModSub
        · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
          have hsub0 : (r' - my').toNat = 0 := by
            have heq0 : r' - my' = 0#64 := by
              apply Classical.byContradiction; intro hne
              exact hnz (bne_iff_ne.mpr hne)
            rw [heq0]; rfl
          rw [hsub0, Nat.zero_mul, Nat.zero_mod] at hModSub
          prog_steps_block
          exact fmod_blk27 onExit envCtx ab v0 v1 hxInf hxNaN
            (f64Fmod_of_normRep_zero hx hy hgt hge hModSub.symm))
  exact Entails.trans (pure_intro ⟨r, e_reg, x_raw, ey_reg, my, rfl, hxRaw, heyEq, hmyEq, heGt, heLe, rfl, hrPos, hrHi, hMod⟩)
    (hMain ((e_reg.truncate 32).toInt - eny).toNat
      [.v128 v0, .int .w64 r, .int .w64 e_reg, .int .w64 x_raw, .int .w64 ey_reg, .int .w64 my])

/-- Block 6 (`0x4c`): normalize normal `y`, then dispatch to division loop (`blk19`) or `blk7`. -/
private theorem fmod_blk6 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    {nx : Nat} {enx : Int}
    (hx : F64NormRep (v0.truncate 64) nx enx)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1))
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (mx y_raw ex_reg x_raw ey_reg : BitVec 64)
    (hxRaw : x_raw = v0.truncate 64) (hyRaw : y_raw = v1.truncate 64)
    (hmxEq : mx.toNat = nx) (hexEq : (ex_reg.truncate 32).toInt = enx)
    (heyNat : ey_reg.toNat = (y_raw.toNat / 2 ^ 52) % 2048)
    (heyLo : 1 ≤ (y_raw.toNat / 2 ^ 52) % 2048) (heyHi : (y_raw.toNat / 2 ^ 52) % 2048 ≤ 2046) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 6
      [.v128 v0, .int .w64 mx, .int .w64 y_raw, .int .w64 ex_reg, .int .w64 x_raw, .int .w64 ey_reg] := by
  have hy : F64NormRep (v1.truncate 64) (2 ^ 52 + y_raw.toNat % 2 ^ 52) ((y_raw.toNat / 2 ^ 52) % 2048 : Nat) := by
    rw [← hyRaw]; exact f64NormRep_normal y_raw heyLo heyHi
  have hge : (((y_raw.toNat / 2 ^ 52) % 2048 : Nat) : Int) ≤ enx :=
    (f64NormRep_gt_implies_ex_ge_ey hx hy hgt).1
  have heyInt : (ey_reg.truncate 32).toInt = ((y_raw.toNat / 2 ^ 52) % 2048 : Nat) := by
    have h1 := BitVec.toInt_eq_toNat_cond (ey_reg.truncate 32)
    have h2 : (ey_reg.truncate 32).toNat = (y_raw.toNat / 2 ^ 52) % 2048 := by
      rw [BitVec.toNat_setWidth, heyNat]; omega
    split at h1 <;> omega
  unfold fmodWpBlk
  prog_steps_block
  have hslt : (ey_reg.truncate 32).slt (ex_reg.truncate 32) =
      decide ((((y_raw.toNat / 2 ^ 52) % 2048 : Nat) : Int) < enx) := by
    rw [BitVec.slt_eq_decide, heyInt, hexEq]
  rw [hslt]
  by_cases hlt : (((y_raw.toNat / 2 ^ 52) % 2048 : Nat) : Int) < enx
  · simp only [hlt, decide_true, ↓reduceIte]
    exact fmod_blk19 onExit envCtx ab v0 v1 hx hy hgt hge hxInf hxNaN
      mx ex_reg x_raw ey_reg (bvInsertBits 0 52 4503599627370496#64 y_raw)
      hxRaw heyInt (bvInsertBits_0_52_2pow52 y_raw) (by omega) (by omega)
      (by have := hx.1; omega) (by have := hx.2.1; omega) (by rw [hmxEq, hexEq])
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact fmod_blk7 onExit envCtx ab v0 v1 hx hy hgt (by omega) hxInf hxNaN
      mx ex_reg x_raw (bvInsertBits 0 52 4503599627370496#64 y_raw)
      hxRaw hmxEq (bvInsertBits_0_52_2pow52 y_raw) hexEq

/-- Block 16 (`0xcc`): finalize subnormal `y` normalization and dispatch to `blk19` or `blk7`. -/
private theorem fmod_blk16 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    {nx : Nat} {enx : Int}
    (hx : F64NormRep (v0.truncate 64) nx enx)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1))
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (mx y_raw ex_reg x_raw ey_reg : BitVec 64) (ky : Nat)
    (hxRaw : x_raw = v0.truncate 64) (hyRaw : y_raw = v1.truncate 64)
    (hmxEq : mx.toNat = nx) (hexEq : (ex_reg.truncate 32).toInt = enx)
    (hyExp0 : (y_raw.toNat / 2 ^ 52) % 2048 = 0) (hyFracPos : y_raw.toNat % 2 ^ 52 ≠ 0)
    (hkyLe : ky ≤ 51) (heyInt : (ey_reg.truncate 32).toInt = -(ky : Int))
    (hyLo : 2 ^ 51 ≤ (y_raw.toNat % 2 ^ 52) * 2 ^ ky)
    (hyHi : (y_raw.toNat % 2 ^ 52) * 2 ^ ky < 2 ^ 52) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 16
      [.v128 v0, .int .w64 mx, .int .w64 y_raw, .int .w64 ex_reg, .int .w64 x_raw, .int .w64 ey_reg] := by
  have hy : F64NormRep (v1.truncate 64) ((y_raw.toNat % 2 ^ 52) * 2 ^ (ky + 1)) (-(ky : Int)) := by
    rw [← hyRaw]; exact f64NormRep_subnormal y_raw ky hyExp0 hyFracPos hkyLe hyLo hyHi
  have hge : -(ky : Int) ≤ enx := (f64NormRep_gt_implies_ex_ge_ey hx hy hgt).1
  have hsh : (BitVec.zeroExtend 64 (1#32 - ey_reg.truncate 32)).toNat % 64 = ky + 1 :=
    bv32_one_sub_neg_toNat_mod64 (ey_reg.truncate 32) ky hkyLe heyInt
  have hmyNat : (y_raw <<< ((BitVec.zeroExtend 64 (1#32 - ey_reg.truncate 32)).toNat % 64)).toNat =
      (y_raw.toNat % 2 ^ 52) * 2 ^ (ky + 1) := by
    rw [hsh]; exact bv64_shl_subnormal_toNat y_raw ky hyExp0 hkyLe hyHi
  unfold fmodWpBlk
  prog_steps_block
  have hslt : (ey_reg.truncate 32).slt (ex_reg.truncate 32) = decide (-(ky : Int) < enx) := by
    rw [BitVec.slt_eq_decide, heyInt, hexEq]
  rw [hslt]
  by_cases hlt : -(ky : Int) < enx
  · simp only [hlt, decide_true, ↓reduceIte]
    exact fmod_blk19 onExit envCtx ab v0 v1 hx hy hgt hge hxInf hxNaN
      mx ex_reg x_raw ey_reg _ hxRaw heyInt hmyNat (by omega) (by omega)
      (by have := hx.1; omega) (by have := hx.2.1; have := hy.1; omega) (by rw [hmxEq, hexEq])
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    exact fmod_blk7 onExit envCtx ab v0 v1 hx hy hgt (by omega) hxInf hxNaN
      mx ex_reg x_raw _ hxRaw hmxEq hmyNat hexEq

/-- Block 15 (`0xc0`, Loop 2): shift subnormal `y` significand left until bit 63 is set. -/
private theorem fmod_blk15 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    {nx : Nat} {enx : Int}
    (hx : F64NormRep (v0.truncate 64) nx enx)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1))
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (mx y_raw ex_reg x_raw ey_reg s : BitVec 64) (ky : Nat)
    (hxRaw : x_raw = v0.truncate 64) (hyRaw : y_raw = v1.truncate 64)
    (hmxEq : mx.toNat = nx) (hexEq : (ex_reg.truncate 32).toInt = enx)
    (hyExp0 : (y_raw.toNat / 2 ^ 52) % 2048 = 0) (hyFracPos : y_raw.toNat % 2 ^ 52 ≠ 0)
    (hkyLt : ky < 51) (heyInt : (ey_reg.truncate 32).toInt = -(ky : Int))
    (hsNat : s.toNat = (y_raw.toNat % 2 ^ 52) * 2 ^ (12 + ky))
    (hsLt : s.toNat < 2 ^ 63) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 15
      [.v128 v0, .int .w64 mx, .int .w64 y_raw, .int .w64 ex_reg, .int .w64 x_raw, .int .w64 ey_reg, .int .w64 s] := by
  let inv : Nat → List Val → SepProp := fun m args =>
    ⌜∃ (ey' s' : BitVec 64) (k' : Nat),
      args = [.v128 v0, .int .w64 mx, .int .w64 y_raw, .int .w64 ex_reg, .int .w64 x_raw, .int .w64 ey', .int .w64 s'] ∧
      k' < 51 ∧ 51 - k' = m ∧ (ey'.truncate 32).toInt = -(k' : Int) ∧
      s'.toNat = (y_raw.toNat % 2 ^ 52) * 2 ^ (12 + k') ∧ s'.toNat < 2 ^ 63⌝
  have hMain := wpBlockTerm_loop_gen (A := arm64V4Arch) (lm := .erased)
    (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (fn := fmod_l2) (ab := ab)
    (post := fmodPost v0 v1) (tailPost := fmodPost v0 v1) (onExit := fun out _ => onExit out)
    15 inv (by
      intro m args ih
      dsimp only [inv]
      refine pure_elim fun ⟨ey', s', k', hArgs, hk'Lt, hmEq, hey', hs', hs'Lt⟩ => ?_
      subst hArgs
      have hsNext : (s' <<< 1).toNat = (y_raw.toNat % 2 ^ 52) * 2 ^ (12 + (k' + 1)) := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hs', show 12 + (k' + 1) = (12 + k') + 1 by omega,
          Nat.pow_succ 2 (12 + k'), ← Nat.mul_assoc]
        exact Nat.mod_eq_of_lt (by omega)
      have heyNext : ((BitVec.zeroExtend 64 (ey'.truncate 32 - 1#32)).truncate 32).toInt =
          -((k' + 1 : Nat) : Int) := by
        rw [bv32_trunc_zext64, bv32_sub_one_toInt (ey'.truncate 32) (by omega) (by omega), hey']
        omega
      prog_steps_block
      by_cases h0 : (s' <<< 1 &&& 9223372036854775808#64 == 0#64) = true
      · simp only [h0, ↓reduceIte]
        have hsNextLt : (s' <<< 1).toNat < 2 ^ 63 := (bv64_bit63_eq_zero_iff (s' <<< 1)).mp h0
        have hk1Lt : k' + 1 < 51 := by
          apply Classical.byContradiction; intro hge51
          have hk1Eq : k' + 1 = 51 := by omega
          rw [hk1Eq] at hsNext
          have hge63 : 2 ^ 63 ≤ (s' <<< 1).toNat := by
            rw [hsNext]; exact Nat.le_trans (by decide : 2 ^ 63 ≤ 1 * 2 ^ (12 + 51))
              (Nat.mul_le_mul_right _ (by omega))
          omega
        exact Entails.trans (pure_intro ⟨BitVec.zeroExtend 64 (ey'.truncate 32 - 1#32), s' <<< 1, k' + 1,
          rfl, hk1Lt, rfl, heyNext, hsNext, hsNextLt⟩)
          (ih (51 - (k' + 1)) _ (by omega))
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have hsNextGe : 2 ^ 63 ≤ (s' <<< 1).toNat := by
          apply Classical.byContradiction; intro hc
          exact h0 ((bv64_bit63_eq_zero_iff (s' <<< 1)).mpr (by omega))
        have hLo : 2 ^ 51 ≤ (y_raw.toNat % 2 ^ 52) * 2 ^ (k' + 1) := by
          have h1 : 2 ^ 51 * 2 ^ 12 ≤ ((y_raw.toNat % 2 ^ 52) * 2 ^ (k' + 1)) * 2 ^ 12 := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (k' + 1)), ← Nat.pow_add 2 12 (k' + 1), ← hsNext]
            exact hsNextGe
          exact Nat.le_of_mul_le_mul_right h1 (by decide)
        have hHi : (y_raw.toNat % 2 ^ 52) * 2 ^ (k' + 1) < 2 ^ 52 := by
          have h1 : ((y_raw.toNat % 2 ^ 52) * 2 ^ (k' + 1)) * 2 ^ 12 < 2 ^ 52 * 2 ^ 12 := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (k' + 1)), ← Nat.pow_add 2 12 (k' + 1), ← hsNext]
            exact (s' <<< 1).isLt
          exact Nat.lt_of_mul_lt_mul_right h1
        exact fmod_blk16 onExit envCtx ab v0 v1 hx hgt hxInf hxNaN mx y_raw ex_reg x_raw
          (BitVec.zeroExtend 64 (ey'.truncate 32 - 1#32)) (k' + 1) hxRaw hyRaw hmxEq hexEq
          hyExp0 hyFracPos (by omega) heyNext hLo hHi)
  exact Entails.trans (pure_intro ⟨ey_reg, s, ky, rfl, hkyLt, rfl, heyInt, hsNat, hsLt⟩)
    (hMain (51 - ky) [.v128 v0, .int .w64 mx, .int .w64 y_raw, .int .w64 ex_reg, .int .w64 x_raw, .int .w64 ey_reg, .int .w64 s])

/-- Block 14 (`0xb4`): enter subnormal `y` normalization. -/
private theorem fmod_blk14 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    {nx : Nat} {enx : Int}
    (hx : F64NormRep (v0.truncate 64) nx enx)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1))
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (mx y_raw ex_reg x_raw : BitVec 64)
    (hxRaw : x_raw = v0.truncate 64) (hyRaw : y_raw = v1.truncate 64)
    (hmxEq : mx.toNat = nx) (hexEq : (ex_reg.truncate 32).toInt = enx)
    (hyExp0 : (y_raw.toNat / 2 ^ 52) % 2048 = 0) (hyFracPos : y_raw.toNat % 2 ^ 52 ≠ 0) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 14
      [.v128 v0, .int .w64 mx, .int .w64 y_raw, .int .w64 ex_reg, .int .w64 x_raw] := by
  unfold fmodWpBlk
  prog_steps_block
  have hs12 : (y_raw <<< 12).toNat = (y_raw.toNat % 2 ^ 52) * 2 ^ 12 := bv64_shl12_toNat y_raw
  have hfLt : y_raw.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  by_cases hnz : (y_raw <<< 12 &&& 9223372036854775808#64 != 0#64) = true
  · simp only [hnz, ↓reduceIte]
    have hGe : 2 ^ 63 ≤ (y_raw <<< 12).toNat := (bv64_bit63_ne_zero_iff (y_raw <<< 12)).mp hnz
    exact fmod_blk16 onExit envCtx ab v0 v1 hx hgt hxInf hxNaN mx y_raw ex_reg x_raw 0#64 0
      hxRaw hyRaw hmxEq hexEq hyExp0 hyFracPos (by omega) (by decide) (by omega) (by omega)
  · simp only [hnz]
    have hLt : (y_raw <<< 12).toNat < 2 ^ 63 := by
      apply Classical.byContradiction; intro hc
      exact hnz ((bv64_bit63_ne_zero_iff (y_raw <<< 12)).mpr (by omega))
    exact fmod_blk15 onExit envCtx ab v0 v1 hx hgt hxInf hxNaN mx y_raw ex_reg x_raw 0#64 (y_raw <<< 12) 0
      hxRaw hyRaw hmxEq hexEq hyExp0 hyFracPos (by omega) (by decide) hs12 hLt

/-- Block 5 (`0x40`): normalize normal `x`, then dispatch on `y` normal (`blk6`) vs subnormal (`blk14`). -/
private theorem fmod_blk5 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1))
    (hynz : f64IsZero (v1.truncate 64) = false) (_hyNaN : f64IsNaN (v1.truncate 64) = false)
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (y_raw ex_reg x_raw ey_reg : BitVec 64)
    (hxRaw : x_raw = v0.truncate 64) (hyRaw : y_raw = v1.truncate 64)
    (hexNat : ex_reg.toNat = (x_raw.toNat / 2 ^ 52) % 2048)
    (hexLo : 1 ≤ (x_raw.toNat / 2 ^ 52) % 2048) (hexHi : (x_raw.toNat / 2 ^ 52) % 2048 ≤ 2046)
    (heyNat : ey_reg.toNat = (y_raw.toNat / 2 ^ 52) % 2048) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 5
      [.v128 v0, .int .w64 y_raw, .int .w64 ex_reg, .int .w64 x_raw, .int .w64 ey_reg] := by
  have hx : F64NormRep (v0.truncate 64) (2 ^ 52 + x_raw.toNat % 2 ^ 52) ((x_raw.toNat / 2 ^ 52) % 2048 : Nat) := by
    rw [← hxRaw]; exact f64NormRep_normal x_raw hexLo hexHi
  have hexInt : (ex_reg.truncate 32).toInt = ((x_raw.toNat / 2 ^ 52) % 2048 : Nat) := by
    have h1 := BitVec.toInt_eq_toNat_cond (ex_reg.truncate 32)
    have h2 : (ex_reg.truncate 32).toNat = (x_raw.toNat / 2 ^ 52) % 2048 := by
      rw [BitVec.toNat_setWidth, hexNat]; omega
    split at h1 <;> omega
  have hAbsGt : y_raw.toNat % 2 ^ 63 < x_raw.toNat % 2 ^ 63 := by
    rw [BitVec.lt_def, bv64_shl1_toNat, bv64_shl1_toNat, ← hxRaw, ← hyRaw] at hgt; omega
  have hly := y_raw.isLt; have hlx := x_raw.isLt
  have heyLe2046 : (y_raw.toNat / 2 ^ 52) % 2048 ≤ 2046 := by omega
  unfold fmodWpBlk
  prog_steps_block
  by_cases hy0 : (ey_reg.truncate 32 == 0#32) = true
  · simp only [hy0, ↓reduceIte]
    have hyExp0 : (y_raw.toNat / 2 ^ 52) % 2048 = 0 := by
      rw [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_setWidth, heyNat] at hy0
      simp only [BitVec.toNat_ofNat] at hy0; omega
    have hyFracPos : y_raw.toNat % 2 ^ 52 ≠ 0 := by
      intro hf0
      have hz : f64IsZero (v1.truncate 64) = true := by
        rw [f64IsZero_iff, ← hyRaw]; omega
      rw [hynz] at hz; exact Bool.noConfusion hz
    exact fmod_blk14 onExit envCtx ab v0 v1 hx hgt hxInf hxNaN
      (bvInsertBits 0 52 4503599627370496#64 x_raw) y_raw ex_reg x_raw
      hxRaw hyRaw (bvInsertBits_0_52_2pow52 x_raw) hexInt hyExp0 hyFracPos
  · simp only [hy0]
    have heyLo : 1 ≤ (y_raw.toNat / 2 ^ 52) % 2048 := by
      have hne : ey_reg.truncate 32 ≠ 0#32 := fun hc => hy0 (beq_iff_eq.mpr hc)
      rw [ne_eq, BitVec.toNat_eq, BitVec.toNat_setWidth, heyNat] at hne
      simp only [BitVec.toNat_ofNat] at hne; omega
    exact fmod_blk6 onExit envCtx ab v0 v1 hx hgt hxInf hxNaN
      (bvInsertBits 0 52 4503599627370496#64 x_raw) y_raw ex_reg x_raw ey_reg
      hxRaw hyRaw (bvInsertBits_0_52_2pow52 x_raw) hexInt heyNat heyLo heyLe2046

/-- Block 13 (`0xa4`): finalize subnormal `x` normalization, then dispatch to `blk6` or `blk14`. -/
private theorem fmod_blk13 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1))
    (hynz : f64IsZero (v1.truncate 64) = false)
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (y_raw ex_reg x_raw ey_reg : BitVec 64) (kx : Nat)
    (hxRaw : x_raw = v0.truncate 64) (hyRaw : y_raw = v1.truncate 64)
    (hxExp0 : (x_raw.toNat / 2 ^ 52) % 2048 = 0) (hxFracPos : x_raw.toNat % 2 ^ 52 ≠ 0)
    (hkxLe : kx ≤ 51) (hexInt : (ex_reg.truncate 32).toInt = -(kx : Int))
    (hxLo : 2 ^ 51 ≤ (x_raw.toNat % 2 ^ 52) * 2 ^ kx)
    (hxHi : (x_raw.toNat % 2 ^ 52) * 2 ^ kx < 2 ^ 52)
    (heyNat : ey_reg.toNat = (y_raw.toNat / 2 ^ 52) % 2048) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 13
      [.v128 v0, .int .w64 y_raw, .int .w64 ex_reg, .int .w64 x_raw, .int .w64 ey_reg] := by
  have hx : F64NormRep (v0.truncate 64) ((x_raw.toNat % 2 ^ 52) * 2 ^ (kx + 1)) (-(kx : Int)) := by
    rw [← hxRaw]; exact f64NormRep_subnormal x_raw kx hxExp0 hxFracPos hkxLe hxLo hxHi
  have hAbsGt : y_raw.toNat % 2 ^ 63 < x_raw.toNat % 2 ^ 63 := by
    rw [BitVec.lt_def, bv64_shl1_toNat, bv64_shl1_toNat, ← hxRaw, ← hyRaw] at hgt; omega
  have hlx := x_raw.isLt; have hly := y_raw.isLt
  have hyExp0 : (y_raw.toNat / 2 ^ 52) % 2048 = 0 := by omega
  have hyFracPos : y_raw.toNat % 2 ^ 52 ≠ 0 := by
    intro hf0
    have hz : f64IsZero (v1.truncate 64) = true := by
      rw [f64IsZero_iff, ← hyRaw]; omega
    rw [hynz] at hz; exact Bool.noConfusion hz
  have hey0 : (ey_reg.truncate 32 != 0#32) = false := by
    have heq : ey_reg.truncate 32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, heyNat, hyExp0]; rfl
    rw [heq]; rfl
  have hsh : (BitVec.zeroExtend 64 (1#32 - ex_reg.truncate 32)).toNat % 64 = kx + 1 :=
    bv32_one_sub_neg_toNat_mod64 (ex_reg.truncate 32) kx hkxLe hexInt
  have hmxNat : (x_raw <<< ((BitVec.zeroExtend 64 (1#32 - ex_reg.truncate 32)).toNat % 64)).toNat =
      (x_raw.toNat % 2 ^ 52) * 2 ^ (kx + 1) := by
    rw [hsh]; exact bv64_shl_subnormal_toNat x_raw kx hxExp0 hkxLe hxHi
  unfold fmodWpBlk
  prog_steps_block
  simp only [hey0, Bool.false_eq_true, ↓reduceIte]
  exact fmod_blk14 onExit envCtx ab v0 v1 hx hgt hxInf hxNaN _ y_raw ex_reg x_raw
    hxRaw hyRaw hmxNat hexInt hyExp0 hyFracPos

/-- Block 12 (`0x98`, Loop 1): shift subnormal `x` significand left until bit 63 is set. -/
private theorem fmod_blk12 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1))
    (hynz : f64IsZero (v1.truncate 64) = false)
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (s y_raw ex_reg x_raw ey_reg : BitVec 64) (kx : Nat)
    (hxRaw : x_raw = v0.truncate 64) (hyRaw : y_raw = v1.truncate 64)
    (hxExp0 : (x_raw.toNat / 2 ^ 52) % 2048 = 0) (hxFracPos : x_raw.toNat % 2 ^ 52 ≠ 0)
    (hkxLt : kx < 51) (hexInt : (ex_reg.truncate 32).toInt = -(kx : Int))
    (hsNat : s.toNat = (x_raw.toNat % 2 ^ 52) * 2 ^ (12 + kx)) (hsLt : s.toNat < 2 ^ 63)
    (heyNat : ey_reg.toNat = (y_raw.toNat / 2 ^ 52) % 2048) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 12
      [.v128 v0, .int .w64 s, .int .w64 y_raw, .int .w64 ex_reg, .int .w64 x_raw, .int .w64 ey_reg] := by
  let inv : Nat → List Val → SepProp := fun m args =>
    ⌜∃ (s' ex' : BitVec 64) (k' : Nat),
      args = [.v128 v0, .int .w64 s', .int .w64 y_raw, .int .w64 ex', .int .w64 x_raw, .int .w64 ey_reg] ∧
      k' < 51 ∧ 51 - k' = m ∧ (ex'.truncate 32).toInt = -(k' : Int) ∧
      s'.toNat = (x_raw.toNat % 2 ^ 52) * 2 ^ (12 + k') ∧ s'.toNat < 2 ^ 63⌝
  have hMain := wpBlockTerm_loop_gen (A := arm64V4Arch) (lm := .erased)
    (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (fn := fmod_l2) (ab := ab)
    (post := fmodPost v0 v1) (tailPost := fmodPost v0 v1) (onExit := fun out _ => onExit out)
    12 inv (by
      intro m args ih
      dsimp only [inv]
      refine pure_elim fun ⟨s', ex', k', hArgs, hk'Lt, hmEq, hex', hs', hs'Lt⟩ => ?_
      subst hArgs
      have hsNext : (s' <<< 1).toNat = (x_raw.toNat % 2 ^ 52) * 2 ^ (12 + (k' + 1)) := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hs', show 12 + (k' + 1) = (12 + k') + 1 by omega,
          Nat.pow_succ 2 (12 + k'), ← Nat.mul_assoc]
        exact Nat.mod_eq_of_lt (by omega)
      have hexNext : ((BitVec.zeroExtend 64 (ex'.truncate 32 - 1#32)).truncate 32).toInt =
          -((k' + 1 : Nat) : Int) := by
        rw [bv32_trunc_zext64, bv32_sub_one_toInt (ex'.truncate 32) (by omega) (by omega), hex']
        omega
      prog_steps_block
      by_cases h0 : (s' <<< 1 &&& 9223372036854775808#64 == 0#64) = true
      · simp only [h0, ↓reduceIte]
        have hsNextLt : (s' <<< 1).toNat < 2 ^ 63 := (bv64_bit63_eq_zero_iff (s' <<< 1)).mp h0
        have hk1Lt : k' + 1 < 51 := by
          apply Classical.byContradiction; intro hge51
          have hk1Eq : k' + 1 = 51 := by omega
          rw [hk1Eq] at hsNext
          have hge63 : 2 ^ 63 ≤ (s' <<< 1).toNat := by
            rw [hsNext]; exact Nat.le_trans (by decide : 2 ^ 63 ≤ 1 * 2 ^ (12 + 51))
              (Nat.mul_le_mul_right _ (by omega))
          omega
        exact Entails.trans (pure_intro ⟨s' <<< 1, BitVec.zeroExtend 64 (ex'.truncate 32 - 1#32), k' + 1,
          rfl, hk1Lt, rfl, hexNext, hsNext, hsNextLt⟩)
          (ih (51 - (k' + 1)) _ (by omega))
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have hsNextGe : 2 ^ 63 ≤ (s' <<< 1).toNat := by
          apply Classical.byContradiction; intro hc
          exact h0 ((bv64_bit63_eq_zero_iff (s' <<< 1)).mpr (by omega))
        have hLo : 2 ^ 51 ≤ (x_raw.toNat % 2 ^ 52) * 2 ^ (k' + 1) := by
          have h1 : 2 ^ 51 * 2 ^ 12 ≤ ((x_raw.toNat % 2 ^ 52) * 2 ^ (k' + 1)) * 2 ^ 12 := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (k' + 1)), ← Nat.pow_add 2 12 (k' + 1), ← hsNext]
            exact hsNextGe
          exact Nat.le_of_mul_le_mul_right h1 (by decide)
        have hHi : (x_raw.toNat % 2 ^ 52) * 2 ^ (k' + 1) < 2 ^ 52 := by
          have h1 : ((x_raw.toNat % 2 ^ 52) * 2 ^ (k' + 1)) * 2 ^ 12 < 2 ^ 52 * 2 ^ 12 := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (k' + 1)), ← Nat.pow_add 2 12 (k' + 1), ← hsNext]
            exact (s' <<< 1).isLt
          exact Nat.lt_of_mul_lt_mul_right h1
        exact fmod_blk13 onExit envCtx ab v0 v1 hgt hynz hxInf hxNaN y_raw
          (BitVec.zeroExtend 64 (ex'.truncate 32 - 1#32)) x_raw ey_reg (k' + 1)
          hxRaw hyRaw hxExp0 hxFracPos (by omega) hexNext hLo hHi heyNat)
  exact Entails.trans (pure_intro ⟨s, ex_reg, kx, rfl, hkxLt, rfl, hexInt, hsNat, hsLt⟩)
    (hMain (51 - kx) [.v128 v0, .int .w64 s, .int .w64 y_raw, .int .w64 ex_reg, .int .w64 x_raw, .int .w64 ey_reg])

/-- Block 11 (`0x8c`): enter subnormal `x` normalization. -/
private theorem fmod_blk11 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1))
    (hynz : f64IsZero (v1.truncate 64) = false)
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (y_raw x_raw ey_reg : BitVec 64)
    (hxRaw : x_raw = v0.truncate 64) (hyRaw : y_raw = v1.truncate 64)
    (hxExp0 : (x_raw.toNat / 2 ^ 52) % 2048 = 0) (hxFracPos : x_raw.toNat % 2 ^ 52 ≠ 0)
    (heyNat : ey_reg.toNat = (y_raw.toNat / 2 ^ 52) % 2048) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 11
      [.v128 v0, .int .w64 y_raw, .int .w64 x_raw, .int .w64 ey_reg] := by
  unfold fmodWpBlk
  prog_steps_block
  have hs12 : (x_raw <<< 12).toNat = (x_raw.toNat % 2 ^ 52) * 2 ^ 12 := bv64_shl12_toNat x_raw
  have hfLt : x_raw.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  by_cases hnz : (x_raw <<< 12 &&& 9223372036854775808#64 != 0#64) = true
  · simp only [hnz, ↓reduceIte]
    have hGe : 2 ^ 63 ≤ (x_raw <<< 12).toNat := (bv64_bit63_ne_zero_iff (x_raw <<< 12)).mp hnz
    exact fmod_blk13 onExit envCtx ab v0 v1 hgt hynz hxInf hxNaN y_raw 0#64 x_raw ey_reg 0
      hxRaw hyRaw hxExp0 hxFracPos (by omega) (by decide) (by omega) (by omega) heyNat
  · simp only [hnz]
    have hLt : (x_raw <<< 12).toNat < 2 ^ 63 := by
      apply Classical.byContradiction; intro hc
      exact hnz ((bv64_bit63_ne_zero_iff (x_raw <<< 12)).mpr (by omega))
    exact fmod_blk12 onExit envCtx ab v0 v1 hgt hynz hxInf hxNaN (x_raw <<< 12) y_raw 0#64 x_raw ey_reg 0
      hxRaw hyRaw hxExp0 hxFracPos (by omega) (by decide) hs12 hLt heyNat

/-- Block 4 (`0x38`): extract `ey`, then dispatch on `x` subnormal (`blk11`) vs normal (`blk5`). -/
private theorem fmod_blk4 (onExit : ProcessOutcome → Prop) (envCtx : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 128)
    (hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1))
    (hynz : f64IsZero (v1.truncate 64) = false) (hyNaN : f64IsNaN (v1.truncate 64) = false)
    (hxInf : f64IsInf (v0.truncate 64) = false) (hxNaN : f64IsNaN (v0.truncate 64) = false)
    (y_raw ex_reg x_raw : BitVec 64)
    (hxRaw : x_raw = v0.truncate 64) (hyRaw : y_raw = v1.truncate 64)
    (hexNat : ex_reg.toNat = (x_raw.toNat / 2 ^ 52) % 2048) :
    emp ⊢ fmodWpBlk onExit envCtx ab v0 v1 4
      [.v128 v0, .int .w64 y_raw, .int .w64 ex_reg, .int .w64 x_raw] := by
  have heyNat : (y_raw >>> 52 &&& 2047#64).toNat = (y_raw.toNat / 2 ^ 52) % 2048 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h2047 : (2047#64).toNat = 2 ^ 11 - 1 := by decide
    rw [h2047, Nat.and_two_pow_sub_one_eq_mod]
  have hexLe2046 : (x_raw.toNat / 2 ^ 52) % 2048 ≤ 2046 := by
    have hne : (x_raw.toNat / 2 ^ 52) % 2048 ≠ 2047 := by
      intro h2047
      rcases (f64_exp_eq_2047_iff x_raw).mp h2047 with hi | hn
      · rw [hxRaw, hxInf] at hi; exact Bool.noConfusion hi
      · rw [hxRaw, hxNaN] at hn; exact Bool.noConfusion hn
    have hlt2048 : (x_raw.toNat / 2 ^ 52) % 2048 < 2048 := Nat.mod_lt _ (by decide)
    omega
  unfold fmodWpBlk
  prog_steps_block
  by_cases hx0 : (ex_reg.truncate 32 == 0#32) = true
  · simp only [hx0, ↓reduceIte]
    have hxExp0 : (x_raw.toNat / 2 ^ 52) % 2048 = 0 := by
      rw [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_setWidth, hexNat] at hx0
      simp only [BitVec.toNat_ofNat] at hx0; omega
    have hxFracPos : x_raw.toNat % 2 ^ 52 ≠ 0 := by
      intro hf0
      have hAbsGt : y_raw.toNat % 2 ^ 63 < x_raw.toNat % 2 ^ 63 := by
        rw [BitVec.lt_def, bv64_shl1_toNat, bv64_shl1_toNat, ← hxRaw, ← hyRaw] at hgt; omega
      have hlx := x_raw.isLt; omega
    exact fmod_blk11 onExit envCtx ab v0 v1 hgt hynz hxInf hxNaN y_raw x_raw _ hxRaw hyRaw
      hxExp0 hxFracPos heyNat
  · simp only [hx0]
    have hexLo : 1 ≤ (x_raw.toNat / 2 ^ 52) % 2048 := by
      have hne : ex_reg.truncate 32 ≠ 0#32 := fun hc => hx0 (beq_iff_eq.mpr hc)
      rw [ne_eq, BitVec.toNat_eq, BitVec.toNat_setWidth, hexNat] at hne
      simp only [BitVec.toNat_ofNat] at hne; omega
    exact fmod_blk5 onExit envCtx ab v0 v1 hgt hynz hyNaN hxInf hxNaN y_raw ex_reg x_raw _
      hxRaw hyRaw hexNat hexLo hexLe2046 heyNat

private theorem fmod_wpFn
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    (fmodV4Spec.pre args ∗ allocaRes fmod_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fmod_l2 ab
        (fun rets => |==> (allocaRes fmod_l2.allocas ab ∗ fmodV4Spec.post args rets))
        (fun rets => |==> (allocaRes fmod_l2.allocas ab ∗ fmodV4Spec.post args rets))
        (fun out _ => onExit out) args := by
  have hAlloc : fmod_l2.allocas = [] := by decide
  rw [hAlloc, allocaRes_nil]
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
  · simp only [fmodV4Spec]; exact Entails.trans (by sep_perm) (pure_elim False.elim)
  · cases a0 <;> (simp only [fmodV4Spec]; exact Entails.trans (by sep_perm) (pure_elim False.elim))
  · cases a0 <;> try (simp only [fmodV4Spec]; exact Entails.trans (by sep_perm) (pure_elim False.elim))
    cases a1 <;> try (simp only [fmodV4Spec]; exact Entails.trans (by sep_perm) (pure_elim False.elim))
    rename_i v0 v1
    simp only [fmodV4Spec]
    refine Entails.trans (by sep_perm) ?_
    change emp ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fmod_l2 ab
      (fmodPost v0 v1) (fmodPost v0 v1) (fun out _ => onExit out) [.v128 v0, .v128 v1]
    prog_enter
    prog_steps_block
    by_cases hy0 : (v1.truncate 64 <<< 1 == 0#64) = true
    · simp only [hy0, ↓reduceIte]
      exact fmod_blk9 onExit envCtx ab v0 v1
        (Or.inl ((f64IsZero_iff_shl1 (v1.truncate 64)).mpr (beq_iff_eq.mp hy0)))
    · simp only [hy0, Bool.false_eq_true, ↓reduceIte]
      have hynz : f64IsZero (v1.truncate 64) = false := by
        cases h : f64IsZero (v1.truncate 64)
        · rfl
        · exact absurd (beq_iff_eq.mpr ((f64IsZero_iff_shl1 _).mp h)) hy0
      prog_steps_block
      by_cases hyNaN : (Arm64.evalFpCmp64 false (v1.truncate 64) (v1.truncate 64)).v = true
      · simp only [hyNaN, ↓reduceIte]
        rw [evalFpCmp64_self_v] at hyNaN
        exact fmod_blk9 onExit envCtx ab v0 v1 (Or.inr (Or.inl hyNaN))
      · simp only [hyNaN, Bool.false_eq_true, ↓reduceIte]
        have hyNotNaN : f64IsNaN (v1.truncate 64) = false := by
          rw [evalFpCmp64_self_v] at hyNaN
          cases h : f64IsNaN (v1.truncate 64) <;> simp_all
        prog_steps_block
        have hexNat : ((v0.truncate 64 >>> 52) &&& 2047#64).toNat =
            ((v0.truncate 64).toNat / 2 ^ 52) % 2048 := by
          rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          have h2047 : (2047#64).toNat = 2 ^ 11 - 1 := by decide
          rw [h2047, Nat.and_two_pow_sub_one_eq_mod]
        by_cases hxSp : (BitVec.truncate 32 ((v0.truncate 64 >>> 52) &&& 2047#64) == 2047#32) = true
        · simp only [hxSp, ↓reduceIte]
          have h2047 : ((v0.truncate 64).toNat / 2 ^ 52) % 2048 = 2047 := by
            rw [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_setWidth, hexNat] at hxSp
            simp only [BitVec.toNat_ofNat] at hxSp; omega
          rcases (f64_exp_eq_2047_iff (v0.truncate 64)).mp h2047 with hi | hn
          · exact fmod_blk9 onExit envCtx ab v0 v1 (Or.inr (Or.inr (Or.inl hi)))
          · exact fmod_blk9 onExit envCtx ab v0 v1 (Or.inr (Or.inr (Or.inr hn)))
        · simp only [hxSp, Bool.false_eq_true, ↓reduceIte]
          have hxNot2047 : ((v0.truncate 64).toNat / 2 ^ 52) % 2048 ≠ 2047 := by
            intro h2047
            have heq : BitVec.truncate 32 ((v0.truncate 64 >>> 52) &&& 2047#64) = 2047#32 := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hexNat, h2047]; rfl
            exact hxSp (beq_iff_eq.mpr heq)
          have hxInf : f64IsInf (v0.truncate 64) = false := by
            cases h : f64IsInf (v0.truncate 64)
            · rfl
            · exact absurd ((f64_exp_eq_2047_iff _).mpr (Or.inl h)) hxNot2047
          have hxNaN : f64IsNaN (v0.truncate 64) = false := by
            cases h : f64IsNaN (v0.truncate 64)
            · rfl
            · exact absurd ((f64_exp_eq_2047_iff _).mpr (Or.inr h)) hxNot2047
          prog_steps_block
          by_cases hle : ((v0.truncate 64 <<< 1).ule (v1.truncate 64 <<< 1)) = true
          · simp only [hle, ↓reduceIte]
            have hle' : (v0.truncate 64 <<< 1) ≤ (v1.truncate 64 <<< 1) := by
              rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hle; exact hle
            exact fmod_blk10 onExit envCtx ab v0 v1 _ rfl hynz hyNotNaN hxInf hxNaN hle'
          · simp only [hle, Bool.false_eq_true, ↓reduceIte]
            have hgt : (v1.truncate 64 <<< 1) < (v0.truncate 64 <<< 1) := by
              rw [BitVec.ule_eq_decide, decide_eq_true_eq] at hle
              rw [BitVec.lt_def]; omega
            exact fmod_blk4 onExit envCtx ab v0 v1 hgt hynz hyNotNaN hxInf hxNaN
              (v1.truncate 64) ((v0.truncate 64 >>> 52) &&& 2047#64) (v0.truncate 64)
              rfl rfl hexNat
  · cases a0 <;> (simp only [fmodV4Spec]; exact Entails.trans (by sep_perm) (pure_elim False.elim))

public theorem fmod_codeAtom_ok
    (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom fmodCanonAtom atom = true) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) fmodSpec := by
  let pl' : LinkPlacement := constAtomAddrPlacement atom.id pl
  have hLoaded : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded fmodCanonAtom pl' :=
    codeAtomLoaded_of_matchesNoRelocAtom (by decide) (by decide) hMatch
  have hVen : CodeAtomLoaded atom pl ⊢ AtomVeneersLoaded fmodCanonAtom pl' :=
    Entails.trans (by sep_perm)
      (atomVeneersLoaded_of_relocs (fun r hr => by
        have hnil : fmodCanonAtom.relocs = [] := by decide
        rw [hnil] at hr; exact nomatch hr))
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) fmod_ccTable
  have hLower :=
    fmod_lowerSound onExit pl' (CodeAtomLoaded atom pl) envCtx hLoaded hVen
  have hEntry : pl'.atomAddr fmodCanonAtom.id = pl.atomAddr atom.id := rfl
  rw [hEntry] at hLower
  exact abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
    (v4Spec := fmodV4Spec)
    (by decide)
    (fun rb => by
      simp only [fmodSpec, fmodV4Spec, readCallConvArgs, fmod_cc, Arm64Loc.readMachineRegs, List.map]
      exact Entails.refl _)
    (fun rb rb' => by
      simp only [fmodSpec, fmodV4Spec, readCallConvArgs, readCallConvRets, fmod_cc,
        Arm64Loc.readMachineRegs, List.map]
      exact Entails.refl _)
    hLower
    (fmod_wpFn onExit envCtx)

private theorem matchesNoRelocAtom_fmodAtomOf (id : AtomId) :
    matchesNoRelocAtom fmodCanonAtom (fmodAtomOf id) = true := by
  dsimp only [matchesNoRelocAtom, fmodAtomOf]
  simp only [beq_self_eq_true, Bool.true_and]
  decide

public theorem fmod_atom_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (fmodAtomOf id) pl) fmodSpec :=
  fmod_codeAtom_ok onExit (fmodAtomOf id) pl (matchesNoRelocAtom_fmodAtomOf id)

public theorem fmod_codeAtom_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom}
    (hsym : pl.symAddr "fmod" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom fmodCanonAtom atom = true) :
    AbiCallOk onExit (pl.symAddr "fmod") ctx fmodSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (fmod_codeAtom_ok onExit atom pl hMatch)

public theorem fmod_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {id : AtomId}
    (hsym : pl.symAddr "fmod" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (fmodAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "fmod") ctx fmodSpec :=
  fmod_codeAtom_sym_ok hsym hcode (matchesNoRelocAtom_fmodAtomOf id)

end VerifiedLibraries.Musl.Math
