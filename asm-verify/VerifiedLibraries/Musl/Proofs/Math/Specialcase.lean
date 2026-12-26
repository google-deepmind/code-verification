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
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

import ProofLib.Arm64.V5
import VerifiedLibraries.Musl.Generated.MathSpecialcaseV4
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Tactics

/-!
# Verified Musl `pow` `specialcase` Helper (`VerifiedLibraries.Musl.Proofs.Math.Specialcase`)

ProofLib V5 (`MidProg`) machine-code verification of stock Zig 0.17.1 / musl 1.2.5 `specialcase`
(`specialcaseCanonAtom`, `54` instructions, `1` relocation `.call26 .sym "fabs"`), together with
reusable exact-value IEEE-754 `binary64` (`f64Val`) arithmetic bounds shared with `Pow.lean`.

Parametric over any caller-provided `fabs` contract (`specialcaseFabsSpec fabsStack`) with zero
dependency on `Math/Basic.lean`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 3500

namespace VerifiedLibraries.Musl.Math

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.MathSpecialcaseV4

public section

/-! ## 1. Public `specialcase` Specifications -/

/-- Rescaled IEEE-754 `binary64` bit pattern formed inside `specialcase` from `(sbits, ki)`. -/
@[expose] def specialcaseScaleBits (sbits ki : BitVec 64) : BitVec 64 :=
  if ki.getLsbD 31 then sbits + 0x3fe0_0000_0000_0000#64
  else sbits + 0xc0f0_0000_0000_0000#64

/-- Precondition on `(sbits, ki, tmp)` for `specialcase`: the rescaled base
    `scale = specialcaseScaleBits sbits ki` is a finite normal `binary64` below `2^1022`, and
    `|tmp| < 0.25`. -/
@[expose] def SpecialcasePre (sbits ki tmp : BitVec 64) : Prop :=
  let scale := specialcaseScaleBits sbits ki
  0x0010_0000_0000_0000#64 ≤ f64Abs scale ∧
  f64Abs scale < 0x7fd0_0000_0000_0000#64 ∧
  f64Abs tmp < 0x3fd0_0000_0000_0000#64

/-- Minimal caller-provided `fabs(double)` contract required by `specialcase`. -/
@[expose] def specialcaseFabsSpec (fabsStack : Nat) : AbiSpec where
  stackNeed := fabsStack
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0.truncate 64 = f64Abs (rb.simd.v0.truncate 64)⌝

/-- ABI contract for musl `specialcase(x0 = sbits, x1 = ki, d0 = tmp)`: on any valid
    `SpecialcasePre` input, returns a non-NaN `binary64` with exact sign
    `f64Sign (specialcaseScaleBits sbits ki)`. -/
@[expose] def specialcaseSpec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre rb := ⌜SpecialcasePre rb.x0 rb.x1 (rb.simd.v0.truncate 64)⌝
  post rb rb' :=
    ⌜f64IsNaN (rb'.simd.v0.truncate 64) = false ∧
     f64Sign (rb'.simd.v0.truncate 64) = f64Sign (specialcaseScaleBits rb.x0 rb.x1)⌝

/-! ## 2. Exact-Value IEEE-754 `binary64` Toolkit (`f64Val`) -/

/-- Exact signed integer value of a finite IEEE-754 `binary64` in units of `2^(-1074)`
    (`0` for non-finite inputs). -/
@[expose] def f64Val (x : BitVec 64) : Int :=
  match AsmCore.fpFormat64.unpackFp x with
  | .finite s sig exp2 =>
      let mag : Int := Int.ofNat (sig * 2 ^ (exp2 + 1074).toNat)
      if s then -mag else mag
  | _ => 0

/-- True iff `x` is a finite `binary64` (`|x| < +∞`, neither `NaN` nor `±∞`). -/
@[expose] def f64IsFinite (x : BitVec 64) : Prop :=
  f64Abs x < f64PosInf

end

/-! ### Bit-Level & Unpacking Helpers -/

private theorem bv64_abs_toNat (x : BitVec 64) : (f64Abs x).toNat = x.toNat % 2 ^ 63 := by
  unfold f64Abs; rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 63

private theorem nat_mod_63_decomp (n : Nat) :
    n % 2 ^ 63 = (n / 2 ^ 52 % 2 ^ 11) * 2 ^ 52 + n % 2 ^ 52 := by
  have h1 := Nat.div_add_mod n (2 ^ 52)
  have h2 := Nat.div_add_mod (n / 2 ^ 52) (2 ^ 11)
  have h3 := Nat.div_add_mod n (2 ^ 63)
  have h4 : (n / 2 ^ 52) / 2 ^ 11 = n / 2 ^ 63 := by rw [Nat.div_div_eq_div_mul]
  omega

private theorem prod_fst_ite {α β : Type} (c : Prop) [Decidable c] (a b : α × β) :
    (if c then a else b).1 = if c then a.1 else b.1 := by
  split <;> rfl

private theorem f64Sign_eq_div (x : BitVec 64) :
    f64Sign x = (x.toNat / 2 ^ 63 % 2 != 0) := by
  have hlt := x.isLt
  unfold f64Sign
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
    Nat.testBit_eq_decide_div_mod_eq]
  have hMod : x.toNat / 2 ^ 63 % 2 = 0 ∨ x.toNat / 2 ^ 63 % 2 = 1 := by omega
  rcases hMod with h | h <;> simp [h]

private theorem f64IsFinite_iff_exp (x : BitVec 64) :
    f64IsFinite x ↔ (x.toNat / 2 ^ 52) % 2 ^ 11 < 2047 := by
  unfold f64IsFinite f64PosInf
  rw [BitVec.lt_def, bv64_abs_toNat]
  have hlt := x.isLt
  have hpos : (0x7ff0_0000_0000_0000#64).toNat = 2047 * 2 ^ 52 := by decide
  rw [hpos]; omega

private theorem nat_or_two_pow_mul_add (k a b : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  have hc : a * 2 ^ k + b = 2 ^ k * a + b := by rw [Nat.mul_comm]
  rw [hc, Nat.testBit_two_pow_mul_add a hb i]
  have h0 : a * 2 ^ k = 2 ^ k * a + 0 := by rw [Nat.mul_comm, Nat.add_zero]
  by_cases hi : i < k
  · have hA : (a * 2 ^ k).testBit i = false := by
      rw [h0, Nat.testBit_two_pow_mul_add a (Nat.pow_pos (by omega)) i]; simp [hi]
    simp [hi, hA]
  · have hB : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    have hA : (a * 2 ^ k).testBit i = a.testBit (i - k) := by
      rw [h0, Nat.testBit_two_pow_mul_add a (Nat.pow_pos (by omega)) i]; simp [hi]
    simp [hi, hA, hB]

private theorem unpackFp64_parts (x : BitVec 64) :
    AsmCore.fpFormat64.unpackFp x =
      let raw := x.toNat
      let sign := ((raw / 2 ^ 63) % 2) != 0
      let exp := (raw / 2 ^ 52) % 2 ^ 11
      let frac := raw % 2 ^ 52
      if exp == 2047 then
        if frac == 0 then .inf sign
        else .nan (((frac / 2 ^ 51) % 2) == 0)
      else if exp == 0 && frac == 0 then
        .zero sign
      else if exp == 0 then
        .finite sign frac (-1074)
      else
        .finite sign (2 ^ 52 + frac) (Int.ofNat exp - 1075) := by
  have hraw : ∀ raw : Nat,
      (let (sign, exp, frac) := AsmCore.fpFormat64.unpackRaw raw
       if exp == AsmCore.fpFormat64.maxExp then
         if frac == 0 then AsmCore.UnpackedFp.inf sign
         else AsmCore.UnpackedFp.nan (((frac >>> (AsmCore.fpFormat64.fracBits - 1)) &&& 1) == 0)
       else if exp == 0 && frac == 0 then
         AsmCore.UnpackedFp.zero sign
       else
         let (s, sig, exp2) := AsmCore.fpFormat64.unpackFinite raw
         AsmCore.UnpackedFp.finite s sig exp2) =
      (let sign := ((raw / 2 ^ 63) % 2) != 0
       let exp := (raw / 2 ^ 52) % 2 ^ 11
       let frac := raw % 2 ^ 52
       if exp == 2047 then
         if frac == 0 then .inf sign
         else .nan (((frac / 2 ^ 51) % 2) == 0)
       else if exp == 0 && frac == 0 then
         .zero sign
       else if exp == 0 then
         .finite sign frac (-1074)
       else
         .finite sign (2 ^ 52 + frac) (Int.ofNat exp - 1075)) := by
    intro raw
    unfold AsmCore.FpFormat.unpackFinite AsmCore.FpFormat.unpackRaw
      AsmCore.FpFormat.maxExp AsmCore.FpFormat.minExp2 AsmCore.FpFormat.bias AsmCore.fpFormat64
    dsimp only
    have h1 : (1 <<< 11) - 1 = 2 ^ 11 - 1 := by decide
    have h2 : (1 <<< 52) - 1 = 2 ^ 52 - 1 := by decide
    have h3 : (1 <<< (11 - 1)) - 1 = 1023 := by decide
    have h4 : (1 : Int) - Int.ofNat 1023 - Int.ofNat 52 = -1074 := by decide
    have h5 : (52 - 1 : Nat) = 51 := rfl
    have h6 : (11 + 52 : Nat) = 63 := rfl
    have h7 : (2 ^ 11 - 1 : Nat) = 2047 := by decide
    have h52 : (1 <<< 52 : Nat) = 1 * 2 ^ 52 := by decide
    simp only [h1, h2, h3, h4, h5, h6, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_one_is_mod]
    simp only [h7]
    have hor : (1 <<< 52) ||| (raw % 2 ^ 52) = 2 ^ 52 + raw % 2 ^ 52 := by
      rw [h52, nat_or_two_pow_mul_add 52 1 (raw % 2 ^ 52) (Nat.mod_lt _ (by decide)), Nat.one_mul]
    rw [hor]
    have hint : Int.ofNat (raw / 2 ^ 52 % 2 ^ 11) - Int.ofNat 1023 - Int.ofNat 52 =
        Int.ofNat (raw / 2 ^ 52 % 2 ^ 11) - 1075 := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hint]
    by_cases hE : (raw / 2 ^ 52 % 2 ^ 11 == 2047) = true
    · by_cases hF : (raw % 2 ^ 52 == 0) = true <;> simp [hE, hF]
    · by_cases hZ : (raw / 2 ^ 52 % 2 ^ 11 == 0) = true
      · by_cases hF : (raw % 2 ^ 52 == 0) = true <;> simp [hE, hZ, hF]
      · simp [hE, hZ]
  exact hraw x.toNat

private theorem packNat64_toNat (sign : Bool) (exp frac : Nat)
    (hExp : exp < 2048) (hFrac : frac < 2 ^ 52) :
    (BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign exp frac)).toNat =
      (if sign then 2 ^ 63 else 0) + exp * 2 ^ 52 + frac := by
  unfold AsmCore.FpFormat.packNat AsmCore.fpFormat64
  dsimp only
  have h1 : (1 <<< (11 + 52) : Nat) = 2 ^ 63 := by decide
  have h2 : (1 <<< 11 : Nat) = 2048 := by decide
  have h3 : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
  rw [h1, h2, h3, Nat.mod_eq_of_lt hExp, Nat.mod_eq_of_lt hFrac, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  have hOr1 := nat_or_two_pow_mul_add 52 exp frac hFrac
  have hBodyLt : exp * 2 ^ 52 + frac < 2 ^ 63 := by
    have : 2048 * 2 ^ 52 = 2 ^ 63 := by decide
    omega
  have hOr2 : (if sign then 2 ^ 63 else 0) ||| (exp * 2 ^ 52 + frac) =
      (if sign then 2 ^ 63 else 0) + (exp * 2 ^ 52 + frac) := by
    cases sign
    · simp
    · simp only [↓reduceIte]
      have := nat_or_two_pow_mul_add 63 1 (exp * 2 ^ 52 + frac) hBodyLt
      simpa only [Nat.one_mul] using this
  rw [Nat.or_assoc, hOr1, hOr2]
  have hTotal : (if sign then 2 ^ 63 else 0) + (exp * 2 ^ 52 + frac) < 2 ^ 64 := by
    cases sign <;> simp <;> omega
  rw [Nat.mod_eq_of_lt hTotal]; omega

private theorem packNat64_props (sign : Bool) (exp frac : Nat)
    (hExp : exp < 2048) (hFrac : frac < 2 ^ 52) :
    let r := BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign exp frac)
    f64Sign r = sign ∧
    (exp < 2047 → f64IsFinite r ∧
      f64Val r =
        let mag : Int := Int.ofNat (if exp = 0 then frac else (2 ^ 52 + frac) * 2 ^ (exp - 1))
        if sign then -mag else mag) ∧
    (exp = 2047 → frac = 0 → f64IsNaN r = false) := by
  intro r
  have hToNat := packNat64_toNat sign exp frac hExp hFrac
  have hSign : f64Sign r = sign := by
    rw [f64Sign_eq_div, hToNat]; cases sign <;> simp <;> omega
  refine ⟨hSign, ?_, ?_⟩
  · intro hFin
    have hExpEq : r.toNat / 2 ^ 52 % 2 ^ 11 = exp := by
      rw [hToNat]; cases sign <;> simp <;> omega
    have hFracEq : r.toNat % 2 ^ 52 = frac := by
      rw [hToNat]; cases sign <;> simp <;> omega
    have hSignEq : (r.toNat / 2 ^ 63 % 2 != 0) = sign := by
      rw [← f64Sign_eq_div, hSign]
    refine ⟨(f64IsFinite_iff_exp r).mpr (by rw [hExpEq]; exact hFin), ?_⟩
    unfold f64Val; rw [unpackFp64_parts]; dsimp only
    rw [hExpEq, hFracEq, hSignEq]
    have hNe2047 : (exp == 2047) = false := beq_false_of_ne (by omega)
    rw [hNe2047]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : exp = 0
    · subst h0
      by_cases hf0 : frac = 0
      · subst hf0; cases sign <;> simp
      · simp [beq_false_of_ne hf0]
    · have hexpToNat : (Int.ofNat exp - 1075 + 1074).toNat = exp - 1 := by
        simp only [Int.ofNat_eq_natCast]; omega
      simp only [beq_false_of_ne h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h0, hexpToNat]
  · intro h2047 h0
    subst h2047; subst h0
    unfold f64IsNaN f64PosInf
    simp only [gt_iff_lt, BitVec.lt_def, bv64_abs_toNat]
    cases sign <;> decide

private theorem unpackFp64_finite_elim {x : BitVec 64} (h : f64IsFinite x) :
    (∃ s, AsmCore.fpFormat64.unpackFp x = .zero s ∧ f64Val x = 0) ∨
    (∃ s sig e, AsmCore.fpFormat64.unpackFp x = .finite s sig e ∧
      s = x.msb ∧ 0 < sig ∧ sig < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971 ∧
      (e = -1074 ∨ 2 ^ 52 ≤ sig) ∧
      f64Val x = if s then -Int.ofNat (sig * 2 ^ (e + 1074).toNat)
                 else Int.ofNat (sig * 2 ^ (e + 1074).toNat)) := by
  have hExpLt := (f64IsFinite_iff_exp x).mp h
  have hFlt := Nat.mod_lt x.toNat (show 0 < 2 ^ 52 by decide)
  have hU := unpackFp64_parts x
  have hNe : ((x.toNat / 2 ^ 52) % 2 ^ 11 == 2047) = false := beq_false_of_ne (by omega)
  have hSgn : ((x.toNat / 2 ^ 63) % 2 != 0) = x.msb := by
    rw [← f64Sign_eq_div, f64Sign_eq_msb]
  by_cases h0 : (x.toNat / 2 ^ 52) % 2 ^ 11 = 0
  · by_cases hf0 : x.toNat % 2 ^ 52 = 0
    · left
      have hu : AsmCore.fpFormat64.unpackFp x = .zero x.msb := by
        rw [hU]; dsimp only; simp [h0, hf0, hSgn]
      exact ⟨x.msb, hu, by unfold f64Val; rw [hu]⟩
    · right
      have hu : AsmCore.fpFormat64.unpackFp x = .finite x.msb (x.toNat % 2 ^ 52) (-1074) := by
        rw [hU]; dsimp only; simp [h0, beq_false_of_ne hf0, hSgn]
      exact ⟨x.msb, x.toNat % 2 ^ 52, -1074, hu, rfl, by omega, by omega, by omega, by omega,
        Or.inl rfl, by unfold f64Val; rw [hu]⟩
  · right
    have hu : AsmCore.fpFormat64.unpackFp x =
        .finite x.msb (2 ^ 52 + x.toNat % 2 ^ 52) (Int.ofNat (x.toNat / 2 ^ 52 % 2 ^ 11) - 1075) := by
      rw [hU]; dsimp only; simp [hNe, beq_false_of_ne h0, hSgn]
    exact ⟨x.msb, 2 ^ 52 + x.toNat % 2 ^ 52, Int.ofNat (x.toNat / 2 ^ 52 % 2 ^ 11) - 1075, hu, rfl,
      by omega, by omega, by simp only [Int.ofNat_eq_natCast]; omega,
      by simp only [Int.ofNat_eq_natCast]; omega, Or.inr (by omega), by unfold f64Val; rw [hu]⟩

public section

theorem f64IsFinite_not_nan {x : BitVec 64} (h : f64IsFinite x) : f64IsNaN x = false := by
  unfold f64IsFinite at h; unfold f64IsNaN
  simp only [gt_iff_lt, decide_eq_false_iff_not]; exact fun hgt => BitVec.lt_asymm h hgt

theorem f64IsFinite_neg {x : BitVec 64} (h : f64IsFinite x) : f64IsFinite (f64Neg x) := by
  unfold f64IsFinite at h ⊢; rwa [f64Abs_neg]

theorem f64IsFinite_abs {x : BitVec 64} (h : f64IsFinite x) : f64IsFinite (f64Abs x) := by
  unfold f64IsFinite at h ⊢; rwa [f64Abs_idempotent]

theorem f64Val_eq_parts {x : BitVec 64} (h : f64IsFinite x) :
    let exp := (x.toNat / 2 ^ 52) % 2 ^ 11
    let frac := x.toNat % 2 ^ 52
    let mag : Int := Int.ofNat (if exp = 0 then frac else (2 ^ 52 + frac) * 2 ^ (exp - 1))
    f64Val x = if f64Sign x then -mag else mag := by
  have hExpLt := (f64IsFinite_iff_exp x).mp h
  unfold f64Val; rw [unpackFp64_parts]; dsimp only
  rw [← f64Sign_eq_div]
  have hNe : ((x.toNat / 2 ^ 52) % 2 ^ 11 == 2047) = false := beq_false_of_ne (by omega)
  rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : (x.toNat / 2 ^ 52) % 2 ^ 11 = 0
  · rw [h0]; simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
    by_cases hf0 : x.toNat % 2 ^ 52 = 0
    · rw [hf0]; cases f64Sign x <;> simp
    · simp [beq_false_of_ne hf0]
  · have hexpToNat : (Int.ofNat ((x.toNat / 2 ^ 52) % 2 ^ 11) - 1075 + 1074).toNat =
        (x.toNat / 2 ^ 52) % 2 ^ 11 - 1 := by
      simp only [Int.ofNat_eq_natCast]; omega
    simp only [beq_false_of_ne h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h0, hexpToNat]

theorem f64Val_neg {x : BitVec 64} (h : f64IsFinite x) : f64Val (f64Neg x) = -f64Val x := by
  rw [f64Val_eq_parts (f64IsFinite_neg h), f64Val_eq_parts h]
  have hlt := x.isLt
  have hneg : (f64Neg x).toNat =
      if x.toNat < 2 ^ 63 then x.toNat + 2 ^ 63 else x.toNat - 2 ^ 63 := by
    have hxor : (f64Neg x).toNat = x.toNat ^^^ 2 ^ 63 := by unfold f64Neg; rw [BitVec.toNat_xor]; rfl
    rw [hxor]; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases h63 : x.toNat < 2 ^ 63
    · simp only [h63, ↓reduceIte]
      have hc : x.toNat + 2 ^ 63 = 2 ^ 63 * 1 + x.toNat := by omega
      rw [hc, Nat.testBit_two_pow_mul_add 1 h63 i]
      by_cases hi : i < 63
      · simp [hi, show 63 ≠ i by omega]
      · by_cases heq : 63 = i
        · subst heq; simp [Nat.testBit_lt_two_pow h63]
        · have h1lt : 1 < 2 ^ (i - 63) := by
            have : 2 ^ 1 ≤ 2 ^ (i - 63) := Nat.pow_le_pow_right (by omega) (by omega); omega
          have h2lt : x.toNat < 2 ^ i :=
            Nat.lt_of_lt_of_le h63 (Nat.pow_le_pow_right (by omega) (by omega))
          simp [hi, heq, Nat.testBit_lt_two_pow h1lt, Nat.testBit_lt_two_pow h2lt]
    · simp only [h63, ↓reduceIte]
      have hrem : x.toNat - 2 ^ 63 < 2 ^ 63 := by omega
      have hsum : x.toNat = 2 ^ 63 * 1 + (x.toNat - 2 ^ 63) := by omega
      have htb : x.toNat.testBit i =
          if i < 63 then (x.toNat - 2 ^ 63).testBit i else (1 : Nat).testBit (i - 63) :=
        (congrArg (fun n => n.testBit i) hsum).trans (Nat.testBit_two_pow_mul_add 1 hrem i)
      rw [htb]
      by_cases hi : i < 63
      · simp [hi, show 63 ≠ i by omega]
      · by_cases heq : 63 = i
        · subst heq; simp [Nat.testBit_lt_two_pow hrem]
        · have h1lt : 1 < 2 ^ (i - 63) := by
            have : 2 ^ 1 ≤ 2 ^ (i - 63) := Nat.pow_le_pow_right (by omega) (by omega); omega
          have h2lt : x.toNat - 2 ^ 63 < 2 ^ i :=
            Nat.lt_of_lt_of_le hrem (Nat.pow_le_pow_right (by omega) (by omega))
          simp [hi, heq, Nat.testBit_lt_two_pow h1lt, Nat.testBit_lt_two_pow h2lt]
  have hE : (f64Neg x).toNat / 2 ^ 52 % 2 ^ 11 = x.toNat / 2 ^ 52 % 2 ^ 11 := by rw [hneg]; split <;> omega
  have hF : (f64Neg x).toNat % 2 ^ 52 = x.toNat % 2 ^ 52 := by rw [hneg]; split <;> omega
  have hS : f64Sign (f64Neg x) = !f64Sign x := by
    rw [f64Sign_eq_div, f64Sign_eq_div, hneg]
    by_cases h63 : x.toNat < 2 ^ 63
    · simp only [h63, ↓reduceIte]
      rw [show (x.toNat + 2 ^ 63) / 2 ^ 63 % 2 = 1 by omega, show x.toNat / 2 ^ 63 % 2 = 0 by omega]; rfl
    · simp only [h63, ↓reduceIte]
      rw [show (x.toNat - 2 ^ 63) / 2 ^ 63 % 2 = 0 by omega, show x.toNat / 2 ^ 63 % 2 = 1 by omega]; rfl
  simp only [hE, hF, hS]; cases f64Sign x <;> simp

theorem f64Val_abs {x : BitVec 64} (h : f64IsFinite x) :
    f64Val (f64Abs x) = Int.ofNat (f64Val x).natAbs := by
  rw [f64Val_eq_parts (f64IsFinite_abs h), f64Val_eq_parts h]
  have hA := bv64_abs_toNat x; have hlt := x.isLt
  have hE : (f64Abs x).toNat / 2 ^ 52 % 2 ^ 11 = x.toNat / 2 ^ 52 % 2 ^ 11 := by rw [hA]; omega
  have hF : (f64Abs x).toNat % 2 ^ 52 = x.toNat % 2 ^ 52 := by rw [hA]; omega
  have hS : f64Sign (f64Abs x) = false := by
    rw [f64Sign_eq_div, hA, Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))]; rfl
  simp only [hE, hF, hS, Bool.false_eq_true, ↓reduceIte]; cases f64Sign x <;> simp

theorem f64Val_eq_zero_iff {x : BitVec 64} (h : f64IsFinite x) :
    f64Val x = 0 ↔ f64IsZero x = true := by
  rw [f64Val_eq_parts h]; unfold f64IsZero
  rw [beq_iff_eq, BitVec.toNat_eq, bv64_abs_toNat]
  have hlt := x.isLt; have h0 : (0#64).toNat = 0 := rfl; rw [h0]
  have hMod := nat_mod_63_decomp x.toNat
  by_cases he : x.toNat / 2 ^ 52 % 2 ^ 11 = 0
  · simp only [he, ↓reduceIte]; cases f64Sign x <;> simp <;> omega
  · simp only [he, ↓reduceIte]
    have hp : 0 < (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (x.toNat / 2 ^ 52 % 2 ^ 11 - 1) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hNe : x.toNat % 2 ^ 63 ≠ 0 := by omega
    simp only [hNe, iff_false]
    cases f64Sign x <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] <;> omega

theorem f64Val_sign_pos {x : BitVec 64} (h : f64IsFinite x) (hPos : 0 < f64Val x) :
    f64Sign x = false := by
  rw [f64Val_eq_parts h] at hPos; cases hs : f64Sign x <;> simp [hs] at hPos ⊢; omega

theorem f64Val_sign_neg {x : BitVec 64} (h : f64IsFinite x) (hNeg : f64Val x < 0) :
    f64Sign x = true := by
  rw [f64Val_eq_parts h] at hNeg; cases hs : f64Sign x <;> simp [hs] at hNeg ⊢; omega

theorem f64Val_sign_nz {x : BitVec 64} (h : f64IsFinite x) (hNz : f64IsZero x = false) :
    (f64Sign x = false → 0 < f64Val x) ∧ (f64Sign x = true → f64Val x < 0) := by
  have hVne : f64Val x ≠ 0 := fun hz => by rw [(f64Val_eq_zero_iff h).mp hz] at hNz; cases hNz
  rw [f64Val_eq_parts h] at hVne ⊢
  constructor <;> intro hs <;> simp [hs] at hVne ⊢ <;> omega

theorem f64Val_bound_lt_pow2 {x : BitVec 64} {e : Nat} (hE1 : 1 ≤ e) (hE2 : e ≤ 2047)
    (hLt : f64Abs x < BitVec.ofNat 64 (e <<< 52)) :
    f64IsFinite x ∧ (f64Val x).natAbs < 2 ^ (e + 51) := by
  have hToNat : (BitVec.ofNat 64 (e <<< 52)).toNat = e * 2 ^ 52 := by
    rw [BitVec.toNat_ofNat, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.lt_def, bv64_abs_toNat, hToNat] at hLt
  have hlt := x.isLt
  have hFin : f64IsFinite x := (f64IsFinite_iff_exp x).mpr (by omega)
  refine ⟨hFin, ?_⟩
  rw [f64Val_eq_parts hFin]
  have hAbs : ∀ (b : Bool) (n : Nat), (if b then -(Int.ofNat n) else Int.ofNat n).natAbs = n := by
    intro b n; cases b <;> simp
  rw [hAbs]
  by_cases h0 : x.toNat / 2 ^ 52 % 2 ^ 11 = 0
  · simp only [h0, ↓reduceIte]
    have h1 := Nat.mod_lt x.toNat (show 0 < 2 ^ 52 by decide)
    have h2 : 2 ^ 52 ≤ 2 ^ (e + 51) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · simp only [h0, ↓reduceIte]
    have h1 : 2 ^ 52 + x.toNat % 2 ^ 52 < 2 ^ 53 := by
      have := Nat.mod_lt x.toNat (show 0 < 2 ^ 52 by decide); omega
    have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (a := 2) (n := x.toNat / 2 ^ 52 % 2 ^ 11 - 1) (by omega))
    have h3 : 2 ^ 53 * 2 ^ (x.toNat / 2 ^ 52 % 2 ^ 11 - 1) = 2 ^ (x.toNat / 2 ^ 52 % 2 ^ 11 + 52) := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have h4 : 2 ^ (x.toNat / 2 ^ 52 % 2 ^ 11 + 52) ≤ 2 ^ (e + 51) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [h3] at h2
    exact Nat.lt_of_lt_of_le h2 h4

theorem f64Val_bound_ge_pow2 {x : BitVec 64} {e : Nat} (hE1 : 1 ≤ e) (hE2 : e ≤ 2046)
    (hFin : f64IsFinite x) (hGe : BitVec.ofNat 64 (e <<< 52) ≤ f64Abs x) :
    2 ^ (e + 51) ≤ (f64Val x).natAbs := by
  have hToNat : (BitVec.ofNat 64 (e <<< 52)).toNat = e * 2 ^ 52 := by
    rw [BitVec.toNat_ofNat, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.le_def, bv64_abs_toNat, hToNat] at hGe
  have hlt := x.isLt
  have hMod := nat_mod_63_decomp x.toNat
  have hExpGe : e ≤ x.toNat / 2 ^ 52 % 2 ^ 11 := by
    rw [hMod] at hGe
    have := Nat.mod_lt x.toNat (show 0 < 2 ^ 52 by decide); omega
  have hNe0 : x.toNat / 2 ^ 52 % 2 ^ 11 ≠ 0 := by omega
  rw [f64Val_eq_parts hFin]
  have hAbs : ∀ (b : Bool) (n : Nat), (if b then -(Int.ofNat n) else Int.ofNat n).natAbs = n := by
    intro b n; cases b <;> simp
  rw [hAbs]; simp only [hNe0, ↓reduceIte]
  have h1 : 2 ^ 52 * 2 ^ (e - 1) = 2 ^ (e + 51) := by
    rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  have h2 := Nat.mul_le_mul (by omega : 2 ^ 52 ≤ 2 ^ 52 + x.toNat % 2 ^ 52)
    (Nat.pow_le_pow_right (n := 2) (by decide) (show e - 1 ≤ x.toNat / 2 ^ 52 % 2 ^ 11 - 1 by omega))
  rw [h1] at h2; exact h2

theorem f64Val_gt_one_step {x : BitVec 64} (hFin : f64IsFinite x)
    (hGt : 2 ^ 1074 < (f64Val x).natAbs) :
    2 ^ 1074 + 2 ^ 1022 ≤ (f64Val x).natAbs := by
  rw [f64Val_eq_parts hFin] at hGt ⊢
  have hAbs : ∀ (b : Bool) (n : Nat), (if b then -(Int.ofNat n) else Int.ofNat n).natAbs = n := by
    intro b n; cases b <;> simp
  rw [hAbs] at hGt ⊢
  by_cases h0 : x.toNat / 2 ^ 52 % 2 ^ 11 = 0
  · simp only [h0, ↓reduceIte] at hGt
    have h1 := Nat.mod_lt x.toNat (show 0 < 2 ^ 52 by decide)
    have h2 : 2 ^ 52 ≤ 2 ^ 1074 := Nat.pow_le_pow_right (by omega) (by omega); omega
  · simp only [h0, ↓reduceIte] at hGt ⊢
    by_cases hLt : x.toNat / 2 ^ 52 % 2 ^ 11 < 1023
    · have h1 : 2 ^ 52 + x.toNat % 2 ^ 52 < 2 ^ 53 := by
        have := Nat.mod_lt x.toNat (show 0 < 2 ^ 52 by decide); omega
      have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (a := 2) (n := x.toNat / 2 ^ 52 % 2 ^ 11 - 1) (by omega))
      have h3 : 2 ^ 53 * 2 ^ (x.toNat / 2 ^ 52 % 2 ^ 11 - 1) = 2 ^ (x.toNat / 2 ^ 52 % 2 ^ 11 + 52) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h4 : 2 ^ (x.toNat / 2 ^ 52 % 2 ^ 11 + 52) ≤ 2 ^ 1074 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · by_cases hEq : x.toNat / 2 ^ 52 % 2 ^ 11 = 1023
      · rw [hEq] at hGt ⊢
        have h1 : (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ 1022 = 2 ^ 1074 + (x.toNat % 2 ^ 52) * 2 ^ 1022 := by
          rw [Nat.add_mul, ← Nat.pow_add]
        rw [h1] at hGt ⊢
        have hfPos : 1 ≤ x.toNat % 2 ^ 52 := by
          rcases Nat.eq_zero_or_pos (x.toNat % 2 ^ 52) with hz | hp
          · rw [hz] at hGt; simp at hGt
          · exact hp
        have := Nat.mul_le_mul_right (2 ^ 1022) hfPos; omega
      · have h1 : 2 ^ 1023 ≤ 2 ^ (x.toNat / 2 ^ 52 % 2 ^ 11 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 := Nat.mul_le_mul (by omega : 2 ^ 52 ≤ 2 ^ 52 + x.toNat % 2 ^ 52) h1
        have h3 : 2 ^ 52 * 2 ^ 1023 = 2 ^ 1075 := by rw [← Nat.pow_add]
        have h4 : 2 ^ 1022 ≤ 2 ^ 1074 := Nat.pow_le_pow_right (by omega) (by omega)
        have h5 : 2 ^ 1075 = 2 ^ 1074 * 2 := Nat.pow_succ 2 1074
        omega

end

/-! ### Master Rounding Lemma (`roundDyadic64_spec`) -/

private theorem nat_log2_bounds {n : Nat} (hPos : 0 < n) :
    2 ^ Nat.log2 n ≤ n ∧ n < 2 ^ (Nat.log2 n + 1) :=
  ⟨Nat.log2_self_le (Nat.ne_of_gt hPos), Nat.lt_log2_self⟩

private def roundDyadic64Val (sign : Bool) (sig : Nat) (exp2 : Int) (stickyIn : Bool) : Nat :=
  if sig == 0 && !stickyIn then AsmCore.fpFormat64.packZero sign
  else
    let bits : Nat := if sig == 0 then 0 else Nat.log2 sig + 1
    let exp2Norm : Int := exp2 + (bits : Int) - 53
    let isTiny : Bool := decide (exp2Norm < -1074)
    let ulpExp2 : Int := if isTiny then -1074 else exp2Norm
    let shift : Int := exp2 - ulpExp2
    let qrs := if shift ≥ 0 then (sig <<< shift.toNat, false, stickyIn)
               else Arm64.rshiftWithRoundSticky (bits + 1) sig (-shift).toNat stickyIn
    let inc := Arm64.fpRoundIncrement sign .RNE ((qrs.1 &&& 1) != 0) qrs.2.1 qrs.2.2
    let qRounded := if inc then qrs.1 + 1 else qrs.1
    let qf := if qRounded ≥ 2 ^ 53 then (qRounded >>> 1, ulpExp2 + 1) else (qRounded, ulpExp2)
    if qf.2 > 971 then AsmCore.fpFormat64.packInf sign
    else if qf.1 < 2 ^ 52 then AsmCore.fpFormat64.packNat sign 0 qf.1
    else AsmCore.fpFormat64.packNat sign (qf.2 + 1075).toNat (qf.1 - 2 ^ 52)

private theorem roundDyadic_fst_ite (sign : Bool) (qf : Nat × Int) (fl : BitVec 32) :
    (if qf.2 > 971 then (AsmCore.fpFormat64.packInf sign, Arm64.fpsrOFC ||| Arm64.fpsrIXC)
     else if qf.1 < 2 ^ 52 then (AsmCore.fpFormat64.packNat sign 0 qf.1, fl)
     else (AsmCore.fpFormat64.packNat sign (qf.2 - -1074 + 1).toNat (qf.1 - 2 ^ 52), fl)).1 =
    (if qf.2 > 971 then AsmCore.fpFormat64.packInf sign
     else if qf.1 < 2 ^ 52 then AsmCore.fpFormat64.packNat sign 0 qf.1
     else AsmCore.fpFormat64.packNat sign (qf.2 + 1075).toNat (qf.1 - 2 ^ 52)) := by
  by_cases hOvf : qf.2 > 971
  · simp only [hOvf, ↓reduceIte]
  · simp only [hOvf, ↓reduceIte]
    by_cases hSub : qf.1 < 2 ^ 52
    · simp only [hSub, ↓reduceIte]
    · simp only [hSub, ↓reduceIte]
      congr 1; omega

private theorem roundDyadic64_fst_eq (sign : Bool) (sig : Nat) (exp2 : Int) (stickyIn : Bool) :
    (Arm64.roundDyadic AsmCore.fpFormat64 .RNE sign sig exp2 stickyIn).1 =
      roundDyadic64Val sign sig exp2 stickyIn := by
  unfold Arm64.roundDyadic roundDyadic64Val
  by_cases hZero : (sig == 0 && !stickyIn) = true
  · simp only [hZero, ↓reduceIte]
  · simp only [hZero, Bool.false_eq_true, ↓reduceIte]
    have hMin : AsmCore.fpFormat64.minExp2 = -1074 := by decide
    have hMax : AsmCore.fpFormat64.maxExp2 = 971 := by decide
    have hFb : AsmCore.fpFormat64.fracBits = 52 := rfl
    have h53 : (1 <<< (52 + 1) : Nat) = 2 ^ 53 := by decide
    have h52 : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
    have h53i : (Int.ofNat (52 + 1) : Int) = 53 := rfl
    simp only [hMin, hMax, hFb, h53, h52, h53i, Int.ofNat_eq_natCast]
    exact roundDyadic_fst_ite sign _ _

private theorem roundDyadic64_not_nan_sign (sign : Bool) (sig : Nat) (exp2 : Int) (stickyIn : Bool) :
    let r := BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE sign sig exp2 stickyIn).1
    f64IsNaN r = false ∧ f64Sign r = sign := by
  dsimp only; rw [roundDyadic64_fst_eq]; unfold roundDyadic64Val
  by_cases hZero : (sig == 0 && !stickyIn) = true
  · simp only [hZero, ↓reduceIte]
    have hP : AsmCore.fpFormat64.packZero sign = AsmCore.fpFormat64.packNat sign 0 0 := rfl
    rw [hP]
    have ⟨hS, hF, _⟩ := packNat64_props sign 0 0 (by omega) (by decide)
    exact ⟨f64IsFinite_not_nan (hF (by omega)).1, hS⟩
  · simp only [hZero]
    let bits : Nat := if sig == 0 then 0 else Nat.log2 sig + 1
    let exp2Norm : Int := exp2 + (bits : Int) - 53
    let isTiny : Bool := decide (exp2Norm < -1074)
    let ulpExp2 : Int := if isTiny then -1074 else exp2Norm
    let shift : Int := exp2 - ulpExp2
    let qrs := if shift ≥ 0 then (sig <<< shift.toNat, false, stickyIn)
               else Arm64.rshiftWithRoundSticky (bits + 1) sig (-shift).toNat stickyIn
    let inc := Arm64.fpRoundIncrement sign .RNE ((qrs.1 &&& 1) != 0) qrs.2.1 qrs.2.2
    let qRounded := if inc then qrs.1 + 1 else qrs.1
    let qf := if qRounded ≥ 2 ^ 53 then (qRounded >>> 1, ulpExp2 + 1) else (qRounded, ulpExp2)
    have hQuotLt : qrs.1 < 2 ^ 53 := by
      by_cases hSig0 : sig = 0
      · subst hSig0
        by_cases hSh : shift ≥ 0
        · simp [qrs, hSh]
        · simp only [qrs, hSh, ↓reduceIte, Arm64.rshiftWithRoundSticky]; split <;> simp
      · have hSigB := nat_log2_bounds (Nat.pos_of_ne_zero hSig0)
        have hBitsEq : bits = Nat.log2 sig + 1 := by simp [bits, hSig0]
        have hSigLt : sig < 2 ^ bits := by rw [hBitsEq]; exact hSigB.2
        have hExpSum : (bits : Int) + shift ≤ 53 := by
          by_cases hT : exp2Norm < -1074 <;> simp [shift, ulpExp2, isTiny, exp2Norm, hT] <;> omega
        by_cases hSh : shift ≥ 0
        · simp only [qrs, hSh, ↓reduceIte, Nat.shiftLeft_eq]
          have h1 := Nat.mul_lt_mul_of_pos_right hSigLt (Nat.pow_pos (a := 2) (n := shift.toNat) (by omega))
          have h2 : 2 ^ bits * 2 ^ shift.toNat = 2 ^ (bits + shift.toNat) := by rw [← Nat.pow_add]
          have h3 : 2 ^ (bits + shift.toNat) ≤ 2 ^ 53 := Nat.pow_le_pow_right (by omega) (by omega)
          rw [h2] at h1; exact Nat.lt_of_lt_of_le h1 h3
        · simp only [qrs, hSh, ↓reduceIte, Arm64.rshiftWithRoundSticky]
          split
          · show 0 < 2 ^ 53; decide
          · rw [Nat.shiftRight_eq_div_pow]
            have h1 : sig < 2 ^ 53 * 2 ^ (-shift).toNat := by
              rw [← Nat.pow_add]
              exact Nat.lt_of_lt_of_le hSigLt (Nat.pow_le_pow_right (by omega) (by omega))
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    have hQFinalLt : qf.1 < 2 ^ 53 := by
      dsimp only [qf]; split
      · rw [Nat.shiftRight_eq_div_pow]
        have : qRounded ≤ 2 ^ 53 := by dsimp only [qRounded]; split <;> omega
        omega
      · omega
    change f64IsNaN (BitVec.ofNat 64
        (if qf.2 > 971 then AsmCore.fpFormat64.packInf sign
         else if qf.1 < 2 ^ 52 then AsmCore.fpFormat64.packNat sign 0 qf.1
         else AsmCore.fpFormat64.packNat sign (qf.2 + 1075).toNat (qf.1 - 2 ^ 52))) = false ∧
      f64Sign (BitVec.ofNat 64
        (if qf.2 > 971 then AsmCore.fpFormat64.packInf sign
         else if qf.1 < 2 ^ 52 then AsmCore.fpFormat64.packNat sign 0 qf.1
         else AsmCore.fpFormat64.packNat sign (qf.2 + 1075).toNat (qf.1 - 2 ^ 52))) = sign
    by_cases hOvf : qf.2 > 971
    · simp only [hOvf, ↓reduceIte]
      have hP : AsmCore.fpFormat64.packInf sign = AsmCore.fpFormat64.packNat sign 2047 0 := rfl
      rw [hP]
      have ⟨hS, _, hInf⟩ := packNat64_props sign 2047 0 (by omega) (by decide)
      exact ⟨hInf rfl rfl, hS⟩
    · simp only [hOvf, ↓reduceIte]
      by_cases hSub : qf.1 < 2 ^ 52
      · simp only [hSub, ↓reduceIte]
        have ⟨hS, hF, _⟩ := packNat64_props sign 0 qf.1 (by omega) hSub
        exact ⟨f64IsFinite_not_nan (hF (by omega)).1, hS⟩
      · simp only [hSub, ↓reduceIte]
        have hB : (qf.2 + 1075).toNat < 2047 := by omega
        have hFrac : qf.1 - 2 ^ 52 < 2 ^ 52 := by omega
        have ⟨hS, hF, _⟩ := packNat64_props sign (qf.2 + 1075).toNat (qf.1 - 2 ^ 52) (by omega) hFrac
        exact ⟨f64IsFinite_not_nan (hF hB).1, hS⟩

private theorem roundDyadic64_val_bound (sign : Bool) (sig : Nat) (exp2 : Int)
    (stickyIn : Bool) (k δ : Nat)
    (hExpK : 0 ≤ exp2 + 1074 + Int.ofNat k)
    (hDelta : δ < 2 ^ (exp2 + 1074 + Int.ofNat k).toNat)
    (hSticky : stickyIn = decide (0 < δ))
    (hStickySmall : stickyIn = false ∨ 2 ^ 54 ≤ sig)
    (hNoOv : sig * 2 ^ (exp2 + 1074 + Int.ofNat k).toNat + δ < 2 ^ 2097 * 2 ^ k) :
    let E := sig * 2 ^ (exp2 + 1074 + Int.ofNat k).toNat + δ
    let r := BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE sign sig exp2 stickyIn).1
    f64IsFinite r ∧ f64Sign r = sign ∧
    f64Val r = (if sign then -Int.ofNat (f64Val r).natAbs else Int.ofNat (f64Val r).natAbs) ∧
    (E < 2 ^ 52 * 2 ^ k → 2 * Int.natAbs (Int.ofNat ((f64Val r).natAbs * 2 ^ k) - Int.ofNat E) ≤ 2 ^ k) ∧
    (2 ^ 52 * 2 ^ k ≤ E → 2 ^ 53 * Int.natAbs (Int.ofNat ((f64Val r).natAbs * 2 ^ k) - Int.ofNat E) ≤ E) ∧
    (stickyIn = false → -1074 ≤ exp2 → sig < 2 ^ 53 → (f64Val r).natAbs * 2 ^ k = E) := by
  intro E r
  have hExpK' : 0 ≤ exp2 + 1074 + (k : Int) := by simpa only [Int.ofNat_eq_natCast] using hExpK
  dsimp only [r]; rw [roundDyadic64_fst_eq]; unfold roundDyadic64Val
  by_cases hZero : (sig == 0 && !stickyIn) = true
  · have hSig0 : sig = 0 := by simp at hZero; exact hZero.1
    have hSt0 : stickyIn = false := by simp at hZero; exact hZero.2
    have hD0 : δ = 0 := by rw [hSt0] at hSticky; simp at hSticky; omega
    have hE0 : E = 0 := by simp [E, hSig0, hD0]
    simp only [hZero, ↓reduceIte]
    have hP : AsmCore.fpFormat64.packZero sign = AsmCore.fpFormat64.packNat sign 0 0 := rfl
    rw [hP]
    have ⟨hS, hF, _⟩ := packNat64_props sign 0 0 (by omega) (by decide)
    have ⟨hFin, hVal⟩ := hF (by omega)
    have hVal0 : f64Val (BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign 0 0)) = 0 := by
      rw [hVal]; cases sign <;> simp
    rw [hVal0, hE0]
    exact ⟨hFin, hS, by cases sign <;> simp, fun _ => by simp,
      fun h => by exfalso; have : 0 < 2 ^ 52 * 2 ^ k := Nat.mul_pos (by decide) (Nat.pow_pos (by omega)); omega,
      fun _ _ _ => by simp⟩
  · simp only [hZero]
    have hSigPos : 0 < sig := by
      rcases hStickySmall with hStF | hBig
      · simp [hStF] at hZero; omega
      · omega
    have hSigB := nat_log2_bounds hSigPos
    let bits : Nat := if sig == 0 then 0 else Nat.log2 sig + 1
    have hBitsEq : bits = Nat.log2 sig + 1 := by simp [bits, show (sig == 0) = false from beq_false_of_ne (by omega)]
    have hBitsLo : 2 ^ (bits - 1) ≤ sig := by rw [hBitsEq]; simpa using hSigB.1
    have hBitsHi : sig < 2 ^ bits := by rw [hBitsEq]; exact hSigB.2
    let exp2Norm : Int := exp2 + (bits : Int) - 53
    let isTiny : Bool := decide (exp2Norm < -1074)
    let ulpExp2 : Int := if isTiny then -1074 else exp2Norm
    let shift : Int := exp2 - ulpExp2
    let qrs := if shift ≥ 0 then (sig <<< shift.toNat, false, stickyIn)
               else Arm64.rshiftWithRoundSticky (bits + 1) sig (-shift).toNat stickyIn
    let quot := qrs.1
    let roundBit := qrs.2.1
    let stickyBit := qrs.2.2
    let inc := Arm64.fpRoundIncrement sign .RNE ((quot &&& 1) != 0) roundBit stickyBit
    let qRounded := if inc then quot + 1 else quot
    let qf := if qRounded ≥ 2 ^ 53 then (qRounded >>> 1, ulpExp2 + 1) else (qRounded, ulpExp2)
    have hUlpGe : -1074 ≤ ulpExp2 := by
      by_cases hT : exp2Norm < -1074 <;> simp [ulpExp2, isTiny, hT] <;> omega
    have hExpNormLe : exp2Norm ≤ 970 := by
      by_cases hLe : exp2Norm ≤ 970
      · exact hLe
      · exfalso
        have h1 : 2 ^ (bits - 1) * 2 ^ (exp2 + 1074 + Int.ofNat k).toNat ≤ E := by
          have := Nat.mul_le_mul_right (2 ^ (exp2 + 1074 + Int.ofNat k).toNat) hBitsLo; omega
        have h2 : 2 ^ (bits - 1) * 2 ^ (exp2 + 1074 + Int.ofNat k).toNat =
            2 ^ (bits - 1 + (exp2 + 1074 + Int.ofNat k).toNat) := by rw [← Nat.pow_add]
        have h3 : 2 ^ (2097 + k) ≤ 2 ^ (bits - 1 + (exp2 + 1074 + Int.ofNat k).toNat) := by
          apply Nat.pow_le_pow_right (by omega)
          have hToN : (exp2 + 1074 + Int.ofNat k).toNat = (exp2 + 1074 + (k : Int)).toNat := rfl
          rw [hToN]; dsimp only [exp2Norm] at hLe; omega
        have h4 : 2 ^ (2097 + k) = 2 ^ 2097 * 2 ^ k := Nat.pow_add 2 2097 k
        rw [h2] at h1; rw [h4] at h3; omega
    have hUlpLe : ulpExp2 ≤ 970 := by dsimp only [ulpExp2]; split <;> omega
    have hQf2Le : qf.2 ≤ 971 := by dsimp only [qf]; split <;> omega
    have hExpSum : (bits : Int) + shift ≤ 53 := by
      by_cases hT : exp2Norm < -1074 <;> simp [shift, ulpExp2, isTiny, exp2Norm, hT] <;> omega
    have hQuotLt : quot < 2 ^ 53 := by
      by_cases hSh : shift ≥ 0
      · simp only [quot, qrs, hSh, ↓reduceIte, Nat.shiftLeft_eq]
        have h1 := Nat.mul_lt_mul_of_pos_right hBitsHi (Nat.pow_pos (a := 2) (n := shift.toNat) (by omega))
        have h2 : 2 ^ bits * 2 ^ shift.toNat = 2 ^ (bits + shift.toNat) := by rw [← Nat.pow_add]
        have h3 : 2 ^ (bits + shift.toNat) ≤ 2 ^ 53 := Nat.pow_le_pow_right (by omega) (by omega)
        rw [h2] at h1; exact Nat.lt_of_lt_of_le h1 h3
      · simp only [quot, qrs, hSh, ↓reduceIte, Arm64.rshiftWithRoundSticky]
        split
        · show 0 < 2 ^ 53; decide
        · rw [Nat.shiftRight_eq_div_pow]
          have h1 : sig < 2 ^ 53 * 2 ^ (-shift).toNat := by
            rw [← Nat.pow_add]
            exact Nat.lt_of_lt_of_le hBitsHi (Nat.pow_le_pow_right (by omega) (by omega))
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)
    have hQFinalLt : qf.1 < 2 ^ 53 := by
      dsimp only [qf]; split
      · rw [Nat.shiftRight_eq_div_pow]
        have : qRounded ≤ 2 ^ 53 := by dsimp only [qRounded]; split <;> omega
        omega
      · omega
    have hQuotGe52_of_notTiny : isTiny = false → 2 ^ 52 ≤ quot := by
      intro hNT
      have hU : ulpExp2 = exp2Norm := by simp [ulpExp2, hNT]
      have hShEq : shift = 53 - (bits : Int) := by dsimp only [shift]; rw [hU]; dsimp only [exp2Norm]; omega
      by_cases hSh : shift ≥ 0
      · simp only [quot, qrs, hSh, ↓reduceIte, Nat.shiftLeft_eq]
        have h1 := Nat.mul_le_mul_right (2 ^ shift.toNat) hBitsLo
        have h2 : 2 ^ (bits - 1) * 2 ^ shift.toNat = 2 ^ 52 := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        rw [h2] at h1; exact h1
      · simp only [quot, qrs, hSh, ↓reduceIte, Arm64.rshiftWithRoundSticky]
        have hNotGt : ¬((-shift).toNat > bits + 1) := by omega
        simp only [hNotGt, ↓reduceIte, Nat.shiftRight_eq_div_pow]
        have h1 : 2 ^ 52 * 2 ^ (-shift).toNat ≤ sig := by
          rw [← Nat.pow_add, show 52 + (-shift).toNat = bits - 1 by omega]; exact hBitsLo
        exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr h1
    have hNotOvf : ¬(qf.2 > 971) := by omega
    let rVal : BitVec 64 := BitVec.ofNat 64
      (if qf.2 > 971 then AsmCore.fpFormat64.packInf sign
       else if qf.1 < 2 ^ 52 then AsmCore.fpFormat64.packNat sign 0 qf.1
       else AsmCore.fpFormat64.packNat sign (qf.2 + 1075).toNat (qf.1 - 2 ^ 52))
    have hREq : rVal = BitVec.ofNat 64
        (if qf.1 < 2 ^ 52 then AsmCore.fpFormat64.packNat sign 0 qf.1
         else AsmCore.fpFormat64.packNat sign (qf.2 + 1075).toNat (qf.1 - 2 ^ 52)) := by
      dsimp only [rVal]; simp only [hNotOvf, ↓reduceIte]
    have hQEq : qf.1 * 2 ^ (qf.2 + 1074).toNat = qRounded * 2 ^ (ulpExp2 + 1074).toNat := by
      dsimp only [qf]; split
      · rename_i hGe
        have hQR : qRounded = 2 ^ 53 := by
          have hQ : qRounded ≤ 2 ^ 53 := by dsimp only [qRounded]; split <;> omega
          omega
        dsimp only
        rw [hQR, Nat.shiftRight_eq_div_pow, show (ulpExp2 + 1 + 1074).toNat = (ulpExp2 + 1074).toNat + 1 by omega,
          show 2 ^ 53 / 2 ^ 1 = 2 ^ 52 by decide, Nat.pow_succ 2 (ulpExp2 + 1074).toNat,
          Nat.mul_comm (2 ^ (ulpExp2 + 1074).toNat) 2, ← Nat.mul_assoc,
          show 2 ^ 52 * 2 = 2 ^ 53 by decide]
      · rfl
    have hFinAndVal :
        f64IsFinite rVal ∧ f64Sign rVal = sign ∧
        f64Val rVal = (if sign then -Int.ofNat (qRounded * 2 ^ (ulpExp2 + 1074).toNat)
                       else Int.ofNat (qRounded * 2 ^ (ulpExp2 + 1074).toNat)) := by
      rw [hREq]
      by_cases hSub : qf.1 < 2 ^ 52
      · simp only [hSub, ↓reduceIte]
        have ⟨hS, hF, _⟩ := packNat64_props sign 0 qf.1 (by omega) hSub
        have ⟨hFin, hVal⟩ := hF (by omega)
        have hTinyMust : isTiny = true := by
          cases hT : isTiny
          · exfalso
            have hQGe := hQuotGe52_of_notTiny hT
            have hQfGe : 2 ^ 52 ≤ qf.1 := by
              dsimp only [qf]; split
              · rw [Nat.shiftRight_eq_div_pow]; omega
              · dsimp only [qRounded]; split <;> omega
            omega
          · rfl
        have hQf2Eq : qf.2 = -1074 := by
          have hU : ulpExp2 = -1074 := by simp [ulpExp2, hTinyMust]
          dsimp only [qf] at hSub ⊢; split at hSub
          · rw [Nat.shiftRight_eq_div_pow] at hSub; omega
          · rename_i hLt; simp only [hLt, ↓reduceIte]; exact hU
        have hEqFinal : qf.1 = qRounded * 2 ^ (ulpExp2 + 1074).toNat := by
          rw [← hQEq, show (qf.2 + 1074).toNat = 0 by omega]; simp
        exact ⟨hFin, hS, by rw [hVal, hEqFinal]; simp⟩
      · simp only [hSub, ↓reduceIte]
        have hB : (qf.2 + 1075).toNat < 2047 := by omega
        have hBNe0 : (qf.2 + 1075).toNat ≠ 0 := by
          have : -1074 ≤ qf.2 := by dsimp only [qf]; split <;> omega
          omega
        have hFrac : qf.1 - 2 ^ 52 < 2 ^ 52 := by omega
        have ⟨hS, hF, _⟩ := packNat64_props sign (qf.2 + 1075).toNat (qf.1 - 2 ^ 52) (by omega) hFrac
        have ⟨hFin, hVal⟩ := hF hB
        refine ⟨hFin, hS, ?_⟩
        rw [hVal]; simp only [hBNe0, ↓reduceIte]
        rw [show 2 ^ 52 + (qf.1 - 2 ^ 52) = qf.1 by omega,
          show (qf.2 + 1075).toNat - 1 = (qf.2 + 1074).toNat by omega, hQEq]
    rcases hFinAndVal with ⟨hFin, hSign, hValEq⟩
    change f64IsFinite rVal ∧ f64Sign rVal = sign ∧
      f64Val rVal = (if sign then -Int.ofNat (f64Val rVal).natAbs else Int.ofNat (f64Val rVal).natAbs) ∧
      (E < 2 ^ 52 * 2 ^ k → 2 * Int.natAbs (Int.ofNat ((f64Val rVal).natAbs * 2 ^ k) - Int.ofNat E) ≤ 2 ^ k) ∧
      (2 ^ 52 * 2 ^ k ≤ E → 2 ^ 53 * Int.natAbs (Int.ofNat ((f64Val rVal).natAbs * 2 ^ k) - Int.ofNat E) ≤ E) ∧
      (stickyIn = false → -1074 ≤ exp2 → sig < 2 ^ 53 → (f64Val rVal).natAbs * 2 ^ k = E)
    have hNatAbs : (f64Val rVal).natAbs = qRounded * 2 ^ (ulpExp2 + 1074).toNat := by
      rw [hValEq]; cases sign <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    have hValSign : f64Val rVal = (if sign then -Int.ofNat (f64Val rVal).natAbs else Int.ofNat (f64Val rVal).natAbs) := by
      rw [hNatAbs]; exact hValEq
    let u : Nat := 2 ^ ((ulpExp2 + 1074).toNat + k)
    have hErr : 2 * Int.natAbs (Int.ofNat ((f64Val rVal).natAbs * 2 ^ k) - Int.ofNat E) ≤ u := by
      rw [hNatAbs, Nat.mul_assoc, ← Nat.pow_add]
      change 2 * Int.natAbs (Int.ofNat (qRounded * u) - Int.ofNat E) ≤ u
      by_cases hSh : shift ≥ 0
      · have hStFalse : stickyIn = false := by
          rcases hStickySmall with hF | hBig
          · exact hF
          · exfalso
            have hBitsGe55 : 55 ≤ bits := by
              by_cases hGe : 55 ≤ bits
              · exact hGe
              · exfalso
                have hP : 2 ^ bits ≤ 2 ^ 54 := Nat.pow_le_pow_right (by omega) (by omega)
                omega
            omega
        have hD0 : δ = 0 := by rw [hStFalse] at hSticky; simp at hSticky; omega
        have hQR : qRounded = sig * 2 ^ shift.toNat := by
          simp [qRounded, inc, Arm64.fpRoundIncrement, roundBit, quot, qrs, hSh, Nat.shiftLeft_eq]
        have hEq : qRounded * u = E := by
          dsimp only [E, u]; rw [hQR, hD0, Nat.add_zero, Nat.mul_assoc, ← Nat.pow_add]
          congr 1; apply congrArg (2 ^ ·); simp only [Int.ofNat_eq_natCast] at hExpK ⊢; omega
        rw [hEq]; simp
      · let rsh := (-shift).toNat
        have hPowEq : (ulpExp2 + 1074).toNat + k = (exp2 + 1074 + Int.ofNat k).toNat + rsh := by
          simp only [Int.ofNat_eq_natCast] at hExpK ⊢; omega
        have hUEq : u = 2 ^ (exp2 + 1074 + Int.ofNat k).toNat * 2 ^ rsh := by
          dsimp only [u]; rw [hPowEq, Nat.pow_add]
        have hTwoPow : 2 ^ rsh = 2 * 2 ^ (rsh - 1) := by
          calc 2 ^ rsh = 2 ^ ((rsh - 1) + 1) := congrArg (2 ^ ·) (by omega)
            _ = 2 * 2 ^ (rsh - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hHalfU : u = 2 * (2 ^ (exp2 + 1074 + Int.ofNat k).toNat * 2 ^ (rsh - 1)) := by
          rw [hUEq, hTwoPow, Nat.mul_left_comm]
        by_cases hBigRsh : rsh > bits + 1
        · have hQR0 : qRounded = 0 := by
            simp [qRounded, inc, Arm64.fpRoundIncrement, roundBit, quot, qrs, hSh,
              Arm64.rshiftWithRoundSticky, rsh, hBigRsh]
          rw [hQR0, Nat.zero_mul]
          have h1 : E < 2 ^ bits * 2 ^ (exp2 + 1074 + Int.ofNat k).toNat := by
            have := Nat.mul_le_mul_right (2 ^ (exp2 + 1074 + Int.ofNat k).toNat) hBitsHi
            dsimp only [E]; rw [Nat.succ_mul] at this; omega
          have h2 : 2 * (2 ^ bits * 2 ^ (exp2 + 1074 + Int.ofNat k).toNat) ≤ u := by
            rw [hUEq]
            have hP : 2 * 2 ^ bits ≤ 2 ^ rsh := by
              rw [show 2 * 2 ^ bits = 2 ^ (bits + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
              exact Nat.pow_le_pow_right (by omega) (by omega)
            have := Nat.mul_le_mul_right (2 ^ (exp2 + 1074 + Int.ofNat k).toNat) hP
            rw [Nat.mul_assoc] at this; rw [Nat.mul_comm (2 ^ (exp2 + 1074 + Int.ofNat k).toNat)]; exact this
          have hAbs0 : Int.natAbs (Int.ofNat 0 - Int.ofNat E) = E := by
            change Int.natAbs (0 - Int.ofNat E) = E
            simp only [Int.zero_sub, Int.ofNat_eq_natCast, Int.natAbs_neg, Int.natAbs_natCast]
          rw [hAbs0]; omega
        · have hQEq' : quot = sig / 2 ^ rsh := by
            simp [quot, qrs, hSh, Arm64.rshiftWithRoundSticky, rsh, hBigRsh, Nat.shiftRight_eq_div_pow]
          have hDivRem : sig = quot * 2 ^ rsh + sig % 2 ^ rsh := by
            rw [hQEq']; exact (Nat.div_add_mod' sig (2 ^ rsh)).symm
          let rem := sig % 2 ^ rsh
          have hRemLt : rem < 2 ^ rsh := Nat.mod_lt _ (Nat.pow_pos (by omega))
          let remScaled := rem * 2 ^ (exp2 + 1074 + Int.ofNat k).toNat + δ
          have hEDecomp : E = quot * u + remScaled := by
            dsimp only [E, remScaled]; rw [hUEq, hDivRem, Nat.add_mul, Nat.mul_assoc,
              Nat.mul_comm (2 ^ rsh) (2 ^ (exp2 + 1074 + Int.ofNat k).toNat), ← Nat.mul_assoc, Nat.add_assoc]
          have hSigDecomp : sig = rem + 2 ^ (rsh - 1) * (quot * 2) := by
            calc sig = quot * (2 * 2 ^ (rsh - 1)) + rem := by rw [← hTwoPow]; exact hDivRem
              _ = rem + 2 ^ (rsh - 1) * (quot * 2) := by
                rw [Nat.add_comm, ← Nat.mul_assoc, Nat.mul_comm (quot * 2)]
          have hRBitIff : roundBit = decide (2 ^ (rsh - 1) ≤ rem) := by
            have hEq : roundBit = (((sig >>> (rsh - 1)) &&& 1) != 0) := by
              simp [roundBit, qrs, hSh, Arm64.rshiftWithRoundSticky, rsh, hBigRsh]
            rw [hEq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
            have hRemLt2 : rem < 2 ^ (rsh - 1) * 2 := by rw [Nat.mul_comm, ← hTwoPow]; exact hRemLt
            have h3 : rem / 2 ^ (rsh - 1) < 2 := Nat.div_lt_of_lt_mul hRemLt2
            have hMod : sig / 2 ^ (rsh - 1) % 2 = rem / 2 ^ (rsh - 1) := by
              rw [hSigDecomp, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h3]
            rw [hMod]
            by_cases hGe : 2 ^ (rsh - 1) ≤ rem
            · have := (Nat.le_div_iff_mul_le (Nat.pow_pos (a := 2) (n := rsh - 1) (by omega))).mpr
                (by rw [Nat.one_mul]; exact hGe)
              simp [show rem / 2 ^ (rsh - 1) = 1 by omega, hGe]
            · simp [Nat.div_eq_of_lt (by omega : rem < 2 ^ (rsh - 1)), hGe]
          have hSBitIff : stickyBit = decide (0 < rem % 2 ^ (rsh - 1) ∨ 0 < δ) := by
            have hEq : stickyBit = (((sig &&& ((1 <<< (rsh - 1)) - 1)) != 0) || stickyIn) := by
              simp [stickyBit, qrs, hSh, Arm64.rshiftWithRoundSticky, rsh, hBigRsh]
            rw [hEq, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, hSticky,
              hSigDecomp, Nat.add_mul_mod_self_left]
            by_cases h1 : 0 < rem % 2 ^ (rsh - 1) <;> by_cases h2 : 0 < δ <;> simp [h1, h2] <;> omega
          by_cases hR : 2 ^ (rsh - 1) ≤ rem
          · have hRBt : roundBit = true := by simp [hRBitIff, hR]
            by_cases hExactHalf : rem = 2 ^ (rsh - 1) ∧ δ = 0
            · have hRS : 2 * remScaled = u := by
                dsimp only [remScaled]; rw [hExactHalf.1, hExactHalf.2, Nat.add_zero, hHalfU, Nat.mul_comm (2 ^ (rsh - 1))]
              dsimp only [qRounded]; split
              · rw [hEDecomp, Nat.add_mul, Nat.one_mul]; simp only [Int.ofNat_eq_natCast]; omega
              · rw [hEDecomp]; simp only [Int.ofNat_eq_natCast]; omega
            · have hSBt : stickyBit = true := by
                rw [hSBitIff]; simp only [decide_eq_true_eq]
                by_cases hD : 0 < δ
                · exact Or.inr hD
                · left
                  have hGt : 2 ^ (rsh - 1) < rem := by
                    have hNe : rem ≠ 2 ^ (rsh - 1) := fun h => hExactHalf ⟨h, by omega⟩; omega
                  have : rem % 2 ^ (rsh - 1) = rem - 2 ^ (rsh - 1) := by
                    have hsub : rem = (rem - 2 ^ (rsh - 1)) + 2 ^ (rsh - 1) * 1 := by omega
                    have hRemSubLt : rem - 2 ^ (rsh - 1) < 2 ^ (rsh - 1) := by omega
                    have hmod := congrArg (· % 2 ^ (rsh - 1)) hsub
                    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hRemSubLt] at hmod
                    exact hmod
                  omega
              have hQR1 : qRounded = quot + 1 := by simp [qRounded, inc, Arm64.fpRoundIncrement, hRBt, hSBt]
              rw [hQR1, hEDecomp, Nat.add_mul, Nat.one_mul]
              have hRSGe : u ≤ 2 * remScaled := by
                dsimp only [remScaled]; rw [hHalfU]
                have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2 ^ (exp2 + 1074 + Int.ofNat k).toNat) hR)
                rw [Nat.mul_comm (2 ^ (rsh - 1))] at this; omega
              have hRSLt : remScaled < u := by
                rw [hUEq]; have := Nat.mul_le_mul_right (2 ^ (exp2 + 1074 + Int.ofNat k).toNat) hRemLt
                dsimp only [remScaled]; rw [Nat.succ_mul] at this
                rw [Nat.mul_comm (2 ^ rsh)] at this; omega
              simp only [Int.ofNat_eq_natCast]; omega
          · have hQR0 : qRounded = quot := by
              simp [qRounded, inc, Arm64.fpRoundIncrement, hRBitIff, hR]
            rw [hQR0, hEDecomp]
            have hRSLt : 2 * remScaled ≤ u := by
              dsimp only [remScaled]; rw [hHalfU]
              have := Nat.mul_le_mul_right (2 ^ (exp2 + 1074 + Int.ofNat k).toNat) (show rem + 1 ≤ 2 ^ (rsh - 1) by omega)
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (rsh - 1))] at this
              have h2 := Nat.mul_le_mul_left 2 this; omega
            simp only [Int.ofNat_eq_natCast]; omega
    refine ⟨hFin, hSign, hValSign, ?_, ?_, ?_⟩
    · intro hELt
      have hTin : isTiny = true := by
        cases hT : isTiny
        · exfalso
          have hGe : -1074 ≤ exp2Norm := by
            have hNotLt : ¬(exp2Norm < -1074) := fun hLt => by
              have : isTiny = true := by simp [isTiny, hLt]
              rw [this] at hT; cases hT
            omega
          have h1 : 2 ^ (bits - 1) * 2 ^ (exp2 + 1074 + Int.ofNat k).toNat ≤ E := by
            have := Nat.mul_le_mul_right (2 ^ (exp2 + 1074 + Int.ofNat k).toNat) hBitsLo; omega
          have h2 : 2 ^ 52 * 2 ^ k ≤ 2 ^ (bits - 1) * 2 ^ (exp2 + 1074 + Int.ofNat k).toNat := by
            rw [← Nat.pow_add, ← Nat.pow_add]
            apply Nat.pow_le_pow_right (by omega)
            simp only [Int.ofNat_eq_natCast] at hExpK ⊢; dsimp only [exp2Norm] at hGe; omega
          omega
        · rfl
      have hUEq : u = 2 ^ k := by dsimp only [u]; rw [show ulpExp2 = -1074 by simp [ulpExp2, hTin]]; simp
      rwa [hUEq] at hErr
    · intro hEGe
      have h52U : 2 ^ 52 * u ≤ E := by
        by_cases hT : isTiny = true
        · rw [show u = 2 ^ k by dsimp only [u]; rw [show ulpExp2 = -1074 by simp [ulpExp2, hT]]; simp]
          exact hEGe
        · have hU : ulpExp2 = exp2Norm := by simp [ulpExp2, hT]
          have h1 : 2 ^ (bits - 1) * 2 ^ (exp2 + 1074 + Int.ofNat k).toNat ≤ E := by
            have := Nat.mul_le_mul_right (2 ^ (exp2 + 1074 + Int.ofNat k).toNat) hBitsLo; omega
          have h2 : 2 ^ 52 * u = 2 ^ (bits - 1) * 2 ^ (exp2 + 1074 + Int.ofNat k).toNat := by
            dsimp only [u]; rw [← Nat.pow_add, ← Nat.pow_add]
            apply congrArg (2 ^ ·); simp only [Int.ofNat_eq_natCast] at hExpK ⊢
            rw [hU]; dsimp only [exp2Norm]; omega
          omega
      have hErr52 := Nat.mul_le_mul_left (2 ^ 52) hErr
      rw [← Nat.mul_assoc, show 2 ^ 52 * 2 = 2 ^ 53 by decide] at hErr52
      exact Nat.le_trans hErr52 h52U
    · intro hStF hExpGe hSigLt53
      have hD0 : δ = 0 := by rw [hStF] at hSticky; simp at hSticky; omega
      have hBitsLe53 : bits ≤ 53 := by
        by_cases hLe : Nat.log2 sig ≤ 52
        · omega
        · exfalso
          have hP : 2 ^ 53 ≤ 2 ^ Nat.log2 sig := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have hShGe : shift ≥ 0 := by
        dsimp only [shift, ulpExp2, exp2Norm]; split <;> omega
      have hQR : qRounded = sig * 2 ^ shift.toNat := by
        simp [qRounded, inc, Arm64.fpRoundIncrement, roundBit, quot, qrs, hShGe, Nat.shiftLeft_eq]
      dsimp only [E]
      rw [hNatAbs, hQR, hD0, Nat.add_zero]
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; apply congrArg (2 ^ ·); simp only [Int.ofNat_eq_natCast] at hExpK ⊢; omega

/-! ### Public `fpAdd64`, `fpSub64`, `fpMul64`, `fpFma64`, `evalFpCmp64` Lemmas -/

private theorem processNaNs2_64_none {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b) :
    Arm64.processNaNs2 AsmCore.fpFormat64 a b = none := by
  unfold Arm64.processNaNs2
  rcases unpackFp64_finite_elim ha with ⟨_, huA, _⟩ | ⟨_, _, _, huA, _⟩ <;>
  rcases unpackFp64_finite_elim hb with ⟨_, huB, _⟩ | ⟨_, _, _, huB, _⟩ <;>
  simp [huA, huB]

private theorem roundDyadic64_add_case (s : Bool) (sig : Nat) (expAl : Int) (st : Bool) (δ : Nat)
    (v : Int) (hPosE : 0 < sig * 2 ^ (expAl + 1074).toNat + δ)
    (hV : v = if s then -Int.ofNat (sig * 2 ^ (expAl + 1074).toNat + δ)
              else Int.ofNat (sig * 2 ^ (expAl + 1074).toNat + δ))
    (hExpAl : -1074 ≤ expAl) (hDLt : δ < 2 ^ (expAl + 1074).toNat)
    (hStEq : st = decide (0 < δ)) (hSmall : st = false ∨ 2 ^ 54 ≤ sig) :
    let r := BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE s sig expAl st).1
    f64IsNaN r = false ∧
    (0 < v → f64Sign r = false) ∧
    (v < 0 → f64Sign r = true) ∧
    (Int.natAbs v < 2 ^ 2097 →
      f64IsFinite r ∧ (v = 0 → f64Val r = 0) ∧ (v ≠ 0 → f64Sign r = decide (v < 0)) ∧
      2 ^ 53 * Int.natAbs (f64Val r - v) ≤ Int.natAbs v) := by
  intro r
  have ⟨hN, hS⟩ := roundDyadic64_not_nan_sign s sig expAl st
  refine ⟨hN, ?_, ?_, ?_⟩
  · intro hP; rw [hS]; rw [hV] at hP; cases s
    · rfl
    · exfalso; simp only [↓reduceIte, Int.ofNat_eq_natCast] at hP; omega
  · intro hNg; rw [hS]; rw [hV] at hNg; cases s
    · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at hNg; omega
    · rfl
  · intro hLe
    have hE0 : (expAl + 1074 + Int.ofNat 0).toNat = (expAl + 1074).toNat := by
      change (expAl + 1074 + 0).toNat = _; rw [Int.add_zero]
    have hNatEq : Int.natAbs v = sig * 2 ^ (expAl + 1074).toNat + δ := by
      rw [hV]; cases s <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    have hNoOv : sig * 2 ^ (expAl + 1074 + Int.ofNat 0).toNat + δ < 2 ^ 2097 * 2 ^ 0 := by
      rw [hE0, Nat.pow_zero, Nat.mul_one, ← hNatEq]; exact hLe
    have ⟨hFin, hSign, hValS, hTinyB, hNormB, _⟩ := roundDyadic64_val_bound s sig expAl st 0 δ
      (by change 0 ≤ expAl + 1074 + 0; omega)
      (by rw [hE0]; exact hDLt) hStEq hSmall hNoOv
    refine ⟨hFin, fun hz => by exfalso; rw [hV] at hz; cases s <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at hz <;> omega,
      fun _ => by
        rw [hSign, hV]; cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
          exact (decide_eq_false (by omega)).symm
        · simp only [↓reduceIte, Int.ofNat_eq_natCast]
          exact (decide_eq_true (by omega)).symm, ?_⟩
    have hDiff : Int.natAbs (f64Val r - v) =
        Int.natAbs (Int.ofNat ((f64Val r).natAbs * 2 ^ 0) -
          Int.ofNat (sig * 2 ^ (expAl + 1074 + Int.ofNat 0).toNat + δ)) := by
      rw [hValS, hV, hE0, Nat.pow_zero, Nat.mul_one]
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] <;> omega
    rw [hNatEq, hDiff]
    by_cases hT : sig * 2 ^ (expAl + 1074 + Int.ofNat 0).toNat + δ < 2 ^ 52 * 2 ^ 0
    · have hB := hTinyB hT
      simp only [Nat.pow_zero] at hB
      have hZ : Int.natAbs (Int.ofNat ((f64Val r).natAbs * 2 ^ 0) -
          Int.ofNat (sig * 2 ^ (expAl + 1074 + Int.ofNat 0).toNat + δ)) = 0 := by
        simp only [Nat.pow_zero]
        have : 2 * Int.natAbs (Int.ofNat ((f64Val r).natAbs * 1) -
            Int.ofNat (sig * 2 ^ (expAl + 1074 + Int.ofNat 0).toNat + δ)) ≤ 1 := hB
        omega
      rw [hZ]; simp
    · have hB := hNormB (by omega)
      simpa only [hE0] using hB

private theorem addFiniteDyadic64_ordered
    (s1 : Bool) (m1 : Nat) (e1 : Int) (s2 : Bool) (m2 : Nat) (e2 : Int)
    (hGe : e1 ≥ e2) (hm1 : 0 < m1 ∧ m1 < 2 ^ 53) (hm2 : 0 < m2 ∧ m2 < 2 ^ 53)
    (he1 : -1074 ≤ e1) (he2 : -1074 ≤ e2)
    (hN1 : e1 = -1074 ∨ 2 ^ 52 ≤ m1) :
    let v1 : Int := if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 1074).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 1074).toNat)
    let v2 : Int := if s2 then -Int.ofNat (m2 * 2 ^ (e2 + 1074).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 1074).toNat)
    let r := BitVec.ofNat 64 (Arm64.addFiniteDyadic AsmCore.fpFormat64 .RNE s1 m1 e1 s2 m2 e2).1
    f64IsNaN r = false ∧
    (0 < v1 + v2 → f64Sign r = false) ∧
    (v1 + v2 < 0 → f64Sign r = true) ∧
    (Int.natAbs (v1 + v2) < 2 ^ 2097 →
      f64IsFinite r ∧ (v1 + v2 = 0 → f64Val r = 0) ∧ (v1 + v2 ≠ 0 → f64Sign r = decide (v1 + v2 < 0)) ∧
      2 ^ 53 * Int.natAbs (f64Val r - (v1 + v2)) ≤ Int.natAbs (v1 + v2)) := by
  intro v1 v2 r
  let diff : Nat := (e1 - e2).toNat
  let maxShift : Nat := 2 * 52 + 6
  let tup :=
    if diff ≤ maxShift then (m1 <<< diff, m2, e2, false)
    else
      let rsh := diff - maxShift
      let m2Sh := if rsh > 256 then 0 else m2 >>> rsh
      let s := if rsh > 256 then (m2 != 0) else (m2 &&& ((1 <<< rsh) - 1)) != 0
      (m1 <<< maxShift, m2Sh, e1 - Int.ofNat maxShift, s)
  let m1Al := tup.1; let m2Al := tup.2.1; let expAl := tup.2.2.1; let st := tup.2.2.2
  have hREq0 : r = BitVec.ofNat 64
      (if s1 == s2 then Arm64.roundDyadic AsmCore.fpFormat64 .RNE s1 (m1Al + m2Al) expAl st
       else if !st then
         if m1Al == m2Al then (AsmCore.fpFormat64.packZero false, 0#32)
         else if m1Al > m2Al then Arm64.roundDyadic AsmCore.fpFormat64 .RNE s1 (m1Al - m2Al) expAl false
         else Arm64.roundDyadic AsmCore.fpFormat64 .RNE s2 (m2Al - m1Al) expAl false
       else Arm64.roundDyadic AsmCore.fpFormat64 .RNE s1 (m1Al - m2Al - 1) expAl true).1 := by
    dsimp only [r]; unfold Arm64.addFiniteDyadic; simp only [hGe, ↓reduceIte, AsmCore.fpFormat64]; rfl
  have hAlign : ∃ δ : Nat, -1074 ≤ expAl ∧ δ < 2 ^ (expAl + 1074).toNat ∧ st = decide (0 < δ) ∧
      m1 * 2 ^ (e1 + 1074).toNat = m1Al * 2 ^ (expAl + 1074).toNat ∧
      m2 * 2 ^ (e2 + 1074).toNat = m2Al * 2 ^ (expAl + 1074).toNat + δ ∧
      (st = true → 2 ^ 162 ≤ m1Al ∧ m2Al < 2 ^ 52) := by
    by_cases hD : diff ≤ maxShift
    · refine ⟨0, ?_⟩
      simp only [m1Al, m2Al, expAl, st, tup, hD, ↓reduceIte, Nat.shiftLeft_eq]
      exact ⟨he2, Nat.pow_pos (by omega), rfl, by rw [Nat.mul_assoc, ← Nat.pow_add]; congr 1; exact congrArg (2 ^ ·) (by omega),
        by simp, fun h => by cases h⟩
    · have hM1Ge : 2 ^ 52 ≤ m1 := by
        rcases hN1 with h | h
        · omega
        · exact h
      have hMax110 : Int.ofNat maxShift = 110 := rfl
      have hM1AlGe : 2 ^ 162 ≤ m1 * 2 ^ maxShift := by
        have : 2 ^ 52 * 2 ^ maxShift = 2 ^ 162 := by decide
        have := Nat.mul_le_mul_right (2 ^ maxShift) hM1Ge; omega
      have hM1Eq : m1 * 2 ^ (e1 + 1074).toNat = m1 * 2 ^ maxShift * 2 ^ (e1 - Int.ofNat maxShift + 1074).toNat := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 1; apply congrArg (2 ^ ·); rw [hMax110]; omega
      let rsh := diff - maxShift
      by_cases hR256 : rsh > 256
      · refine ⟨m2 * 2 ^ (e2 + 1074).toNat, ?_⟩
        have hR256' : (diff - maxShift > 256) := hR256
        simp only [m1Al, m2Al, expAl, st, tup, hD, hR256', ↓reduceIte, Nat.shiftLeft_eq]
        rw [Nat.zero_mul, Nat.zero_add]
        have hM2Pos := Nat.mul_pos hm2.1 (Nat.pow_pos (a := 2) (n := (e2 + 1074).toNat) (by omega))
        have hM2Lt : m2 * 2 ^ (e2 + 1074).toNat < 2 ^ (e1 - Int.ofNat maxShift + 1074).toNat := by
          have h1 := Nat.mul_lt_mul_of_pos_right hm2.2 (Nat.pow_pos (a := 2) (n := (e2 + 1074).toNat) (by omega))
          have h2 : 2 ^ 53 * 2 ^ (e2 + 1074).toNat = 2 ^ (53 + (e2 + 1074).toNat) := by rw [← Nat.pow_add]
          have h3 : 2 ^ (53 + (e2 + 1074).toNat) ≤ 2 ^ (e1 - Int.ofNat maxShift + 1074).toNat := by
            apply Nat.pow_le_pow_right (by omega); rw [hMax110]; omega
          rw [h2] at h1; exact Nat.lt_of_lt_of_le h1 h3
        exact ⟨by rw [hMax110]; omega, hM2Lt, by simp [show (m2 != 0) = true by simp; omega, hM2Pos], hM1Eq, rfl,
          fun _ => ⟨hM1AlGe, by decide⟩⟩
      · refine ⟨(m2 % 2 ^ rsh) * 2 ^ (e2 + 1074).toNat, ?_⟩
        have hR256' : ¬(diff - maxShift > 256) := hR256
        simp only [m1Al, m2Al, expAl, st, tup, hD, hR256', ↓reduceIte, Nat.shiftRight_eq_div_pow,
          Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
        have hPowEq : (e1 - Int.ofNat maxShift + 1074).toNat = rsh + (e2 + 1074).toNat := by rw [hMax110]; omega
        have hDLt : (m2 % 2 ^ rsh) * 2 ^ (e2 + 1074).toNat < 2 ^ (e1 - Int.ofNat maxShift + 1074).toNat := by
          rw [hPowEq, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
        have hM2Eq : m2 * 2 ^ (e2 + 1074).toNat =
            (m2 / 2 ^ rsh) * 2 ^ (e1 - Int.ofNat maxShift + 1074).toNat +
            (m2 % 2 ^ rsh) * 2 ^ (e2 + 1074).toNat := by
          rw [hPowEq, Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul]
          congr 1; exact (Nat.div_add_mod' m2 (2 ^ rsh)).symm
        have hStEq : (m2 % 2 ^ rsh != 0) = decide (0 < (m2 % 2 ^ rsh) * 2 ^ (e2 + 1074).toNat) := by
          have hP := Nat.pow_pos (a := 2) (n := (e2 + 1074).toNat) (by omega)
          by_cases h0 : m2 % 2 ^ rsh = 0
          · simp [h0]
          · simp [h0, Nat.mul_pos (by omega : 0 < m2 % 2 ^ rsh) hP]
        have hM2ShLt : m2 / 2 ^ rsh < 2 ^ 52 := by
          have h1 : 2 ^ 1 ≤ 2 ^ rsh := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : m2 < 2 ^ 52 * 2 ^ rsh := by have := Nat.mul_le_mul_left (2 ^ 52) h1; omega
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
        exact ⟨by rw [hMax110]; omega, hDLt, hStEq, hM1Eq, hM2Eq, fun _ => ⟨hM1AlGe, hM2ShLt⟩⟩
  rcases hAlign with ⟨δ, hExpAl, hDLt, hStEq, hU1, hU2, hStBig⟩
  have hMag1Pos := Nat.mul_pos hm1.1 (Nat.pow_pos (a := 2) (n := (e1 + 1074).toNat) (by omega))
  have hMag2Pos := Nat.mul_pos hm2.1 (Nat.pow_pos (a := 2) (n := (e2 + 1074).toNat) (by omega))
  by_cases hSame : s1 = s2
  · subst hSame
    have hSumEq : (m1Al + m2Al) * 2 ^ (expAl + 1074).toNat + δ =
        m1 * 2 ^ (e1 + 1074).toNat + m2 * 2 ^ (e2 + 1074).toNat := by
      rw [Nat.add_mul, ← hU1, hU2]; omega
    have hVSum : v1 + v2 = if s1 then -Int.ofNat ((m1Al + m2Al) * 2 ^ (expAl + 1074).toNat + δ)
                           else Int.ofNat ((m1Al + m2Al) * 2 ^ (expAl + 1074).toNat + δ) := by
      dsimp only [v1, v2]; rw [hSumEq]
      cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] <;> omega
    have hSmall : st = false ∨ 2 ^ 54 ≤ m1Al + m2Al := by
      cases hst : st
      · left; rfl
      · right; have := hStBig hst; omega
    have hR := roundDyadic64_add_case s1 (m1Al + m2Al) expAl st δ (v1 + v2) (by omega) hVSum hExpAl hDLt hStEq hSmall
    have hREq : r = BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE s1 (m1Al + m2Al) expAl st).1 := by
      rw [hREq0]; simp only [beq_self_eq_true, ↓reduceIte]
    rwa [hREq]
  · have hS2Eq : s2 = !s1 := by cases s1 <;> cases s2 <;> simp_all
    have hNeq : (s1 == s2) = false := beq_false_of_ne hSame
    by_cases hSt : st = false
    · have hD0 : δ = 0 := by rw [hSt] at hStEq; simp at hStEq; omega
      have hM2Pure : m2 * 2 ^ (e2 + 1074).toNat = m2Al * 2 ^ (expAl + 1074).toNat := by rw [hU2, hD0, Nat.add_zero]
      by_cases hEq : m1Al = m2Al
      · have hV0 : v1 + v2 = 0 := by
          dsimp only [v1, v2]; rw [hU1, hM2Pure, hEq, hS2Eq]
          cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, Int.ofNat_eq_natCast] <;> omega
        have hREq : r = BitVec.ofNat 64 (AsmCore.fpFormat64.packNat false 0 0) := by
          rw [hREq0]; simp only [hNeq, hSt, hEq, beq_self_eq_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte]; rfl
        have ⟨_, hF, _⟩ := packNat64_props false 0 0 (by omega) (by decide)
        have ⟨hFin, hVal⟩ := hF (by omega)
        rw [hREq, hV0]
        have hVal0 : f64Val (BitVec.ofNat 64 (AsmCore.fpFormat64.packNat false 0 0)) = 0 := by rw [hVal]; simp
        exact ⟨f64IsFinite_not_nan hFin, fun h => by omega, fun h => by omega,
          fun _ => ⟨hFin, fun _ => hVal0, fun h => (h rfl).elim, by rw [hVal0]; simp⟩⟩
      · by_cases hGt : m1Al > m2Al
        · have hVSum : v1 + v2 = if s1 then -Int.ofNat ((m1Al - m2Al) * 2 ^ (expAl + 1074).toNat + 0)
                                 else Int.ofNat ((m1Al - m2Al) * 2 ^ (expAl + 1074).toNat + 0) := by
            have hGtM := Nat.mul_lt_mul_of_pos_right hGt (Nat.pow_pos (a := 2) (n := (expAl + 1074).toNat) (by omega))
            rw [Nat.add_zero, Nat.sub_mul, ← hU1, ← hM2Pure]; dsimp only [v1, v2]; rw [hS2Eq]
            cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, Int.ofNat_eq_natCast] <;> omega
          have hR := roundDyadic64_add_case s1 (m1Al - m2Al) expAl false 0 (v1 + v2)
            (by rw [Nat.add_zero]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
            hVSum hExpAl (Nat.pow_pos (by omega)) rfl (Or.inl rfl)
          have hREq : r = BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE s1 (m1Al - m2Al) expAl false).1 := by
            rw [hREq0]; simp only [hNeq, hSt, beq_false_of_ne hEq, hGt, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
          rwa [hREq]
        · have hVSum : v1 + v2 = if s2 then -Int.ofNat ((m2Al - m1Al) * 2 ^ (expAl + 1074).toNat + 0)
                                 else Int.ofNat ((m2Al - m1Al) * 2 ^ (expAl + 1074).toNat + 0) := by
            have hGtM := Nat.mul_lt_mul_of_pos_right (show m1Al < m2Al by omega) (Nat.pow_pos (a := 2) (n := (expAl + 1074).toNat) (by omega))
            rw [Nat.add_zero, Nat.sub_mul, ← hU1, ← hM2Pure]; dsimp only [v1, v2]; rw [hS2Eq]
            cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, Int.ofNat_eq_natCast] <;> omega
          have hR := roundDyadic64_add_case s2 (m2Al - m1Al) expAl false 0 (v1 + v2)
            (by rw [Nat.add_zero]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
            hVSum hExpAl (Nat.pow_pos (by omega)) rfl (Or.inl rfl)
          have hREq : r = BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE s2 (m2Al - m1Al) expAl false).1 := by
            rw [hREq0]; simp only [hNeq, hSt, beq_false_of_ne hEq, hGt, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
          rwa [hREq]
    · have hStT : st = true := by
        cases h : st
        · exact (hSt h).elim
        · rfl
      have ⟨hM1Big, hM2Small⟩ := hStBig hStT
      have hDPos : 0 < δ := by rw [hStT] at hStEq; simp at hStEq; exact hStEq
      let δ' := 2 ^ (expAl + 1074).toNat - δ
      have hSubEq : (m1Al - m2Al - 1) * 2 ^ (expAl + 1074).toNat + δ' =
          m1 * 2 ^ (e1 + 1074).toNat - m2 * 2 ^ (e2 + 1074).toNat := by
        rw [hU1, hU2]
        have h1 : m1Al * 2 ^ (expAl + 1074).toNat =
            (m1Al - m2Al - 1) * 2 ^ (expAl + 1074).toNat + m2Al * 2 ^ (expAl + 1074).toNat +
              2 ^ (expAl + 1074).toNat := by
          have : m1Al = (m1Al - m2Al - 1) + m2Al + 1 := by omega
          calc m1Al * 2 ^ (expAl + 1074).toNat
            _ = ((m1Al - m2Al - 1) + m2Al + 1) * 2 ^ (expAl + 1074).toNat := congrArg (· * _) this
            _ = (m1Al - m2Al - 1) * 2 ^ (expAl + 1074).toNat + m2Al * 2 ^ (expAl + 1074).toNat +
                  2 ^ (expAl + 1074).toNat := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      have hGtM : m2 * 2 ^ (e2 + 1074).toNat < m1 * 2 ^ (e1 + 1074).toNat := by
        rw [hU1, hU2]
        have := Nat.mul_le_mul_right (2 ^ (expAl + 1074).toNat) (show m2Al + 1 ≤ m1Al by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hVSum : v1 + v2 = if s1 then -Int.ofNat ((m1Al - m2Al - 1) * 2 ^ (expAl + 1074).toNat + δ')
                             else Int.ofNat ((m1Al - m2Al - 1) * 2 ^ (expAl + 1074).toNat + δ') := by
        dsimp only [v1, v2]; rw [hSubEq, hS2Eq]
        cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, Int.ofNat_eq_natCast] <;> omega
      have hR := roundDyadic64_add_case s1 (m1Al - m2Al - 1) expAl true δ' (v1 + v2)
        (by omega) hVSum hExpAl (by omega) (by simp [show 0 < δ' by omega]) (Or.inr (by omega))
      have hREq : r = BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE s1 (m1Al - m2Al - 1) expAl true).1 := by
        rw [hREq0]; simp only [hNeq, hStT, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      rwa [hREq]

public section

theorem fpAdd64_finite_props {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b) :
    let r := Arm64.fpAdd64 a b
    f64IsNaN r = false ∧
    (0 < f64Val a + f64Val b → f64Sign r = false) ∧
    (f64Val a + f64Val b < 0 → f64Sign r = true) ∧
    (Int.natAbs (f64Val a + f64Val b) < 2 ^ 2097 →
      f64IsFinite r ∧ (f64Val a + f64Val b = 0 → f64Val r = 0) ∧
      (f64Val a + f64Val b ≠ 0 → f64Sign r = decide (f64Val a + f64Val b < 0)) ∧
      2 ^ 53 * Int.natAbs (f64Val r - (f64Val a + f64Val b)) ≤ Int.natAbs (f64Val a + f64Val b)) := by
  dsimp only
  unfold Arm64.fpAdd64 Arm64.fpAdd
  rw [processNaNs2_64_none ha hb]; dsimp only
  rcases unpackFp64_finite_elim ha with ⟨sA, huA, hVa⟩ | ⟨sA, sigA, expA, huA, _, hA1, hA2, hA3, _, hA5, hVa⟩ <;>
  rcases unpackFp64_finite_elim hb with ⟨sB, huB, hVb⟩ | ⟨sB, sigB, expB, huB, _, hB1, hB2, hB3, _, hB5, hVb⟩
  · rw [huA, huB]; dsimp only
    let s0 : Bool := if sA == sB then sA else false
    have hP : AsmCore.fpFormat64.packZero s0 = AsmCore.fpFormat64.packNat s0 0 0 := rfl
    have ⟨_, hF, _⟩ := packNat64_props s0 0 0 (by omega) (by decide)
    have ⟨hFin, hVal⟩ := hF (by omega)
    have hVal0 : f64Val (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s0)) = 0 := by
      rw [hP, hVal]; cases s0 <;> simp
    change f64IsNaN (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s0)) = false ∧
      (0 < f64Val a + f64Val b → f64Sign (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s0)) = false) ∧
      (f64Val a + f64Val b < 0 → f64Sign (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s0)) = true) ∧
      (Int.natAbs (f64Val a + f64Val b) < 2 ^ 2097 →
        f64IsFinite (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s0)) ∧
        (f64Val a + f64Val b = 0 → f64Val (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s0)) = 0) ∧
        (f64Val a + f64Val b ≠ 0 → f64Sign (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s0)) = decide (f64Val a + f64Val b < 0)) ∧
        2 ^ 53 * Int.natAbs (f64Val (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s0)) - (f64Val a + f64Val b)) ≤ Int.natAbs (f64Val a + f64Val b))
    rw [hVa, hVb]; exact ⟨f64IsFinite_not_nan hFin, fun h => by omega, fun h => by omega,
      fun _ => ⟨hFin, fun _ => hVal0, fun h => (h rfl).elim, by rw [hVal0]; simp⟩⟩
  · rw [huA, huB]; dsimp only
    rw [hVa, Int.zero_add]
    exact ⟨f64IsFinite_not_nan hb, f64Val_sign_pos hb, f64Val_sign_neg hb,
      fun _ => ⟨hb, id, fun hne => by
        by_cases hlt : f64Val b < 0
        · simp [hlt, f64Val_sign_neg hb hlt]
        · simp [hlt, f64Val_sign_pos hb (by omega)], by simp⟩⟩
  · rw [huA, huB]; dsimp only
    rw [hVb, Int.add_zero]
    exact ⟨f64IsFinite_not_nan ha, f64Val_sign_pos ha, f64Val_sign_neg ha,
      fun _ => ⟨ha, id, fun hne => by
        by_cases hlt : f64Val a < 0
        · simp [hlt, f64Val_sign_neg ha hlt]
        · simp [hlt, f64Val_sign_pos ha (by omega)], by simp⟩⟩
  · rw [huA, huB]; dsimp only; rw [hVa, hVb]
    by_cases hGe : expA ≥ expB
    · exact addFiniteDyadic64_ordered sA sigA expA sB sigB expB hGe ⟨hA1, hA2⟩ ⟨hB1, hB2⟩ hA3 hB3 hA5
    · have hSym : Arm64.addFiniteDyadic AsmCore.fpFormat64 .RNE sA sigA expA sB sigB expB =
          Arm64.addFiniteDyadic AsmCore.fpFormat64 .RNE sB sigB expB sA sigA expA := by
        unfold Arm64.addFiniteDyadic; simp [hGe, show expB ≥ expA by omega]
      rw [hSym]
      have hOrd := addFiniteDyadic64_ordered sB sigB expB sA sigA expA (by omega) ⟨hB1, hB2⟩ ⟨hA1, hA2⟩ hB3 hA3 hB5
      have hComm : (if sA then -Int.ofNat (sigA * 2 ^ (expA + 1074).toNat) else Int.ofNat (sigA * 2 ^ (expA + 1074).toNat)) +
          (if sB then -Int.ofNat (sigB * 2 ^ (expB + 1074).toNat) else Int.ofNat (sigB * 2 ^ (expB + 1074).toNat)) =
          (if sB then -Int.ofNat (sigB * 2 ^ (expB + 1074).toNat) else Int.ofNat (sigB * 2 ^ (expB + 1074).toNat)) +
          (if sA then -Int.ofNat (sigA * 2 ^ (expA + 1074).toNat) else Int.ofNat (sigA * 2 ^ (expA + 1074).toNat)) :=
        Int.add_comm _ _
      rw [hComm]; exact hOrd

theorem fpSub64_eq_add_neg {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b) :
    Arm64.fpSub64 a b = Arm64.fpAdd64 a (f64Neg b) := by
  unfold Arm64.fpSub64 Arm64.fpSub; rw [processNaNs2_64_none ha hb]; rfl

theorem fpSub64_finite_props {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b) :
    let r := Arm64.fpSub64 a b
    f64IsNaN r = false ∧
    (0 < f64Val a - f64Val b → f64Sign r = false) ∧
    (f64Val a - f64Val b < 0 → f64Sign r = true) ∧
    (Int.natAbs (f64Val a - f64Val b) < 2 ^ 2097 →
      f64IsFinite r ∧ (f64Val a - f64Val b = 0 → f64Val r = 0) ∧
      (f64Val a - f64Val b ≠ 0 → f64Sign r = decide (f64Val a - f64Val b < 0)) ∧
      2 ^ 53 * Int.natAbs (f64Val r - (f64Val a - f64Val b)) ≤ Int.natAbs (f64Val a - f64Val b)) := by
  rw [fpSub64_eq_add_neg ha hb]
  have h := fpAdd64_finite_props ha (f64IsFinite_neg hb)
  rw [f64Val_neg hb] at h; simpa only [Int.sub_eq_add_neg] using h

/-- Sterbenz exact subtraction lemma for finite `binary64` values with the same sign and
    magnitudes within a factor of 2. -/
theorem fpSub64_sterbenz {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b)
    (hSameSign : (0 ≤ f64Val a ∧ 0 ≤ f64Val b) ∨ (f64Val a ≤ 0 ∧ f64Val b ≤ 0))
    (hB1 : (f64Val a).natAbs ≤ 2 * (f64Val b).natAbs)
    (hB2 : (f64Val b).natAbs ≤ 2 * (f64Val a).natAbs) :
    f64IsFinite (Arm64.fpSub64 a b) ∧ f64Val (Arm64.fpSub64 a b) = f64Val a - f64Val b := by
  rw [fpSub64_eq_add_neg ha hb]
  have hNb := f64IsFinite_neg hb
  unfold Arm64.fpAdd64 Arm64.fpAdd; rw [processNaNs2_64_none ha hNb]; dsimp only
  rcases unpackFp64_finite_elim ha with ⟨sA, huA, hVa⟩ | ⟨sA, sigA, expA, huA, _, hA1, hA2, hA3, hA4, hA5, hVa⟩ <;>
  rcases unpackFp64_finite_elim hNb with ⟨sB, huB, hVnb⟩ | ⟨sB, sigB, expB, huB, _, hB1', hB2', hB3', hB4', hB5', hVnb⟩
  · rw [huA, huB]; dsimp only
    let s0 : Bool := if sA == sB then sA else false
    have hP : AsmCore.fpFormat64.packZero s0 = AsmCore.fpFormat64.packNat s0 0 0 := rfl
    have ⟨_, hF, _⟩ := packNat64_props s0 0 0 (by omega) (by decide)
    have ⟨hFin, hVal⟩ := hF (by omega)
    have hVb : f64Val b = 0 := by rw [f64Val_neg hb] at hVnb; omega
    have hVal0 : f64Val (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s0)) = 0 := by
      rw [hP, hVal]; cases s0 <;> simp
    change f64IsFinite (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s0)) ∧
      f64Val (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s0)) = f64Val a - f64Val b
    exact ⟨hFin, by rw [hVa, hVb, hVal0]; rfl⟩
  · rw [huA, huB]; dsimp only
    have hVb : f64Val b = 0 := by rw [hVa] at hB2; omega
    exact ⟨hNb, by rw [hVa, f64Val_neg hb, hVb]; simp⟩
  · rw [huA, huB]; dsimp only
    have hVb : f64Val b = 0 := by rw [f64Val_neg hb] at hVnb; omega
    exact ⟨ha, by rw [hVb, Int.sub_zero]⟩
  · rw [huA, huB]; dsimp only
    have hVb : f64Val b = -f64Val (f64Neg b) := by rw [f64Val_neg hb]; omega
    have hOpp : sA ≠ sB := by
      have hPosA := Nat.mul_pos hA1 (Nat.pow_pos (a := 2) (n := (expA + 1074).toNat) (by omega))
      have hPosB := Nat.mul_pos hB1' (Nat.pow_pos (a := 2) (n := (expB + 1074).toNat) (by omega))
      intro hEq; subst hEq
      rcases hSameSign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (rw [hVa] at h1; rw [hVb, hVnb] at h2; cases sA <;>
         simp only [↓reduceIte, Bool.false_eq_true, Int.neg_neg, Int.ofNat_eq_natCast] at h1 h2 <;> omega)
    have hMagA : (f64Val a).natAbs = sigA * 2 ^ (expA + 1074).toNat := by
      rw [hVa]; cases sA <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    have hMagB : (f64Val b).natAbs = sigB * 2 ^ (expB + 1074).toNat := by
      rw [hVb, hVnb]; cases sB <;> simp only [↓reduceIte, Bool.false_eq_true, Int.neg_neg, Int.ofNat_eq_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hMagA, hMagB] at hB1 hB2
    have hCore : ∀ (s1 : Bool) (m1 : Nat) (e1 : Int) (s2 : Bool) (m2 : Nat) (e2 : Int),
        s1 ≠ s2 → e1 ≥ e2 → (0 < m1 ∧ m1 < 2 ^ 53) → (0 < m2 ∧ m2 < 2 ^ 53) →
        -1074 ≤ e1 → e1 ≤ 971 → -1074 ≤ e2 → (e1 = -1074 ∨ 2 ^ 52 ≤ m1) → (e2 = -1074 ∨ 2 ^ 52 ≤ m2) →
        m1 * 2 ^ (e1 + 1074).toNat ≤ 2 * (m2 * 2 ^ (e2 + 1074).toNat) →
        m2 * 2 ^ (e2 + 1074).toNat ≤ 2 * (m1 * 2 ^ (e1 + 1074).toNat) →
        let r' := BitVec.ofNat 64 (Arm64.addFiniteDyadic AsmCore.fpFormat64 .RNE s1 m1 e1 s2 m2 e2).1
        f64IsFinite r' ∧
        f64Val r' =
          (if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 1074).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 1074).toNat)) +
          (if s2 then -Int.ofNat (m2 * 2 ^ (e2 + 1074).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 1074).toNat)) := by
      intro s1 m1 e1 s2 m2 e2 hNe hGe hm1 hm2 he1 he1u he2 hN1 hN2 hLe1 hLe2
      dsimp only
      have hS2 : s2 = !s1 := by cases s1 <;> cases s2 <;> simp_all
      have hPow : m1 * 2 ^ (e1 + 1074).toNat = (m1 * 2 ^ (e1 - e2).toNat) * 2 ^ (e2 + 1074).toNat := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 1; exact congrArg (2 ^ ·) (by omega)
      have hP2Pos := Nat.pow_pos (a := 2) (n := (e2 + 1074).toNat) (by omega)
      have hI1 : m1 * 2 ^ (e1 - e2).toNat ≤ 2 * m2 :=
        Nat.le_of_mul_le_mul_right (by rw [← hPow, Nat.mul_assoc]; exact hLe1) hP2Pos
      have hI2 : m2 ≤ 2 * (m1 * 2 ^ (e1 - e2).toNat) :=
        Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc, ← hPow]; exact hLe2) hP2Pos
      have hDiffLe : (e1 - e2).toNat ≤ 54 := by
        by_cases hL : (e1 - e2).toNat ≤ 54
        · exact hL
        · exfalso
          have hP55 : 2 ^ 55 ≤ 2 ^ (e1 - e2).toNat := Nat.pow_le_pow_right (by omega) (by omega)
          have := Nat.mul_le_mul hm1.1 hP55; omega
      have hDL : (e1 - e2).toNat ≤ 2 * 52 + 6 := by omega
      unfold Arm64.addFiniteDyadic
      simp only [hGe, ↓reduceIte, AsmCore.fpFormat64, hDL, beq_false_of_ne hNe, Bool.false_eq_true, Bool.not_false]
      let m1Al := m1 <<< (e1 - e2).toNat
      have hAlEq : m1Al = m1 * 2 ^ (e1 - e2).toNat := Nat.shiftLeft_eq m1 _
      have hPowAl : m1 * 2 ^ (e1 + 1074).toNat = m1Al * 2 ^ (e2 + 1074).toNat := by rw [hAlEq]; exact hPow
      have hNoOv : ∀ d : Nat, d < 2 ^ 53 →
          (e2 = 971 → d < 2 ^ 52) → d * 2 ^ (e2 + 1074).toNat < 2 ^ 2097 := by
        intro d hd53 hdTop
        by_cases hE2Top : e2 = 971
        · have h1 := hdTop hE2Top
          rw [show (e2 + 1074).toNat = 2045 by omega]
          have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide) : 0 < 2 ^ 2045)
          have h3 : 2 ^ 52 * 2 ^ 2045 = 2 ^ 2097 := by rw [← Nat.pow_add]
          rw [h3] at h2; exact h2
        · have h1 := Nat.mul_lt_mul_of_pos_right hd53 (Nat.pow_pos (a := 2) (n := (e2 + 1074).toNat) (by decide))
          have h2 : 2 ^ 53 * 2 ^ (e2 + 1074).toNat ≤ 2 ^ 53 * 2 ^ 2044 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (show (e2 + 1074).toNat ≤ 2044 by omega))
          have h3 : 2 ^ 53 * 2 ^ 2044 = 2 ^ 2097 := by rw [← Nat.pow_add]
          rw [h3] at h2; exact Nat.lt_of_lt_of_le h1 h2
      have hTopGap : e2 = 971 → m1Al - m2 < 2 ^ 52 ∧ m2 - m1Al < 2 ^ 52 := by
        intro h971
        have hD0 : (e1 - e2).toNat = 0 := by omega
        have hM1G : 2 ^ 52 ≤ m1 := by
          rcases hN1 with h | h
          · omega
          · exact h
        have hM2G : 2 ^ 52 ≤ m2 := by
          rcases hN2 with h | h
          · omega
          · exact h
        rw [hAlEq, hD0, Nat.pow_zero, Nat.mul_one]; omega
      by_cases hEq : m1 <<< (e1 - e2).toNat = m2
      · simp only [hEq, beq_self_eq_true, ↓reduceIte]
        change f64IsFinite (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero false)) ∧
          f64Val (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero false)) = _
        have hP : AsmCore.fpFormat64.packZero false = AsmCore.fpFormat64.packNat false 0 0 := rfl
        rw [hP]
        have ⟨_, hF, _⟩ := packNat64_props false 0 0 (by omega) (by decide)
        have ⟨hFin, hVal⟩ := hF (by omega)
        exact ⟨hFin, by rw [hVal, hPowAl, show m1Al = m2 from hEq, hS2]; cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, Int.ofNat_eq_natCast] <;> omega⟩
      · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
        by_cases hGt : m1 <<< (e1 - e2).toNat > m2
        · simp only [hGt, ↓reduceIte]
          have hGt' : m1Al > m2 := hGt
          have hOv := hNoOv (m1Al - m2) (by rw [hAlEq]; omega) (fun h => (hTopGap h).1)
          have ⟨hFin, _, hValS, _, _, hExact⟩ := roundDyadic64_val_bound s1 (m1Al - m2) e2 false 0 0
            (by change 0 ≤ e2 + 1074 + 0; omega)
            (Nat.pow_pos (by omega)) rfl (Or.inl rfl) (by simpa using hOv)
          have hEx := hExact rfl he2 (by omega)
          have hEx' : (f64Val (BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE s1 (m1Al - m2) e2 false).1)).natAbs =
              (m1Al - m2) * 2 ^ (e2 + 1074).toNat := by
            have hE0 : (e2 + 1074 + Int.ofNat 0).toNat = (e2 + 1074).toNat := by
              change (e2 + 1074 + 0).toNat = _; rw [Int.add_zero]
            simpa only [Nat.pow_zero, Nat.mul_one, hE0, Nat.add_zero] using hEx
          refine ⟨hFin, ?_⟩
          change f64Val (BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE s1 (m1Al - m2) e2 false).1) = _
          rw [hValS, hEx', hPowAl, hS2, Nat.sub_mul]
          have := Nat.mul_lt_mul_of_pos_right hGt' hP2Pos
          cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, Int.ofNat_eq_natCast] <;> omega
        · simp only [hGt, ↓reduceIte]
          have hLt' : m1Al < m2 := by dsimp only [m1Al]; omega
          have hOv := hNoOv (m2 - m1Al) (by omega) (fun h => (hTopGap h).2)
          have ⟨hFin, _, hValS, _, _, hExact⟩ := roundDyadic64_val_bound s2 (m2 - m1Al) e2 false 0 0
            (by change 0 ≤ e2 + 1074 + 0; omega)
            (Nat.pow_pos (by omega)) rfl (Or.inl rfl) (by simpa using hOv)
          have hEx := hExact rfl he2 (by omega)
          have hEx' : (f64Val (BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE s2 (m2 - m1Al) e2 false).1)).natAbs =
              (m2 - m1Al) * 2 ^ (e2 + 1074).toNat := by
            have hE0 : (e2 + 1074 + Int.ofNat 0).toNat = (e2 + 1074).toNat := by
              change (e2 + 1074 + 0).toNat = _; rw [Int.add_zero]
            simpa only [Nat.pow_zero, Nat.mul_one, hE0, Nat.add_zero] using hEx
          refine ⟨hFin, ?_⟩
          change f64Val (BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE s2 (m2 - m1Al) e2 false).1) = _
          rw [hValS, hEx', hPowAl, hS2, Nat.sub_mul]
          have := Nat.mul_lt_mul_of_pos_right hLt' hP2Pos
          cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, Int.ofNat_eq_natCast] <;> omega
    by_cases hGe : expA ≥ expB
    · have ⟨hFin, hVal⟩ := hCore sA sigA expA sB sigB expB hOpp hGe ⟨hA1, hA2⟩ ⟨hB1', hB2'⟩ hA3 hA4 hB3' hA5 hB5' hB1 hB2
      exact ⟨hFin, by change f64Val (BitVec.ofNat 64 _) = _; rw [hVal, ← hVa, ← hVnb, hVb]; omega⟩
    · have hSym : Arm64.addFiniteDyadic AsmCore.fpFormat64 .RNE sA sigA expA sB sigB expB =
          Arm64.addFiniteDyadic AsmCore.fpFormat64 .RNE sB sigB expB sA sigA expA := by
        unfold Arm64.addFiniteDyadic; simp [hGe, show expB ≥ expA by omega]
      rw [hSym]
      have ⟨hFin, hVal⟩ := hCore sB sigB expB sA sigA expA (Ne.symm hOpp) (by omega) ⟨hB1', hB2'⟩ ⟨hA1, hA2⟩ hB3' hB4' hA3 hB5' hA5 hB2 hB1
      exact ⟨hFin, by change f64Val (BitVec.ofNat 64 _) = _; rw [hVal, ← hVa, ← hVnb, hVb]; omega⟩

/-- Multiplying a positive finite non-zero `c` by ANY non-NaN `y` (finite, zero, or `±∞`) yields
    a non-NaN result with exact sign `f64Sign y` (unless `y = ±∞`, Wait: `c * ±∞ = ±∞`, also non-NaN
    with sign `f64Sign y`!). -/
theorem fpMul64_posFiniteNz_nonNaN {c y : BitVec 64}
    (hcFin : f64IsFinite c) (hcSign : f64Sign c = false) (hcNz : f64IsZero c = false)
    (hyNotNaN : f64IsNaN y = false) :
    let r := Arm64.fpMul64 c y
    f64IsNaN r = false ∧ f64Sign r = f64Sign y := by
  intro r
  have hcUnp : ∃ sigC expC, AsmCore.fpFormat64.unpackFp c = .finite false sigC expC := by
    rcases unpackFp64_finite_elim hcFin with ⟨s, hu, hV⟩ | ⟨s, sig, e, hu, hS, _⟩
    · exfalso; have := (f64Val_eq_zero_iff hcFin).mp hV; rw [hcNz] at this; cases this
    · have hSf : s = false := by rw [hS, ← f64Sign_eq_msb, hcSign]
      subst hSf; exact ⟨sig, e, hu⟩
  rcases hcUnp with ⟨sigC, expC, huC⟩
  have hcMsb : c.msb = false := by rw [← f64Sign_eq_msb, hcSign]
  have hSignEq : (c.msb != y.msb) = f64Sign y := by rw [hcMsb, ← f64Sign_eq_msb]; cases f64Sign y <;> rfl
  have hNoNaN : ∀ s, AsmCore.fpFormat64.unpackFp y ≠ .nan s := by
    intro s huY
    have hAbsLt : ¬(f64Abs y > f64PosInf) := by
      unfold f64IsNaN at hyNotNaN; simpa only [decide_eq_false_iff_not] using hyNotNaN
    rw [unpackFp64_parts y] at huY; dsimp only at huY
    split at huY
    · rename_i h2047
      split at huY
      · cases huY
      · rename_i hFne
        apply hAbsLt; rw [gt_iff_lt, BitVec.lt_def, bv64_abs_toNat]
        have hpos : f64PosInf.toNat = 2047 * 2 ^ 52 := by decide
        have hlt := y.isLt
        have hE : y.toNat / 2 ^ 52 % 2 ^ 11 = 2047 := beq_iff_eq.mp h2047
        have hF : y.toNat % 2 ^ 52 ≠ 0 := by simpa using hFne
        rw [hpos]; omega
    · split at huY
      · cases huY
      · split at huY <;> cases huY
  dsimp only [r]
  unfold Arm64.fpMul64 Arm64.fpMul
  have hNone : Arm64.processNaNs2 AsmCore.fpFormat64 c y = none := by
    unfold Arm64.processNaNs2; rw [huC]
    cases huY : AsmCore.fpFormat64.unpackFp y with
    | nan s => exact absurd huY (hNoNaN s)
    | _ => rfl
  rw [hNone, huC]; dsimp only
  cases huY : AsmCore.fpFormat64.unpackFp y with
  | nan s => exact absurd huY (hNoNaN s)
  | inf _ =>
    change f64IsNaN (BitVec.ofNat 64 (AsmCore.fpFormat64.packInf (c.msb != y.msb))) = false ∧
      f64Sign (BitVec.ofNat 64 (AsmCore.fpFormat64.packInf (c.msb != y.msb))) = f64Sign y
    rw [hSignEq]
    have hP : AsmCore.fpFormat64.packInf (f64Sign y) = AsmCore.fpFormat64.packNat (f64Sign y) 2047 0 := rfl
    rw [hP]; have ⟨hS, _, hInf⟩ := packNat64_props (f64Sign y) 2047 0 (by omega) (by decide)
    exact ⟨hInf rfl rfl, hS⟩
  | zero _ =>
    change f64IsNaN (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero (c.msb != y.msb))) = false ∧
      f64Sign (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero (c.msb != y.msb))) = f64Sign y
    rw [hSignEq]
    have hP : AsmCore.fpFormat64.packZero (f64Sign y) = AsmCore.fpFormat64.packNat (f64Sign y) 0 0 := rfl
    rw [hP]; have ⟨hS, hF, _⟩ := packNat64_props (f64Sign y) 0 0 (by omega) (by decide)
    exact ⟨f64IsFinite_not_nan (hF (by omega)).1, hS⟩
  | finite _ sigY expY =>
    change f64IsNaN (BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE (c.msb != y.msb) (sigC * sigY) (expC + expY) false).1) = false ∧
      f64Sign (BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE (c.msb != y.msb) (sigC * sigY) (expC + expY) false).1) = f64Sign y
    rw [hSignEq]
    exact roundDyadic64_not_nan_sign (f64Sign y) (sigC * sigY) (expC + expY) false

theorem fpMul64_finite_props {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b) :
    let r := Arm64.fpMul64 a b
    f64IsNaN r = false ∧
    f64Sign r = (f64Sign a != f64Sign b) ∧
    (Int.natAbs (f64Val a * f64Val b) < 2 ^ 2097 * 2 ^ 1074 →
      f64IsFinite r ∧
      (Int.natAbs (f64Val a * f64Val b) < 2 ^ 52 * 2 ^ 1074 →
        2 * Int.natAbs (2 ^ 1074 * f64Val r - f64Val a * f64Val b) ≤ 2 ^ 1074) ∧
      (2 ^ 52 * 2 ^ 1074 ≤ Int.natAbs (f64Val a * f64Val b) →
        2 ^ 53 * Int.natAbs (2 ^ 1074 * f64Val r - f64Val a * f64Val b) ≤ Int.natAbs (f64Val a * f64Val b))) := by
  dsimp only
  have hSignOut : (a.msb != b.msb) = (f64Sign a != f64Sign b) := by rw [f64Sign_eq_msb, f64Sign_eq_msb]
  have hZeroMul : ∀ (s : Bool),
      f64Val a * f64Val b = 0 → s = (f64Sign a != f64Sign b) →
      let z := BitVec.ofNat 64 (AsmCore.fpFormat64.packZero s)
      f64IsNaN z = false ∧ f64Sign z = (f64Sign a != f64Sign b) ∧
      (Int.natAbs (f64Val a * f64Val b) < 2 ^ 2097 * 2 ^ 1074 →
        f64IsFinite z ∧
        (Int.natAbs (f64Val a * f64Val b) < 2 ^ 52 * 2 ^ 1074 →
          2 * Int.natAbs (2 ^ 1074 * f64Val z - f64Val a * f64Val b) ≤ 2 ^ 1074) ∧
        (2 ^ 52 * 2 ^ 1074 ≤ Int.natAbs (f64Val a * f64Val b) →
          2 ^ 53 * Int.natAbs (2 ^ 1074 * f64Val z - f64Val a * f64Val b) ≤ Int.natAbs (f64Val a * f64Val b))) := by
    intro s h0 hSEq z
    have hP : AsmCore.fpFormat64.packZero s = AsmCore.fpFormat64.packNat s 0 0 := rfl
    have ⟨hS, hF, _⟩ := packNat64_props s 0 0 (by omega) (by decide)
    have ⟨hFin, hVal⟩ := hF (by omega)
    have hVal0 : f64Val z = 0 := by dsimp only [z]; rw [hP, hVal]; cases s <;> simp
    rw [h0]
    exact ⟨f64IsFinite_not_nan hFin, hS.trans hSEq, fun _ => ⟨hFin, fun _ => by rw [hVal0]; simp,
      fun h => by exfalso; have : 0 < 2 ^ 52 * 2 ^ 1074 := Nat.mul_pos (by decide) (Nat.pow_pos (by decide)); omega⟩⟩
  unfold Arm64.fpMul64 Arm64.fpMul; rw [processNaNs2_64_none ha hb]; dsimp only
  rcases unpackFp64_finite_elim ha with ⟨sA, huA, hVa⟩ | ⟨sA, sigA, expA, huA, hSA, _, _, heA, _, _, hVa⟩ <;>
  rcases unpackFp64_finite_elim hb with ⟨sB, huB, hVb⟩ | ⟨sB, sigB, expB, huB, hSB, _, _, heB, _, _, hVb⟩
  · rw [huA, huB]; exact hZeroMul (a.msb != b.msb) (by rw [hVa, Int.zero_mul]) hSignOut
  · rw [huA, huB]; exact hZeroMul (a.msb != b.msb) (by rw [hVa, Int.zero_mul]) hSignOut
  · rw [huA, huB]; exact hZeroMul (a.msb != b.msb) (by rw [hVb, Int.mul_zero]) hSignOut
  · rw [huA, huB]
    let rVal := BitVec.ofNat 64 (Arm64.roundDyadic AsmCore.fpFormat64 .RNE (a.msb != b.msb) (sigA * sigB) (expA + expB) false).1
    change f64IsNaN rVal = false ∧ f64Sign rVal = (f64Sign a != f64Sign b) ∧
      (Int.natAbs (f64Val a * f64Val b) < 2 ^ 2097 * 2 ^ 1074 →
        f64IsFinite rVal ∧
        (Int.natAbs (f64Val a * f64Val b) < 2 ^ 52 * 2 ^ 1074 →
          2 * Int.natAbs (2 ^ 1074 * f64Val rVal - f64Val a * f64Val b) ≤ 2 ^ 1074) ∧
        (2 ^ 52 * 2 ^ 1074 ≤ Int.natAbs (f64Val a * f64Val b) →
          2 ^ 53 * Int.natAbs (2 ^ 1074 * f64Val rVal - f64Val a * f64Val b) ≤ Int.natAbs (f64Val a * f64Val b)))
    have ⟨hN, hS⟩ := roundDyadic64_not_nan_sign (a.msb != b.msb) (sigA * sigB) (expA + expB) false
    refine ⟨hN, hS.trans hSignOut, ?_⟩
    intro hNoOv
    have hNatMul : sigA * 2 ^ (expA + 1074).toNat * (sigB * 2 ^ (expB + 1074).toNat) =
        sigA * sigB * 2 ^ (expA + expB + 1074 + Int.ofNat 1074).toNat := by
      have hE : (expA + 1074).toNat + (expB + 1074).toNat = (expA + expB + 1074 + Int.ofNat 1074).toNat := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [← hE, Nat.pow_add]
      calc sigA * 2 ^ (expA + 1074).toNat * (sigB * 2 ^ (expB + 1074).toNat)
        _ = sigA * (2 ^ (expA + 1074).toNat * sigB) * 2 ^ (expB + 1074).toNat := by simp only [Nat.mul_assoc]
        _ = sigA * (sigB * 2 ^ (expA + 1074).toNat) * 2 ^ (expB + 1074).toNat := by rw [Nat.mul_comm (2 ^ (expA + 1074).toNat) sigB]
        _ = sigA * sigB * (2 ^ (expA + 1074).toNat * 2 ^ (expB + 1074).toNat) := by simp only [Nat.mul_assoc]
    have hProdMag : Int.natAbs (f64Val a * f64Val b) =
        sigA * sigB * 2 ^ (expA + expB + 1074 + Int.ofNat 1074).toNat := by
      rw [hVa, hVb]
      cases sA <;> cases sB <;> simp only [↓reduceIte, Bool.false_eq_true, Int.mul_neg, Int.neg_mul,
        Int.neg_neg, Int.natAbs_neg, Int.ofNat_eq_natCast, ← Int.natCast_mul, Int.natAbs_natCast, hNatMul]
    have hProdVal : f64Val a * f64Val b =
        if (a.msb != b.msb) then -Int.ofNat (sigA * sigB * 2 ^ (expA + expB + 1074 + Int.ofNat 1074).toNat)
        else Int.ofNat (sigA * sigB * 2 ^ (expA + expB + 1074 + Int.ofNat 1074).toNat) := by
      rw [hVa, hVb, ← hSA, ← hSB]
      cases sA <;> cases sB <;> simp only [bne_self_eq_false, bne_iff_ne, ne_eq, Bool.false_eq_true,
        not_false_eq_true, Bool.true_eq_false, ↓reduceIte, Int.mul_neg, Int.neg_mul, Int.neg_neg,
        Int.ofNat_eq_natCast, ← Int.natCast_mul, hNatMul]
    have ⟨hFin, _, hValS, hTinyB, hNormB, _⟩ := roundDyadic64_val_bound (a.msb != b.msb) (sigA * sigB)
      (expA + expB) false 1074 0
      (by simp only [Int.ofNat_eq_natCast]; omega) (Nat.pow_pos (by decide)) rfl (Or.inl rfl)
      (by rw [Nat.add_zero, ← hProdMag]; exact hNoOv)
    have hDiff : Int.natAbs (2 ^ 1074 * f64Val rVal - f64Val a * f64Val b) =
        Int.natAbs (Int.ofNat ((f64Val rVal).natAbs * 2 ^ 1074) -
          Int.ofNat (sigA * sigB * 2 ^ (expA + expB + 1074 + Int.ofNat 1074).toNat + 0)) := by
      rw [hValS, hProdVal, Nat.add_zero]
      cases (a.msb != b.msb) <;>
        simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast, Int.natCast_mul] <;>
        (rw [Int.mul_comm (2 ^ 1074 : Int)]; omega)
    refine ⟨hFin, fun hLt => by rw [hDiff]; exact hTinyB (by rw [Nat.add_zero, ← hProdMag]; exact hLt),
      fun hGe => by rw [hDiff, hProdMag]; simpa only [Nat.add_zero] using hNormB (by rw [Nat.add_zero, ← hProdMag]; exact hGe)⟩

theorem fpMul64_abs_le_third {scale tmp : BitVec 64}
    (hScale : f64IsFinite scale) (hScaleNorm : 2 ^ 52 ≤ (f64Val scale).natAbs)
    (hTmp : f64IsFinite tmp) (hTmpQuarter : (f64Val tmp).natAbs < 2 ^ 1072) :
    let d := Arm64.fpMul64 scale tmp
    f64IsFinite d ∧ 3 * (f64Val d).natAbs ≤ (f64Val scale).natAbs := by
  intro d
  have hSLe := (f64Val_bound_lt_pow2 (e := 2047) (by omega) (by omega) hScale).2
  have hProdLt : Int.natAbs (f64Val scale * f64Val tmp) < (f64Val scale).natAbs * 2 ^ 1072 := by
    rw [Int.natAbs_mul]; exact Nat.mul_lt_mul_of_pos_left hTmpQuarter (by omega)
  have hNoOv : Int.natAbs (f64Val scale * f64Val tmp) < 2 ^ 2097 * 2 ^ 1074 := by
    have h1 := Nat.mul_le_mul_right (2 ^ 1072) (Nat.le_of_lt hSLe)
    have h2 : 2 ^ 2098 * 2 ^ 1072 < 2 ^ 2097 * 2 ^ 1074 := by
      rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hProdLt h1) (Nat.le_of_lt h2)
  have ⟨_, _, hFinP⟩ := fpMul64_finite_props hScale hTmp
  have ⟨hFin, hTiny, hNorm⟩ := hFinP hNoOv
  refine ⟨hFin, ?_⟩
  have hPow4 : 2 ^ 1074 = 4 * 2 ^ 1072 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ 1072)]
  have hPos1074 : 0 < 2 ^ 1074 := Nat.pow_pos (by decide)
  by_cases hT : Int.natAbs (f64Val scale * f64Val tmp) < 2 ^ 52 * 2 ^ 1074
  · have hB := hTiny hT
    have hTri : 2 ^ 1074 * (f64Val d).natAbs ≤
        Int.natAbs (f64Val scale * f64Val tmp) + Int.natAbs (2 ^ 1074 * f64Val d - f64Val scale * f64Val tmp) :=
      calc 2 ^ 1074 * (f64Val d).natAbs
        _ = (2 ^ 1074 * f64Val d).natAbs := by rw [Int.natAbs_mul]; rfl
        _ = (f64Val scale * f64Val tmp + (2 ^ 1074 * f64Val d - f64Val scale * f64Val tmp)).natAbs :=
            congrArg Int.natAbs (by omega)
        _ ≤ _ := Int.natAbs_add_le _ _
    have hD2 : 2 * (2 ^ 1074 * (f64Val d).natAbs) ≤ 2 * ((f64Val scale).natAbs * 2 ^ 1072) + 2 ^ 1074 := by
      have h2 := Nat.mul_le_mul_left 2 hTri; rw [Nat.mul_add] at h2
      have h3 := Nat.mul_le_mul_left 2 (Nat.le_of_lt hProdLt)
      exact Nat.le_trans h2 (Nat.add_le_add h3 hB)
    have h3 : (3 * (f64Val d).natAbs) * (2 * 2 ^ 1074) ≤ (f64Val scale).natAbs * (2 * 2 ^ 1074) := by
      have hL : (3 * (f64Val d).natAbs) * (2 * 2 ^ 1074) = 3 * (2 * (2 ^ 1074 * (f64Val d).natAbs)) := by
        calc (3 * (f64Val d).natAbs) * (2 * 2 ^ 1074)
          _ = 3 * ((f64Val d).natAbs * (2 * 2 ^ 1074)) := Nat.mul_assoc _ _ _
          _ = 3 * (2 * (2 ^ 1074 * (f64Val d).natAbs)) := by
            rw [Nat.mul_comm (f64Val d).natAbs, Nat.mul_assoc]
      have hM : 3 * (2 * ((f64Val scale).natAbs * 2 ^ 1072) + 2 ^ 1074) ≤ (f64Val scale).natAbs * (2 * 2 ^ 1074) := by
        rw [hPow4]
        have hLHS : 3 * (2 * ((f64Val scale).natAbs * 2 ^ 1072) + 4 * 2 ^ 1072) =
            (6 * (f64Val scale).natAbs + 12) * 2 ^ 1072 := by
          calc 3 * (2 * ((f64Val scale).natAbs * 2 ^ 1072) + 4 * 2 ^ 1072)
            _ = 3 * (2 * (f64Val scale).natAbs * 2 ^ 1072 + 4 * 2 ^ 1072) := by rw [Nat.mul_assoc 2]
            _ = 3 * ((2 * (f64Val scale).natAbs + 4) * 2 ^ 1072) := by rw [← Nat.add_mul]
            _ = (3 * (2 * (f64Val scale).natAbs + 4)) * 2 ^ 1072 := (Nat.mul_assoc _ _ _).symm
            _ = (6 * (f64Val scale).natAbs + 12) * 2 ^ 1072 := by congr 1; omega
        have hR : (f64Val scale).natAbs * (2 * (4 * 2 ^ 1072)) = (8 * (f64Val scale).natAbs) * 2 ^ 1072 := by
          calc (f64Val scale).natAbs * (2 * (4 * 2 ^ 1072))
            _ = (f64Val scale).natAbs * (8 * 2 ^ 1072) := by rw [← Nat.mul_assoc]
            _ = (8 * (f64Val scale).natAbs) * 2 ^ 1072 := by rw [← Nat.mul_assoc, Nat.mul_comm (f64Val scale).natAbs 8]
        rw [hLHS, hR]
        have h12 : 12 ≤ 2 ^ 52 := by decide
        exact Nat.mul_le_mul_right _ (by omega)
      rw [hL]; exact Nat.le_trans (Nat.mul_le_mul_left 3 hD2) hM
    exact Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos (by omega) hPos1074)
  · have hB := hNorm (by omega)
    have hTri : 2 ^ 53 * (2 ^ 1074 * (f64Val d).natAbs) ≤
        (2 ^ 53 + 1) * Int.natAbs (f64Val scale * f64Val tmp) := by
      have hD : 2 ^ 1074 * (f64Val d).natAbs ≤
          Int.natAbs (f64Val scale * f64Val tmp) + Int.natAbs (2 ^ 1074 * f64Val d - f64Val scale * f64Val tmp) :=
        calc 2 ^ 1074 * (f64Val d).natAbs
          _ = (2 ^ 1074 * f64Val d).natAbs := by rw [Int.natAbs_mul]; rfl
          _ = (f64Val scale * f64Val tmp + (2 ^ 1074 * f64Val d - f64Val scale * f64Val tmp)).natAbs :=
              congrArg Int.natAbs (by omega)
          _ ≤ _ := Int.natAbs_add_le _ _
      have hM := Nat.mul_le_mul_left (2 ^ 53) hD
      rw [Nat.mul_add] at hM
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans hM (Nat.add_le_add_left hB _)
    have h1 : 3 * (2 ^ 53 * (2 ^ 1074 * (f64Val d).natAbs)) ≤
        3 * ((2 ^ 53 + 1) * ((f64Val scale).natAbs * 2 ^ 1072)) :=
      Nat.mul_le_mul_left 3 (Nat.le_trans hTri (Nat.mul_le_mul_left _ (Nat.le_of_lt hProdLt)))
    have hL : (3 * (f64Val d).natAbs) * (2 ^ 53 * 2 ^ 1074) = 3 * (2 ^ 53 * (2 ^ 1074 * (f64Val d).natAbs)) := by
      calc (3 * (f64Val d).natAbs) * (2 ^ 53 * 2 ^ 1074)
        _ = 3 * ((f64Val d).natAbs * (2 ^ 53 * 2 ^ 1074)) := Nat.mul_assoc _ _ _
        _ = 3 * (2 ^ 53 * ((f64Val d).natAbs * 2 ^ 1074)) := by rw [Nat.mul_left_comm (f64Val d).natAbs (2 ^ 53)]
        _ = 3 * (2 ^ 53 * (2 ^ 1074 * (f64Val d).natAbs)) := by rw [Nat.mul_comm (f64Val d).natAbs]
    have hR : 3 * ((2 ^ 53 + 1) * ((f64Val scale).natAbs * 2 ^ 1072)) ≤
        (f64Val scale).natAbs * (2 ^ 53 * 2 ^ 1074) := by
      rw [hPow4]
      have hA : 3 * ((2 ^ 53 + 1) * ((f64Val scale).natAbs * 2 ^ 1072)) =
          (3 * (2 ^ 53 + 1)) * ((f64Val scale).natAbs * 2 ^ 1072) := (Nat.mul_assoc _ _ _).symm
      have hB' : (f64Val scale).natAbs * (2 ^ 53 * (4 * 2 ^ 1072)) =
          (4 * 2 ^ 53) * ((f64Val scale).natAbs * 2 ^ 1072) := by
        calc (f64Val scale).natAbs * (2 ^ 53 * (4 * 2 ^ 1072))
          _ = (f64Val scale).natAbs * ((4 * 2 ^ 53) * 2 ^ 1072) := by rw [Nat.mul_left_comm (2 ^ 53) 4, ← Nat.mul_assoc]
          _ = ((f64Val scale).natAbs * (4 * 2 ^ 53)) * 2 ^ 1072 := (Nat.mul_assoc _ _ _).symm
          _ = ((4 * 2 ^ 53) * (f64Val scale).natAbs) * 2 ^ 1072 := by rw [Nat.mul_comm (f64Val scale).natAbs]
          _ = (4 * 2 ^ 53) * ((f64Val scale).natAbs * 2 ^ 1072) := Nat.mul_assoc _ _ _
      rw [hA, hB']
      exact Nat.mul_le_mul_right _ (by decide)
    have hPos53 : 0 < 2 ^ 53 := by decide
    have hAll : (3 * (f64Val d).natAbs) * (2 ^ 53 * 2 ^ 1074) ≤ (f64Val scale).natAbs * (2 ^ 53 * 2 ^ 1074) := by
      rw [hL]; exact Nat.le_trans h1 hR
    exact Nat.le_of_mul_le_mul_right hAll (Nat.mul_pos hPos53 hPos1074)

theorem f64Abs_lt_iff_val_lt {u v : BitVec 64} (hu : f64IsFinite u) (hv : f64IsFinite v) :
    f64Abs u < f64Abs v ↔ (f64Val u).natAbs < (f64Val v).natAbs := by
  rw [BitVec.lt_def, bv64_abs_toNat, bv64_abs_toNat, f64Val_eq_parts hu, f64Val_eq_parts hv]
  have hAbs : ∀ (s : Bool) (n : Nat), (if s then -(Int.ofNat n) else Int.ofNat n).natAbs = n := by
    intro s n; cases s <;> simp
  rw [hAbs, hAbs]
  have hlu := u.isLt; have hlv := v.isLt
  have hFu := Nat.mod_lt u.toNat (show 0 < 2 ^ 52 by decide)
  have hFv := Nat.mod_lt v.toNat (show 0 < 2 ^ 52 by decide)
  let eu := u.toNat / 2 ^ 52 % 2 ^ 11; let ev := v.toNat / 2 ^ 52 % 2 ^ 11
  let fu := u.toNat % 2 ^ 52; let fv := v.toNat % 2 ^ 52
  change (u.toNat % 2 ^ 63 < v.toNat % 2 ^ 63 ↔
    (if eu = 0 then fu else (2 ^ 52 + fu) * 2 ^ (eu - 1)) <
    (if ev = 0 then fv else (2 ^ 52 + fv) * 2 ^ (ev - 1)))
  rw [show u.toNat % 2 ^ 63 = eu * 2 ^ 52 + fu by omega,
      show v.toNat % 2 ^ 63 = ev * 2 ^ 52 + fv by omega]
  by_cases heu0 : eu = 0 <;> by_cases hev0 : ev = 0
  · simp only [heu0, hev0, ↓reduceIte]; omega
  · simp only [heu0, hev0, ↓reduceIte]
    have hGe : 2 ^ 52 ≤ (2 ^ 52 + fv) * 2 ^ (ev - 1) := by
      have := Nat.mul_le_mul (by omega : 2 ^ 52 ≤ 2 ^ 52 + fv) (Nat.one_le_pow (ev - 1) 2 (by omega)); omega
    constructor <;> intro _ <;> omega
  · simp only [heu0, hev0, ↓reduceIte]
    have hGe : 2 ^ 52 ≤ (2 ^ 52 + fu) * 2 ^ (eu - 1) := by
      have := Nat.mul_le_mul (by omega : 2 ^ 52 ≤ 2 ^ 52 + fu) (Nat.one_le_pow (eu - 1) 2 (by omega)); omega
    constructor <;> intro _ <;> omega
  · simp only [heu0, hev0, ↓reduceIte]
    rcases Nat.lt_trichotomy eu ev with hLtE | hEqE | hGtE
    · have h1 := Nat.mul_lt_mul_of_pos_right (show 2 ^ 52 + fu < 2 ^ 53 by omega) (Nat.pow_pos (a := 2) (n := eu - 1) (by omega))
      have h2 : 2 ^ 53 * 2 ^ (eu - 1) = 2 ^ 52 * 2 ^ eu := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [h2] at h1
      have h3 := Nat.mul_le_mul (by omega : 2 ^ 52 ≤ 2 ^ 52 + fv) (Nat.pow_le_pow_right (n := 2) (by decide) (show eu ≤ ev - 1 by omega))
      constructor <;> intro _ <;> omega
    · rw [hEqE]; constructor <;> intro h
      · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      · have := Nat.lt_of_mul_lt_mul_right h; omega
    · have h1 := Nat.mul_lt_mul_of_pos_right (show 2 ^ 52 + fv < 2 ^ 53 by omega) (Nat.pow_pos (a := 2) (n := ev - 1) (by omega))
      have h2 : 2 ^ 53 * 2 ^ (ev - 1) = 2 ^ 52 * 2 ^ ev := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [h2] at h1
      have h3 := Nat.mul_le_mul (by omega : 2 ^ 52 ≤ 2 ^ 52 + fu) (Nat.pow_le_pow_right (n := 2) (by decide) (show ev ≤ eu - 1 by omega))
      constructor <;> intro _ <;> omega

theorem f64Val_lt_one_gap {u : BitVec 64} (hu : f64IsFinite u) (hLt : (f64Val u).natAbs < 2 ^ 1074) :
    (f64Val u).natAbs ≤ 2 ^ 1074 - 2 ^ 1021 := by
  have hOneFin : f64IsFinite f64One := by unfold f64IsFinite; decide
  have hOneVal : f64Val f64One = 2 ^ 1074 := by decide
  have hLtBits : f64Abs u < f64One := (f64Abs_lt_iff_val_lt hu hOneFin).mpr (by rw [hOneVal]; exact hLt)
  rw [f64Val_eq_parts hu]
  have hAbs : ∀ (b : Bool) (n : Nat), (if b then -(Int.ofNat n) else Int.ofNat n).natAbs = n := by
    intro b n; cases b <;> simp
  rw [hAbs]; rw [BitVec.lt_def, bv64_abs_toNat] at hLtBits
  have hC : f64One.toNat = 1023 * 2 ^ 52 := by decide
  rw [hC] at hLtBits; have hlt := u.isLt
  have hExpLt : u.toNat / 2 ^ 52 % 2 ^ 11 < 1023 := by
    have : u.toNat % 2 ^ 63 = (u.toNat / 2 ^ 52 % 2 ^ 11) * 2 ^ 52 + u.toNat % 2 ^ 52 := by omega
    omega
  by_cases h0 : u.toNat / 2 ^ 52 % 2 ^ 11 = 0
  · simp only [h0, ↓reduceIte]
    have h1 := Nat.mod_lt u.toNat (show 0 < 2 ^ 52 by decide)
    have h2 : 2 ^ 52 ≤ 2 ^ 1021 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ 1022 ≤ 2 ^ 1074 := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 2 ^ 1022 = 2 ^ 1021 * 2 := Nat.pow_succ 2 1021; omega
  · simp only [h0, ↓reduceIte]
    have h1 : 2 ^ 52 + u.toNat % 2 ^ 52 ≤ 2 ^ 53 - 1 := by
      have := Nat.mod_lt u.toNat (show 0 < 2 ^ 52 by decide); omega
    have h3 := Nat.mul_le_mul h1 (Nat.pow_le_pow_right (n := 2) (by decide) (by clear hLt; omega : u.toNat / 2 ^ 52 % 2 ^ 11 - 1 ≤ 1021))
    have h4 : (2 ^ 53 - 1) * 2 ^ 1021 = 2 ^ 1074 - 2 ^ 1021 := by
      rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]
    exact h4 ▸ h3

theorem f64Val_gt_two_step {u : BitVec 64} (hu : f64IsFinite u) (hGt : 2 * 2 ^ 1074 < (f64Val u).natAbs) :
    2 * 2 ^ 1074 + 2 ^ 1023 ≤ (f64Val u).natAbs := by
  rw [f64Val_eq_parts hu] at hGt ⊢
  have hAbs : ∀ (b : Bool) (n : Nat), (if b then -(Int.ofNat n) else Int.ofNat n).natAbs = n := by
    intro b n; cases b <;> simp
  rw [hAbs] at hGt ⊢
  have h2_75 : 2 * 2 ^ 1074 = 2 ^ 1075 := by rw [Nat.pow_succ, Nat.mul_comm]
  by_cases h0 : u.toNat / 2 ^ 52 % 2 ^ 11 = 0
  · simp only [h0, ↓reduceIte] at hGt
    have h1 := Nat.mod_lt u.toNat (show 0 < 2 ^ 52 by decide)
    have h2 : 2 ^ 52 ≤ 2 ^ 1075 := Nat.pow_le_pow_right (by omega) (by omega); omega
  · simp only [h0, ↓reduceIte] at hGt ⊢
    by_cases hLt : u.toNat / 2 ^ 52 % 2 ^ 11 < 1024
    · exfalso
      have h1 : 2 ^ 52 + u.toNat % 2 ^ 52 < 2 ^ 53 := by
        have := Nat.mod_lt u.toNat (show 0 < 2 ^ 52 by decide); omega
      have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (a := 2) (n := u.toNat / 2 ^ 52 % 2 ^ 11 - 1) (by omega))
      have h3 : 2 ^ 53 * 2 ^ (u.toNat / 2 ^ 52 % 2 ^ 11 - 1) = 2 ^ (u.toNat / 2 ^ 52 % 2 ^ 11 + 52) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h4 : 2 ^ (u.toNat / 2 ^ 52 % 2 ^ 11 + 52) ≤ 2 ^ 1075 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · by_cases hEq : u.toNat / 2 ^ 52 % 2 ^ 11 = 1024
      · rw [hEq] at hGt ⊢
        have h1 : (2 ^ 52 + u.toNat % 2 ^ 52) * 2 ^ 1023 = 2 ^ 1075 + (u.toNat % 2 ^ 52) * 2 ^ 1023 := by
          rw [Nat.add_mul, ← Nat.pow_add]
        rw [h1, ← h2_75] at hGt ⊢
        have hfP : 1 ≤ u.toNat % 2 ^ 52 := by
          rcases Nat.eq_zero_or_pos (u.toNat % 2 ^ 52) with hz | hp
          · rw [hz] at hGt; simp at hGt
          · exact hp
        have := Nat.mul_le_mul_right (2 ^ 1023) hfP; omega
      · have h1 : 2 ^ 1024 ≤ 2 ^ (u.toNat / 2 ^ 52 % 2 ^ 11 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 := Nat.mul_le_mul (by omega : 2 ^ 52 ≤ 2 ^ 52 + u.toNat % 2 ^ 52) h1
        have h3 : 2 ^ 52 * 2 ^ 1024 = 2 ^ 1076 := by rw [← Nat.pow_add]
        have h4 : 2 ^ 1023 ≤ 2 ^ 1075 := Nat.pow_le_pow_right (by omega) (by omega)
        have h5 : 2 ^ 1076 = 2 ^ 1075 + 2 ^ 1075 := by rw [Nat.pow_succ, Nat.mul_two]
        omega

private theorem fpEq64_finite_iff {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b) :
    Arm64.fpEq AsmCore.fpFormat64 a b = decide (f64Val a = f64Val b) := by
  unfold Arm64.fpEq
  have hNa : Arm64.fpIsNaN AsmCore.fpFormat64 a = false := f64IsFinite_not_nan ha
  have hNb : Arm64.fpIsNaN AsmCore.fpFormat64 b = false := f64IsFinite_not_nan hb
  simp only [hNa, hNb, Bool.not_false, Bool.true_and]
  have hZa : Arm64.fpIsZero AsmCore.fpFormat64 a = f64IsZero a := rfl
  have hZb : Arm64.fpIsZero AsmCore.fpFormat64 b = f64IsZero b := rfl
  rw [hZa, hZb]
  change ((f64IsZero a && f64IsZero b) || (a == b)) = decide (f64Val a = f64Val b)
  by_cases hA0 : f64Val a = 0
  · have hAZ := (f64Val_eq_zero_iff ha).mp hA0
    by_cases hB0 : f64Val b = 0
    · simp [hA0, hB0, hAZ, (f64Val_eq_zero_iff hb).mp hB0]
    · have hBZ : f64IsZero b = false := by
        cases h : f64IsZero b
        · rfl
        · exact absurd ((f64Val_eq_zero_iff hb).mpr h) hB0
      have hNe : a ≠ b := fun h => hB0 (h ▸ hA0)
      rw [hAZ, hBZ, beq_false_of_ne hNe, hA0]
      simp [Ne.symm hB0]
  · have hAZ : f64IsZero a = false := by
      cases h : f64IsZero a
      · rfl
      · exact absurd ((f64Val_eq_zero_iff ha).mpr h) hA0
    simp only [hAZ, Bool.false_and, Bool.false_or]
    by_cases hAB : a = b
    · subst hAB; simp
    · simp only [beq_false_of_ne hAB]
      have hNeVal : f64Val a ≠ f64Val b := fun hEqV => hAB (by
        have hSa : f64Sign a = f64Sign b := by
          by_cases hP : 0 < f64Val a
          · rw [f64Val_sign_pos ha hP, f64Val_sign_pos hb (hEqV ▸ hP)]
          · rw [f64Val_sign_neg ha (by omega), f64Val_sign_neg hb (by omega)]
        have hAbsEq : f64Abs a = f64Abs b := by
          rcases Nat.lt_trichotomy (f64Abs a).toNat (f64Abs b).toNat with hL | hE | hG
          · exfalso; have := (f64Abs_lt_iff_val_lt ha hb).mp (BitVec.lt_def.mpr hL); rw [hEqV] at this; omega
          · exact BitVec.eq_of_toNat_eq hE
          · exfalso; have := (f64Abs_lt_iff_val_lt hb ha).mp (BitVec.lt_def.mpr hG); rw [hEqV] at this; omega
        apply BitVec.eq_of_toNat_eq
        have h1 : a.toNat % 2 ^ 63 = b.toNat % 2 ^ 63 := by
          rw [← bv64_abs_toNat, ← bv64_abs_toNat, hAbsEq]
        rw [f64Sign_eq_div, f64Sign_eq_div] at hSa
        have haLt := a.isLt; have hbLt := b.isLt
        have hDivEq : a.toNat / 2 ^ 63 = b.toNat / 2 ^ 63 := by
          by_cases ha1 : a.toNat / 2 ^ 63 = 1 <;> by_cases hb1 : b.toNat / 2 ^ 63 = 1
          · omega
          · simp [ha1, show b.toNat / 2 ^ 63 = 0 by omega] at hSa
          · simp [hb1, show a.toNat / 2 ^ 63 = 0 by omega] at hSa
          · omega
        omega)
      simp [hNeVal]

theorem evalFpCmp64_finite_n {sig : Bool} {a b : BitVec 64}
    (ha : f64IsFinite a) (hb : f64IsFinite b) :
    (Arm64.evalFpCmp64 sig a b).n = decide (f64Val a < f64Val b) := by
  unfold Arm64.evalFpCmp64 Arm64.fpCmp
  have hNa : Arm64.fpIsNaN AsmCore.fpFormat64 a = false := f64IsFinite_not_nan ha
  have hNb : Arm64.fpIsNaN AsmCore.fpFormat64 b = false := f64IsFinite_not_nan hb
  simp only [hNa, hNb, Bool.or_self, Bool.false_eq_true, ↓reduceIte, fpEq64_finite_iff ha hb]
  have hLt : Arm64.fpLt AsmCore.fpFormat64 a b = decide (f64Val a < f64Val b) := by
    unfold Arm64.fpLt
    simp only [hNa, hNb, Bool.not_false, Bool.true_and]
    change (!(f64IsZero a && f64IsZero b) &&
      if a.msb != b.msb then a.msb else if a.msb then f64Abs b < f64Abs a else f64Abs a < f64Abs b) = _
    rw [← f64Sign_eq_msb, ← f64Sign_eq_msb]
    by_cases hBothZ : f64IsZero a = true ∧ f64IsZero b = true
    · simp [hBothZ.1, hBothZ.2, (f64Val_eq_zero_iff ha).mpr hBothZ.1, (f64Val_eq_zero_iff hb).mpr hBothZ.2]
    · have hNB : (!(f64IsZero a && f64IsZero b)) = true := by
        cases h1 : f64IsZero a <;> cases h2 : f64IsZero b <;> simp_all
      rw [hNB]; simp only [Bool.true_and]
      have hSV : ∀ u, f64IsFinite u → f64Val u = if f64Sign u then -Int.ofNat (f64Val u).natAbs else Int.ofNat (f64Val u).natAbs :=
        fun u hu => by rw [f64Val_eq_parts hu]; cases f64Sign u <;> simp
      have hVaS := hSV a ha; have hVbS := hSV b hb
      have hNz : 0 < (f64Val a).natAbs ∨ 0 < (f64Val b).natAbs := by
        rcases Nat.eq_zero_or_pos (f64Val a).natAbs with ha0 | hpa
        · rcases Nat.eq_zero_or_pos (f64Val b).natAbs with hb0 | hpb
          · exact absurd ⟨(f64Val_eq_zero_iff ha).mp (by omega), (f64Val_eq_zero_iff hb).mp (by omega)⟩ hBothZ
          · exact Or.inr hpb
        · exact Or.inl hpa
      cases hSa : f64Sign a <;> cases hSb : f64Sign b <;>
        simp only [bne_self_eq_false, bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true,
          Bool.true_eq_false, ↓reduceIte, decide_eq_decide]
      · rw [hVaS, hVbS, hSa, hSb]; simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
        rw [f64Abs_lt_iff_val_lt ha hb]; constructor <;> intro h <;> omega
      · rw [hVaS, hVbS, hSa, hSb]; simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
        exact (decide_eq_false (by omega)).symm
      · rw [hVaS, hVbS, hSa, hSb]; simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
        exact (decide_eq_true (by omega)).symm
      · rw [hVaS, hVbS, hSa, hSb]; simp only [↓reduceIte, Int.ofNat_eq_natCast]
        rw [f64Abs_lt_iff_val_lt hb ha]; constructor <;> intro h <;> omega
  rw [hLt]
  by_cases he : f64Val a = f64Val b
  · simp [he]
  · by_cases hl : f64Val a < f64Val b <;> simp [he, hl]

theorem evalFpCmp64_finite_z {sig : Bool} {a b : BitVec 64}
    (ha : f64IsFinite a) (hb : f64IsFinite b) :
    (Arm64.evalFpCmp64 sig a b).z = decide (f64Val a = f64Val b) := by
  unfold Arm64.evalFpCmp64 Arm64.fpCmp
  have hNa : Arm64.fpIsNaN AsmCore.fpFormat64 a = false := f64IsFinite_not_nan ha
  have hNb : Arm64.fpIsNaN AsmCore.fpFormat64 b = false := f64IsFinite_not_nan hb
  simp only [hNa, hNb, Bool.or_self, Bool.false_eq_true, ↓reduceIte, fpEq64_finite_iff ha hb]
  by_cases he : f64Val a = f64Val b
  · simp [he]
  · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]; split <;> rfl

end

/-! ## 3. Pure Correctness of All Three `specialcase` Leaves -/

private theorem specialcase_branch1_ok {scale tmp : BitVec 64}
    (hNorm : 0x0010_0000_0000_0000#64 ≤ f64Abs scale)
    (hScaleLt : f64Abs scale < 0x7fd0_0000_0000_0000#64)
    (hTmpLt : f64Abs tmp < 0x3fd0_0000_0000_0000#64) :
    let r := Arm64.fpMul64 0x7f00_0000_0000_0000#64 (Arm64.fpAdd64 scale (Arm64.fpMul64 scale tmp))
    f64IsNaN r = false ∧ f64Sign r = f64Sign scale := by
  intro r
  have ⟨hScaleFin, _⟩ := f64Val_bound_lt_pow2 (e := 2045) (by omega) (by omega) hScaleLt
  have hScaleValGe := f64Val_bound_ge_pow2 (e := 1) (by omega) (by omega) hScaleFin hNorm
  have ⟨hTmpFin, hTmpValLt⟩ := f64Val_bound_lt_pow2 (e := 1021) (by omega) (by omega) hTmpLt
  have ⟨hProdFin, hProdLe⟩ := fpMul64_abs_le_third hScaleFin hScaleValGe hTmpFin hTmpValLt
  have hScaleNz : f64IsZero scale = false := by
    cases h : f64IsZero scale; · rfl
    · have := (f64Val_eq_zero_iff hScaleFin).mpr h; omega
  have ⟨hP, hN⟩ := f64Val_sign_nz hScaleFin hScaleNz
  have ⟨hSumNotNaN, hSumPos, hSumNeg, _⟩ := fpAdd64_finite_props hScaleFin hProdFin
  have hSumSign : f64Sign (Arm64.fpAdd64 scale (Arm64.fpMul64 scale tmp)) = f64Sign scale := by
    cases hs : f64Sign scale
    · exact hSumPos (by have := hP hs; omega)
    · exact hSumNeg (by have := hN hs; omega)
  have ⟨hRNotNaN, hRSign⟩ := fpMul64_posFiniteNz_nonNaN
    (c := 0x7f00_0000_0000_0000#64) (by unfold f64IsFinite; decide) (by decide) (by decide) hSumNotNaN
  exact ⟨hRNotNaN, hRSign.trans hSumSign⟩

private theorem specialcase_branch2b_ok {scale tmp : BitVec 64}
    (hNorm : 0x0010_0000_0000_0000#64 ≤ f64Abs scale)
    (hScaleLt : f64Abs scale < 0x7fd0_0000_0000_0000#64)
    (hTmpLt : f64Abs tmp < 0x3fd0_0000_0000_0000#64) :
    let y := Arm64.fpAdd64 scale (Arm64.fpMul64 scale tmp)
    let r := Arm64.fpMul64 0x0010_0000_0000_0000#64 y
    f64IsNaN r = false ∧ f64Sign r = f64Sign scale := by
  intro y r
  have ⟨hScaleFin, _⟩ := f64Val_bound_lt_pow2 (e := 2045) (by omega) (by omega) hScaleLt
  have hScaleValGe := f64Val_bound_ge_pow2 (e := 1) (by omega) (by omega) hScaleFin hNorm
  have ⟨hTmpFin, hTmpValLt⟩ := f64Val_bound_lt_pow2 (e := 1021) (by omega) (by omega) hTmpLt
  have ⟨hProdFin, hProdLe⟩ := fpMul64_abs_le_third hScaleFin hScaleValGe hTmpFin hTmpValLt
  have hScaleNz : f64IsZero scale = false := by
    cases h : f64IsZero scale
    · rfl
    · have := (f64Val_eq_zero_iff hScaleFin).mpr h; omega
  have ⟨hP, hN⟩ := f64Val_sign_nz hScaleFin hScaleNz
  have ⟨hSumNotNaN, hSumPos, hSumNeg, _⟩ := fpAdd64_finite_props hScaleFin hProdFin
  have hSumSign : f64Sign y = f64Sign scale := by
    cases hs : f64Sign scale
    · exact hSumPos (by have := hP hs; omega)
    · exact hSumNeg (by have := hN hs; omega)
  have ⟨hRNotNaN, hRSign⟩ := fpMul64_posFiniteNz_nonNaN
    (c := 0x0010_0000_0000_0000#64) (by unfold f64IsFinite; decide) (by decide) (by decide) hSumNotNaN
  exact ⟨hRNotNaN, hRSign.trans hSumSign⟩

private theorem specialcase_sterbenz_bounds (S D Y : Int)
    (hSPos : 0 < S) (hD : 3 * D.natAbs ≤ S.natAbs)
    (hErr : 2 ^ 53 * Int.natAbs (Y - (S + D)) ≤ Int.natAbs (S + D)) :
    0 < Y ∧ S.natAbs ≤ 2 * Y.natAbs ∧ Y.natAbs ≤ 2 * S.natAbs := by
  have h1 : 2 * S ≤ 3 * (S + D) ∧ 3 * (S + D) ≤ 4 * S := by omega
  omega

private theorem err53_abs_bound (x s : Int)
    (h : 2 ^ 53 * Int.natAbs (x - s) ≤ Int.natAbs s) :
    2 ^ 53 * x.natAbs ≤ (2 ^ 53 + 1) * s.natAbs := by
  omega

private theorem specialcase_lo_bound (S' Y L : Int)
    (hYErr : 2 ^ 53 * Int.natAbs (Y - S') ≤ Int.natAbs S')
    (hLErr : 2 ^ 53 * Int.natAbs (L - (S' - Y)) ≤ Int.natAbs (S' - Y)) :
    2 ^ 52 * L.natAbs ≤ Y.natAbs := by
  have h1 : 2 ^ 53 * L.natAbs ≤ (2 ^ 53 + 1) * Int.natAbs (S' - Y) := err53_abs_bound L (S' - Y) hLErr
  have h2 : (2 ^ 53 - 1) * Int.natAbs S' ≤ 2 ^ 53 * Y.natAbs := by omega
  have hSym : Int.natAbs (S' - Y) = Int.natAbs (Y - S') := by omega
  rw [hSym] at h1
  have h3 : 2 ^ 53 * (2 ^ 53 * L.natAbs) ≤ (2 ^ 53 + 1) * Int.natAbs S' := by
    have ha := Nat.mul_le_mul_left (2 ^ 53) h1
    have hb := Nat.mul_le_mul_left (2 ^ 53 + 1) hYErr
    rw [Nat.mul_left_comm (2 ^ 53) (2 ^ 53 + 1)] at ha
    exact Nat.le_trans ha hb
  have h4a := Nat.mul_le_mul_left (2 ^ 53 - 1) h3
  have h4b := Nat.mul_le_mul_left (2 ^ 53 + 1) h2
  rw [Nat.mul_left_comm (2 ^ 53 - 1) (2 ^ 53 + 1)] at h4a
  have h4 := Nat.le_trans h4a h4b
  have hC : ((2 ^ 53 + 1) * 2 ^ 53) * (2 ^ 52 * L.natAbs) ≤ ((2 ^ 53 + 1) * 2 ^ 53) * Y.natAbs := by
    have hK : (2 ^ 53 + 1) * 2 ^ 53 * 2 ^ 52 ≤ (2 ^ 53 - 1) * 2 ^ 53 * 2 ^ 53 := by decide
    have hK' := Nat.mul_le_mul_right L.natAbs hK
    simp only [Nat.mul_assoc] at hK' h4 ⊢
    exact Nat.le_trans hK' h4
  exact Nat.le_of_mul_le_mul_left hC (by decide)

/-- Sign-symmetric pure integer core for Branch 2a (`P` stands for `2^1019`, keeping all
    linear-arithmetic coefficients at `≤ 56` bits). -/
private theorem branch2a_hi_bounds (P : Nat) (_hP : 0 < P) (vY vHi : Int)
    (hYPos : 0 < vY) (hYGap : vY ≤ 2 ^ 55 * P - 4 * P)
    (hHiErr : 2 ^ 53 * Int.natAbs (vHi - (2 ^ 55 * P + vY)) ≤ Int.natAbs (2 ^ 55 * P + vY))
    (hHiGap : vHi < 2 ^ 55 * P → vHi ≤ 2 ^ 55 * P - 4 * P)
    (hHiStep2 : 2 * (2 ^ 55 * P) < vHi → 2 * (2 ^ 55 * P) + 16 * P ≤ vHi) :
    2 ^ 55 * P ≤ vHi ∧ vHi ≤ 2 * (2 ^ 55 * P) := by
  constructor
  · by_cases h : 2 ^ 55 * (P : Int) ≤ vHi
    · exact h
    · have := hHiGap (by omega); omega
  · by_cases h : vHi ≤ 2 * (2 ^ 55 * (P : Int))
    · exact h
    · have := hHiStep2 (by omega); omega

private theorem rel53_bound (x s M : Int)
    (hErr : 2 ^ 53 * Int.natAbs (x - s) ≤ Int.natAbs s)
    (hS : Int.natAbs s ≤ M) :
    2 ^ 53 * (s - x) ≤ M ∧ 2 ^ 53 * (x - s) ≤ M := by
  omega

private theorem branch2a_round_ge_one (P : Nat) (s x : Int)
    (hS : 2 ^ 55 * (P : Int) < s)
    (hErr : 2 ^ 53 * Int.natAbs (x - s) ≤ Int.natAbs s)
    (hGap : x < 2 ^ 55 * (P : Int) → x ≤ 2 ^ 55 * (P : Int) - 4 * (P : Int)) :
    2 ^ 55 * (P : Int) ≤ x := by
  by_cases h : 2 ^ 55 * (P : Int) ≤ x
  · exact h
  · have hG := hGap (by omega)
    have hDiff : 2 ^ 53 * (s - x) ≤ s := by omega
    have h1 : s - 2 ^ 55 * (P : Int) + 4 * (P : Int) ≤ s - x := by omega
    have h2 : 2 ^ 53 * (s - 2 ^ 55 * (P : Int) + 4 * (P : Int)) ≤ s := by
      have := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 2 ^ 53)
      exact Int.le_trans this hDiff
    have h3 : 2 ^ 53 * (s - 2 ^ 55 * (P : Int) + 4 * (P : Int)) =
        s + (2 ^ 53 - 1) * (s - 2 ^ 55 * (P : Int)) := by
      have hMul : (2 ^ 53 : Int) * (4 * (P : Int)) = 2 ^ 55 * (P : Int) := by
        rw [← Int.mul_assoc, show (2 ^ 53 : Int) * 4 = 2 ^ 55 by decide]
      have hDist : ∀ (a b c : Int), (2 ^ 53 : Int) * (a - b + c) = 2 ^ 53 * a - 2 ^ 53 * b + 2 ^ 53 * c := by
        intro a b c; omega
      have hDist2 : ∀ (a b : Int), a + (2 ^ 53 - 1) * (a - b) = 2 ^ 53 * a - 2 ^ 53 * b + b := by
        intro a b; omega
      rw [hDist, hMul, hDist2]
    rw [h3] at h2
    have hPos2 : 0 < (2 ^ 53 - 1) * (s - 2 ^ 55 * (P : Int)) :=
      Int.mul_pos (by decide) (by omega)
    omega

private theorem branch2a_hilo_ge_one (P : Nat) (hP : 0 < P) (vY vLo vHi vD3' vLo' vHiLo' : Int)
    (hYPos : 0 < vY) (hYLt : vY < 2 ^ 55 * P)
    (hLo52 : 2 ^ 52 * vLo.natAbs ≤ vY.natAbs)
    (hHiGe : 2 ^ 55 * P ≤ vHi) (hHiLe : vHi ≤ 2 * (2 ^ 55 * P))
    (hHiStep1 : 2 ^ 55 * P < vHi → 2 ^ 55 * P + 8 * P ≤ vHi)
    (hHiErr : 2 ^ 53 * Int.natAbs (vHi - (2 ^ 55 * P + vY)) ≤ Int.natAbs (2 ^ 55 * P + vY))
    (hD3'Err : 2 ^ 53 * Int.natAbs (vD3' - (2 ^ 55 * P + vY - vHi)) ≤ Int.natAbs (2 ^ 55 * P + vY - vHi))
    (hLo'Err : 2 ^ 53 * Int.natAbs (vLo' - (vD3' + vLo)) ≤ Int.natAbs (vD3' + vLo))
    (hHiLo'Err : 2 ^ 53 * Int.natAbs (vHiLo' - (vHi + vLo')) ≤ Int.natAbs (vHi + vLo'))
    (hHiLo'Gap : vHiLo' < 2 ^ 55 * P → vHiLo' ≤ 2 ^ 55 * P - 4 * P) :
    2 ^ 55 * P ≤ vHiLo' := by
  have hStrict : 2 ^ 55 * (P : Int) < vHi + vLo' := by
    by_cases hEq1 : vHi = 2 ^ 55 * P
    · rw [hEq1] at hD3'Err ⊢
      have hD3'Sub : 2 ^ 55 * (P : Int) + vY - 2 ^ 55 * (P : Int) = vY := by omega
      rw [hD3'Sub] at hD3'Err
      have hD3'B := (rel53_bound vD3' vY vY hD3'Err (by omega)).1
      have hLoB : -vY ≤ 2 ^ 52 * vLo := by
        clear hYLt hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hD3'B
        omega
      have hSumPos : 0 < vD3' + vLo := by
        clear hYLt hLo52 hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap
        omega
      have hLo'B := (rel53_bound vLo' (vD3' + vLo) (vD3' + vLo) hLo'Err (by omega)).1
      have hLo'Pos : 0 < vLo' := by
        clear hYPos hYLt hLo52 hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hD3'B hLoB
        omega
      omega
    · have hHiGe2 : 2 ^ 55 * (P : Int) + 8 * P ≤ vHi := hHiStep1 (by omega)
      have hHiB := rel53_bound vHi (2 ^ 55 * P + vY) (2 * (2 ^ 55 * P)) hHiErr (by omega)
      have hDiffLo : -(8 * (P : Int)) < 2 ^ 55 * P + vY - vHi := by
        have hStrict2 : ((2 ^ 55 * (P : Int) + vY).natAbs : Int) < 2 ^ 53 * (8 * (P : Int)) := by
          have : 2 ^ 53 * (8 * (P : Int)) = 2 * (2 ^ 55 * (P : Int)) := by
            rw [← Int.mul_assoc, ← Int.mul_assoc, show (2 ^ 53 : Int) * 8 = 2 * 2 ^ 55 by decide]
          omega
        have h3 : 2 ^ 53 * (vHi - (2 ^ 55 * (P : Int) + vY)) < 2 ^ 53 * (8 * (P : Int)) := by
          clear hLo52 hHiGe hHiLe hHiStep1 hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hEq1 hHiGe2 hHiB
          omega
        have := Int.lt_of_mul_lt_mul_left h3 (by decide : (0 : Int) ≤ 2 ^ 53)
        omega
      have hDiffHi : 2 ^ 55 * P + vY - vHi ≤ 8 * (P : Int) := by
        have h1 : 2 ^ 53 * ((2 ^ 55 * P + vY) - vHi) ≤ 2 ^ 53 * (8 * (P : Int)) := by
          have h2 : 2 * (2 ^ 55 * (P : Int)) = 2 ^ 53 * (8 * (P : Int)) := by
            rw [← Int.mul_assoc, ← Int.mul_assoc, show (2 : Int) * 2 ^ 55 = 2 ^ 53 * 8 by decide]
          rw [← h2]; exact hHiB.1
        have := Int.le_of_mul_le_mul_left h1 (by decide : (0 : Int) < 2 ^ 53)
        omega
      have hD3'B := rel53_bound vD3' (2 ^ 55 * P + vY - vHi) (8 * P) hD3'Err (by omega)
      have hD3'Tight : -(P : Int) ≤ 4 * (vD3' - (2 ^ 55 * P + vY - vHi)) ∧
          4 * (vD3' - (2 ^ 55 * P + vY - vHi)) ≤ P := by
        clear hYPos hYLt hLo52 hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hEq1 hHiGe2 hHiB hDiffLo hDiffHi
        omega
      have hLo8 : -(8 * (P : Int)) ≤ vLo ∧ vLo ≤ 8 * (P : Int) := by
        have h1 : 2 ^ 52 * (vLo.natAbs : Int) ≤ 2 ^ 52 * (8 * (P : Int)) := by
          have h2 : 2 ^ 52 * (8 * (P : Int)) = 2 ^ 55 * (P : Int) := by
            rw [← Int.mul_assoc, show (2 ^ 52 : Int) * 8 = 2 ^ 55 by decide]
          rw [h2]; clear hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hEq1 hHiGe2 hHiB hDiffLo hDiffHi hD3'B hD3'Tight
          omega
        have := Int.le_of_mul_le_mul_left h1 (by decide : (0 : Int) < 2 ^ 52)
        omega
      have hSum17 : ((vD3' + vLo).natAbs : Int) ≤ 17 * (P : Int) := by
        clear hYPos hYLt hLo52 hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hEq1 hHiGe2 hHiB hD3'B
        omega
      have hLo'B := rel53_bound vLo' (vD3' + vLo) (17 * P) hLo'Err hSum17
      have hLo'Tight : -(P : Int) ≤ 4 * (vLo' - (vD3' + vLo)) := by
        clear hYPos hYLt hLo52 hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hEq1 hHiGe2 hHiB hDiffLo hDiffHi hD3'B hD3'Tight hLo8 hSum17
        omega
      by_cases hHiGe3 : 2 ^ 55 * (P : Int) + 16 * P ≤ vHi
      · have hYGe : 8 * (P : Int) < vY := by
          clear hLo52 hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hEq1 hHiGe2 hHiB hD3'B hD3'Tight hLo8 hSum17 hLo'B hLo'Tight
          omega
        have hYPlusLo : 4 * (P : Int) < vY + vLo := by
          clear hYLt hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hEq1 hHiGe2 hHiB hDiffLo hDiffHi hD3'B hD3'Tight hLo8 hSum17 hLo'B hLo'Tight hHiGe3
          omega
        clear hYPos hYLt hLo52 hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hEq1 hHiGe2 hHiB hDiffLo hDiffHi hD3'B hLo8 hSum17 hLo'B hHiGe3 hYGe
        omega
      · have hYSmall : vY < 24 * (P : Int) := by
          clear hLo52 hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hEq1 hHiGe2 hHiB hD3'B hD3'Tight hLo8 hSum17 hLo'B hLo'Tight
          omega
        have hSumPos2 : 0 ≤ 2 ^ 55 * (P : Int) + vY :=
          Int.add_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg P)) (Int.le_of_lt hYPos)
        have hSumLe24 : ((2 ^ 55 * (P : Int) + vY).natAbs : Int) ≤ 2 ^ 55 * (P : Int) + 24 * (P : Int) := by
          rw [Int.ofNat_natAbs_of_nonneg hSumPos2]
          exact Int.add_le_add_left (Int.le_of_lt hYSmall) _
        have hHiB2 := rel53_bound vHi (2 ^ 55 * P + vY) (2 ^ 55 * P + 24 * P) hHiErr hSumLe24
        have hYGe3 : 3 * (P : Int) ≤ vY := by
          have h1 : 2 ^ 53 * (vHi - (2 ^ 55 * P + vY)) ≤ 2 ^ 53 * (5 * (P : Int)) := by
            have h2 : 2 ^ 55 * (P : Int) + 24 * (P : Int) ≤ 2 ^ 53 * (5 * (P : Int)) := by
              have hEq : 2 ^ 53 * (5 * (P : Int)) = 2 ^ 55 * (P : Int) + 2 ^ 53 * (P : Int) := by
                rw [← Int.mul_assoc, show (2 ^ 53 : Int) * 5 = 2 ^ 55 + 2 ^ 53 by decide, Int.add_mul]
              rw [hEq]
              exact Int.add_le_add_left (Int.mul_le_mul_of_nonneg_right (by decide) (Int.natCast_nonneg P)) _
            exact Int.le_trans hHiB2.2 h2
          have hDiff5 := Int.le_of_mul_le_mul_left h1 (by decide : (0 : Int) < 2 ^ 53)
          clear hYPos hYLt hLo52 hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hEq1 hHiB hDiffLo hDiffHi hD3'B hD3'Tight hLo8 hSum17 hLo'B hLo'Tight hHiGe3 hYSmall hSumPos2 hSumLe24 hHiB2 h1
          omega
        have hLoTiny : -(P : Int) ≤ 4 * vLo := by
          clear hYLt hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hEq1 hHiGe2 hHiB hDiffLo hDiffHi hD3'B hD3'Tight hLo8 hSum17 hLo'B hLo'Tight hHiGe3 hSumPos2 hSumLe24 hHiB2 hYGe3
          omega
        clear hYPos hYLt hLo52 hHiGe hHiLe hHiStep1 hHiErr hD3'Err hLo'Err hHiLo'Err hHiLo'Gap hEq1 hHiGe2 hHiB hDiffLo hDiffHi hD3'B hLo8 hSum17 hLo'B hHiGe3 hYSmall hSumPos2 hSumLe24 hHiB2
        omega
  exact branch2a_round_ge_one P (vHi + vLo') vHiLo' hStrict hHiLo'Err hHiLo'Gap


private theorem specialcase_branch2a_ok {scale tmp : BitVec 64}
    (hNorm : 0x0010_0000_0000_0000#64 ≤ f64Abs scale)
    (hScaleLt : f64Abs scale < 0x7fd0_0000_0000_0000#64)
    (hTmpLt : f64Abs tmp < 0x3fd0_0000_0000_0000#64)
    (hAbsYLtOne :
      (Arm64.evalFpCmp64 true (f64Abs (Arm64.fpAdd64 scale (Arm64.fpMul64 scale tmp))) f64One).n = true) :
    let d3 := Arm64.fpMul64 scale tmp
    let y := Arm64.fpAdd64 scale d3
    let one := if (Arm64.evalFpCmp64 true y 0#64).n then f64NegOne else f64One
    let lo := Arm64.fpAdd64 (Arm64.fpSub64 scale y) d3
    let hi := Arm64.fpAdd64 one y
    let d3' := Arm64.fpAdd64 (Arm64.fpSub64 one hi) y
    let lo' := Arm64.fpAdd64 d3' lo
    let y' := Arm64.fpSub64 (Arm64.fpAdd64 hi lo') one
    let d8 := if (Arm64.evalFpCmp64 false y' 0#64).z then (scale &&& 0x8000_0000_0000_0000#64) else y'
    let r := Arm64.fpMul64 0x0010_0000_0000_0000#64 d8
    f64IsNaN r = false ∧ f64Sign r = f64Sign scale := by
  intro d3 y one lo hi d3' lo' y' d8 r
  have ⟨hScaleFin, hScaleValLt⟩ := f64Val_bound_lt_pow2 (e := 2045) (by omega) (by omega) hScaleLt
  have hScaleValGe := f64Val_bound_ge_pow2 (e := 1) (by omega) (by omega) hScaleFin hNorm
  have ⟨hTmpFin, hTmpValLt⟩ := f64Val_bound_lt_pow2 (e := 1021) (by omega) (by omega) hTmpLt
  have ⟨hD3Fin, hD3Le⟩ := fpMul64_abs_le_third hScaleFin hScaleValGe hTmpFin hTmpValLt
  have hScaleNz : f64IsZero scale = false := by
    cases h : f64IsZero scale
    · rfl
    · have := (f64Val_eq_zero_iff hScaleFin).mpr h; omega
  have ⟨hP, hN⟩ := f64Val_sign_nz hScaleFin hScaleNz
  -- `|scale + d3| ≤ (4/3) * |scale| < 2^2097`
  have hSumLe : Int.natAbs (f64Val scale + f64Val d3) < 2 ^ 2097 := by
    have hTri : 3 * Int.natAbs (f64Val scale + f64Val d3) ≤ 4 * (f64Val scale).natAbs := by
      have h1 := Nat.mul_le_mul_left 3 (Int.natAbs_add_le (f64Val scale) (f64Val d3))
      rw [Nat.mul_add] at h1
      exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_left hD3Le _) (Nat.le_of_eq (Nat.succ_mul 3 _).symm))
    have h4Lt : 4 * (f64Val scale).natAbs < 3 * 2 ^ 2097 := by
      have h1 := Nat.mul_lt_mul_of_pos_left hScaleValLt (by omega : 0 < 4)
      have h2 : 4 * 2 ^ 2096 = 2 * 2 ^ 2097 := by
        rw [Nat.pow_succ 2 2096, Nat.mul_comm (2 ^ 2096) 2, ← Nat.mul_assoc]
      have h3 : 2 * 2 ^ 2097 < 3 * 2 ^ 2097 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
      exact Nat.lt_of_lt_of_le (by rw [h2] at h1; exact h1) (Nat.le_of_lt h3)
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hTri h4Lt)
  have ⟨hYFin, _, hYSignEq, hYErr⟩ := (fpAdd64_finite_props hScaleFin hD3Fin).2.2.2 hSumLe
  have hOneFin : f64IsFinite f64One := by unfold f64IsFinite; decide
  have hOneVal : f64Val f64One = 2 ^ 1074 := by decide
  have hNegOneVal : f64Val f64NegOne = -(2 ^ 1074) := by decide
  have hZeroFin : f64IsFinite 0#64 := by unfold f64IsFinite; decide
  have hZeroVal : f64Val 0#64 = 0 := by decide
  have hYLtOne : (f64Val y).natAbs < 2 ^ 1074 := by
    rw [evalFpCmp64_finite_n (f64IsFinite_abs hYFin) hOneFin, f64Val_abs hYFin, hOneVal] at hAbsYLtOne
    have hLtI : Int.ofNat (f64Val y).natAbs < 2 ^ 1074 := by
      simpa only [decide_eq_true_eq, Int.ofNat_eq_natCast] using hAbsYLtOne
    exact Int.ofNat_lt.mp hLtI
  -- Sign orientation `dir : Int → Int := if f64Sign scale then (- ·) else id`
  let s : Bool := f64Sign scale
  let dir : Int → Int := fun z => if s then -z else z
  have hDirAdd : ∀ a b, dir (a + b) = dir a + dir b := fun a b => by
    dsimp [dir]; cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hDirSub : ∀ a b, dir (a - b) = dir a - dir b := fun a b => by
    dsimp [dir]; cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hDirAbs : ∀ a, (dir a).natAbs = a.natAbs := fun a => by dsimp [dir]; cases s <;> simp
  have hDirScalePos : 0 < dir (f64Val scale) := by
    dsimp only [dir, s]
    rcases Bool.eq_false_or_eq_true (f64Sign scale) with hs | hs
    · simp only [hs, ↓reduceIte]; have := hN hs; exact Int.neg_pos.mpr this
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact hP hs
  have hDirYErr : 2 ^ 53 * Int.natAbs (dir (f64Val y) - (dir (f64Val scale) + dir (f64Val d3))) ≤
      Int.natAbs (dir (f64Val scale) + dir (f64Val d3)) := by
    rw [← hDirAdd, ← hDirSub, hDirAbs, hDirAbs]; exact hYErr
  have ⟨hDirYPos, hSterb1, hSterb2⟩ := specialcase_sterbenz_bounds
    (dir (f64Val scale)) (dir (f64Val d3)) (dir (f64Val y))
    hDirScalePos (by rw [hDirAbs, hDirAbs]; exact hD3Le) hDirYErr
  have hOneEq : one = if s then f64NegOne else f64One := by
    dsimp only [one, s]
    rw [evalFpCmp64_finite_n hYFin hZeroFin, hZeroVal]
    dsimp only [dir, s] at hDirYPos
    rcases Bool.eq_false_or_eq_true (f64Sign scale) with hs | hs
    · simp only [hs, ↓reduceIte] at hDirYPos ⊢
      have hNeg : f64Val y < 0 := Int.neg_pos.mp hDirYPos
      rw [decide_eq_true hNeg]; rfl
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hDirYPos ⊢
      have hNotNeg : ¬(f64Val y < 0) := Int.not_lt.mpr (Int.le_of_lt hDirYPos)
      rw [decide_eq_false hNotNeg]; rfl
  have hOneF : f64IsFinite one := by
    rw [hOneEq]; cases s <;> unfold f64IsFinite <;> decide
  have hDirOne : dir (f64Val one) = 2 ^ 1074 := by
    rw [hOneEq]; dsimp [dir]; cases s <;> simp [hOneVal, hNegOneVal]
  -- Sterbenz on `scale - y` (immediate from `specialcase_sterbenz_bounds`!)
  have hScaleY_sterbenz : f64IsFinite (Arm64.fpSub64 scale y) ∧
      f64Val (Arm64.fpSub64 scale y) = f64Val scale - f64Val y := by
    rw [hDirAbs, hDirAbs] at hSterb1 hSterb2
    refine fpSub64_sterbenz hScaleFin hYFin ?_ hSterb1 hSterb2
    dsimp only [dir, s] at hDirScalePos hDirYPos
    rcases Bool.eq_false_or_eq_true (f64Sign scale) with hs | hs
    · right; simp only [hs, ↓reduceIte] at hDirScalePos hDirYPos
      exact ⟨Int.le_of_lt (Int.neg_pos.mp hDirScalePos), Int.le_of_lt (Int.neg_pos.mp hDirYPos)⟩
    · left; simp only [hs, Bool.false_eq_true, ↓reduceIte] at hDirScalePos hDirYPos
      exact ⟨Int.le_of_lt hDirScalePos, Int.le_of_lt hDirYPos⟩
  -- `lo = (scale - y) + d3`
  have hLoExact : f64Val (Arm64.fpSub64 scale y) + f64Val d3 = (f64Val scale + f64Val d3) - f64Val y := by
    rw [hScaleY_sterbenz.2]; omega
  have hLoSumBound : 2 ^ 53 * Int.natAbs (f64Val (Arm64.fpSub64 scale y) + f64Val d3) ≤
      Int.natAbs (f64Val scale + f64Val d3) := by
    rw [hLoExact, show Int.natAbs ((f64Val scale + f64Val d3) - f64Val y) =
      Int.natAbs (f64Val y - (f64Val scale + f64Val d3)) by omega]; exact hYErr
  have hLoSumLe : Int.natAbs (f64Val (Arm64.fpSub64 scale y) + f64Val d3) < 2 ^ 2097 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2 ^ 53)) hLoSumBound) hSumLe
  have ⟨hLoFin, _, _, hLoErr⟩ := (fpAdd64_finite_props hScaleY_sterbenz.1 hD3Fin).2.2.2 hLoSumLe
  have hLo52 : 2 ^ 52 * (f64Val lo).natAbs ≤ (f64Val y).natAbs :=
    specialcase_lo_bound (f64Val scale + f64Val d3) (f64Val y) (f64Val lo) hYErr
      (by rw [← hLoExact]; exact hLoErr)
  have hP1074 : (2 ^ 1074 : Nat) = 2 ^ 55 * 2 ^ 1019 := by rw [← Nat.pow_add]
  have hP1021 : (2 ^ 1021 : Nat) = 4 * 2 ^ 1019 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ 1019)]
  have hP1022 : (2 ^ 1022 : Nat) = 8 * 2 ^ 1019 := by
    rw [Nat.pow_succ, hP1021, Nat.mul_comm _ 2, ← Nat.mul_assoc]
  have hP1023 : (2 ^ 1023 : Nat) = 16 * 2 ^ 1019 := by
    rw [Nat.pow_succ, hP1022, Nat.mul_comm _ 2, ← Nat.mul_assoc]
  have hLoLt1 : (f64Val lo).natAbs < 2 ^ 1074 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2 ^ 52)) hLo52) hYLtOne
  -- Helper: `5 * 2^1074 < 2^2097`
  have hFiveOneLt : 5 * 2 ^ 1074 < 2 ^ 2097 := by
    have h1 : 2 ^ 1077 < 2 ^ 2097 := Nat.pow_lt_pow_right (by omega) (by omega)
    have h2 : 2 ^ 1077 = 8 * 2 ^ 1074 := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (2 ^ 1074)]
    have h3 : 5 * 2 ^ 1074 ≤ 8 * 2 ^ 1074 := Nat.mul_le_mul_right _ (by omega)
    exact Nat.lt_of_le_of_lt (by rw [← h2] at h3; exact h3) h1
  -- `hi = one + y`
  have hOneAbs : (f64Val one).natAbs = 2 ^ 1074 := by rw [← hDirAbs, hDirOne]; rfl
  have hHiSumLe : Int.natAbs (f64Val one + f64Val y) < 2 ^ 2097 := by
    have h1 := Int.natAbs_add_le (f64Val one) (f64Val y)
    have h2 : (f64Val one).natAbs + (f64Val y).natAbs ≤ 5 * 2 ^ 1074 := by
      rw [hOneAbs]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hYLtOne) _)
        (by rw [show 2 ^ 1074 + 2 ^ 1074 = 2 * 2 ^ 1074 by omega]; exact Nat.mul_le_mul_right _ (by omega))
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hFiveOneLt
  have ⟨hHiFin, _, _, hHiErr⟩ := (fpAdd64_finite_props hOneF hYFin).2.2.2 hHiSumLe
  have hP1074Int : (2 ^ 1074 : Int) = 2 ^ 55 * ((2 ^ 1019 : Nat) : Int) := by
    have h : ((2 ^ 1074 : Nat) : Int) = ((2 ^ 55 * 2 ^ 1019 : Nat) : Int) := congrArg Nat.cast hP1074
    rw [Int.natCast_mul] at h
    exact h
  have hDirHiErr : 2 ^ 53 * Int.natAbs (dir (f64Val hi) - (2 ^ 55 * (2 ^ 1019 : Nat) + dir (f64Val y))) ≤
      Int.natAbs (2 ^ 55 * (2 ^ 1019 : Nat) + dir (f64Val y)) := by
    have hEq : (2 ^ 55 * (2 ^ 1019 : Nat) : Int) + dir (f64Val y) = dir (f64Val one + f64Val y) := by
      rw [hDirAdd, hDirOne, hP1074Int]
    rw [hEq, ← hDirSub, hDirAbs, hDirAbs]; exact hHiErr
  have h4P_le : (4 * ((2 ^ 1019 : Nat) : Int)) ≤ 2 ^ 55 * ((2 ^ 1019 : Nat) : Int) := by
    have hN : ((4 * 2 ^ 1019 : Nat) : Int) ≤ ((2 ^ 55 * 2 ^ 1019 : Nat) : Int) :=
      Int.ofNat_le.mpr (Nat.mul_le_mul_right (2 ^ 1019) (by decide : 4 ≤ 2 ^ 55))
    rw [Int.natCast_mul, Int.natCast_mul] at hN; exact hN
  have hCastSub : (((2 ^ 55 * 2 ^ 1019 - 4 * 2 ^ 1019 : Nat) : Int)) =
      2 ^ 55 * ((2 ^ 1019 : Nat) : Int) - 4 * ((2 ^ 1019 : Nat) : Int) := by
    have h4Le : 4 * 2 ^ 1019 ≤ 2 ^ 55 * 2 ^ 1019 := Nat.mul_le_mul_right _ (by decide)
    rw [Int.ofNat_sub h4Le, Int.natCast_mul, Int.natCast_mul]; rfl
  have hHiBounds : 2 ^ 55 * (2 ^ 1019 : Nat) ≤ dir (f64Val hi) ∧
      dir (f64Val hi) ≤ 2 * (2 ^ 55 * (2 ^ 1019 : Nat)) := by
    refine branch2a_hi_bounds (2 ^ 1019) (Nat.pow_pos (by decide)) (dir (f64Val y)) (dir (f64Val hi))
      hDirYPos ?_ hDirHiErr ?_ ?_
    · have hG := f64Val_lt_one_gap hYFin hYLtOne
      rw [← hDirAbs, hP1074, hP1021] at hG
      rw [← Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hDirYPos), ← hCastSub]
      exact Int.ofNat_le.mpr hG
    · intro hLt
      by_cases hp : 0 ≤ dir (f64Val hi)
      · have hNatLt : (f64Val hi).natAbs < 2 ^ 1074 := by
          rw [← hDirAbs]; exact Int.ofNat_lt.mp (by rw [Int.ofNat_natAbs_of_nonneg hp]; change dir (f64Val hi) < (2 ^ 1074 : Int); rw [hP1074Int]; exact hLt)
        have hG := f64Val_lt_one_gap hHiFin hNatLt
        rw [← hDirAbs, hP1074, hP1021] at hG
        rw [← Int.ofNat_natAbs_of_nonneg hp, ← hCastSub]
        exact Int.ofNat_le.mpr hG
      · have hHiNeg : dir (f64Val hi) ≤ 0 := Int.le_of_lt (Int.not_le.mp hp)
        have hSubNonneg : 0 ≤ 2 ^ 55 * ((2 ^ 1019 : Nat) : Int) - 4 * ((2 ^ 1019 : Nat) : Int) :=
          Int.sub_nonneg.mpr h4P_le
        exact Int.le_trans hHiNeg hSubNonneg
    · intro hGt
      have hHiPos : 0 ≤ dir (f64Val hi) := by
        have h0 : (0 : Int) ≤ 2 * (2 ^ 55 * (2 ^ 1019 : Nat)) :=
          Int.mul_nonneg (by decide) (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
        exact Int.le_trans h0 (Int.le_of_lt hGt)
      have hNatGt : 2 * 2 ^ 1074 < (f64Val hi).natAbs := by
        rw [← hDirAbs]; exact Int.ofNat_lt.mp (by
          rw [Int.ofNat_natAbs_of_nonneg hHiPos, Int.natCast_mul]
          change 2 * (2 ^ 1074 : Int) < dir (f64Val hi)
          rw [hP1074Int]; exact hGt)
      have hG := f64Val_gt_two_step hHiFin hNatGt
      rw [← hDirAbs, hP1074, hP1023] at hG
      rw [← Int.ofNat_natAbs_of_nonneg hHiPos]
      have hG' := Int.ofNat_le.mpr hG
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at hG'
      exact hG'
  -- Sterbenz on `one - hi`
  have hHiGe1 : 2 ^ 1074 ≤ dir (f64Val hi) := by rw [hP1074Int]; exact hHiBounds.1
  have hHiLe2 : dir (f64Val hi) ≤ 2 * 2 ^ 1074 := by rw [hP1074Int]; exact hHiBounds.2
  have hHiNonneg : 0 ≤ dir (f64Val hi) :=
    Int.le_trans (Int.natCast_nonneg (2 ^ 1074)) hHiGe1
  have hHiAbsGe : 2 ^ 1074 ≤ (f64Val hi).natAbs := by
    rw [← hDirAbs]; exact Int.ofNat_le.mp (by rw [Int.ofNat_natAbs_of_nonneg hHiNonneg]; exact hHiGe1)
  have hHiAbsLe : (f64Val hi).natAbs ≤ 2 * 2 ^ 1074 := by
    rw [← hDirAbs]; exact Int.ofNat_le.mp (by rw [Int.ofNat_natAbs_of_nonneg hHiNonneg]; exact hHiLe2)
  have hOneHi_sterbenz : f64IsFinite (Arm64.fpSub64 one hi) ∧
      f64Val (Arm64.fpSub64 one hi) = f64Val one - f64Val hi := by
    refine fpSub64_sterbenz hOneF hHiFin ?_
      (by rw [hOneAbs]; exact Nat.le_trans hHiAbsGe (Nat.le_mul_of_pos_left _ (by omega)))
      (by rw [hOneAbs]; exact hHiAbsLe)
    dsimp only [dir, s] at hDirOne hHiGe1
    have hPos1074 : (0 : Int) < 2 ^ 1074 := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    rcases Bool.eq_false_or_eq_true (f64Sign scale) with hs | hs
    · right; simp only [hs, ↓reduceIte] at hDirOne hHiGe1
      have h1 : f64Val one < 0 := Int.neg_pos.mp (by rw [hDirOne]; exact hPos1074)
      have h2 : f64Val hi < 0 := Int.neg_pos.mp (Int.lt_of_lt_of_le hPos1074 hHiGe1)
      exact ⟨Int.le_of_lt h1, Int.le_of_lt h2⟩
    · left; simp only [hs, Bool.false_eq_true, ↓reduceIte] at hDirOne hHiGe1
      exact ⟨Int.le_of_lt (by rw [hDirOne]; exact hPos1074), Int.le_of_lt (Int.lt_of_lt_of_le hPos1074 hHiGe1)⟩
  -- `d3' = (one - hi) + y`, `lo' = d3' + lo`, `hi + lo'`
  have hD3'SumEq : f64Val (Arm64.fpSub64 one hi) + f64Val y = (f64Val one + f64Val y) - f64Val hi := by
    rw [hOneHi_sterbenz.2]; omega
  have hD3'SumLe1 : Int.natAbs (f64Val (Arm64.fpSub64 one hi) + f64Val y) ≤ 2 ^ 1074 := by
    rw [hD3'SumEq, ← hDirAbs, hDirSub, hDirAdd, hDirOne]
    have hYNonneg : 0 ≤ dir (f64Val y) := Int.le_of_lt hDirYPos
    have hYLtI : dir (f64Val y) < 2 ^ 1074 := by
      rw [← Int.ofNat_natAbs_of_nonneg hYNonneg, hDirAbs]; exact Int.ofNat_lt.mpr hYLtOne
    have hBnd : ∀ (B : Nat) (a b : Int), 0 < a → a < B → (B : Int) ≤ b → b ≤ 2 * (B : Int) →
        Int.natAbs ((B : Int) + a - b) ≤ B := fun B a b _ _ _ _ => by omega
    exact hBnd (2 ^ 1074) (dir (f64Val y)) (dir (f64Val hi)) hDirYPos hYLtI hHiGe1 hHiLe2
  have hD3'SumLe : Int.natAbs (f64Val (Arm64.fpSub64 one hi) + f64Val y) < 2 ^ 2097 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hD3'SumLe1 (Nat.le_mul_of_pos_left _ (by omega : 0 < 5))) hFiveOneLt
  have ⟨hD3'Fin, _, _, hD3'Err⟩ := (fpAdd64_finite_props hOneHi_sterbenz.1 hYFin).2.2.2 hD3'SumLe
  have hD3'Le2 : (f64Val d3').natAbs ≤ 2 * 2 ^ 1074 := by
    have h1 := err53_abs_bound (f64Val d3') (f64Val (Arm64.fpSub64 one hi) + f64Val y) hD3'Err
    have h2 : 2 ^ 53 * (f64Val d3').natAbs ≤ (2 ^ 53 + 1) * 2 ^ 1074 :=
      Nat.le_trans h1 (Nat.mul_le_mul_left _ hD3'SumLe1)
    have h3 : (2 ^ 53 + 1) * 2 ^ 1074 ≤ 2 ^ 53 * (2 * 2 ^ 1074) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h2 h3) (by decide)
  have hLo'SumLe3 : Int.natAbs (f64Val d3' + f64Val lo) ≤ 3 * 2 ^ 1074 := by
    have h1 := Int.natAbs_add_le (f64Val d3') (f64Val lo)
    have hAdd := Nat.add_le_add hD3'Le2 (Nat.le_of_lt hLoLt1)
    exact Nat.le_trans h1 (Nat.le_trans hAdd (Nat.le_of_eq (Nat.succ_mul 2 _).symm))
  have hLo'SumLe : Int.natAbs (f64Val d3' + f64Val lo) < 2 ^ 2097 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hLo'SumLe3 (Nat.mul_le_mul_right _ (by omega : 3 ≤ 5))) hFiveOneLt
  have ⟨hLo'Fin, _, _, hLo'Err⟩ := (fpAdd64_finite_props hD3'Fin hLoFin).2.2.2 hLo'SumLe
  have hLo'Le4 : (f64Val lo').natAbs ≤ 4 * 2 ^ 1074 := by
    have h1 := err53_abs_bound (f64Val lo') (f64Val d3' + f64Val lo) hLo'Err
    have h2 := Nat.le_trans h1 (Nat.mul_le_mul_left _ hLo'SumLe3)
    have h3 : (2 ^ 53 + 1) * (3 * 2 ^ 1074) ≤ 2 ^ 53 * (4 * 2 ^ 1074) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h2 h3) (by decide)
  have hHiLo'Sum6 : Int.natAbs (f64Val hi + f64Val lo') ≤ 6 * 2 ^ 1074 := by
    have h1 := Int.natAbs_add_le (f64Val hi) (f64Val lo')
    have hAdd := Nat.add_le_add hHiAbsLe hLo'Le4
    exact Nat.le_trans h1 (Nat.le_trans hAdd (Nat.le_of_eq (by rw [← Nat.add_mul])))
  have hHiLo'SumLe : Int.natAbs (f64Val hi + f64Val lo') < 2 ^ 2097 := by
    have h6Lt : 6 * 2 ^ 1074 < 2 ^ 2097 := by
      have h1' : 2 ^ 1077 < 2 ^ 2097 := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2' : 2 ^ 1077 = 8 * 2 ^ 1074 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (2 ^ 1074)]
      exact Nat.lt_of_le_of_lt (by rw [h2']; exact Nat.mul_le_mul_right _ (by omega)) h1'
    exact Nat.lt_of_le_of_lt hHiLo'Sum6 h6Lt
  have ⟨hHiLo'Fin, _, _, hHiLo'Err⟩ := (fpAdd64_finite_props hHiFin hLo'Fin).2.2.2 hHiLo'SumLe
  -- Invoke `branch2a_hilo_ge_one` to get `2^1074 ≤ dir (f64Val (fpAdd64 hi lo'))`!
  have hDirHiLo'Ge : 2 ^ 1074 ≤ dir (f64Val (Arm64.fpAdd64 hi lo')) := by
    rw [hP1074Int]
    refine branch2a_hilo_ge_one (2 ^ 1019) (Nat.pow_pos (by decide))
      (dir (f64Val y)) (dir (f64Val lo)) (dir (f64Val hi)) (dir (f64Val d3'))
      (dir (f64Val lo')) (dir (f64Val (Arm64.fpAdd64 hi lo')))
      hDirYPos
      (by rw [← hP1074Int, ← Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hDirYPos), hDirAbs]; exact Int.ofNat_lt.mpr hYLtOne)
      (by rwa [hDirAbs, hDirAbs])
      hHiBounds.1 hHiBounds.2
      (fun hGt => by
        have hNatGt : 2 ^ 1074 < (f64Val hi).natAbs := by
          rw [← hDirAbs]; exact Int.ofNat_lt.mp (by rw [Int.ofNat_natAbs_of_nonneg hHiNonneg]; change (2 ^ 1074 : Int) < dir (f64Val hi); rw [hP1074Int]; exact hGt)
        have hG := f64Val_gt_one_step hHiFin hNatGt
        rw [← hDirAbs, hP1074, hP1022] at hG
        rw [← Int.ofNat_natAbs_of_nonneg hHiNonneg]
        have hG' := Int.ofNat_le.mpr hG
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at hG'
        exact hG')
      hDirHiErr
      (by
        have hEq : (2 ^ 55 * (2 ^ 1019 : Nat) : Int) + dir (f64Val y) - dir (f64Val hi) =
            dir (f64Val (Arm64.fpSub64 one hi) + f64Val y) := by
          rw [hD3'SumEq, hDirSub, hDirAdd, hDirOne, hP1074Int]
        rw [hEq, ← hDirSub, hDirAbs, hDirAbs]; exact hD3'Err)
      (by rw [← hDirAdd, ← hDirSub, hDirAbs, hDirAbs]; exact hLo'Err)
      (by rw [← hDirAdd, ← hDirSub, hDirAbs, hDirAbs]; exact hHiLo'Err)
      (fun hLt => by
        by_cases hp : 0 ≤ dir (f64Val (Arm64.fpAdd64 hi lo'))
        · have hNatLt : (f64Val (Arm64.fpAdd64 hi lo')).natAbs < 2 ^ 1074 := by
            rw [← hDirAbs]; exact Int.ofNat_lt.mp (by rw [Int.ofNat_natAbs_of_nonneg hp]; change dir (f64Val (Arm64.fpAdd64 hi lo')) < (2 ^ 1074 : Int); rw [hP1074Int]; exact hLt)
          have hG := f64Val_lt_one_gap hHiLo'Fin hNatLt
          rw [← hDirAbs, hP1074, hP1021] at hG
          rw [← Int.ofNat_natAbs_of_nonneg hp, ← hCastSub]
          exact Int.ofNat_le.mpr hG
        · exact Int.le_trans (Int.le_of_lt (Int.not_le.mp hp)) (Int.sub_nonneg.mpr h4P_le))
  -- `y' = (hi + lo') - one` and `d8 = if y' == 0 then (scale &&& signbit) else y'`
  have hY'SumLe : Int.natAbs (f64Val (Arm64.fpAdd64 hi lo') - f64Val one) < 2 ^ 2097 := by
    have hHiLo'Le7 : (f64Val (Arm64.fpAdd64 hi lo')).natAbs ≤ 7 * 2 ^ 1074 := by
      have h1 := err53_abs_bound (f64Val (Arm64.fpAdd64 hi lo')) (f64Val hi + f64Val lo') hHiLo'Err
      have h2 := Nat.le_trans h1 (Nat.mul_le_mul_left _ hHiLo'Sum6)
      have h3 : (2 ^ 53 + 1) * (6 * 2 ^ 1074) ≤ 2 ^ 53 * (7 * 2 ^ 1074) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans h2 h3) (by decide)
    have hTri : Int.natAbs (f64Val (Arm64.fpAdd64 hi lo') - f64Val one) ≤ 8 * 2 ^ 1074 := by
      have h1 : Int.natAbs (f64Val (Arm64.fpAdd64 hi lo') - f64Val one) ≤
          (f64Val (Arm64.fpAdd64 hi lo')).natAbs + (f64Val one).natAbs := by
        rw [Int.sub_eq_add_neg]; exact Nat.le_trans (Int.natAbs_add_le _ _) (by rw [Int.natAbs_neg]; exact Nat.le_refl _)
      rw [hOneAbs] at h1
      exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right hHiLo'Le7 _) (Nat.le_of_eq (Nat.succ_mul 7 _).symm))
    have h8Lt : 8 * 2 ^ 1074 < 2 ^ 2097 := by
      have h1' : 2 ^ 1077 < 2 ^ 2097 := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2' : 2 ^ 1077 = 8 * 2 ^ 1074 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (2 ^ 1074)]
      rwa [← h2']
    exact Nat.lt_of_le_of_lt hTri h8Lt
  have ⟨hY'Fin, hY'Z, hY'SignEq, _⟩ := (fpSub64_finite_props hHiLo'Fin hOneF).2.2.2 hY'SumLe
  have hD8Props : f64IsNaN d8 = false ∧ f64Sign d8 = f64Sign scale := by
    dsimp only [d8]
    rw [evalFpCmp64_finite_z hY'Fin hZeroFin, hZeroVal]
    by_cases hZ : f64Val y' = 0
    · have hZ' : f64Val (Arm64.fpSub64 (Arm64.fpAdd64 hi lo') one) = 0 := hZ
      rw [decide_eq_true hZ']; simp only [↓reduceIte]
      have hMask : scale &&& 0x8000_0000_0000_0000#64 = f64PackZero (f64Sign scale) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, f64Sign_eq_div]
        have hM : (0x8000_0000_0000_0000#64).toNat = 2 ^ 63 := by decide
        rw [hM]; have hlt := scale.isLt
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow]
        by_cases h63 : i = 63
        · subst h63
          have hDiv : scale.toNat / 2 ^ 63 % 2 = 0 ∨ scale.toNat / 2 ^ 63 % 2 = 1 := by omega
          rcases hDiv with hd | hd
          · simp [hd, f64PackZero, f64PosZero, Nat.testBit_eq_decide_div_mod_eq]
          · simp [hd, f64PackZero, f64NegZero, Nat.testBit_eq_decide_div_mod_eq]
        · have hne : 63 ≠ i := by omega
          have hDiv : scale.toNat / 2 ^ 63 % 2 = 0 ∨ scale.toNat / 2 ^ 63 % 2 = 1 := by omega
          rcases hDiv with hd | hd
          · simp [hd, hne, f64PackZero, f64PosZero]
          · have hNeg0 : f64NegZero.toNat = 2 ^ 63 := by decide
            have h1 : (1 != 0) = true := rfl
            simp only [hd, f64PackZero, h1, ↓reduceIte, hNeg0]
            rw [Nat.testBit_two_pow]; simp [hne]
      rw [hMask]; cases f64Sign scale <;> decide
    · have hZ' : f64Val (Arm64.fpSub64 (Arm64.fpAdd64 hi lo') one) ≠ 0 := hZ
      rw [decide_eq_false hZ']; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨f64IsFinite_not_nan hY'Fin, ?_⟩
      have hDiffNz : f64Val (Arm64.fpAdd64 hi lo') - f64Val one ≠ 0 := fun h0 => hZ (hY'Z h0)
      rw [hY'SignEq hDiffNz]
      have hDirDiff : 0 < dir (f64Val (Arm64.fpAdd64 hi lo') - f64Val one) := by
        have hNonneg : 0 ≤ dir (f64Val (Arm64.fpAdd64 hi lo') - f64Val one) := by
          rw [hDirSub, hDirOne]; exact Int.sub_nonneg.mpr hDirHiLo'Ge
        have hNz : dir (f64Val (Arm64.fpAdd64 hi lo') - f64Val one) ≠ 0 := fun h0 =>
          hDiffNz (by have := hDirAbs (f64Val (Arm64.fpAdd64 hi lo') - f64Val one); rw [h0] at this; exact Int.natAbs_eq_zero.mp this.symm)
        omega
      dsimp only [dir, s] at hDirDiff
      rcases Bool.eq_false_or_eq_true (f64Sign scale) with hs | hs
      · simp only [hs, ↓reduceIte] at hDirDiff ⊢
        have hNeg : f64Val (Arm64.fpAdd64 hi lo') - f64Val one < 0 := Int.neg_pos.mp hDirDiff
        exact decide_eq_true hNeg
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hDirDiff ⊢
        have hNotNeg : ¬(f64Val (Arm64.fpAdd64 hi lo') - f64Val one < 0) := Int.not_lt.mpr (Int.le_of_lt hDirDiff)
        exact decide_eq_false hNotNeg
  have ⟨hRNotNaN, hRSign⟩ := fpMul64_posFiniteNz_nonNaN
    (c := 0x0010_0000_0000_0000#64) (by unfold f64IsFinite; decide) (by decide) (by decide) hD8Props.1
  exact ⟨hRNotNaN, hRSign.trans hD8Props.2⟩

/-! ## 4. Local `Op.isaRaw 0x118` (`preserveLow64`) Stepper & V5 `MidProg` Proof -/

private theorem wpOps_isaRaw_preserveLow64
    {A : V4Arch SepProp} [hRaw : HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {vIn : BitVec 128}
    (hIns : envGetList env argVars = [.v128 vIn])
    (hCont : ∀ vOut : BitVec 128, vOut.truncate 64 = vIn.truncate 64 →
      P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 vOut :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x118 argVars :: rest) env k := by
  have hLog : ∀ Q R : SepProp, A.logic.Entails Q R ↔ (Q ⊢ R) := by
    intro Q R; rw [hRaw.logic_eq]; rfl
  rw [← hLog]
  refine ProofLib.V4.Tactics.wpOps_isaRaw_erased (id := 0x118)
    (eff := .pureUndef) (timing := .ditSafe) (retTys := [.v128])
    (by rw [hRaw.rawTable_eq]; decide) fun outs hRel _ => ?_
  rcases hRaw.rawRel_imp cfg 0x118 _ outs hRel with ⟨c, hc⟩
  rw [hIns, arm64RawRel_preserveLow64] at hc
  rcases hc with ⟨vIn', vOut, hEqIn, rfl, hTrunc⟩
  injection hEqIn with hEq1; injection hEq1 with hEqV; subst hEqV
  rw [hLog]
  exact hCont vOut hTrunc

private theorem pure_elim_sep {φ : Prop} {Q : SepProp} (h : φ → (emp ⊢ Q)) :
    (⌜φ⌝ : SepProp) ⊢ Q := by
  have h1 : (⌜φ⌝ : SepProp) ⊢ emp ∗ ⌜φ⌝ := by sep_perm
  exact h1.trans (AtomSep.pure_sepConj_elim_right h)

private def specialcaseV4Spec : V4CallSpec SepProp where
  cc := specialcase_l2.cc
  pre args :=
    match args with
    | [.int .w64 sbits, .int .w64 ki, .v128 tmp] =>
        ⌜SpecialcasePre sbits ki (tmp.truncate 64)⌝
    | _ => ⌜False⌝
  post args rets :=
    match args, rets with
    | [.int .w64 sbits, .int .w64 ki, .v128 _], [.v128 r] =>
        ⌜f64IsNaN (r.truncate 64) = false ∧
         f64Sign (r.truncate 64) = f64Sign (specialcaseScaleBits sbits ki)⌝
    | _, _ => ⌜False⌝

private def fabsV4Spec (ccId : CallConvId) : V4CallSpec SepProp where
  cc := ccId
  pre args :=
    match args with
    | [.v128 _] => emp
    | _ => ⌜False⌝
  post args rets :=
    match args, rets with
    | [.v128 v], [.v128 r] => ⌜r.truncate 64 = f64Abs (v.truncate 64)⌝
    | _, _ => ⌜False⌝

private theorem specialcase_cc_eq :
    specialcase_cc = aapcs64CallConv 2 0 1 1 false := by decide

private theorem bv64_and_bit31_ne_zero_iff (ki : BitVec 64) :
    (ki &&& 2147483648#64 != 0#64) = ki.getLsbD 31 := by
  have hM : (2147483648#64 : BitVec 64).toNat = 2 ^ 31 := by decide
  have hTest : ((ki &&& 2147483648#64).toNat ≠ 0) ↔ ki.toNat.testBit 31 = true := by
    rw [BitVec.toNat_and, hM]
    constructor
    · intro hne
      cases ht : ki.toNat.testBit 31
      · exfalso; apply hne
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow]
        by_cases h31 : 31 = i
        · subst h31; simp [ht]
        · simp [h31]
      · rfl
    · intro ht h0
      have h0' := congrArg (fun n => n.testBit 31) h0
      rw [Nat.testBit_and, Nat.testBit_two_pow, ht] at h0'
      simp at h0'
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
  cases h : ki.toNat.testBit 31
  · simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
    rcases Nat.eq_zero_or_pos (ki &&& 2147483648#64).toNat with hz | hp
    · exact hz
    · exfalso; have := hTest.mp (by omega); rw [h] at this; cases this
  · simp only [bne_iff_ne, ne_eq]
    intro h0; have := hTest.mpr h; rw [h0] at this; simp at this

private theorem trunc64_zext128 (x : BitVec 64) :
    BitVec.truncate 64 (BitVec.zeroExtend 128 x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]

private theorem trunc64_ite_zext128 (c : Bool) (a b : BitVec 64) :
    BitVec.truncate 64 (if c = true then BitVec.zeroExtend 128 a else BitVec.zeroExtend 128 b) =
      if c = true then a else b := by
  cases c <;> simp

private theorem specialcase_branch2a_from_regs {scale tmp v8 v9 v10 : BitVec 64}
    (hv10 : v10 = scale) (hv9 : v9 = tmp)
    (hv8 : v8 = Arm64.fpAdd64 scale (Arm64.fpMul64 scale tmp))
    (hNorm : 0x0010_0000_0000_0000#64 ≤ f64Abs scale)
    (hScaleLt : f64Abs scale < 0x7fd0_0000_0000_0000#64)
    (hTmpLt : f64Abs tmp < 0x3fd0_0000_0000_0000#64)
    (hCmp : (Arm64.evalFpCmp64 true (f64Abs (Arm64.fpAdd64 scale (Arm64.fpMul64 scale tmp))) f64One).n = true) :
    let one := if (Arm64.evalFpCmp64 true v8 0#64).n then f64NegOne else f64One
    let lo := Arm64.fpAdd64 (Arm64.fpSub64 v10 v8) (Arm64.fpMul64 v10 v9)
    let hi := Arm64.fpAdd64 one v8
    let d3' := Arm64.fpAdd64 (Arm64.fpSub64 one hi) v8
    let lo' := Arm64.fpAdd64 d3' lo
    let y' := Arm64.fpSub64 (Arm64.fpAdd64 hi lo') one
    let d8 := if (Arm64.evalFpCmp64 false y' 0#64).z then (scale &&& 0x8000_0000_0000_0000#64) else y'
    let r := Arm64.fpMul64 0x0010_0000_0000_0000#64 d8
    f64IsNaN r = false ∧ f64Sign r = f64Sign scale := by
  subst hv10; subst hv9; subst hv8
  exact specialcase_branch2a_ok hNorm hScaleLt hTmpLt hCmp

private theorem evalFp2Op64_eq_mul (a b : BitVec 64) : Arm64.evalFp2Op64 0#4 a b = Arm64.fpMul64 a b := rfl
private theorem evalFp2Op64_eq_add (a b : BitVec 64) : Arm64.evalFp2Op64 2#4 a b = Arm64.fpAdd64 a b := rfl
private theorem evalFp2Op64_eq_sub (a b : BitVec 64) : Arm64.evalFp2Op64 3#4 a b = Arm64.fpSub64 a b := rfl

private theorem wpBlockTerm_v128_arg {A : V4Arch SepProp} {lm : LeakModel} {envCtx : A.EnvCtx}
    {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop} {blk : BlockId} {v : BitVec 128}
    {P : SepProp}
    (h : ∀ r : BitVec 128, r = v →
      P ⊢ wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blk [.v128 r]) :
    P ⊢ wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blk [.v128 v] :=
  h v rfl

private theorem specialcase_wp
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (sbits ki : BitVec 64) (tmp : BitVec 128)
    (hPre : SpecialcasePre sbits ki (tmp.truncate 64)) :
    let symAddr : SymId → BitVec 64 := fun s =>
      if s == 0 then pl.symAddr "fabs" else pl.atomAddr specialcaseAtomId
    let ext : Arm64EnvCtx :=
      (Arm64EnvCtx.empty symAddr specialcase_ccTable).withCall 0 1 (fabsV4Spec 1)
    let prog : MidProg :=
      MidProg.empty.add 100 { fn := specialcase_l2, cc := specialcase_l2.cc }
    emp ⊢
      wpProgCall arm64V4Arch .erased prog ext { tlsBase := 0#64 }
        (fun o _ => onExit o) 100 specialcase_l2.cc
        [.int .w64 sbits, .int .w64 ki, .v128 tmp]
        (specialcaseV4Spec.post [.int .w64 sbits, .int .w64 ki, .v128 tmp]) := by
  intro symAddr ext prog
  prog_inline
  intro ab _
  prog_steps
  split
  · rename_i hKi
    have hKiBit : ki.getLsbD 31 = true := by rwa [bv64_and_bit31_ne_zero_iff] at hKi
    have hScaleEq : specialcaseScaleBits sbits ki = sbits + 0x3fe0_0000_0000_0000#64 := by
      unfold specialcaseScaleBits; rw [hKiBit]; rfl
    rcases hPre with ⟨hNorm, hScaleLt, hTmpLt⟩
    rw [hScaleEq] at hNorm hScaleLt
    prog_steps
    prog_ext_call! => _
    intro rets
    rcases rets with _ | ⟨r0, _ | _⟩
    · simp only [fabsV4Spec]
      rw [← AtomSep.sepConj_pure_swap]; exact AtomSep.pure_sepConj_elim_right False.elim
    · cases r0 with
      | int _ _ | bool _ =>
        simp only [fabsV4Spec]
        rw [← AtomSep.sepConj_pure_swap]; exact AtomSep.pure_sepConj_elim_right False.elim
      | v128 rFabs =>
        simp only [fabsV4Spec, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append]
        rw [← AtomSep.sepConj_pure_swap]
        refine AtomSep.pure_sepConj_elim_right fun hFabs => ?_
        refine wpOps_isaRaw_preserveLow64 rfl fun v8 hv8 => ?_
        refine wpOps_isaRaw_preserveLow64 rfl fun v9 hv9 => ?_
        refine wpOps_isaRaw_preserveLow64 rfl fun v10 hv10 => ?_
        prog_steps_block
        split
        · rename_i hCmpLt
          prog_steps_block
          refine wpBlockTerm_v128_arg fun d8Ret hD8Eq => ?_
          prog_steps_block
          refine wpBlockTerm_v128_arg fun rRet hREq => ?_
          prog_steps_block
          simp only [specialcaseV4Spec, hScaleEq]
          refine AtomSep.pure_intro ?_
          have hOneImm : Arm64.vfpExpandImm64 (BitVec.ofNat 8 ((3952 - 3584) % 256)) = f64One := by decide
          have hNegOneImm : Arm64.vfpExpandImm64 (BitVec.ofNat 8 ((4080 - 3584) % 256)) = f64NegOne := by decide
          have hCmp1 : ((345 - 344) % 2 == 1) = true := rfl
          have hCmp2 : ((346 - 344) % 2 == 1) = false := rfl
          have hv10' : v10.truncate 64 = sbits + 0x3fe0_0000_0000_0000#64 := by
            rw [hv10, trunc64_zext128]
          have hv9' : v9.truncate 64 = tmp.truncate 64 := by
            rw [hv9, trunc64_zext128]
          have hv8' : v8.truncate 64 = Arm64.fpAdd64 (sbits + 0x3fe0_0000_0000_0000#64)
              (Arm64.fpMul64 (sbits + 0x3fe0_0000_0000_0000#64) (tmp.truncate 64)) := by
            rw [hv8]; repeat rw [trunc64_zext128]
            rw [evalFp2Op64_eq_add, evalFp2Op64_eq_mul]
          have hCmpLt' : (Arm64.evalFpCmp64 true
              (f64Abs (Arm64.fpAdd64 (sbits + 0x3fe0_0000_0000_0000#64)
                (Arm64.fpMul64 (sbits + 0x3fe0_0000_0000_0000#64) (tmp.truncate 64)))) f64One).n = true := by
            rw [hFabs, hOneImm] at hCmpLt
            repeat rw [trunc64_zext128] at hCmpLt
            rw [evalFp2Op64_eq_add, evalFp2Op64_eq_mul] at hCmpLt
            exact hCmpLt
          have hTrunc : rRet.truncate 64 =
              let one := if (Arm64.evalFpCmp64 true (v8.truncate 64) 0#64).n then f64NegOne else f64One
              let lo := Arm64.fpAdd64 (Arm64.fpSub64 (v10.truncate 64) (v8.truncate 64))
                  (Arm64.fpMul64 (v10.truncate 64) (v9.truncate 64))
              let hi := Arm64.fpAdd64 one (v8.truncate 64)
              let d3' := Arm64.fpAdd64 (Arm64.fpSub64 one hi) (v8.truncate 64)
              let lo' := Arm64.fpAdd64 d3' lo
              let y' := Arm64.fpSub64 (Arm64.fpAdd64 hi lo') one
              let d8 := if (Arm64.evalFpCmp64 false y' 0#64).z then
                  ((sbits + 0x3fe0_0000_0000_0000#64) &&& 0x8000_0000_0000_0000#64) else y'
              Arm64.fpMul64 0x0010_0000_0000_0000#64 d8 := by
            rw [hREq, hD8Eq]
            repeat rw [hOneImm]
            repeat rw [hNegOneImm]
            repeat rw [hCmp1]
            repeat rw [hCmp2]
            repeat rw [trunc64_zext128]
            repeat rw [trunc64_ite_zext128]
            repeat rw [evalFp2Op64_eq_mul]
            repeat rw [evalFp2Op64_eq_add]
            repeat rw [evalFp2Op64_eq_sub]
          rw [hTrunc]
          exact specialcase_branch2a_from_regs hv10' hv9' hv8' hNorm hScaleLt hTmpLt hCmpLt'
        · prog_steps_block
          refine wpBlockTerm_v128_arg fun rRet hREq => ?_
          prog_steps_block
          simp only [specialcaseV4Spec, hScaleEq]
          refine AtomSep.pure_intro ?_
          have hTrunc : rRet.truncate 64 =
              Arm64.fpMul64 0x0010_0000_0000_0000#64
                (Arm64.fpAdd64 (sbits + 0x3fe0_0000_0000_0000#64)
                  (Arm64.fpMul64 (sbits + 0x3fe0_0000_0000_0000#64) (tmp.truncate 64))) := by
            rw [hREq]; repeat rw [trunc64_zext128]
            rw [hv8]; repeat rw [trunc64_zext128]
            repeat rw [evalFp2Op64_eq_mul]
            repeat rw [evalFp2Op64_eq_add]
          rw [hTrunc]
          exact specialcase_branch2b_ok hNorm hScaleLt hTmpLt
    · simp only [fabsV4Spec]
      rw [← AtomSep.sepConj_pure_swap]; exact AtomSep.pure_sepConj_elim_right False.elim
  · rename_i hKi
    have hKiBit : ki.getLsbD 31 = false := by
      rw [bv64_and_bit31_ne_zero_iff] at hKi
      cases h : ki.getLsbD 31
      · rfl
      · exact absurd h hKi
    have hScaleEq : specialcaseScaleBits sbits ki = sbits + 0xc0f0_0000_0000_0000#64 := by
      unfold specialcaseScaleBits; rw [hKiBit]; rfl
    rcases hPre with ⟨hNorm, hScaleLt, hTmpLt⟩
    rw [hScaleEq] at hNorm hScaleLt
    prog_steps_block
    refine wpBlockTerm_v128_arg fun rRet hREq => ?_
    prog_steps_block
    simp only [specialcaseV4Spec, hScaleEq]
    refine AtomSep.pure_intro ?_
    have hTrunc : rRet.truncate 64 =
        Arm64.fpMul64 0x7f00_0000_0000_0000#64
          (Arm64.fpAdd64 (sbits + 0xc0f0_0000_0000_0000#64)
            (Arm64.fpMul64 (sbits + 0xc0f0_0000_0000_0000#64) (tmp.truncate 64))) := by
      rw [hREq]
      repeat rw [trunc64_zext128]
      repeat rw [evalFp2Op64_eq_mul]
      repeat rw [evalFp2Op64_eq_add]
    rw [hTrunc]
    exact specialcase_branch1_ok hNorm hScaleLt hTmpLt

private theorem specialcase_canon_abiCallOk
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded specialcaseCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded specialcaseCanonAtom pl)
    (fabsStack : Nat)
    (hFabs : AbiCallOk onExit (pl.symAddr "fabs") ctx (specialcaseFabsSpec fabsStack)) :
    AbiCallOk onExit (pl.atomAddr specialcaseAtomId) ctx (specialcaseSpec (48 + fabsStack)) := by
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr "fabs" else pl.atomAddr specialcaseAtomId
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr specialcase_ccTable).withCall 0 1 (fabsV4Spec 1)
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then fabsStack else 48 + fabsStack
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    refine arm64ExtSound_withCall (cc := aapcs64CallConv 0 0 1 1 false)
      (sig := CallSig.mixed 0 1 0 1 fabsStack .sysv)
      (arm64ExtSound_empty symAddr specialcase_ccTable stackOf)
      (show specialcase_ccTable.lookup 1 = some (aapcs64CallConv 0 0 1 1 false) by decide)
      rfl ?_
    refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 0 1 1 false)
      (stackNeed := fabsStack) (sig := CallSig.mixed 0 1 0 1 fabsStack .sysv)
      rfl (Nat.le_refl _) ?_ ?_ hFabs
    · intro rb; change emp ⊢ emp; sep_perm
    · intro rb rb'
      change ⌜rb'.simd.v0.truncate 64 = f64Abs (rb.simd.v0.truncate 64)⌝ ⊢
        ⌜rb'.simd.v0.truncate 64 = f64Abs (rb.simd.v0.truncate 64)⌝
      sep_perm
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 100) ctx envCtx
        specialcase_cc (stackOf 100) .sysv specialcase_l2 := by
    intro envCtx _ _ _ hCalls tp rb avail post tailPost hSp hAvail
    have hRaw := specialcase_lowerSoundWith onExit pl ctx envCtx fabsStack (fun _ => fabsStack)
      hCode hVen (fun _ _ => Nat.le_refl _)
      (fun desc calleeCc sig spec hMem hLk hSig hCall => by
        have hAll : specialcase_hints.callees.all (fun d =>
            d.sym == 0 && d.target == .sym "fabs" false && d.addend == 0 &&
            d.flavor == .sysv) = true := by decide
        have hD := List.all_eq_true.mp hAll desc hMem
        simp only [Bool.and_eq_true, beq_iff_eq] at hD
        rcases hD with ⟨⟨⟨hS, hT⟩, hA⟩, hFl⟩
        have hFl' : desc.flavor = .sysv := by
          cases hf : desc.flavor
          · rfl
          · exact absurd hFl (by rw [hf]; decide)
          · exact absurd hFl (by rw [hf]; decide)
        rw [hT, hA]
        refine ⟨rfl, ?_⟩
        have hAddr : pl.resolveTarget (.sym "fabs" false) 0 = ext.symAddr desc.sym := by
          rw [hS]
          change pl.symAddr "fabs" + 0#64 = pl.symAddr "fabs"
          exact BitVec.add_zero _
        rw [hAddr]
        have hSt : stackOf desc.sym = fabsStack := by simp [stackOf, hS]
        rw [← hSt, hFl'] at hSig
        exact hCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall)
      tp rb avail post tailPost hSp hAvail
    rcases hRaw with ⟨ab, _, hR⟩
    exact ⟨ab, hR⟩
  have hAbi := abiCallOk_of_singleMidFn_noTpidr
    (ext := ext) (stackOf := stackOf) (sym := 100) (ccId := specialcase_l2.cc)
    (cc := specialcase_cc) (sig := CallSig.mixed 2 1 0 1 (48 + fabsStack) .sysv)
    (fn := specialcase_l2) (spec := specialcaseV4Spec)
    hExtSound (show specialcase_ccTable.lookup specialcase_l2.cc = some specialcase_cc by decide)
    (by rw [specialcase_cc_eq]; rfl) hLower ?_
  · refine AbiCallOk.conseq (Nat.le_refl _) ?_ ?_ hAbi
    · intro rb
      change (specialcaseSpec (48 + fabsStack)).pre rb ⊢
        specialcaseV4Spec.pre (readCallConvArgs specialcase_cc rb)
      rw [specialcase_cc_eq]
      change ⌜SpecialcasePre rb.x0 rb.x1 (rb.simd.v0.truncate 64)⌝ ⊢
        ⌜SpecialcasePre rb.x0 rb.x1 (rb.simd.v0.truncate 64)⌝
      sep_perm
    · intro rb rb'
      change specialcaseV4Spec.post (readCallConvArgs specialcase_cc rb)
          (readCallConvRets specialcase_cc rb') ⊢
        (specialcaseSpec (48 + fabsStack)).post rb rb'
      rw [specialcase_cc_eq]
      change ⌜f64IsNaN (rb'.simd.v0.truncate 64) = false ∧
          f64Sign (rb'.simd.v0.truncate 64) = f64Sign (specialcaseScaleBits rb.x0 rb.x1)⌝ ⊢
        ⌜f64IsNaN (rb'.simd.v0.truncate 64) = false ∧
          f64Sign (rb'.simd.v0.truncate 64) = f64Sign (specialcaseScaleBits rb.x0 rb.x1)⌝
      sep_perm
  · intro args
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩
    · simp only [specialcaseV4Spec]; exact pure_elim_sep False.elim
    · simp only [specialcaseV4Spec]; exact pure_elim_sep False.elim
    · simp only [specialcaseV4Spec]; exact pure_elim_sep False.elim
    · cases a0 with
      | int w0 sbits =>
        cases w0
        all_goals try (simp only [specialcaseV4Spec]; exact pure_elim_sep False.elim)
        cases a1 with
        | int w1 ki =>
          cases w1
          all_goals try (simp only [specialcaseV4Spec]; exact pure_elim_sep False.elim)
          cases a2 with
          | v128 tmp =>
            simp only [specialcaseV4Spec]
            exact pure_elim_sep fun hPre => specialcase_wp onExit pl sbits ki tmp hPre
          | int _ _ | bool _ => simp only [specialcaseV4Spec]; exact pure_elim_sep False.elim
        | v128 _ | bool _ => simp only [specialcaseV4Spec]; exact pure_elim_sep False.elim
      | v128 _ | bool _ => simp only [specialcaseV4Spec]; exact pure_elim_sep False.elim
    · simp only [specialcaseV4Spec]; exact pure_elim_sep False.elim

public section

/-- Template-transported `AbiCallOk` for any caller `CodeAtom` matching `specialcaseCanonAtom`
    (with no veneer at offset `0x58` and any caller-provided `fabs` contract). -/
theorem specialcase_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : pl.veneerAt atom.id 0x58 = none)
    (fabsStack : Nat)
    (hFabs : AbiCallOk onExit (pl.symAddr "fabs") ctx (specialcaseFabsSpec fabsStack))
    (hMatch : matchesCodeAtomTemplate (fun _ => atom.id) specialcaseCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (specialcaseSpec (48 + fabsStack)) := by
  let idMap : AtomId → AtomId := fun _ => atom.id
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded specialcaseCanonAtom pl' :=
    hCode.trans (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded specialcaseCanonAtom pl' := by
    have hEmp : ctx ⊢ emp := by sep_perm
    refine hEmp.trans (atomVeneersLoaded_of_relocs fun r hMem _ => ?_)
    have hOff : r.offset = 0x58 := by
      have hAll : specialcaseCanonAtom.relocs.all (fun x => x.offset == 0x58) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp hAll r hMem)
    simp [pl', remapAtomPlacement, idMap, hOff, hVen]
  exact specialcase_canon_abiCallOk (pl := pl') hCode' hVen' fabsStack hFabs

/-- Canonical-atom `AbiCallOk` for `specialcaseCanonAtom` placed at any `AtomId`. -/
theorem specialcase_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (id : AtomId)
    (hCode : ctx ⊢ CodeAtomLoaded { specialcaseCanonAtom with id := id } pl)
    (hVen : pl.veneerAt id 0x58 = none)
    (fabsStack : Nat)
    (hFabs : AbiCallOk onExit (pl.symAddr "fabs") ctx (specialcaseFabsSpec fabsStack)) :
    AbiCallOk onExit (pl.atomAddr id) ctx (specialcaseSpec (48 + fabsStack)) :=
  specialcase_codeAtom_ok { specialcaseCanonAtom with id := id } hCode hVen fabsStack hFabs
    (by
      unfold matchesCodeAtomTemplate remapRelocTargetsInjective remapReloc remapTargetRef
      simp [specialcaseCanonAtom])

end

end VerifiedLibraries.Musl.Math
