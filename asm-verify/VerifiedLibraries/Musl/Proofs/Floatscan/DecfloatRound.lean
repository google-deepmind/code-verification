/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Floatscan.FloatscanEnv

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# Verified Phase 3 (`DecfloatRound`) of Musl `__floatscan`

ProofLib V5 (`MidProg`) machine-code verification of blocks `bAssemble4` (`254`, `0x0ee0`)
through `bScalbnlTail` (`290`, `0x125c`) of `floatscan_l2`: 4-limb assembly into `binary128`
(including `Ring2047Inv` zero-padding), denormal clamping, bias/`fmodl` rounding, tail-limb
adjustment, `ERANGE` overflow/underflow detection, `8272`-byte local alloca reclaim, and
tail-call to `scalbnl`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.FloatscanFloatscanV4

/-! ## 1. Pure `binary128`, Ring-Buffer, & BitVec Helpers -/

section PureHelpers

private theorem f128OneE9_lo64_zero : f128OneE9.extractLsb' 0 64 = 0#64 := by decide
private theorem f128Half_lo64_zero : f128Half.extractLsb' 0 64 = 0#64 := by decide
private theorem f128OneE9_exp_le : (f128Exp f128OneE9).toNat ≤ 16412 := by decide
private theorem f128Zero_exp_le : (f128Exp f128Zero).toNat ≤ 16414 := by decide
private theorem f128One_exp_le : (f128Exp f128One).toNat ≤ 16383 := by decide
private theorem f128One_finite : f128IsFinite f128One = true := by decide
private theorem f128One_nonzero : f128IsZero f128One = false := by decide
private theorem f128Half_finite : f128IsFinite f128Half = true := by decide
private theorem f128Half_nonzero : f128IsZero f128Half = false := by decide
private theorem f128OfInt32_one_eq : f128OfInt32 1#32 = f128One := by decide
private theorem f128OfInt32_zero_eq : f128OfInt32 0#32 = f128Zero := by decide
private theorem scvtf_one_f64 : Arm64.evalIntToFp64_32 false (1#32 : BitVec 32) = f64One := by decide
private theorem f128IsNaN_two_eps : f128IsNaN (f128Div (f128OfInt32 2#32) f128Eps) = false := by
  rw [f128Div_two_eps]; decide

private theorem fsDivNoUnderflow_two_eps : FsDivNoUnderflow (f128OfInt32 2#32) f128Eps := by
  unfold FsDivNoUnderflow
  have h1 : fpFormat128.unpackFp (f128OfInt32 2#32) = .finite false (2 ^ 112) (-111) := by decide +kernel
  have h2 : fpFormat128.unpackFp f128Eps = .finite false (2 ^ 112) (-224) := by decide +kernel
  rw [h1, h2]; dsimp only
  have hge : (0 : Int) ≤ (-111 : Int) - (-224 : Int) + 16382 := by omega
  simp only [hge, ↓reduceIte]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

private theorem f128IsFinite_of_exp_lt {x : BitVec 128} (h : (f128Exp x).toNat < 0x7fff) :
    f128IsFinite x = true := by
  unfold f128IsFinite; simp only [bne_iff_ne, ne_eq]
  intro heq; have hto := congrArg BitVec.toNat heq
  have h32767 : (0x7fff#15 : BitVec 15).toNat = 32767 := rfl; omega

private theorem f128Exp_packNat_round (sign : Bool) (exp frac : Nat) (hexp : exp < 0x8000) :
    (f128Exp (BitVec.ofNat 128 (fpFormat128.packNat sign exp frac))).toNat = exp := by
  have hexpEq : f128Exp (BitVec.ofNat 128 (fpFormat128.packNat sign exp frac)) =
      BitVec.ofNat 15 exp := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold f128Exp AsmCore.FpFormat.packNat fpFormat128
    have hs : Nat.testBit (if sign then 1 <<< (15 + 112) else 0) (112 + i) = false := by
      cases sign
      · exact Nat.zero_testBit _
      · simp only [↓reduceIte]; rw [Nat.testBit_shiftLeft]
        have hlt : ¬ (112 + i ≥ 15 + 112) := by omega
        simp [hlt]
    have hm : Nat.testBit (frac % (1 <<< 112)) (112 + i) = false := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 112))
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have he : Nat.testBit ((exp % (1 <<< 15)) <<< 112) (112 + i) = Nat.testBit exp i := by
      rw [Nat.testBit_shiftLeft]
      have hge : 112 + i ≥ 112 := by omega
      have hsub : 112 + i - 112 = i := by omega
      rw [decide_eq_true hge, Bool.true_and, hsub, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (by omega)]
    have hlt128 : 112 + i < 128 := by omega
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and,
      BitVec.getLsbD_ofNat, decide_eq_true hlt128, Bool.true_and,
      BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
      Nat.testBit_or, Nat.testBit_or, hs, he, hm]
    simp
  rw [hexpEq, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hexp

private theorem f128Exp_packZero_round (sign : Bool) :
    (f128Exp (BitVec.ofNat 128 (fpFormat128.packZero sign))).toNat = 0 :=
  f128Exp_packNat_round sign 0 0 (by decide)

private theorem unpackFp_finite_bounds_round {x : BitVec 128} {E : Nat}
    (hE : (f128Exp x).toNat ≤ E) (hElt : E < 0x7fff)
    {s : Bool} {sig : Nat} {exp : Int}
    (hu : fpFormat128.unpackFp x = .finite s sig exp) :
    0 < sig ∧ sig < 2 ^ 113 ∧ exp ≤ (E : Int) - 16494 := by
  have hexpRaw : (fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width x)).2.1 =
      (f128Exp x).toNat := by
    change (fpFormat128.unpackRaw x.toNat).2.1 = (f128Exp x).toNat
    unfold AsmCore.FpFormat.unpackRaw f128Exp fpFormat128
    simp only [BitVec.extractLsb'_toNat]
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  have hfracRaw : (fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width x)).2.2 =
      (f128Mant x).toNat := by
    change (fpFormat128.unpackRaw x.toNat).2.2 = (f128Mant x).toNat
    unfold AsmCore.FpFormat.unpackRaw f128Mant fpFormat128
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  dsimp only [AsmCore.FpFormat.unpackFp, AsmCore.FpFormat.unpackFinite] at hu
  rw [hexpRaw, hfracRaw] at hu
  have hmax : fpFormat128.maxExp = 32767 := rfl
  have hmin : fpFormat128.minExp2 = -16494 := by decide
  have hbias : fpFormat128.bias = 16383 := by decide
  have hfrac : fpFormat128.fracBits = 112 := rfl
  have hne : (f128Exp x).toNat ≠ 32767 := by omega
  simp only [hmax, beq_iff_eq, hne, ↓reduceIte] at hu
  by_cases h0 : (f128Exp x).toNat = 0
  · simp only [h0, ↓reduceIte] at hu
    split at hu
    · cases hu
    · rename_i hmne0
      cases hu
      have hmPos : 0 < (f128Mant x).toNat := by
        have : (f128Mant x).toNat ≠ 0 := by simpa using hmne0
        omega
      have hm : (f128Mant x).toNat < 2 ^ 112 := (f128Mant x).isLt
      exact ⟨hmPos, Nat.lt_trans hm (Nat.pow_lt_pow_right (by omega) (by omega)), by rw [hmin]; omega⟩
  · have hne0 : ((f128Exp x).toNat == 0) = false := beq_false_of_ne h0
    simp only [hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hu
    cases hu
    simp only [h0, ↓reduceIte]
    have hm : (f128Mant x).toNat < 2 ^ 112 := (f128Mant x).isLt
    rw [hfrac, hbias]
    have hPos : 0 < (1 <<< 112) ||| (f128Mant x).toNat := by
      refine Nat.pos_of_ne_zero fun hEq0 => ?_
      have htb := congrArg (fun n => Nat.testBit n 112) hEq0
      rw [Nat.testBit_or, Nat.testBit_shiftLeft] at htb
      have h1 : (decide (112 ≥ 112) && Nat.testBit 1 (112 - 112)) = true := by decide
      rw [h1, Bool.true_or, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    refine ⟨hPos, ?_, by simp only [Int.ofNat_eq_natCast]; omega⟩
    exact Nat.or_lt_two_pow
      (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega))
      (Nat.lt_trans hm (Nat.pow_lt_pow_right (by omega) (by omega)))

private theorem unpackFp_no_nan_inf {x : BitVec 128} (hx : f128IsFinite x = true) :
    (∀ sn, fpFormat128.unpackFp x ≠ .nan sn) ∧ (∀ s, fpFormat128.unpackFp x ≠ .inf s) := by
  have hexpRaw : (fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width x)).2.1 =
      (f128Exp x).toNat := by
    change (fpFormat128.unpackRaw x.toNat).2.1 = (f128Exp x).toNat
    unfold AsmCore.FpFormat.unpackRaw f128Exp fpFormat128
    simp only [BitVec.extractLsb'_toNat]
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  unfold f128IsFinite at hx
  have hne : (f128Exp x).toNat ≠ 32767 := by
    simp only [bne_iff_ne, ne_eq] at hx
    intro heq; apply hx; apply BitVec.eq_of_toNat_eq; exact heq
  have hmax : fpFormat128.maxExp = 32767 := rfl
  constructor <;> (intro _ hu; dsimp only [AsmCore.FpFormat.unpackFp] at hu; rw [hexpRaw, hmax] at hu
                   simp only [beq_iff_eq, hne, ↓reduceIte] at hu
                   split at hu <;> cases hu)

private theorem fpProcessNaNs2_none_of_finite {a b : BitVec 128}
    (ha : f128IsFinite a = true) (hb : f128IsFinite b = true) :
    fpProcessNaNs2 fpFormat128 a b = none := by
  unfold fpProcessNaNs2
  cases hua : fpFormat128.unpackFp a with
  | nan sn => exact False.elim ((unpackFp_no_nan_inf ha).1 sn hua)
  | _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim ((unpackFp_no_nan_inf hb).1 sn hub)
    | _ => rfl

private theorem f128Exp_fpRoundDyadicRN_le (sign : Bool) (sig : Nat) (exp2 : Int) (st : Bool)
    (B E : Nat) (hsig : sig < 2 ^ B) (hE2 : 2 ≤ E) (hElt : E < 0x7fff)
    (hBound : exp2 + (B : Int) + 16383 ≤ (E : Int)) :
    (f128Exp (BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sign sig exp2 st))).toNat ≤ E := by
  unfold fpRoundDyadicRN
  split
  · rw [f128Exp_packZero_round]; omega
  · have hbits : (if (sig == 0) = true then 0 else Nat.log2 sig + 1) ≤ B := by
      split
      · omega
      · rename_i hne
        have hsig0 : sig ≠ 0 := by simpa using hne
        have hlt : Nat.log2 sig < B := (Nat.log2_lt hsig0).mpr hsig
        omega
    have hmin : fpFormat128.minExp2 = -16494 := by decide
    have hmax : fpFormat128.maxExp2 = 16271 := by decide
    have hfrac : fpFormat128.fracBits = 112 := rfl
    have hAux : ∀ (qFinal : Nat) (ulpExp2Final : Int), ulpExp2Final ≤ (E : Int) - 16495 →
        (f128Exp (BitVec.ofNat 128
          (if ulpExp2Final > fpFormat128.maxExp2 then fpFormat128.packInf sign
           else if qFinal < 1 <<< fpFormat128.fracBits then fpFormat128.packNat sign 0 qFinal
           else fpFormat128.packNat sign (ulpExp2Final - fpFormat128.minExp2 + 1).toNat
                  (qFinal - (1 <<< fpFormat128.fracBits))))).toNat ≤ E := by
      intro qFinal ulpExp2Final hfinalLe
      have hnotGt : ¬ (ulpExp2Final > fpFormat128.maxExp2) := by rw [hmax]; omega
      simp only [hnotGt, ↓reduceIte]
      split
      · rw [f128Exp_packNat_round sign 0 _ (by decide)]; omega
      · have hbLe : (ulpExp2Final - fpFormat128.minExp2 + 1).toNat ≤ E := by rw [hmin]; omega
        rw [f128Exp_packNat_round sign _ _ (by omega)]; exact hbLe
    have hStep : ∀ (thresh bits : Nat) (qr : Nat × Bool × Bool), bits ≤ B →
        (let targetBits := fpFormat128.fracBits + 1
         let exp2Norm : Int := exp2 + Int.ofNat bits - Int.ofNat targetBits
         let isTiny := decide (exp2Norm < fpFormat128.minExp2)
         let ulpExp2 : Int := if isTiny = true then fpFormat128.minExp2 else exp2Norm
         match qr with
         | (quot, roundBit, stickyBit) =>
           let inc := roundBit && (stickyBit || quot &&& 1 != 0)
           let qRounded := if inc = true then quot + 1 else quot
           match if qRounded ≥ thresh then (qRounded >>> 1, ulpExp2 + 1)
                 else (qRounded, ulpExp2) with
           | (qFinal, ulpExp2Final) =>
             (f128Exp (BitVec.ofNat 128
               (if ulpExp2Final > fpFormat128.maxExp2 then fpFormat128.packInf sign
                else if qFinal < 1 <<< fpFormat128.fracBits then fpFormat128.packNat sign 0 qFinal
                else fpFormat128.packNat sign (ulpExp2Final - fpFormat128.minExp2 + 1).toNat
                       (qFinal - (1 <<< fpFormat128.fracBits))))).toNat ≤ E) := by
      intro thresh bits ⟨quot, roundBit, stickyBit⟩ hble
      dsimp only
      have hulpLe :
          (if decide (exp2 + Int.ofNat bits - Int.ofNat (fpFormat128.fracBits + 1) < fpFormat128.minExp2) = true
           then fpFormat128.minExp2
           else exp2 + Int.ofNat bits - Int.ofNat (fpFormat128.fracBits + 1)) + 1 ≤
          (E : Int) - 16495 := by
        rw [hmin, hfrac]; simp only [Int.ofNat_eq_natCast, decide_eq_true_eq]; split <;> omega
      by_cases hq : (if (roundBit && (stickyBit || quot &&& 1 != 0)) = true then quot + 1 else quot) ≥ thresh
      · simp only [hq, ↓reduceIte]; exact hAux _ _ hulpLe
      · simp only [hq, ↓reduceIte]; exact hAux _ _ (Int.le_trans (by omega) hulpLe)
    exact hStep (1 <<< (fpFormat128.fracBits + 1))
      (if (sig == 0) = true then 0 else Nat.log2 sig + 1) _ hbits

private theorem f128Exp_neg (x : BitVec 128) : f128Exp (f128Neg x) = f128Exp x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold f128Exp f128Neg
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_append]
  have hge : ¬ (112 + i < 64) := by omega
  simp only [hge, ↓reduceIte]
  have hhi : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := rfl
  rw [hhi, BitVec.getLsbD_shiftLeft]
  have hlt : 112 + i - 64 < 63 := by omega
  simp [hlt]

private theorem f128Exp_copysign (x y : BitVec 128) : f128Exp (f128Copysign x y) = f128Exp x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold f128Exp f128Copysign f128Abs
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_or,
    BitVec.getLsbD_and]
  have hm1 : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128) =
      (0x7fffffffffffffff#64 ++ 0xffffffffffffffff#64) := rfl
  have hm2 : (0x80000000000000000000000000000000#128 : BitVec 128) =
      (0x8000000000000000#64 ++ 0#64) := rfl
  rw [hm1, hm2, BitVec.getLsbD_append, BitVec.getLsbD_append]
  have hge : ¬ (112 + i < 64) := by omega
  simp only [hge, ↓reduceIte]
  have h1 : (0x7fffffffffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 63 - 1) := rfl
  have h2 : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := rfl
  rw [h1, h2, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, BitVec.getLsbD_shiftLeft]
  have hlt1 : 112 + i - 64 < 63 := by omega
  have hlt2 : 112 + i - 64 < 64 := by omega
  simp [hlt1, hlt2]

private theorem f128Exp_ofUInt32_le (u : BitVec 32) :
    (f128Exp (f128OfUInt32 u)).toNat ≤ 16414 := by
  unfold f128OfUInt32
  split
  · decide
  · rename_i hne
    have huNe0 : u.toNat ≠ 0 := fun h0 => hne (by simpa using BitVec.eq_of_toNat_eq (by simpa using h0))
    have hlog : Nat.log2 u.toNat < 32 := (Nat.log2_lt huNe0).mpr u.isLt
    have hlt2 : u.toNat < 2 ^ (Nat.log2 u.toNat + 1) := Nat.lt_log2_self
    have h1 : u.toNat - 2 ^ Nat.log2 u.toNat < 2 ^ Nat.log2 u.toNat := by
      rw [Nat.pow_succ] at hlt2; omega
    have hrem : (u.toNat - 2 ^ Nat.log2 u.toNat) * 2 ^ (112 - Nat.log2 u.toNat) < 2 ^ 112 :=
      calc _ < 2 ^ Nat.log2 u.toNat * 2 ^ (112 - Nat.log2 u.toNat) :=
              Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        _ = 2 ^ 112 := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hlt128 : (16383 + Nat.log2 u.toNat) * 2 ^ 112 +
        (u.toNat - 2 ^ Nat.log2 u.toNat) * 2 ^ (112 - Nat.log2 u.toNat) < 2 ^ 128 := by
      have h16 : (16383 + Nat.log2 u.toNat + 1) * 2 ^ 112 ≤ 2 ^ 16 * 2 ^ 112 :=
        Nat.mul_le_mul_right _ (by omega)
      have hpow : 2 ^ 16 * 2 ^ 112 = 2 ^ 128 := (Nat.pow_add 2 16 112).symm
      rw [Nat.add_mul, Nat.one_mul] at h16; omega
    unfold f128Exp
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128,
        Nat.shiftRight_eq_div_pow, Nat.mul_comm (16383 + Nat.log2 u.toNat),
        Nat.mul_add_div (Nat.two_pow_pos 112), Nat.div_eq_of_lt hrem, Nat.add_zero,
        Nat.mod_eq_of_lt (by omega)]
    omega

private theorem f128Exp_ofInt32_sign {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    (f128Exp (f128OfInt32 sign)).toNat = 16383 := by
  rcases hs with rfl | rfl <;> decide

private theorem f128Exp_f128Mul_le {a b : BitVec 128} {E1 E2 : Nat}
    (ha : (f128Exp a).toNat ≤ E1) (hb : (f128Exp b).toNat ≤ E2)
    (h1 : E1 < 0x7fff) (h2 : E2 < 0x7fff) (hSum : Nat.max 2 (E1 + E2 - 16379) < 0x7fff) :
    (f128Exp (f128Mul a b)).toNat ≤ Nat.max 2 (E1 + E2 - 16379) := by
  have haFin := f128IsFinite_of_exp_lt (by omega : (f128Exp a).toNat < 0x7fff)
  have hbFin := f128IsFinite_of_exp_lt (by omega : (f128Exp b).toNat < 0x7fff)
  unfold f128Mul fpMulRN
  rw [fpProcessNaNs2_none_of_finite haFin hbFin]
  cases hua : fpFormat128.unpackFp a with
  | nan sn => exact False.elim ((unpackFp_no_nan_inf haFin).1 sn hua)
  | inf s => exact False.elim ((unpackFp_no_nan_inf haFin).2 s hua)
  | zero _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim ((unpackFp_no_nan_inf hbFin).1 sn hub)
    | inf s => exact False.elim ((unpackFp_no_nan_inf hbFin).2 s hub)
    | zero _ =>
      change (f128Exp (BitVec.ofNat 128 (fpFormat128.packZero _))).toNat ≤ _
      rw [f128Exp_packZero_round]; omega
    | finite _ _ _ =>
      change (f128Exp (BitVec.ofNat 128 (fpFormat128.packZero _))).toNat ≤ _
      rw [f128Exp_packZero_round]; omega
  | finite _ ma ea =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim ((unpackFp_no_nan_inf hbFin).1 sn hub)
    | inf s => exact False.elim ((unpackFp_no_nan_inf hbFin).2 s hub)
    | zero _ =>
      change (f128Exp (BitVec.ofNat 128 (fpFormat128.packZero _))).toNat ≤ _
      rw [f128Exp_packZero_round]; omega
    | finite _ mb eb =>
      obtain ⟨_, hmaLt, heaLe⟩ := unpackFp_finite_bounds_round ha h1 hua
      obtain ⟨_, hmbLt, hebLe⟩ := unpackFp_finite_bounds_round hb h2 hub
      have hProd : ma * mb < 2 ^ 226 := by
        have := Nat.mul_lt_mul'' hmaLt hmbLt
        rw [← Nat.pow_add] at this; exact this
      have hBnd : ea + eb + (226 : Int) + 16383 ≤ (Nat.max 2 (E1 + E2 - 16379) : Int) := by
        have hmx : E1 + E2 - 16379 ≤ Nat.max 2 (E1 + E2 - 16379) := Nat.le_max_right _ _
        omega
      have hge2 : 2 ≤ Nat.max 2 (E1 + E2 - 16379) := Nat.le_max_left _ _
      exact f128Exp_fpRoundDyadicRN_le _ _ _ _ 226 _ hProd hge2 hSum hBnd

private theorem f128Exp_f128Add_le {a b : BitVec 128} {E : Nat}
    (ha : (f128Exp a).toNat ≤ E) (hb : (f128Exp b).toNat ≤ E)
    (hE1 : 1 ≤ E) (hElt : E + 3 < 0x7fff) :
    (f128Exp (f128Add a b)).toNat ≤ E + 3 := by
  have haFin := f128IsFinite_of_exp_lt (by omega : (f128Exp a).toNat < 0x7fff)
  have hbFin := f128IsFinite_of_exp_lt (by omega : (f128Exp b).toNat < 0x7fff)
  unfold f128Add fpAddRN
  rw [fpProcessNaNs2_none_of_finite haFin hbFin]
  dsimp only
  cases hua : fpFormat128.unpackFp a with
  | nan sn => exact False.elim ((unpackFp_no_nan_inf haFin).1 sn hua)
  | inf s => exact False.elim ((unpackFp_no_nan_inf haFin).2 s hua)
  | zero _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim ((unpackFp_no_nan_inf hbFin).1 sn hub)
    | inf s => exact False.elim ((unpackFp_no_nan_inf hbFin).2 s hub)
    | zero _ =>
      change (f128Exp (BitVec.ofNat 128 (fpFormat128.packZero _))).toNat ≤ _
      rw [f128Exp_packZero_round]; omega
    | finite _ _ _ => exact Nat.le_trans hb (by omega)
  | finite sa ma ea =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim ((unpackFp_no_nan_inf hbFin).1 sn hub)
    | inf s => exact False.elim ((unpackFp_no_nan_inf hbFin).2 s hub)
    | zero _ => exact Nat.le_trans ha (by omega)
    | finite sb mb eb =>
      dsimp only
      obtain ⟨_, hmaLt, heaLe⟩ := unpackFp_finite_bounds_round ha (by omega) hua
      obtain ⟨_, hmbLt, hebLe⟩ := unpackFp_finite_bounds_round hb (by omega) hub
      change (f128Exp (BitVec.ofNat 128 (fpAddFiniteDyadicRN fpFormat128 sa ma ea sb mb eb))).toNat ≤ E + 3
      unfold fpAddFiniteDyadicRN
      have hStep : ∀ (s1 s2 : Bool) (m1 m2 : Nat) (e1 e2 : Int),
          m1 < 2 ^ 113 → m2 < 2 ^ 113 → e1 ≤ (E : Int) - 16494 → e2 ≤ e1 →
          (f128Exp (BitVec.ofNat 128 (
            let diff := (e1 - e2).toNat
            let maxShift := 2 * fpFormat128.fracBits + 6
            let (m1A, m2A, expA, st) :=
              if diff ≤ maxShift then (m1 <<< diff, m2, e2, false)
              else
                let rshift := diff - maxShift
                let m2S := if rshift > 256 then 0 else m2 >>> rshift
                let st' := if rshift > 256 then (m2 != 0) else (m2 &&& ((1 <<< rshift) - 1)) != 0
                (m1 <<< maxShift, m2S, e1 - Int.ofNat maxShift, st')
            if s1 == s2 then fpRoundDyadicRN fpFormat128 s1 (m1A + m2A) expA st
            else if !st then
              if m1A == m2A then fpFormat128.packZero false
              else if m1A > m2A then fpRoundDyadicRN fpFormat128 s1 (m1A - m2A) expA false
              else fpRoundDyadicRN fpFormat128 s2 (m2A - m1A) expA false
            else fpRoundDyadicRN fpFormat128 s1 (m1A - m2A - 1) expA true))).toNat ≤ E + 3 := by
        intro s1 s2 m1 m2 e1 e2 hm1 hm2 he1 he2
        dsimp only
        let diff := (e1 - e2).toNat
        let maxShift := 2 * fpFormat128.fracBits + 6
        have hPair : ∃ (k m1A m2A : Nat) (expA : Int) (st : Bool),
            (if diff ≤ maxShift then (m1 <<< diff, m2, e2, false)
             else
               let rshift := diff - maxShift
               let m2S := if rshift > 256 then 0 else m2 >>> rshift
               let st' := if rshift > 256 then (m2 != 0) else (m2 &&& ((1 <<< rshift) - 1)) != 0
               (m1 <<< maxShift, m2S, e1 - Int.ofNat maxShift, st')) =
              (m1A, m2A, expA, st) ∧
            m1A + m2A < 2 ^ (114 + k) ∧
            expA + ((114 + k : Nat) : Int) + 16383 ≤ ((E + 3 : Nat) : Int) := by
          by_cases hd : diff ≤ maxShift
          · refine ⟨diff, m1 <<< diff, m2, e2, false, by simp [hd], ?_, ?_⟩
            · rw [Nat.shiftLeft_eq]
              have h1 := Nat.mul_lt_mul_of_pos_right hm1 (Nat.two_pow_pos diff)
              have h2 := Nat.lt_of_lt_of_le hm2 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos diff))
              have hpow : 2 ^ (114 + diff) = 2 ^ 113 * 2 ^ diff + 2 ^ 113 * 2 ^ diff := by
                rw [show 114 + diff = (113 + diff) + 1 by omega, Nat.pow_succ, Nat.pow_add]; omega
              omega
            · have he2eq : e2 = e1 - (diff : Int) := by dsimp only [diff]; omega
              omega
          · refine ⟨maxShift, m1 <<< maxShift,
              if diff - maxShift > 256 then 0 else m2 >>> (diff - maxShift),
              e1 - Int.ofNat maxShift,
              if diff - maxShift > 256 then (m2 != 0)
              else (m2 &&& ((1 <<< (diff - maxShift)) - 1)) != 0,
              by simp [hd], ?_, by simp only [Int.ofNat_eq_natCast]; omega⟩
            rw [Nat.shiftLeft_eq]
            have h1 := Nat.mul_lt_mul_of_pos_right hm1 (Nat.two_pow_pos maxShift)
            have hm2s : (if diff - maxShift > 256 then 0 else m2 >>> (diff - maxShift)) < 2 ^ 113 := by
              split
              · exact Nat.two_pow_pos 113
              · rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm2
            have h2 := Nat.lt_of_lt_of_le hm2s (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos maxShift))
            have hpow : 2 ^ (114 + maxShift) = 2 ^ 113 * 2 ^ maxShift + 2 ^ 113 * 2 ^ maxShift := by
              rw [show 114 + maxShift = (113 + maxShift) + 1 by omega, Nat.pow_succ, Nat.pow_add]; omega
            omega
        rcases hPair with ⟨k, m1A, m2A, expA, st, hEq, hSumLt, hExpLe⟩
        rw [hEq]; dsimp only
        split
        · exact f128Exp_fpRoundDyadicRN_le _ _ _ _ (114 + k) (E + 3) hSumLt (by omega) hElt hExpLe
        · split
          · split
            · rw [f128Exp_packZero_round]; omega
            · split
              · exact f128Exp_fpRoundDyadicRN_le _ _ _ _ (114 + k) (E + 3) (by omega) (by omega) hElt hExpLe
              · exact f128Exp_fpRoundDyadicRN_le _ _ _ _ (114 + k) (E + 3) (by omega) (by omega) hElt hExpLe
          · exact f128Exp_fpRoundDyadicRN_le _ _ _ _ (114 + k) (E + 3) (by omega) (by omega) hElt hExpLe
      by_cases hge : ea ≥ eb
      · simp only [hge, ↓reduceIte]
        exact hStep sa sb ma mb ea eb hmaLt hmbLt heaLe (by omega)
      · simp only [hge, ↓reduceIte]
        exact hStep sb sa mb ma eb ea hmbLt hmaLt hebLe (by omega)

private theorem f128Exp_f128Sub_le {a b : BitVec 128} {E : Nat}
    (ha : (f128Exp a).toNat ≤ E) (hb : (f128Exp b).toNat ≤ E)
    (hE1 : 1 ≤ E) (hElt : E + 3 < 0x7fff) :
    (f128Exp (f128Sub a b)).toNat ≤ E + 3 := by
  unfold f128Sub fpSubRN
  have haFin := f128IsFinite_of_exp_lt (by omega : (f128Exp a).toNat < 0x7fff)
  have hbFin := f128IsFinite_of_exp_lt (by omega : (f128Exp b).toNat < 0x7fff)
  rw [fpProcessNaNs2_none_of_finite haFin hbFin]
  have hNegEq : fpNegPure fpFormat128 b = f128Neg b := by unfold fpNegPure f128Neg fpFormat128; congr 1
  rw [hNegEq]
  exact f128Exp_f128Add_le ha (by rw [f128Exp_neg]; exact hb) hE1 hElt

private theorem f128Exp_f128Fmod_le {a b : BitVec 128} {E : Nat}
    (ha : f128IsFinite a = true) (hb : (f128Exp b).toNat ≤ E)
    (hbz : f128IsZero b = false) (hE : E + 3 < 0x7fff) :
    (f128Exp (f128Fmod a b)).toNat ≤ Nat.max 2 (E + 2) := by
  have hbFin : f128IsFinite b = true := f128IsFinite_of_exp_lt (by omega)
  have hNoZeroB : ∀ s, fpFormat128.unpackFp b ≠ .zero s := by
    intro s hu
    have hnan := f128IsNaN_f128Fmod_of_finite_nonzero (a := f128One) (b := b) f128One_finite hbFin hbz
    unfold f128Fmod at hnan; rw [hu] at hnan
    have h1 : fpFormat128.unpackFp f128One = .finite false (2 ^ 112) (-112) := by decide +kernel
    rw [h1] at hnan; dsimp only at hnan
    rw [f128IsNaN_defaultQNaN] at hnan
    exact Bool.noConfusion hnan
  unfold f128Fmod
  cases hua : fpFormat128.unpackFp a with
  | nan sn => exact False.elim ((unpackFp_no_nan_inf ha).1 sn hua)
  | inf s => exact False.elim ((unpackFp_no_nan_inf ha).2 s hua)
  | zero sx =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim ((unpackFp_no_nan_inf hbFin).1 sn hub)
    | inf s => exact False.elim ((unpackFp_no_nan_inf hbFin).2 s hub)
    | zero _ => exact False.elim (hNoZeroB _ hub)
    | finite _ _ _ => rw [f128Exp_packZero_round]; omega
  | finite sx mx ex =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim ((unpackFp_no_nan_inf hbFin).1 sn hub)
    | inf s => exact False.elim ((unpackFp_no_nan_inf hbFin).2 s hub)
    | zero _ => exact False.elim (hNoZeroB _ hub)
    | finite _ my ey =>
      dsimp only
      split
      · rw [f128Exp_packZero_round]; omega
      · obtain ⟨hmyPos, hmyLt, heyLe⟩ := unpackFp_finite_bounds_round hb (by omega) hub
        let k := (ey - min ex ey).toNat
        have hmyEq : my <<< k = my * 2 ^ k := Nat.shiftLeft_eq my k
        have hayPos : 0 < my <<< k := by
          rw [hmyEq]; exact Nat.mul_pos hmyPos (Nat.two_pow_pos k)
        have hrLt : (mx <<< (ex - min ex ey).toNat) % (my <<< k) < 2 ^ (113 + k) := by
          have h1 : (mx <<< (ex - min ex ey).toNat) % (my <<< k) < my * 2 ^ k :=
            Nat.lt_of_lt_of_eq (Nat.mod_lt _ hayPos) hmyEq
          have h2 := Nat.mul_lt_mul_of_pos_right hmyLt (Nat.two_pow_pos k)
          rw [← Nat.pow_add] at h2; omega
        have hminEq : min ex ey + (k : Int) = ey := by dsimp only [k]; omega
        have hge2 : 2 ≤ Nat.max 2 (E + 2) := Nat.le_max_left _ _
        have hmx : E + 2 ≤ Nat.max 2 (E + 2) := Nat.le_max_right _ _
        have hltMax : Nat.max 2 (E + 2) < 0x7fff := by
          simp only [Nat.max_def]; split <;> omega
        exact f128Exp_fpRoundDyadicRN_le sx _ (min ex ey) false (113 + k) _ hrLt
          hge2 hltMax (by omega)

private theorem scalbn_225_sub_exp_le_fin : ∀ (k : Fin 113),
    (f128Exp (f64ToF128 (scalbnF64Model f64One (225#32 - BitVec.ofNat 32 k.val)))).toNat ≤ 16608 := by
  decide +kernel

private theorem scalbn_225_sub_exp_le {k : BitVec 32} (hk : k.toNat < 113) :
    (f128Exp (f64ToF128 (scalbnF64Model f64One (225#32 - k)))).toNat ≤ 16608 := by
  have hkEq : BitVec.ofNat 32 k.toNat = k := by simp
  rw [← hkEq]; exact scalbn_225_sub_exp_le_fin ⟨k.toNat, hk⟩

private theorem scalbn_113_sub_props_fin : ∀ (k : Fin 113),
    let m := f64ToF128 (scalbnF64Model f64One (113#32 - BitVec.ofNat 32 k.val))
    (f128Exp m).toNat ≤ 16496 ∧ f128IsFinite m = true ∧ f128IsZero m = false := by
  decide +kernel

private theorem scalbn_113_sub_props {k : BitVec 32} (hk : k.toNat < 113) :
    let m := f64ToF128 (scalbnF64Model f64One (113#32 - k))
    (f128Exp m).toNat ≤ 16496 ∧ f128IsFinite m = true ∧ f128IsZero m = false := by
  have hkEq : BitVec.ofNat 32 k.toNat = k := by simp
  rw [← hkEq]; exact scalbn_113_sub_props_fin ⟨k.toNat, hk⟩

private theorem nudge_quarter_ok {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    f64ToF128 (Arm64.evalFp2Op64 0b0000#4 0x3fd0000000000000#64 (Arm64.evalIntToFp64_32 false sign)) =
      f128SignMulF64 sign 0x3fd0000000000000#64 ∧
    (f128Exp (f128SignMulF64 sign 0x3fd0000000000000#64)).toNat ≤ 16383 := by
  rcases hs with rfl | rfl <;> decide +kernel

private theorem nudge_half_ok {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    f64ToF128 (Arm64.evalFp2Op64 0b0000#4 0x3fe0000000000000#64 (Arm64.evalIntToFp64_32 false sign)) =
      f128SignMulF64 sign 0x3fe0000000000000#64 ∧
    (f128Exp (f128SignMulF64 sign 0x3fe0000000000000#64)).toNat ≤ 16383 := by
  rcases hs with rfl | rfl <;> decide +kernel

private theorem nudge_threeQuarters_ok {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    f64ToF128 (Arm64.evalFp2Op64 0b0000#4 0x3fe8000000000000#64 (Arm64.evalIntToFp64_32 false sign)) =
      f128SignMulF64 sign 0x3fe8000000000000#64 ∧
    (f128Exp (f128SignMulF64 sign 0x3fe8000000000000#64)).toNat ≤ 16383 := by
  rcases hs with rfl | rfl <;> decide +kernel

private theorem bv32_clamp_nonneg (x : BitVec 32) :
    x &&& ~~~(x.sshiftRight 31) = if x.msb then 0#32 else x := by
  have hsh : x.sshiftRight 31 = if x.msb then BitVec.allOnes 32 else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hnotle : ¬ (32 ≤ i) := by omega
    simp only [BitVec.getLsbD_sshiftRight, hnotle, decide_false, Bool.not_false, Bool.true_and]
    by_cases h0 : i = 0
    · subst h0
      have hmsb : x.getLsbD 31 = x.msb := by rw [BitVec.msb_eq_getLsbD_last]
      cases h : x.msb
      · simp only [Nat.add_zero, show (31 < 32) = true by decide, ↓reduceIte, hmsb, h,
          Bool.false_eq_true, BitVec.getLsbD_zero]
      · simp only [Nat.add_zero, show (31 < 32) = true by decide, ↓reduceIte, hmsb, h,
          BitVec.getLsbD_allOnes, hi, decide_true]
    · have hge : ¬ (31 + i < 32) := by omega
      cases h : x.msb
      · simp [hge]
      · simp only [hge, ↓reduceIte, BitVec.getLsbD_allOnes, hi, decide_true]
  rw [hsh]
  cases x.msb
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.not_zero, BitVec.and_allOnes]
  · simp only [↓reduceIte, BitVec.not_allOnes, BitVec.and_zero]

private theorem bv32_slt_zero_eq_msb (x : BitVec 32) :
    BitVec.slt x 0#32 = x.msb := by
  rw [BitVec.slt, BitVec.toInt_zero, BitVec.msb_eq_toInt]

private theorem bits_valid_bounds {bits emin sign : BitVec 32}
    (h : HexfloatArgsValid bits emin sign) :
    (bits = 24#32 ∧ emin = BitVec.ofInt 32 (-149)) ∨
    (bits = 53#32 ∧ emin = BitVec.ofInt 32 (-1074)) ∨
    (bits = 113#32 ∧ emin = BitVec.ofInt 32 (-16494)) := by
  rcases h with ⟨⟨prec, hlt, rfl, rfl⟩, _⟩
  match prec, hlt with
  | 0, _ => left; exact ⟨rfl, rfl⟩
  | 1, _ => right; left; exact ⟨rfl, rfl⟩
  | 2, _ => right; right; exact ⟨rfl, rfl⟩

private theorem emax_sub5_eq (emin bits : BitVec 32) :
    ((0#32 - emin) - bits) - 2#32 = ((0#32 - emin) - bits + 3#32) - 5#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem b285_sle_iff {bits emin sign e2 e2F : BitVec 32}
    (hValid : HexfloatArgsValid bits emin sign)
    (he2Lo : -200000 ≤ e2.toInt) (he2Hi : e2.toInt ≤ 200000)
    (he2F : e2F = e2 ∨ e2F = e2 + 1#32) :
    BitVec.sle (e2F + 0x6e#32) ((0#32 - emin) - bits) =
      !decide (((0#32 - emin) - bits + 3#32).toInt < (e2F + 113#32).toInt) := by
  have he2FInt : -200000 ≤ e2F.toInt ∧ e2F.toInt ≤ 200001 := by
    rcases he2F with rfl | rfl
    · omega
    · have h1 : (e2 + 1#32).toInt = e2.toInt + 1 := by
        rw [BitVec.toInt_add]
        have : (1#32 : BitVec 32).toInt = 1 := by decide
        rw [this]; exact Int.bmod_eq_of_le (by omega) (by omega)
      omega
  have hL : (e2F + 0x6e#32).toInt = e2F.toInt + 110 := by
    rw [BitVec.toInt_add]
    have : (0x6e#32 : BitVec 32).toInt = 110 := by decide
    rw [this]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hR : (e2F + 113#32).toInt = e2F.toInt + 113 := by
    rw [BitVec.toInt_add]
    have : (113#32 : BitVec 32).toInt = 113 := by decide
    rw [this]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rcases bits_valid_bounds hValid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : ((0#32 - BitVec.ofInt 32 (-149)) - 24#32 : BitVec 32).toInt = 125 := by decide
    have h2 : (((0#32 - BitVec.ofInt 32 (-149)) - 24#32) + 3#32 : BitVec 32).toInt = 128 := by decide
    rw [BitVec.sle, hL, hR, h1, h2]
    by_cases hc : 128 < e2F.toInt + 113 <;> simp [hc] <;> omega
  · have h1 : ((0#32 - BitVec.ofInt 32 (-1074)) - 53#32 : BitVec 32).toInt = 1021 := by decide
    have h2 : (((0#32 - BitVec.ofInt 32 (-1074)) - 53#32) + 3#32 : BitVec 32).toInt = 1024 := by decide
    rw [BitVec.sle, hL, hR, h1, h2]
    by_cases hc : 1024 < e2F.toInt + 113 <;> simp [hc] <;> omega
  · have h1 : ((0#32 - BitVec.ofInt 32 (-16494)) - 113#32 : BitVec 32).toInt = 16381 := by decide
    have h2 : (((0#32 - BitVec.ofInt 32 (-16494)) - 113#32) + 3#32 : BitVec 32).toInt = 16384 := by decide
    rw [BitVec.sle, hL, hR, h1, h2]
    by_cases hc : 16384 < e2F.toInt + 113 <;> simp [hc] <;> omega

private theorem b284_denormal_eq (bits bitsSub bits' : BitVec 32) :
    (if (if BitVec.slt bitsSub bits then (bits' == bitsSub) else true) then 0#32 else 1#32) =
    (if (if decide (bitsSub.toInt < bits.toInt) && decide (bits' = bitsSub)
         then false else decide (bitsSub.toInt < bits.toInt))
     then 1#32 else 0#32) := by
  rw [BitVec.slt]
  by_cases h1 : bitsSub.toInt < bits.toInt <;> by_cases h2 : bits' = bitsSub <;> simp [h1, h2]

private def Pad2047Safe (arr : List (BitVec 32)) (a z : Nat) : Prop :=
  a < 2048 ∧ z < 2048 ∧ ((1024 ≤ a ∧ a ≤ z ∧ z ≤ 2047) → arr.getD 2047 0#32 = 0#32)

private theorem pad2047Safe_of_ring2047Inv {arr : List (BitVec 32)} {a z : Nat}
    (h : Ring2047Inv arr a z) : Pad2047Safe arr a z :=
  ⟨h.1, h.2.1, h.2.2.2⟩

private theorem ringSet_2047_noop {arr : List (BitVec 32)}
    (hlen : arr.length = 2048) (h0 : arr.getD 2047 0#32 = 0#32) :
    ringSet arr 2047 0#32 = arr := by
  unfold ringSet
  have hmod : 2047 % 2048 = 2047 := by decide
  rw [hmod]
  apply List.ext_getElem (by simp [hlen])
  intro j hj1 hj2
  by_cases hj : j = 2047
  · subst hj
    simp only [List.getElem_set_self]
    have hget : arr.getD 2047 0#32 = arr[2047]'(by omega) := by
      simp [List.getD, List.getElem?_eq_getElem (by omega : 2047 < arr.length)]
    rw [← hget, h0]
  · rw [List.getElem_set_ne (by omega)]

private theorem pad2047Safe_step {arr : List (BitVec 32)} {a z i : Nat}
    (hSafe : Pad2047Safe arr a z) (hlen : arr.length = 2048)
    (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (hEq : (a + i) % 2048 = z) :
    Pad2047Safe (ringSet arr z 0#32) a ((z + 1) % 2048) ∧
    (z = 2047 → ringSet arr 2047 0#32 = arr) := by
  rcases hSafe with ⟨ha, hz, h2047⟩
  constructor
  · refine ⟨ha, Nat.mod_lt _ (by omega), fun ⟨ha1, haz, _⟩ => ?_⟩
    by_cases hz2047 : z = 2047
    · subst hz2047; omega
    · have hz' : (z + 1) % 2048 = z + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hz'] at haz
      have hne : z % 2048 ≠ 2047 := by omega
      have hget : (ringSet arr z 0#32).getD 2047 0#32 = arr.getD 2047 0#32 := by
        unfold ringSet
        simp [List.getD, List.getElem?_set_ne hne]
      rw [hget]
      exact h2047 ⟨ha1, by omega, by omega⟩
  · intro hz2047
    exact ringSet_2047_noop hlen (h2047 ⟨by omega, by omega, by omega⟩)

private def pad68Res (base : BitVec 64) : Option (BitVec 32) → SepProp
  | none => ptsToUninit (base + 68#64) 4
  | some v => ptsTo (base + 68#64) .full (Val.encodeLE .w32 (Val.int .w32 v))

/-- Working `8272`-byte local alloca state during `b255..b290` (after `+32` and `+36` have been
    merged into a `16`-byte `v128` spill slot). -/
private def roundWorkStack (base : BitVec 64) (bits emin : BitVec 32)
    (s16 s32 s48 : BitVec 128) (arr : List (BitVec 32))
    (pad68 : Option (BitVec 32) := none) : SepProp :=
  ptsToU32 base .full ((0#32 - emin) - bits) ∗
  ptsToUninit (base + 4#64) 4 ∗
  ptsToU32 (base + 8#64) .full emin ∗
  ptsToU32 (base + 12#64) .full bits ∗
  ptsToU128 (base + 16#64) .full s16 ∗
  ptsToU128 (base + 32#64) .full s32 ∗
  ptsToU128 (base + 48#64) .full s48 ∗
  ptsToUninit (base + 64#64) 4 ∗
  pad68Res base pad68 ∗
  ptsToWords32 (base + 72#64) arr ∗
  ptsToUninit (base + 8264#64) 8

private theorem roundWorkStack_reclaim (ab : AllocaId → BitVec 64)
    (bits emin : BitVec 32) (s16 s32 s48 : BitVec 128) (arr : List (BitVec 32))
    {pad68 : Option (BitVec 32)}
    (hBound : (ab 0).toNat + 8272 ≤ 2 ^ 64) (hLen : arr.length = 2048) :
    roundWorkStack (ab 0) bits emin s16 s32 s48 arr pad68 ⊢
      |==> allocaRes floatscan_l2.allocas ab := by
  rw [allocaRes_floatscan_eq]
  unfold roundWorkStack
  have hu0 := AtomSep.ptsToU32_to_uninit (ab 0) ((0#32 - emin) - bits)
  have hu8 := AtomSep.ptsToU32_to_uninit (ab 0 + 8#64) emin
  have hu12 := AtomSep.ptsToU32_to_uninit (ab 0 + 12#64) bits
  have hu16 := AtomSep.IPM.EnvsEntails.ptsToU128_uninit_of_full (ab 0 + 16#64) s16
  have hu32 := AtomSep.IPM.EnvsEntails.ptsToU128_uninit_of_full (ab 0 + 32#64) s32
  have hu48 := AtomSep.IPM.EnvsEntails.ptsToU128_uninit_of_full (ab 0 + 48#64) s48
  have hu68 : pad68Res (ab 0) pad68 ⊢ |==> ptsToUninit (ab 0 + 68#64) 4 := by
    cases pad68 with
    | none => exact bupd_intro _
    | some v => exact AtomSep.ptsToU32_to_uninit (ab 0 + 68#64) v
  have hu72 : ptsToWords32 (ab 0 + 72#64) arr ⊢ |==> ptsToUninit (ab 0 + 72#64) 8192 := by
    simpa [hLen] using ptsToWords32_to_uninit (ab 0 + 72#64) arr
  have hAll :
      (ptsToU32 (ab 0) .full ((0#32 - emin) - bits) ∗
       ptsToUninit (ab 0 + 4#64) 4 ∗
       ptsToU32 (ab 0 + 8#64) .full emin ∗
       ptsToU32 (ab 0 + 12#64) .full bits ∗
       ptsToU128 (ab 0 + 16#64) .full s16 ∗
       ptsToU128 (ab 0 + 32#64) .full s32 ∗
       ptsToU128 (ab 0 + 48#64) .full s48 ∗
       ptsToUninit (ab 0 + 64#64) 4 ∗
       pad68Res (ab 0) pad68 ∗
       ptsToWords32 (ab 0 + 72#64) arr ∗
       ptsToUninit (ab 0 + 8264#64) 8) ⊢
      |==> (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 8#64) 4 ∗
            ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
            ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
            ptsToUninit (ab 0 + 64#64) 4 ∗ ptsToUninit (ab 0 + 68#64) 4 ∗
            ptsToUninit (ab 0 + 72#64) 8192 ∗ ptsToUninit (ab 0 + 8264#64) 8) := by
    refine ProofLib.Arm64.V5.bupd_sep_pair hu0 (ProofLib.Arm64.V5.bupd_sep_pair (bupd_intro _)
      (ProofLib.Arm64.V5.bupd_sep_pair hu8 (ProofLib.Arm64.V5.bupd_sep_pair hu12
        (ProofLib.Arm64.V5.bupd_sep_pair hu16 (ProofLib.Arm64.V5.bupd_sep_pair hu32
          (ProofLib.Arm64.V5.bupd_sep_pair hu48 (ProofLib.Arm64.V5.bupd_sep_pair (bupd_intro _)
            (ProofLib.Arm64.V5.bupd_sep_pair hu68
              (ProofLib.Arm64.V5.bupd_sep_pair hu72 (bupd_intro _))))))))))
  refine Entails.trans hAll (bupd_mono (Entails.trans (floatscanStack_reclaim_uninit (ab 0)) ?_))
  refine Entails.trans (by sep_perm : ptsToUninit (ab 0) 8272 ⊢ emp ∗ ptsToUninit (ab 0) 8272 ∗ emp) ?_
  exact sepConj_mono (pure_intro hBound) (Entails.refl _)

end PureHelpers

/-! ## 2. Callee Lookup Helpers & Call Unpackers -/

local macro "solve_fs_call" : tactic =>
  `(tactic| (
    refine floatscanEnvCtx_of_nonTail (hCall := ?_)
    unfold floatscanEnvCtxNonTail
    repeat (first | exact Arm64EnvCtx.withCall_self _ _ _ _
                  | apply Arm64EnvCtx.withCall_prev
                  | apply Arm64EnvCtx.withCallFam_prev)))

private theorem fsCalls_floatsitf {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symFloatsitf 3 fsFloatsitfV4Spec := by solve_fs_call
private theorem fsCalls_errnoLoc {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symErrnoLocation 5 (fsErrnoLocationV4Spec tp) := by solve_fs_call
private theorem fsCalls_floatunsitf {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symFloatunsitf 3 fsFloatunsitfV4Spec := by solve_fs_call
private theorem fsCalls_multf3 {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symMultf3 8 fsMultf3V4Spec := by solve_fs_call
private theorem fsCalls_extenddftf2 {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symExtenddftf2 4 fsExtenddftf2V4Spec := by solve_fs_call
private theorem fsCalls_divtf3 {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symDivtf3 8 fsDivtf3V4Spec := by solve_fs_call
private theorem fsCalls_addtf3 {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symAddtf3 8 fsAddtf3V4Spec := by solve_fs_call
private theorem fsCalls_scalbn {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symScalbn 9 fsScalbnV4Spec := by solve_fs_call
private theorem fsCalls_copysignl {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symCopysignl 8 fsCopysignlV4Spec := by solve_fs_call
private theorem fsCalls_fmodl {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symFmodl 8 fsFmodlV4Spec := by solve_fs_call
private theorem fsCalls_subtf3 {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symSubtf3 8 fsSubtf3V4Spec := by solve_fs_call
private theorem fsCalls_netf2 {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symNetf2 10 fsCmpLeV4Spec := by solve_fs_call
private theorem fsCalls_fabsl {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symFabsl 4 fsFabslV4Spec := by solve_fs_call
private theorem fsCalls_getf2 {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symGetf2 10 fsCmpGeV4Spec := by solve_fs_call
private theorem fsCalls_eqtf2 {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    (s : SymId → BitVec 64) (f b tp : BitVec 64) (bs : List (BitVec 8)) :
    (floatscanEnvCtx onExit s f b tp bs ab).calls symEqtf2 10 fsCmpLeV4Spec := by solve_fs_call

/-- Call an external `v128`-returning pure-postcondition callee and bind `(r, hr)`. -/
local macro "fs_v128_call" h:term " => " r:ident hr:ident : tactic =>
  `(tactic| (
    refine fs_wpOps_call_emp $h rfl ?_
    dsimp only [envGetList, List.map, envGet, List.reverse, List.reverseAux, List.append]
    repeat (first | rw [List.getD_cons_succ] | rw [List.getD_cons_zero])
    refine fun
      | [Val.v128 $r] => ?_
      | [] | [.int _ _] | [.bool _] | _ :: _ :: _ => by
        simp only [fsFloatsitfV4Spec, fsFloatunsitfV4Spec, fsMultf3V4Spec, fsExtenddftf2V4Spec,
          fsDivtf3V4Spec, fsAddtf3V4Spec, fsScalbnV4Spec, fsCopysignlV4Spec, fsFmodlV4Spec,
          fsSubtf3V4Spec, fsFabslV4Spec]
        exact pure_sepConj_elim_left False.elim
    dsimp only [List.reverse, List.reverseAux, HAppend.hAppend, Append.append, List.append,
      fsFloatsitfV4Spec, fsFloatunsitfV4Spec, fsMultf3V4Spec, fsExtenddftf2V4Spec,
      fsDivtf3V4Spec, fsAddtf3V4Spec, fsScalbnV4Spec, fsCopysignlV4Spec, fsFmodlV4Spec,
      fsSubtf3V4Spec, fsFabslV4Spec]
    refine pure_sepConj_elim_left fun $hr => ?_
    try simp only [BitVec.or_self] at $hr:ident))

/-- Call an external `i64`-returning pure-postcondition callee (`__netf2`/`__getf2`/`__eqtf2`). -/
local macro "fs_cmp_call" h:term " => " r:ident hr:ident : tactic =>
  `(tactic| (
    refine fs_wpOps_call_emp $h rfl ?_
    dsimp only [envGetList, List.map, envGet, List.reverse, List.reverseAux, List.append]
    repeat (first | rw [List.getD_cons_succ] | rw [List.getD_cons_zero])
    refine fun
      | [Val.int .w64 $r] => ?_
      | [] | [.int .w8 _] | [.int .w16 _] | [.int .w32 _] | [.v128 _] | [.bool _] | _ :: _ :: _ => by
        simp only [fsCmpLeV4Spec, fsCmpGeV4Spec]
        exact pure_sepConj_elim_left False.elim
    dsimp only [List.reverse, List.reverseAux, HAppend.hAppend, Append.append, List.append,
      fsCmpLeV4Spec, fsCmpGeV4Spec]
    refine pure_sepConj_elim_left fun $hr => ?_
    try simp only [BitVec.or_self] at $hr:ident))

private theorem floatscanEnvCtx_symAddr (onExit : ProcessOutcome → Prop)
    (symAddr : SymId → BitVec 64) (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (s : SymId) :
    arm64V4Arch.symAddr (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab) s = symAddr s := rfl

local macro "fs_rodata_pull" hLem:term : tactic =>
  `(tactic| (
    prog_steps_block
    rw [floatscanEnvCtx_symAddr]
    ipm enter
    ipm have [_hCst, _hRo] by $hLem
    ipm exit
    try refine Entails.trans (sepConj_mono (pers_elim _) (Entails.refl _)) ?_
    dsimp only [symCst16OneE9, symCst16Zero, symCst16One, symCst16Eps]
    prog_steps_block))

/-! ## 3. Finalize, `ERANGE`, & `scalbnl` Tail (`b282..b290`) -/

section Finalize

private def decfloatFinalizePure (bits emin e2 bitsSub bits' : BitVec 32)
    (denormal0 : Bool) (yPre frac2 bias : BitVec 128) : BitVec 128 × Option (BitVec 32) :=
  let yRounded := f128Sub (f128Add yPre frac2) bias
  let emax : BitVec 32 := (0#32 - emin) - bits + 3#32
  let e2Masked : BitVec 32 := (e2 + 113#32) &&& 0x7fffffff#32
  if e2Masked.toInt ≤ (emax - 5#32).toInt then
    (scalbnlModelStd yRounded e2, none)
  else
    let twoOverEps := f128Div (f128OfInt32 2#32) f128Eps
    let (yFinal, e2Final, denormal1) :=
      if (f128CmpGe (f128Abs yRounded) twoOverEps).msb then
        (yRounded, e2, denormal0)
      else
        let den' := if denormal0 && decide (bits' = bitsSub) then false else denormal0
        (f128Mul yRounded f128Half, e2 + 1#32, den')
    let isErr : Bool :=
      decide (emax.toInt < (e2Final + 113#32).toInt) ||
      (denormal1 && decide (f128CmpLe frac2 f128Zero ≠ 0#32))
    (scalbnlModelStd yFinal e2Final, if isErr then some 34#32 else none)

private def roundResPost (tp : BitVec 64)
    (oldErrno : BitVec 32) (res : BitVec 128 × Option (BitVec 32)) : List Val → SepProp :=
  fun rets => |==>
    match rets with
    | [Val.v128 rv] =>
        ⌜rv = res.1⌝ ∗ tpidrOwn .discarded tp ∗
        ptsToU32 (tp - 0xa4#64) .full (res.2.getD oldErrno)
    | _ => ⌜False⌝

private theorem wp_b290_scalbnl
    (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) {retPost : List Val → SepProp}
    (oldErrno bits emin : BitVec 32)
    (s16 s32 s48 : BitVec 128) (arr : List (BitVec 32)) {pad68 : Option (BitVec 32)}
    (e2_64 : BitVec 64) (e2F : BitVec 32) (yF : BitVec 128)
    (errnoOpt : Option (BitVec 32))
    (hBound : (ab 0).toNat + 8272 ≤ 2 ^ 64) (hLen : arr.length = 2048)
    (he2 : e2_64.truncate 32 = e2F) (hyNotNaN : f128IsNaN yF = false) :
    (roundWorkStack (ab 0) bits emin s16 s32 s48 arr pad68 ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full (errnoOpt.getD oldErrno)) ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost
      bScalbnlTail [Val.int .w64 e2_64, Val.v128 yF]
      (roundResPost tp oldErrno (scalbnlModelStd yF e2F, errnoOpt)) := by
  prog_steps_block
  have hRec := roundWorkStack_reclaim ab bits emin s16 s32 s48 arr (pad68 := pad68) hBound hLen
  refine fs_wpTerm_tailCall (floatscanEnvCtx_calls_scalbnl symAddr fPtr bufPtr tp bs ab)
    (F := tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full (errnoOpt.getD oldErrno)) ?_ fun rets => ?_
  · dsimp only [V4CallSpec.withTailAlloca, fsScalbnlV4Spec, envGetList, List.map, envGet]
    repeat (first | rw [List.getD_cons_succ] | rw [List.getD_cons_zero])
    dsimp only [fsScalbnlV4Spec]
    exact Entails.trans (sepConj_mono hRec (Entails.refl _)) (by sep_perm)
  · match rets with
    | [Val.v128 rv] =>
      dsimp only [V4CallSpec.withTailAlloca, fsScalbnlV4Spec, roundResPost, envGetList, List.map, envGet]
      repeat (first | rw [List.getD_cons_succ] | rw [List.getD_cons_zero])
      dsimp only [fsScalbnlV4Spec]
      refine pure_sepConj_elim_left fun hEq => ?_
      rw [bv32_trunc_zext64, he2] at hEq
      have hrv : rv = scalbnlModelStd yF e2F :=
        f128ResultEq_eq_of_not_nan hEq (f128IsNaN_scalbnlModelStd_of_not_nan e2F hyNotNaN)
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans (by sep_perm :
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full (errnoOpt.getD oldErrno)) ⊢
        (emp ∗ (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full (errnoOpt.getD oldErrno)))) ?_
      exact Entails.trans (sepConj_mono (pure_intro hrv) (Entails.refl _)) (by sep_perm)
    | [] | [.int _ _] | [.bool _] =>
      dsimp only [V4CallSpec.withTailAlloca, fsScalbnlV4Spec, envGetList, List.map, envGet]
      repeat (first | rw [List.getD_cons_succ] | rw [List.getD_cons_zero])
      exact pure_sepConj_elim_left False.elim
    | a :: _ :: _ =>
      cases a <;> (try rename_i w _; cases w) <;> (
        dsimp only [V4CallSpec.withTailAlloca, fsScalbnlV4Spec, envGetList, List.map, envGet]
        repeat (first | rw [List.getD_cons_succ] | rw [List.getD_cons_zero])
        exact pure_sepConj_elim_left False.elim)

private theorem wp_b289_load_scalbnl
    (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) {retPost : List Val → SepProp}
    (oldErrno bits emin : BitVec 32)
    (s16 yF s48 : BitVec 128) (arr : List (BitVec 32)) {pad68 : Option (BitVec 32)}
    (e2_64 : BitVec 64) (e2F : BitVec 32) (errnoOpt : Option (BitVec 32))
    (hBound : (ab 0).toNat + 8272 ≤ 2 ^ 64) (hLen : arr.length = 2048)
    (he2 : e2_64.truncate 32 = e2F) (hyNotNaN : f128IsNaN yF = false) :
    (roundWorkStack (ab 0) bits emin s16 yF s48 arr pad68 ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full (errnoOpt.getD oldErrno)) ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost
      289 [Val.int .w64 e2_64]
      (roundResPost tp oldErrno (scalbnlModelStd yF e2F, errnoOpt)) := by
  unfold roundWorkStack
  prog_steps_block
  refine Entails.trans ?_ (wp_b290_scalbnl onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin
    s16 yF s48 arr (pad68 := pad68) e2_64 e2F yF errnoOpt hBound hLen he2 hyNotNaN)
  unfold roundWorkStack; sep_perm

private theorem wp_b286_set_erange
    (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) {retPost : List Val → SepProp}
    (oldErrno bits emin : BitVec 32)
    (s16 yF s48 : BitVec 128) (arr : List (BitVec 32)) {pad68 : Option (BitVec 32)}
    (e2_64 : BitVec 64) (e2F : BitVec 32)
    (hBound : (ab 0).toNat + 8272 ≤ 2 ^ 64) (hLen : arr.length = 2048)
    (he2 : e2_64.truncate 32 = e2F) (hyNotNaN : f128IsNaN yF = false) :
    (roundWorkStack (ab 0) bits emin s16 yF s48 arr pad68 ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno) ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost
      286 [Val.int .w64 e2_64]
      (roundResPost tp oldErrno (scalbnlModelStd yF e2F, some 34#32)) := by
  prog_steps_block
  refine fs_wpOps_call (fsCalls_errnoLoc symAddr fPtr bufPtr tp bs)
    (by dsimp only [fsErrnoLocationV4Spec, envGetList, List.map, envGet]; sep_perm) fun rets => ?_
  match rets with
  | [Val.int .w64 pErr] =>
    dsimp only [fsErrnoLocationV4Spec, envGetList, List.map, envGet, List.reverse, List.reverseAux, List.append]
    refine Entails.trans (by sep_perm : ((_ ∗ ⌜pErr = tp - 0xa4#64⌝) ∗ _) ⊢ (⌜pErr = tp - 0xa4#64⌝ ∗ _)) ?_
    refine pure_sepConj_elim_left fun hpErr => ?_
    subst hpErr
    prog_steps_block
    refine Entails.trans ?_ (wp_b289_load_scalbnl onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin
      s16 yF s48 arr (pad68 := pad68) e2_64 e2F (some 34#32) hBound hLen he2 hyNotNaN)
    sep_perm
  | [] | [.int .w8 _] | [.int .w16 _] | [.int .w32 _] | [.v128 _] | [.bool _] =>
    simp only [fsErrnoLocationV4Spec]
    exact pure_sepConj_elim_left False.elim
  | a :: _ :: _ =>
    cases a <;> (try rename_i w _; cases w) <;> (
      simp only [fsErrnoLocationV4Spec]
      exact pure_sepConj_elim_left False.elim)

private theorem wp_b285_erange
    (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) {retPost : List Val → SepProp}
    (oldErrno bits emin sign e2 : BitVec 32)
    (s16 yF frac2 : BitVec 128) (arr : List (BitVec 32)) {pad68 : Option (BitVec 32)}
    (e2_64 den_64 negEB_64 : BitVec 64) (e2F : BitVec 32) (den1 : Bool)
    (hBound : (ab 0).toNat + 8272 ≤ 2 ^ 64) (hLen : arr.length = 2048)
    (hValid : HexfloatArgsValid bits emin sign)
    (he2Lo : -200000 ≤ e2.toInt) (he2Hi : e2.toInt ≤ 200000)
    (he2F : e2F = e2 ∨ e2F = e2 + 1#32) (he2 : e2_64.truncate 32 = e2F)
    (hden : den_64.truncate 32 = if den1 then 1#32 else 0#32)
    (hnegEB : negEB_64.truncate 32 = (0#32 - emin) - bits)
    (hyNotNaN : f128IsNaN yF = false) :
    let emax : BitVec 32 := (0#32 - emin) - bits + 3#32
    let isErr : Bool := decide (emax.toInt < (e2F + 113#32).toInt) ||
      (den1 && decide (f128CmpLe frac2 f128Zero ≠ 0#32))
    (roundWorkStack (ab 0) bits emin s16 yF frac2 arr pad68 ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno) ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost
      285 [Val.int .w64 e2_64, Val.int .w64 den_64, Val.int .w64 negEB_64]
      (roundResPost tp oldErrno (scalbnlModelStd yF e2F, if isErr then some 34#32 else none)) := by
  dsimp only
  unfold roundWorkStack
  prog_steps_block
  rw [he2, hnegEB, b285_sle_iff hValid he2Lo he2Hi he2F]
  by_cases hOv : ((0#32 - emin) - bits + 3#32).toInt < (e2F + 113#32).toInt
  · simp only [hOv, decide_true, Bool.not_true, Bool.false_eq_true, Bool.true_or, ↓reduceIte]
    refine Entails.trans ?_ (wp_b286_set_erange onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin
      s16 yF frac2 arr (pad68 := pad68) e2_64 e2F hBound hLen he2 hyNotNaN)
    unfold roundWorkStack; sep_perm
  · simp only [hOv, decide_false, Bool.not_false, Bool.false_or, ↓reduceIte]
    prog_steps_block
    rw [hden]
    cases den1
    · -- den1 = false → b289
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, beq_self_eq_true]
      refine Entails.trans ?_ (wp_b289_load_scalbnl onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin
        s16 yF frac2 arr (pad68 := pad68) e2_64 e2F none hBound hLen he2 hyNotNaN)
      unfold roundWorkStack; sep_perm
    · -- den1 = true → b288
      simp only [↓reduceIte, Bool.true_and, show (1#32 == 0#32) = false by decide, Bool.false_eq_true]
      fs_rodata_pull (floatscanRodataMem_zero symAddr)
      fs_cmp_call (fsCalls_eqtf2 symAddr fPtr bufPtr tp bs) => rCmp hrCmp
      subst hrCmp
      prog_steps_block
      by_cases hNe : f128CmpLe frac2 f128Zero ≠ 0#32
      · have hbne : (f128CmpLe frac2 f128Zero != 0#32) = true := bne_iff_ne.mpr hNe
        have hdec : decide (f128CmpLe frac2 f128Zero ≠ 0#32) = true := decide_eq_true hNe
        simp only [hbne, hdec, ↓reduceIte]
        refine Entails.trans ?_ (wp_b286_set_erange onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin
          s16 yF frac2 arr (pad68 := pad68) e2_64 e2F hBound hLen he2 hyNotNaN)
        unfold roundWorkStack; sep_perm
      · have hbne : (f128CmpLe frac2 f128Zero != 0#32) = false := by
          cases h : (f128CmpLe frac2 f128Zero != 0#32)
          · rfl
          · exact False.elim (hNe (bne_iff_ne.mp h))
        have hdec : decide (f128CmpLe frac2 f128Zero ≠ 0#32) = false := decide_eq_false hNe
        simp only [hbne, hdec, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_ (wp_b289_load_scalbnl onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin
          s16 yF frac2 arr (pad68 := pad68) e2_64 e2F none hBound hLen he2 hyNotNaN)
        unfold roundWorkStack; sep_perm

private theorem wp_b282_finalize
    (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) {retPost : List Val → SepProp}
    (oldErrno bits emin sign e2 bitsSub bits' : BitVec 32)
    (denormal0 : Bool) (yPre frac2 bias s32 s48 : BitVec 128) (arr : List (BitVec 32))
    {pad68 : Option (BitVec 32)}
    (e2_64 e2p_64 den_64 negEB_64 bsub_64 bp_64 bits_64 : BitVec 64)
    (hBound : (ab 0).toNat + 8272 ≤ 2 ^ 64) (hLen : arr.length = 2048)
    (hValid : HexfloatArgsValid bits emin sign)
    (he2Lo : -200000 ≤ e2.toInt) (he2Hi : e2.toInt ≤ 200000)
    (he2 : e2_64.truncate 32 = e2) (he2p : e2p_64.truncate 32 = e2 + 113#32)
    (hden : den_64.truncate 32 = if denormal0 then 1#32 else 0#32)
    (hdenDef : denormal0 = decide (bitsSub.toInt < bits.toInt))
    (hnegEB : negEB_64.truncate 32 = (0#32 - emin) - bits)
    (hbsub : bsub_64.truncate 32 = bitsSub) (hbp : bp_64.truncate 32 = bits')
    (hbits : bits_64.truncate 32 = bits)
    (hyPre : (f128Exp yPre).toNat ≤ 16700) (hfrac2 : (f128Exp frac2).toNat ≤ 16700)
    (hbias : (f128Exp bias).toNat ≤ 16700) :
    (roundWorkStack (ab 0) bits emin bias s32 s48 arr pad68 ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno) ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost
      282 [Val.int .w64 e2_64, Val.int .w64 e2p_64, Val.int .w64 den_64, Val.int .w64 negEB_64,
           Val.int .w64 bsub_64, Val.int .w64 bp_64, Val.int .w64 bits_64, Val.v128 frac2, Val.v128 yPre]
      (roundResPost tp oldErrno
        (decfloatFinalizePure bits emin e2 bitsSub bits' denormal0 yPre frac2 bias)) := by
  have hyPlusExp : (f128Exp (f128Add yPre frac2)).toNat ≤ 16703 :=
    f128Exp_f128Add_le hyPre hfrac2 (by omega) (by omega)
  have hyPlusNotNaN : f128IsNaN (f128Add yPre frac2) = false :=
    f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega))
  have hyRndExp : (f128Exp (f128Sub (f128Add yPre frac2) bias)).toNat ≤ 16706 :=
    f128Exp_f128Sub_le hyPlusExp (by omega) (by omega) (by omega)
  have hyRndFin : f128IsFinite (f128Sub (f128Add yPre frac2) bias) = true :=
    f128IsFinite_of_exp_lt (by omega)
  have hyRndNotNaN : f128IsNaN (f128Sub (f128Add yPre frac2) bias) = false :=
    f128IsNaN_of_isFinite hyRndFin
  unfold roundWorkStack
  prog_steps_block
  fs_v128_call (fsCalls_addtf3 symAddr fPtr bufPtr tp bs) => yPlus hyPlusRel
  have hyPlusEq : yPlus = f128Add yPre frac2 := f128ResultEq_eq_of_not_nan hyPlusRel hyPlusNotNaN
  subst hyPlusEq
  prog_steps_block
  fs_v128_call (fsCalls_subtf3 symAddr fPtr bufPtr tp bs) => yRnd hyRndRel
  have hyRndEq : yRnd = f128Sub (f128Add yPre frac2) bias := f128ResultEq_eq_of_not_nan hyRndRel hyRndNotNaN
  subst hyRndEq
  prog_steps_block
  rw [he2p, hnegEB, emax_sub5_eq]
  unfold decfloatFinalizePure; dsimp only
  by_cases hInRange : (((e2 + 113#32) &&& 0x7fffffff#32).toInt ≤ (((0#32 - emin) - bits + 3#32) - 5#32).toInt)
  · have hsle : BitVec.sle ((e2 + 113#32) &&& 0x7fffffff#32) (((0#32 - emin) - bits + 3#32) - 5#32) = true := by
      rw [BitVec.sle]; exact decide_eq_true hInRange
    simp only [hInRange, hsle, ↓reduceIte]
    refine Entails.trans ?_ (wp_b290_scalbnl onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin
      bias s32 frac2 arr (pad68 := pad68) e2_64 e2 (f128Sub (f128Add yPre frac2) bias) none hBound hLen he2 hyRndNotNaN)
    unfold roundWorkStack; sep_perm
  · have hsle : BitVec.sle ((e2 + 113#32) &&& 0x7fffffff#32) (((0#32 - emin) - bits + 3#32) - 5#32) = false := by
      rw [BitVec.sle]; exact decide_eq_false hInRange
    simp only [hInRange, hsle, Bool.false_eq_true, ↓reduceIte]
    -- b283: fabsl, 2 / LDBL_EPSILON, __getf2
    prog_steps_block
    fs_v128_call (fsCalls_fabsl symAddr fPtr bufPtr tp bs) => yAbs hyAbs
    subst hyAbs
    prog_steps_block
    fs_v128_call (fsCalls_floatsitf symAddr fPtr bufPtr tp bs) => twoF128 hTwo
    subst hTwo
    fs_rodata_pull (floatscanRodataMem_eps symAddr)
    fs_v128_call (fsCalls_divtf3 symAddr fPtr bufPtr tp bs) => twoEps hTwoEps
    have hTwoEpsEq : twoEps = f128Div (f128OfInt32 2#32) f128Eps :=
      f128ResultEq_eq_of_not_nan (hTwoEps fsDivNoUnderflow_two_eps) f128IsNaN_two_eps
    subst hTwoEpsEq
    prog_steps_block
    fs_cmp_call (fsCalls_getf2 symAddr fPtr bufPtr tp bs) => cmpGe hCmpGe
    subst hCmpGe
    prog_steps_block
    rw [bv32_slt_zero_eq_msb]
    by_cases hLt : (f128CmpGe (f128Abs (f128Sub (f128Add yPre frac2) bias))
        (f128Div (f128OfInt32 2#32) f128Eps)).msb = true
    · simp only [hLt, ↓reduceIte]
      refine Entails.trans ?_ (wp_b285_erange onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
        (f128Abs (f128Sub (f128Add yPre frac2) bias)) (f128Sub (f128Add yPre frac2) bias) frac2 arr (pad68 := pad68)
        e2_64 den_64 negEB_64 e2 denormal0 hBound hLen hValid he2Lo he2Hi (Or.inl rfl) he2 hden hnegEB hyRndNotNaN)
      unfold roundWorkStack; sep_perm
    · have hLtF : (f128CmpGe (f128Abs (f128Sub (f128Add yPre frac2) bias))
          (f128Div (f128OfInt32 2#32) f128Eps)).msb = false := by
        cases h : (f128CmpGe (f128Abs (f128Sub (f128Add yPre frac2) bias))
          (f128Div (f128OfInt32 2#32) f128Eps)).msb <;> simp_all
      simp only [hLtF, Bool.false_eq_true, ↓reduceIte]
      -- b284: update denormal, y *= 0.5, e2++
      prog_steps_block
      fs_v128_call (fsCalls_extenddftf2 symAddr fPtr bufPtr tp bs) => halfF128 hHalfExt
      subst hHalfExt
      prog_steps_block
      fs_v128_call (fsCalls_multf3 symAddr fPtr bufPtr tp bs) => yHalf hyHalfRel
      have hHalfEq : f64ToF128 (BitVec.truncate 64 (BitVec.zeroExtend 128 (vfpExpandImm64 96#8))) =
          f128Half := by decide +kernel
      rw [hHalfEq] at hyHalfRel
      have hHalfNotNaN : f128IsNaN (f128Mul (f128Sub (f128Add yPre frac2) bias) f128Half) = false :=
        f128IsNaN_f128Mul_of_finite hyRndFin f128Half_finite
      have hyHalfEq : yHalf = f128Mul (f128Sub (f128Add yPre frac2) bias) f128Half :=
        f128ResultEq_eq_of_not_nan (hyHalfRel (Or.inr (Or.inl f128Half_lo64_zero))) hHalfNotNaN
      subst hyHalfEq
      prog_steps_block
      have hDen1Eq :
          ((if (if BitVec.slt (bsub_64.truncate 32) (bits_64.truncate 32) then
                  (bp_64.truncate 32 == bsub_64.truncate 32)
                else true) then 0#32 else 1#32).zeroExtend 64).truncate 32 =
          if (if denormal0 && decide (bits' = bitsSub) then false else denormal0) then 1#32 else 0#32 := by
        rw [bv32_trunc_zext64, hbsub, hbp, hbits, hdenDef]
        exact b284_denormal_eq bits bitsSub bits'
      refine Entails.trans ?_ (wp_b285_erange onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
        (f128Abs (f128Sub (f128Add yPre frac2) bias))
        (f128Mul (f128Sub (f128Add yPre frac2) bias) f128Half) frac2 arr (pad68 := pad68)
        ((e2_64.truncate 32 + 1#32).zeroExtend 64) _ negEB_64 (e2 + 1#32)
        (if denormal0 && decide (bits' = bitsSub) then false else denormal0)
        hBound hLen hValid he2Lo he2Hi (Or.inr rfl) (by rw [bv32_trunc_zext64, he2])
        hDen1Eq hnegEB hHalfNotNaN)
      unfold roundWorkStack; sep_perm

end Finalize

/-! ## 4. Tail Limb & `fmodl(frac, 1.0L)` Rounding (`b264..b281`) -/

section TailAndFmod1

private theorem bv32_and_7ff_eq (n : Nat) :
    (BitVec.ofNat 32 n &&& 0x7ff#32) = BitVec.ofNat 32 (n % 2048) := by
  apply BitVec.eq_of_toNat_eq
  have hmask : (0x7ff#32 : BitVec 32).toNat = 2 ^ 11 - 1 := by decide
  rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hdvd : 2 ^ 11 ∣ 2 ^ 32 := ⟨2 ^ 21, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have hlt : n % 2048 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by omega)) (by decide)
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem bv32_add_ofNat (n k : Nat) :
    BitVec.ofNat 32 n + BitVec.ofNat 32 k = BitVec.ofNat 32 (n + k) :=
  (BitVec.ofNat_add n k).symm

private theorem ring_idx_addr (base : BitVec 64) (i : Nat) :
    (base + 72#64) + ((BitVec.ofNat 32 (i % 2048)).zeroExtend 64 <<< 2) =
      (base + 72#64) + BitVec.ofNat 64 (4 * (i % 2048)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hi : i % 2048 < 2048 := Nat.mod_lt _ (by omega)
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i % 2048 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : i % 2048 < 2 ^ 64),
      Nat.shiftLeft_eq]
  have hmul : i % 2048 * 2 ^ 2 = 4 * (i % 2048) := by omega
  rw [hmul, Nat.mod_eq_of_lt (by omega : 4 * (i % 2048) < 2 ^ 64)]

private theorem bv32_ne_ofNat_lt2048 {x y : Nat} (hx : x < 2048) (hy : y < 2048) :
    (BitVec.ofNat 32 x != BitVec.ofNat 32 y) = decide (x ≠ y) := by
  by_cases h : x = y
  · subst h; simp
  · have hne : BitVec.ofNat 32 x ≠ BitVec.ofNat 32 y := by
      intro heq; apply h
      have hto := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : y < 2 ^ 32)] at hto
      exact hto
    simp [hne, h]

private theorem bits'_ult_111_iff {bits' : BitVec 32} (h : bits'.toNat ≤ 113) :
    (0x6f#32 : BitVec 32).ult bits' = !decide (2 ≤ (113#32 - bits').toInt) := by
  have h111 : (0x6f#32 : BitVec 32).toNat = 111 := rfl
  have hsub : (113#32 - bits').toNat = 113 - bits'.toNat := by
    rw [BitVec.toNat_sub]; have : (113#32 : BitVec 32).toNat = 113 := rfl; omega
  have hsubInt : (113#32 - bits').toInt = ((113 - bits'.toNat : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hsub]; split <;> omega
  rw [BitVec.ult, h111, hsubInt]
  by_cases hc : 111 < bits'.toNat <;> simp [hc] <;> omega

private theorem bv32_ule_500M_iff (t : BitVec 32) :
    (0x1dcd6500#32 : BitVec 32).ule t = !decide (t.toNat < 500000000) := by
  have h5 : (0x1dcd6500#32 : BitVec 32).toNat = 500000000 := by decide
  rw [BitVec.ule, h5]
  by_cases hc : t.toNat < 500000000 <;> simp [hc] <;> omega

private theorem bv32_eq_500M_iff (t : BitVec 32) :
    (t == 0x1dcd6500#32) = decide (t.toNat = 500000000) := by
  have h5 : (0x1dcd6500#32 : BitVec 32).toNat = 500000000 := by decide
  by_cases hc : t.toNat = 500000000
  · have heq : t = 0x1dcd6500#32 := BitVec.eq_of_toNat_eq (by omega)
    simp [heq]
  · have hne : t ≠ 0x1dcd6500#32 := fun heq => hc (by rw [heq, h5])
    simp [hne, hc]

private theorem bv32_ne_zero_iff (t : BitVec 32) :
    (t != 0#32) = !decide (t.toNat = 0) := by
  by_cases hc : t.toNat = 0
  · have heq : t = 0#32 := BitVec.eq_of_toNat_eq (by simpa using hc)
    simp [heq]
  · have hne : t ≠ 0#32 := fun heq => hc (by subst heq; rfl)
    simp [hne, hc]

private theorem ring_unfocus_ro (base addr : BitVec 64) (arr : List (BitVec 32)) (i : Nat) :
    ptsToU32 addr .full (ringGet arr i) ∗
      (ptsToU32 addr .full (ringGet arr i) -∗ ptsToWords32 base arr) ⊢
    ptsToWords32 base arr := by
  ipm enter
  ipm have _hRes from hyp H1 with [hyp H]
  ipm frame!

private theorem ring_unfocus_rw (base addr : BitVec 64) (arr : List (BitVec 32)) (i : Nat) (v : BitVec 32) :
    ptsTo addr .full (Val.encodeLE .w32 (Val.int .w32 v)) ∗
      (∀ₛ w : BitVec 32, ptsToU32 addr .full w -∗ ptsToWords32 base (ringSet arr i w)) ⊢
    ptsToWords32 base (ringSet arr i v) := by
  ipm enter
  ipm have _hRes from hyp H1 with [val v, hyp H]
  ipm frame!

private theorem wp_b277_fmod1
    (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) {retPost : List Val → SepProp}
    (oldErrno bits emin sign e2 bitsSub bits' : BitVec 32)
    (denormal0 : Bool) (yPre frac1 bias s48 : BitVec 128) (arr : List (BitVec 32))
    {pad68 : Option (BitVec 32)}
    (e2_64 e2p_64 den_64 negEB_64 bsub_64 bp_64 bits_64 : BitVec 64)
    (hBound : (ab 0).toNat + 8272 ≤ 2 ^ 64) (hLen : arr.length = 2048)
    (hValid : HexfloatArgsValid bits emin sign)
    (he2Lo : -200000 ≤ e2.toInt) (he2Hi : e2.toInt ≤ 200000)
    (he2 : e2_64.truncate 32 = e2) (he2p : e2p_64.truncate 32 = e2 + 113#32)
    (hden : den_64.truncate 32 = if denormal0 then 1#32 else 0#32)
    (hdenDef : denormal0 = decide (bitsSub.toInt < bits.toInt))
    (hnegEB : negEB_64.truncate 32 = (0#32 - emin) - bits)
    (hbsub : bsub_64.truncate 32 = bitsSub) (hbp : bp_64.truncate 32 = bits')
    (hbits : bits_64.truncate 32 = bits) (hbpLe : bits'.toNat ≤ 113)
    (hyPre : (f128Exp yPre).toNat ≤ 16700) (hfrac1 : (f128Exp frac1).toNat ≤ 16690)
    (hbias : (f128Exp bias).toNat ≤ 16700) :
    let frac2 :=
      if 2 ≤ (113#32 - bits').toInt then
        if f128CmpLe (f128Fmod frac1 f128One) f128Zero = 0#32 then f128Add frac1 f128One
        else frac1
      else frac1
    (roundWorkStack (ab 0) bits emin bias yPre s48 arr pad68 ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno) ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost
      277 [Val.int .w64 e2_64, Val.int .w64 e2p_64, Val.int .w64 den_64, Val.int .w64 negEB_64,
           Val.int .w64 bsub_64, Val.int .w64 bp_64, Val.int .w64 bits_64,
           Val.v128 frac1, Val.v128 yPre]
      (roundResPost tp oldErrno
        (decfloatFinalizePure bits emin e2 bitsSub bits' denormal0 yPre frac2 bias)) := by
  dsimp only
  unfold roundWorkStack
  prog_steps_block
  rw [hbp, bits'_ult_111_iff hbpLe]
  by_cases hGe2 : 2 ≤ (113#32 - bits').toInt
  · simp only [hGe2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- b278: fmodl(frac1, 1.0L), __netf2(..., 0.0L)
    prog_steps_block
    fs_v128_call (fsCalls_floatsitf symAddr fPtr bufPtr tp bs) => oneV hOne
    subst hOne
    have hOne1 : f128OfInt32 (BitVec.truncate 32 1#64) = f128One := f128OfInt32_one_eq
    rw [hOne1]
    prog_steps_block
    fs_v128_call (fsCalls_fmodl symAddr fPtr bufPtr tp bs) => rMod hrMod
    have hfrac1Fin : f128IsFinite frac1 = true := f128IsFinite_of_exp_lt (by omega)
    have hrModEq : rMod = f128Fmod frac1 f128One :=
      f128ResultEq_eq_of_not_nan hrMod
        (f128IsNaN_f128Fmod_of_finite_nonzero hfrac1Fin f128One_finite f128One_nonzero)
    subst hrModEq
    fs_rodata_pull (floatscanRodataMem_zero symAddr)
    fs_cmp_call (fsCalls_netf2 symAddr fPtr bufPtr tp bs) => rCmp hrCmp
    subst hrCmp
    prog_steps_block
    by_cases hEq0 : f128CmpLe (f128Fmod frac1 f128One) f128Zero = 0#32
    · simp only [hEq0, beq_self_eq_true, ↓reduceIte]
      -- b280: frac2 = frac1 + 1.0L → b281 → b282
      fs_rodata_pull (floatscanRodataMem_one symAddr)
      fs_v128_call (fsCalls_addtf3 symAddr fPtr bufPtr tp bs) => frac2V hFrac2Rel
      have hFrac2Exp : (f128Exp (f128Add frac1 f128One)).toNat ≤ 16693 :=
        f128Exp_f128Add_le hfrac1 (by have := f128One_exp_le; omega) (by omega) (by omega)
      have hFrac2NotNaN : f128IsNaN (f128Add frac1 f128One) = false :=
        f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega))
      have hFrac2Eq : frac2V = f128Add frac1 f128One :=
        f128ResultEq_eq_of_not_nan hFrac2Rel hFrac2NotNaN
      subst hFrac2Eq
      prog_steps_block
      simp only [BitVec.or_self]
      prog_steps_block
      refine Entails.trans ?_ (wp_b282_finalize onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
        bitsSub bits' denormal0 yPre (f128Add frac1 f128One) bias yPre frac1 arr (pad68 := pad68)
        e2_64 e2p_64 den_64 negEB_64 bsub_64 bp_64 bits_64
        hBound hLen hValid he2Lo he2Hi he2 he2p hden hdenDef hnegEB hbsub hbp hbits
        hyPre (by omega) hbias)
      unfold roundWorkStack; sep_perm
    · have hBeqF : (f128CmpLe (f128Fmod frac1 f128One) f128Zero == 0#32) = false := beq_false_of_ne hEq0
      simp only [hEq0, hBeqF, Bool.false_eq_true, ↓reduceIte]
      -- b279 → b281 → b282
      prog_steps_block
      prog_steps_block
      refine Entails.trans ?_ (wp_b282_finalize onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
        bitsSub bits' denormal0 yPre frac1 bias yPre frac1 arr (pad68 := pad68)
        e2_64 e2p_64 den_64 negEB_64 bsub_64 bp_64 bits_64
        hBound hLen hValid he2Lo he2Hi he2 he2p hden hdenDef hnegEB hbsub hbp hbits
        hyPre (by omega) hbias)
      unfold roundWorkStack; sep_perm
  · simp only [hGe2, decide_false, Bool.not_false, ↓reduceIte]
    -- b277 → b282 directly
    refine Entails.trans ?_ (wp_b282_finalize onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
      bitsSub bits' denormal0 yPre frac1 bias yPre s48 arr (pad68 := pad68)
      e2_64 e2p_64 den_64 negEB_64 bsub_64 bp_64 bits_64
      hBound hLen hValid he2Lo he2Hi he2 he2p hden hdenDef hnegEB hbsub hbp hbits
      hyPre (by omega) hbias)
    unfold roundWorkStack; sep_perm

private theorem wp_b276_add_nudge
    (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) {retPost : List Val → SepProp}
    (oldErrno bits emin sign e2 bitsSub bits' : BitVec 32)
    (denormal0 : Bool) (yPre frac0 bias : BitVec 128) (arr : List (BitVec 32))
    {pad68 : Option (BitVec 32)}
    (e2_64 e2p_64 den_64 bsub_64 bp_64 bits_64 : BitVec 64)
    (signF64_v128 nudge_v128 : BitVec 128) (nudgeF64 : BitVec 64)
    (hBound : (ab 0).toNat + 8272 ≤ 2 ^ 64) (hLen : arr.length = 2048)
    (hValid : HexfloatArgsValid bits emin sign)
    (he2Lo : -200000 ≤ e2.toInt) (he2Hi : e2.toInt ≤ 200000)
    (he2 : e2_64.truncate 32 = e2) (he2p : e2p_64.truncate 32 = e2 + 113#32)
    (hden : den_64.truncate 32 = if denormal0 then 1#32 else 0#32)
    (hdenDef : denormal0 = decide (bitsSub.toInt < bits.toInt))
    (hbsub : bsub_64.truncate 32 = bitsSub) (hbp : bp_64.truncate 32 = bits')
    (hbits : bits_64.truncate 32 = bits) (hbpLe : bits'.toNat ≤ 113)
    (hyPre : (f128Exp yPre).toNat ≤ 16700) (hfrac0 : (f128Exp frac0).toNat ≤ 16650)
    (hbias : (f128Exp bias).toNat ≤ 16700)
    (hNudgeEq : f64ToF128 (Arm64.evalFp2Op64 0b0000#4 (nudge_v128.truncate 64) (signF64_v128.truncate 64)) =
        f128SignMulF64 sign nudgeF64)
    (hNudgeExp : (f128Exp (f128SignMulF64 sign nudgeF64)).toNat ≤ 16383) :
    let frac1 := f128Add frac0 (f128SignMulF64 sign nudgeF64)
    let frac2 :=
      if 2 ≤ (113#32 - bits').toInt then
        if f128CmpLe (f128Fmod frac1 f128One) f128Zero = 0#32 then f128Add frac1 f128One
        else frac1
      else frac1
    (roundWorkStack (ab 0) bits emin bias yPre frac0 arr pad68 ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno) ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost
      276 [Val.int .w64 e2_64, Val.int .w64 e2p_64, Val.int .w64 den_64, Val.v128 signF64_v128,
           Val.int .w64 bsub_64, Val.int .w64 bp_64, Val.int .w64 bits_64, Val.v128 nudge_v128]
      (roundResPost tp oldErrno
        (decfloatFinalizePure bits emin e2 bitsSub bits' denormal0 yPre frac2 bias)) := by
  dsimp only
  unfold roundWorkStack
  prog_steps_block
  fs_v128_call (fsCalls_extenddftf2 symAddr fPtr bufPtr tp bs) => nudge128 hNudge128
  subst hNudge128
  prog_steps_block
  fs_v128_call (fsCalls_addtf3 symAddr fPtr bufPtr tp bs) => frac1V hFrac1Rel
  have hTrunc : (BitVec.zeroExtend 128
      (Arm64.evalFp2Op64 0b0000#4 (nudge_v128.truncate 64) (signF64_v128.truncate 64))).truncate 64 =
      Arm64.evalFp2Op64 0b0000#4 (nudge_v128.truncate 64) (signF64_v128.truncate 64) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hTrunc, hNudgeEq] at hFrac1Rel
  have hFrac1Exp : (f128Exp (f128Add frac0 (f128SignMulF64 sign nudgeF64))).toNat ≤ 16653 :=
    f128Exp_f128Add_le hfrac0 (by omega) (by omega) (by omega)
  have hFrac1NotNaN : f128IsNaN (f128Add frac0 (f128SignMulF64 sign nudgeF64)) = false :=
    f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega))
  have hFrac1Eq : frac1V = f128Add frac0 (f128SignMulF64 sign nudgeF64) :=
    f128ResultEq_eq_of_not_nan hFrac1Rel hFrac1NotNaN
  subst hFrac1Eq
  prog_steps_block
  simp only [BitVec.or_self]
  refine Entails.trans ?_ (wp_b277_fmod1 onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
    bitsSub bits' denormal0 yPre (f128Add frac0 (f128SignMulF64 sign nudgeF64)) bias frac0 arr (pad68 := pad68)
    e2_64 e2p_64 den_64 (((0#32 - emin) - bits).zeroExtend 64) bsub_64 bp_64 bits_64
    hBound hLen hValid he2Lo he2Hi he2 he2p hden hdenDef (by rw [bv32_trunc_zext64]) hbsub hbp hbits hbpLe
    hyPre (by omega) hbias)
  unfold roundWorkStack; sep_perm

private theorem wp_b264_tail
    (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) {retPost : List Val → SepProp}
    (oldErrno bits emin sign e2 bitsSub bits' : BitVec 32)
    (denormal0 : Bool) (yPre frac0 bias s32 s48 : BitVec 128) (arr3 : List (BitVec 32))
    {pad68 : Option (BitVec 32)}
    (a z3 : Nat) (e2_64 e2p_64 den_64 sign_64 bsub_64 bp_64 z3_64 bits_64 a_64 : BitVec 64)
    (hBound : (ab 0).toNat + 8272 ≤ 2 ^ 64) (hLen : arr3.length = 2048)
    (_haLt : a < 2048) (hz3Lt : z3 < 2048)
    (hValid : HexfloatArgsValid bits emin sign)
    (he2Lo : -200000 ≤ e2.toInt) (he2Hi : e2.toInt ≤ 200000)
    (he2 : e2_64.truncate 32 = e2) (he2p : e2p_64.truncate 32 = e2 + 113#32)
    (hden : den_64.truncate 32 = if denormal0 then 1#32 else 0#32)
    (hdenDef : denormal0 = decide (bitsSub.toInt < bits.toInt))
    (hsign : sign_64.truncate 32 = sign)
    (hbsub : bsub_64.truncate 32 = bitsSub) (hbp : bp_64.truncate 32 = bits')
    (hz3 : z3_64.truncate 32 = BitVec.ofNat 32 z3)
    (hbits : bits_64.truncate 32 = bits) (ha : a_64.truncate 32 = BitVec.ofNat 32 a)
    (hbpLe : bits'.toNat ≤ 113)
    (hyPre : (f128Exp yPre).toNat ≤ 16700) (hfrac0 : (f128Exp frac0).toNat ≤ 16650)
    (hbias : (f128Exp bias).toNat ≤ 16700) :
    let i4 := (a + 4) % 2048
    let i5 := (a + 5) % 2048
    let frac1 :=
      if i4 = z3 then frac0
      else
        let t := (ringGet arr3 i4).toNat
        if t < 500000000 then
          if t = 0 ∧ i5 = z3 then frac0
          else f128Add frac0 (f128SignMulF64 sign 0x3fd0000000000000#64)
        else if t > 500000000 then
          f128Add frac0 (f128SignMulF64 sign 0x3fe8000000000000#64)
        else
          let nudge := if i5 = z3 then 0x3fe0000000000000#64 else 0x3fe8000000000000#64
          f128Add frac0 (f128SignMulF64 sign nudge)
    let frac2 :=
      if i4 ≠ z3 ∧ 2 ≤ (113#32 - bits').toInt then
        if f128CmpLe (f128Fmod frac1 f128One) f128Zero = 0#32 then f128Add frac1 f128One
        else frac1
      else frac1
    (roundWorkStack (ab 0) bits emin bias s32 s48 arr3 pad68 ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno) ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost
      264 [Val.int .w64 e2_64, Val.int .w64 e2p_64, Val.int .w64 den_64, Val.int .w64 sign_64,
           Val.int .w64 bsub_64, Val.int .w64 bp_64, Val.int .w64 z3_64, Val.int .w64 bits_64,
           Val.int .w64 a_64, Val.v128 frac0, Val.v128 yPre]
      (roundResPost tp oldErrno
        (decfloatFinalizePure bits emin e2 bitsSub bits' denormal0 yPre frac2 bias)) := by
  dsimp only
  have hSignCases : sign = 1#32 ∨ sign = -1#32 := hValid.2
  have hi4Lt : (a + 4) % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hi5Lt : (a + 5) % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hI4Eq : ((a_64.truncate 32 + 4#32) &&& 0x7ff#32) = BitVec.ofNat 32 ((a + 4) % 2048) := by
    rw [ha, bv32_add_ofNat a 4, bv32_and_7ff_eq]
  have hI5Eq : ((a_64.truncate 32 + 5#32) &&& 0x7ff#32) = BitVec.ofNat 32 ((a + 5) % 2048) := by
    rw [ha, bv32_add_ofNat a 5, bv32_and_7ff_eq]
  unfold roundWorkStack
  prog_steps_block
  rw [hI4Eq, hz3, bv32_ne_ofNat_lt2048 hi4Lt hz3Lt]
  by_cases hi4 : (a + 4) % 2048 = z3
  · -- i4 = z3 → b265 → b282
    simp only [hi4, ne_eq, not_true_eq_false, decide_false, false_and, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    refine Entails.trans ?_ (wp_b282_finalize onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
      bitsSub bits' denormal0 yPre frac0 bias s32 s48 arr3 (pad68 := pad68)
      e2_64 e2p_64 den_64 (((0#32 - emin) - bits).zeroExtend 64) bsub_64 bp_64 bits_64
      hBound hLen hValid he2Lo he2Hi he2 he2p hden hdenDef (by rw [bv32_trunc_zext64]) hbsub hbp hbits
      hyPre (by omega) hbias)
    unfold roundWorkStack; sep_perm
  · -- i4 ≠ z3 → b266
    simp only [hi4, ne_eq, not_false_eq_true, decide_true, true_and, ↓reduceIte]
    prog_steps_block
    -- Focus arr3[i4] to load t = ringGet arr3 ((a + 4) % 2048)
    have hFocus := ptsToWords32_ring_focus_ro (base := ab 0 + 72#64) (arr := arr3) hLen (a + 4) rfl
    ipm enter
    ipm have [hElem, hWand] by hFocus
    ipm exit
    try refine Entails.trans (sepConj_mono (pers_elim _) (Entails.refl _)) ?_
    rw [ring_idx_addr (ab 0) (a + 4)]
    prog_steps_block
    -- Cancel wand to restore ptsToWords32 (ab 0 + 72) arr3
    refine Entails.trans (Entails.trans (by sep_perm)
      (sepConj_mono (ring_unfocus_ro (ab 0 + 72#64) ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * ((a + 4) % 2048))) arr3 (a + 4))
        (Entails.refl _))) ?_
    have hRingMod : ringGet arr3 (a + 4) = ringGet arr3 ((a + 4) % 2048) := by
      simp [ringGet]
    rw [hRingMod]
    generalize ringGet arr3 ((a + 4) % 2048) = t
    rw [bv32_ule_500M_iff t, bv32_eq_500M_iff t]
    have hs64 : (BitVec.zeroExtend 128 (Arm64.evalIntToFp64_32 false (sign_64.truncate 32))).truncate 64 =
        Arm64.evalIntToFp64_32 false sign := by rw [hsign]; apply BitVec.eq_of_toNat_eq; simp
    have hNudgeClose : ∀ (imm : BitVec 8) (nudgeF64 : BitVec 64),
        (BitVec.zeroExtend 128 (vfpExpandImm64 imm)).truncate 64 = nudgeF64 →
        (f64ToF128 (Arm64.evalFp2Op64 0b0000#4 nudgeF64 (Arm64.evalIntToFp64_32 false sign)) =
            f128SignMulF64 sign nudgeF64 ∧
          (f128Exp (f128SignMulF64 sign nudgeF64)).toNat ≤ 16383) →
        ∀ (v1 v2 : BitVec 128),
          v1 = BitVec.zeroExtend 128 (Arm64.evalIntToFp64_32 false (sign_64.truncate 32)) →
          v2 = BitVec.zeroExtend 128 (vfpExpandImm64 imm) →
          (ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (Val.v128 frac0)) ∗
            ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (Val.v128 yPre)) ∗
            ptsToU32 (ab 0) .full (0#32 - emin - bits) ∗
            ptsToUninit (ab 0 + 4#64) 4 ∗
            ptsToU32 (ab 0 + 8#64) .full emin ∗
            ptsToU32 (ab 0 + 12#64) .full bits ∗
            ptsToU128 (ab 0 + 16#64) .full bias ∗
            ptsToUninit (ab 0 + 64#64) 4 ∗
            pad68Res (ab 0) pad68 ∗
            ptsToWords32 (ab 0 + 72#64) arr3 ∗
            ptsToUninit (ab 0 + 8264#64) 8 ∗
            floatscanRodataMem symAddr ∗
            tpidrOwn .discarded tp ∗
            ptsToU32 (tp - 0xa4#64) .full oldErrno) ⊢
          FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost
            276 [Val.int .w64 e2_64, Val.int .w64 e2p_64, Val.int .w64 den_64,
                 Val.v128 v1, Val.int .w64 bsub_64, Val.int .w64 bp_64, Val.int .w64 bits_64,
                 Val.v128 v2]
            (roundResPost tp oldErrno
              (decfloatFinalizePure bits emin e2 bitsSub bits' denormal0 yPre
                (let frac1 := f128Add frac0 (f128SignMulF64 sign nudgeF64)
                 if 2 ≤ (113#32 - bits').toInt then
                   if f128CmpLe (f128Fmod frac1 f128One) f128Zero = 0#32 then
                     f128Add frac1 f128One else frac1
                 else frac1)
                bias)) := by
      intro imm nudgeF64 hImm hOk v1 v2 hv1 hv2
      subst hv1 hv2
      have hNEq : f64ToF128 (Arm64.evalFp2Op64 0b0000#4
          ((BitVec.zeroExtend 128 (vfpExpandImm64 imm)).truncate 64)
          ((BitVec.zeroExtend 128 (Arm64.evalIntToFp64_32 false (sign_64.truncate 32))).truncate 64)) =
          f128SignMulF64 sign nudgeF64 := by
        rw [hImm, hs64]; exact hOk.1
      refine Entails.trans ?_ (wp_b276_add_nudge onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
        bitsSub bits' denormal0 yPre frac0 bias arr3 (pad68 := pad68) e2_64 e2p_64 den_64 bsub_64 bp_64 bits_64
        _ _ nudgeF64 hBound hLen hValid he2Lo he2Hi he2 he2p hden hdenDef
        hbsub hbp hbits hbpLe hyPre hfrac0 hbias hNEq hOk.2)
      unfold roundWorkStack; sep_perm
    by_cases htLt : t.toNat < 500000000
    · -- t < 500000000 → b267
      simp only [htLt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      rw [bv32_ne_zero_iff t]
      by_cases ht0 : t.toNat = 0
      · -- t = 0 → b268
        simp only [ht0, decide_true, Bool.not_true, Bool.false_eq_true, true_and, ↓reduceIte]
        prog_steps_block
        rw [hI5Eq, hz3, bv32_ne_ofNat_lt2048 hi5Lt hz3Lt]
        by_cases hi5 : (a + 5) % 2048 = z3
        · -- t = 0 ∧ i5 = z3 → b269 → b277
          simp only [hi5, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          refine Entails.trans ?_ (wp_b277_fmod1 onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
            bitsSub bits' denormal0 yPre frac0 bias frac0 arr3 (pad68 := pad68)
            e2_64 e2p_64 den_64 (((0#32 - emin) - bits).zeroExtend 64) bsub_64 bp_64 bits_64
            hBound hLen hValid he2Lo he2Hi he2 he2p hden hdenDef (by rw [bv32_trunc_zext64])
            hbsub hbp hbits hbpLe hyPre (by omega) hbias)
          unfold roundWorkStack; sep_perm
        · -- t = 0 ∧ i5 ≠ z3 → b273 (0.25) → b276
          simp only [hi5, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          prog_steps_block
          refine Entails.trans ?_ (hNudgeClose 80#8 0x3fd0000000000000#64 (by decide +kernel)
            (nudge_quarter_ok hSignCases) _ _ rfl rfl)
          sep_perm
      · -- t ≠ 0 ∧ t < 500M → b273 (0.25) → b276
        simp only [ht0, decide_false, Bool.not_false, false_and, ↓reduceIte]
        prog_steps_block
        refine Entails.trans ?_ (hNudgeClose 80#8 0x3fd0000000000000#64 (by decide +kernel)
          (nudge_quarter_ok hSignCases) _ _ rfl rfl)
        sep_perm
    · -- t ≥ 500000000 → b270
      simp only [htLt, decide_false, Bool.not_false, ↓reduceIte]
      prog_steps_block
      by_cases htEq : t.toNat = 500000000
      · -- t = 500000000 → b271
        simp only [htEq, decide_true, ↓reduceIte]
        prog_steps_block
        rw [hI5Eq, hz3, bv32_ne_ofNat_lt2048 hi5Lt hz3Lt]
        by_cases hi5 : (a + 5) % 2048 = z3
        · -- t = 500M ∧ i5 = z3 → b272 (0.5) → b276
          simp only [hi5, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          refine Entails.trans ?_ (hNudgeClose 96#8 0x3fe0000000000000#64 (by decide +kernel)
            (nudge_half_ok hSignCases) _ _ rfl rfl)
          sep_perm
        · -- t = 500M ∧ i5 ≠ z3 → b275 (0.75) → b276
          simp only [hi5, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          prog_steps_block
          refine Entails.trans ?_ (hNudgeClose 104#8 0x3fe8000000000000#64 (by decide +kernel)
            (nudge_threeQuarters_ok hSignCases) _ _ rfl rfl)
          sep_perm
      · -- t > 500000000 → b274 → b275 (0.75) → b276
        have hGt : t.toNat > 500000000 := by omega
        simp only [htEq, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        prog_steps_block
        simp only [hGt, ↓reduceIte]
        refine Entails.trans ?_ (hNudgeClose 104#8 0x3fe8000000000000#64 (by decide +kernel)
          (nudge_threeQuarters_ok hSignCases) _ _ rfl rfl)
        sep_perm

end TailAndFmod1

/-! ## 5. Unrolled 4-Limb Assembly, Denormal Bias, & Entry (`b254..b263`) -/

section AssembleAndTop

private theorem f128OneE9_lo64 : BitVec.extractLsb' 0 64 f128OneE9 = 0#64 := by decide +kernel
private theorem f128OfInt32_sign_lo64 {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    BitVec.extractLsb' 0 64 (f128OfInt32 sign) = 0#64 := by
  rcases hs with rfl | rfl <;> decide +kernel

private theorem ring_pad_addr_lt2047 {z : Nat} (hz : z < 2047) (base : BitVec 64) :
    ((base + 72#64) + ((BitVec.ofNat 32 ((z + 1) % 2048)).zeroExtend 64 <<< 2)) + 0xfffffffffffffffc#64 =
      (base + 72#64) + BitVec.ofNat 64 (4 * (z % 2048)) := by
  have hL : ((BitVec.ofNat 32 ((z + 1) % 2048)).zeroExtend 64 <<< 2 : BitVec 64) =
      BitVec.ofNat 64 (4 * (z % 2048)) + 4#64 := by
    apply BitVec.eq_of_toNat_eq
    have hz1 : (z + 1) % 2048 = z + 1 := Nat.mod_eq_of_lt (by omega)
    have hz0 : z % 2048 = z := Nat.mod_eq_of_lt (by omega)
    rw [hz1, hz0]
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : z + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : z + 1 < 2 ^ 64),
        Nat.shiftLeft_eq]
    have h1 : (z + 1) * 2 ^ 2 = 4 * z + 4 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : 4 * z + 4 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 4 * z < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 4 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 4 * z + 4 < 2 ^ 64)]
  have h4 : (4#64 : BitVec 64) + 0xfffffffffffffffc#64 = 0#64 := by decide +kernel
  rw [hL, BitVec.add_assoc (base + 72#64), BitVec.add_assoc (BitVec.ofNat 64 _), h4, BitVec.add_zero]

private theorem ring_pad_addr_2047 (base : BitVec 64) :
    ((base + 72#64) + ((BitVec.ofNat 32 ((2047 + 1) % 2048)).zeroExtend 64 <<< 2)) + 0xfffffffffffffffc#64 =
      base + 68#64 := by
  have h0 : ((BitVec.ofNat 32 ((2047 + 1) % 2048)).zeroExtend 64 <<< 2 : BitVec 64) = 0#64 := by decide +kernel
  rw [h0, BitVec.add_zero, BitVec.add_assoc]; rfl

private theorem merge32_to_uninit16 (base : BitVec 64) (sign : BitVec 32) :
    ptsToU32 (base + 32#64) .full sign ∗ ptsToUninit (base + 36#64) 12 ⊢
      |==> ptsToUninit (base + 32#64) 16 := by
  refine Entails.trans (ProofLib.Arm64.V5.bupd_sep_pair
    (AtomSep.ptsToU32_to_uninit (base + 32#64) sign) (bupd_intro _)) (bupd_mono ?_)
  exact ptsToUninit_join (by rw [BitVec.add_assoc]; rfl)

private theorem wpOps_store_absorb_bupd
    {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {fPtr bufPtr tp : BitVec 64} {bs : List (BitVec 8)}
    {ab : AllocaId → BitVec 64} {w : MemW} {addrVar valVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    |==> wpOps arm64V4Arch .erased (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) (.store w addrVar valVar :: rest) env k ⊢
    wpOps arm64V4Arch .erased (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab)
      { tlsBase := 0#64 } ab (fun o _ => onExit o) (.store w addrVar valVar :: rest) env k :=
  (ProofLib.Core.V5.instElimBupdWpOpsStore
    (A := arm64V4Arch)
    (floatscanEnvCtx onExit symAddr fPtr bufPtr tp bs ab) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) w addrVar valVar rest env k).elim_bupd

private theorem bits'_bounds_and_ult {bits emin sign bitsSub : BitVec 32}
    (hValid : HexfloatArgsValid bits emin sign) :
    let bits' := if bitsSub.toInt < bits.toInt then (if bitsSub.msb then 0#32 else bitsSub) else bits
    bits'.toNat ≤ 113 ∧
    ((0x70#32 : BitVec 32).ult bits' = !decide (bits'.toInt < 113)) ∧
    (bits'.toInt < 113 → bits'.toNat < 113) := by
  intro bits'
  have hBitsLe : bits.toNat ≤ 113 ∧ bits.toInt = (bits.toNat : Int) := by
    rcases bits_valid_bounds hValid with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hNonnegAndLe : bits'.toNat ≤ 113 ∧ bits'.toInt = (bits'.toNat : Int) := by
    dsimp only [bits']
    split
    · next hlt =>
      split
      · exact ⟨by decide, by decide⟩
      · next hmsb =>
        have hGe0 : 0 ≤ bitsSub.toInt := by
          have := BitVec.msb_eq_toInt (x := bitsSub); simp [hmsb] at this; omega
        have hLt32 : bitsSub.toNat < 2 ^ 32 := bitsSub.isLt
        have hCond := BitVec.toInt_eq_toNat_cond (x := bitsSub)
        have hEq : bitsSub.toInt = (bitsSub.toNat : Int) := by
          split at hCond <;> omega
        omega
    · exact hBitsLe
  have h112 : (0x70#32 : BitVec 32).toNat = 112 := rfl
  refine ⟨hNonnegAndLe.1, ?_, fun hlt => by omega⟩
  rw [BitVec.ult, h112, hNonnegAndLe.2]
  by_cases hc : bits'.toNat < 113
  · have h1 : ¬ (112 < bits'.toNat) := by omega
    have h2 : (bits'.toNat : Int) < 113 := by omega
    simp [h1, h2]
  · have h1 : 112 < bits'.toNat := by omega
    have h2 : ¬ ((bits'.toNat : Int) < 113) := by omega
    simp [h1, h2]

private theorem bv32_sle_select_den (bits bitsSub : BitVec 32) :
    (if BitVec.sle bits bitsSub then 0#32 else 1#32) =
      (if decide (bitsSub.toInt < bits.toInt) then 1#32 else 0#32) := by
  rw [BitVec.sle]
  by_cases h : bitsSub.toInt < bits.toInt <;> simp [h] <;> omega

private theorem bv32_slt_select_bp (bits bitsSub : BitVec 32) :
    (if BitVec.slt bitsSub bits then bitsSub &&& ~~~(bitsSub.sshiftRight 31) else bits) =
      (if bitsSub.toInt < bits.toInt then (if bitsSub.msb then 0#32 else bitsSub) else bits) := by
  rw [BitVec.slt, bv32_clamp_nonneg]
  by_cases h : bitsSub.toInt < bits.toInt <;> simp [h]

/-- Pure suffix of `decfloatRound` starting from `b261` (with `y2`, `arr3`, `z3` ready). -/
private def decfloatFromB261 (arr3 : List (BitVec 32)) (a z3 : Nat)
    (bits emin sign e2 : BitVec 32) (y2 : BitVec 128) : BitVec 128 × Option (BitVec 32) :=
  let i3 := (a + 3) % 2048
  let y3 := f128Add (f128Mul f128OneE9 y2) (f128OfUInt32 (ringGet arr3 i3))
  let yInit := f128Mul y3 (f128OfInt32 sign)
  let e2Plus113 : BitVec 32 := e2 + 113#32
  let bitsSub : BitVec 32 := e2Plus113 - emin
  let bits' : BitVec 32 :=
    if bitsSub.toInt < bits.toInt then (if bitsSub.msb then 0#32 else bitsSub) else bits
  let denormal0 : Bool := decide (bitsSub.toInt < bits.toInt)
  let (yPre, frac0, bias) :=
    if bits'.toInt < 113 then
      let b0 := f64ToF128 (scalbnF64Model f64One (225#32 - bits'))
      let b1 := f128Copysign b0 yInit
      let modArg := f64ToF128 (scalbnF64Model f64One (113#32 - bits'))
      let rem := f128Fmod yInit modArg
      let ySub := f128Sub yInit rem
      let yPlus := f128Add ySub b1
      (yPlus, rem, b1)
    else
      (yInit, f128Zero, f128Zero)
  let i4 := (a + 4) % 2048
  let i5 := (a + 5) % 2048
  let frac1 :=
    if i4 = z3 then frac0
    else
      let t := (ringGet arr3 i4).toNat
      if t < 500000000 then
        if t = 0 ∧ i5 = z3 then frac0
        else f128Add frac0 (f128SignMulF64 sign 0x3fd0000000000000#64)
      else if t > 500000000 then
        f128Add frac0 (f128SignMulF64 sign 0x3fe8000000000000#64)
      else
        let nudge := if i5 = z3 then 0x3fe0000000000000#64 else 0x3fe8000000000000#64
        f128Add frac0 (f128SignMulF64 sign nudge)
  let frac2 :=
    if i4 ≠ z3 ∧ 2 ≤ (113#32 - bits').toInt then
      if f128CmpLe (f128Fmod frac1 f128One) f128Zero = 0#32 then
        f128Add frac1 f128One
      else frac1
    else frac1
  decfloatFinalizePure bits emin e2 bitsSub bits' denormal0 yPre frac2 bias

private theorem wp_b261_denorm_bias
    (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) {retPost : List Val → SepProp}
    (oldErrno bits emin sign e2 : BitVec 32)
    (s16 : BitVec 128) (arr3 : List (BitVec 32)) {pad68 : Option (BitVec 32)}
    (a z3 : Nat) (y2 : BitVec 128)
    (e2_64 i3_64 sign_64 z3_64 bits_64 a_64 : BitVec 64)
    (hBound : (ab 0).toNat + 8272 ≤ 2 ^ 64) (hLen : arr3.length = 2048)
    (haLt : a < 2048) (hz3Lt : z3 < 2048)
    (hValid : HexfloatArgsValid bits emin sign)
    (he2Lo : -200000 ≤ e2.toInt) (he2Hi : e2.toInt ≤ 200000)
    (he2 : e2_64.truncate 32 = e2)
    (hi3 : i3_64.truncate 32 = BitVec.ofNat 32 ((a + 3) % 2048))
    (hsign : sign_64.truncate 32 = sign)
    (hz3 : z3_64.truncate 32 = BitVec.ofNat 32 z3)
    (hbits : bits_64.truncate 32 = bits) (ha : a_64.truncate 32 = BitVec.ofNat 32 a)
    (hy2 : (f128Exp y2).toNat ≤ 16489) :
    (roundWorkStack (ab 0) bits emin s16 f128OneE9 f128Zero arr3 pad68 ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno) ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost
      261 [Val.int .w64 e2_64, Val.int .w64 i3_64, Val.int .w64 sign_64,
           Val.int .w64 z3_64, Val.int .w64 bits_64, Val.int .w64 a_64, Val.v128 y2]
      (roundResPost tp oldErrno (decfloatFromB261 arr3 a z3 bits emin sign e2 y2)) := by
  have hSignCases : sign = 1#32 ∨ sign = -1#32 := hValid.2
  unfold roundWorkStack
  prog_steps_block
  fs_v128_call (fsCalls_multf3 symAddr fPtr bufPtr tp bs) => p3V hp3Rel
  have hp3Dom : FsMulDomain f128OneE9 y2 := Or.inl f128OneE9_lo64
  have hp3Exp : (f128Exp (f128Mul f128OneE9 y2)).toNat ≤ 16522 :=
    Nat.le_trans (f128Exp_f128Mul_le f128OneE9_exp_le hy2 (by omega) (by omega) (by decide)) (by decide)
  have hp3Eq : p3V = f128Mul f128OneE9 y2 :=
    f128ResultEq_eq_of_not_nan (hp3Rel hp3Dom)
      (f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega)))
  subst hp3Eq
  prog_steps_block
  have hFocus := ptsToWords32_ring_focus_ro (base := ab 0 + 72#64) (arr := arr3) hLen (a + 3) rfl
  ipm enter
  ipm have [_hElem, _hWand] by hFocus
  ipm exit
  try refine Entails.trans (sepConj_mono (pers_elim _) (Entails.refl _)) ?_
  rw [hi3, ring_idx_addr (ab 0) (a + 3)]
  prog_steps_block
  refine Entails.trans (Entails.trans (by sep_perm)
    (sepConj_mono (ring_unfocus_ro (ab 0 + 72#64) ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * ((a + 3) % 2048))) arr3 (a + 3))
      (Entails.refl _))) ?_
  fs_v128_call (fsCalls_floatunsitf symAddr fPtr bufPtr tp bs) => x3V hx3V
  subst hx3V
  rw [bv32_trunc_zext64]
  have hRing3 : ringGet arr3 (a + 3) = ringGet arr3 ((a + 3) % 2048) := by simp [ringGet]
  rw [hRing3]
  prog_steps_block
  simp only [BitVec.or_self]
  fs_v128_call (fsCalls_addtf3 symAddr fPtr bufPtr tp bs) => y3V hy3Rel
  have hx3Exp : (f128Exp (f128OfUInt32 (ringGet arr3 ((a + 3) % 2048)))).toNat ≤ 16414 :=
    f128Exp_ofUInt32_le _
  have hy3Exp : (f128Exp (f128Add (f128Mul f128OneE9 y2) (f128OfUInt32 (ringGet arr3 ((a + 3) % 2048))))).toNat ≤ 16525 :=
    f128Exp_f128Add_le hp3Exp (by omega) (by omega) (by omega)
  have hy3Eq : y3V = f128Add (f128Mul f128OneE9 y2) (f128OfUInt32 (ringGet arr3 ((a + 3) % 2048))) :=
    f128ResultEq_eq_of_not_nan hy3Rel
      (f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega)))
  subst hy3Eq
  prog_steps_block
  fs_v128_call (fsCalls_floatsitf symAddr fPtr bufPtr tp bs) => sgnV hsgnV
  subst hsgnV
  rw [bv32_trunc_zext64, hsign]
  prog_steps_block
  simp only [BitVec.or_self]
  fs_v128_call (fsCalls_multf3 symAddr fPtr bufPtr tp bs) => yInitV hyInitRel
  have hsgnExp : (f128Exp (f128OfInt32 sign)).toNat ≤ 16383 := by rw [f128Exp_ofInt32_sign hSignCases]; omega
  have hyInitDom : FsMulDomain
      (f128Add (f128Mul f128OneE9 y2) (f128OfUInt32 (ringGet arr3 ((a + 3) % 2048))))
      (f128OfInt32 sign) :=
    Or.inr (Or.inl (f128OfInt32_sign_lo64 hSignCases))
  have hyInitExp : (f128Exp (f128Mul
      (f128Add (f128Mul f128OneE9 y2) (f128OfUInt32 (ringGet arr3 ((a + 3) % 2048))))
      (f128OfInt32 sign))).toNat ≤ 16529 :=
    Nat.le_trans (f128Exp_f128Mul_le hy3Exp hsgnExp (by omega) (by omega) (by decide)) (by decide)
  have hyInitEq : yInitV = f128Mul
      (f128Add (f128Mul f128OneE9 y2) (f128OfUInt32 (ringGet arr3 ((a + 3) % 2048))))
      (f128OfInt32 sign) :=
    f128ResultEq_eq_of_not_nan (hyInitRel hyInitDom)
      (f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega)))
  subst hyInitEq
  prog_steps_block
  simp only [BitVec.or_self]
  rw [he2, hbits, bv32_sle_select_den, bv32_slt_select_bp]
  obtain ⟨hbpLe, hbpUlt, hbpNatLt⟩ := bits'_bounds_and_ult (bitsSub := (e2 + 113#32) - emin) hValid
  rw [hbpUlt]
  by_cases hBpLt : (if ((e2 + 113#32) - emin).toInt < bits.toInt then
      (if ((e2 + 113#32) - emin).msb then 0#32 else (e2 + 113#32) - emin) else bits).toInt < 113
  · -- bits' < 113 → b262
    simp only [hBpLt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hBpNat := hbpNatLt hBpLt
    prog_steps_block
    fs_v128_call (fsCalls_scalbn symAddr fPtr bufPtr tp bs) => b0F64 hb0F64
    rw [bv32_trunc_zext64] at hb0F64
    have hOneF64 : (BitVec.zeroExtend 128 (Arm64.evalIntToFp64_32 false (BitVec.truncate 32 1#64))).truncate 64 = f64One := by
      decide +kernel
    rw [hOneF64] at hb0F64
    fs_v128_call (fsCalls_extenddftf2 symAddr fPtr bufPtr tp bs) => b0V hb0V
    subst hb0V; rw [hb0F64]
    prog_steps_block
    fs_v128_call (fsCalls_copysignl symAddr fPtr bufPtr tp bs) => biasV hbiasV
    subst hbiasV
    prog_steps_block
    fs_v128_call (fsCalls_scalbn symAddr fPtr bufPtr tp bs) => modF64 hmodF64
    rw [bv32_trunc_zext64, hOneF64] at hmodF64
    fs_v128_call (fsCalls_extenddftf2 symAddr fPtr bufPtr tp bs) => modV hmodV
    subst hmodV; rw [hmodF64]
    prog_steps_block
    simp only [BitVec.or_self]
    fs_v128_call (fsCalls_fmodl symAddr fPtr bufPtr tp bs) => remV hremRel
    obtain ⟨hModExp, hModFin, hModNz⟩ := scalbn_113_sub_props hBpNat
    have hYInitFin := f128IsFinite_of_exp_lt (Nat.lt_of_le_of_lt hyInitExp (by decide))
    have hRemEq : remV = f128Fmod _ _ :=
      f128ResultEq_eq_of_not_nan hremRel
        (f128IsNaN_f128Fmod_of_finite_nonzero hYInitFin hModFin hModNz)
    subst hRemEq
    have hRemExp : (f128Exp (f128Fmod _ _)).toNat ≤ 16498 :=
      Nat.le_trans (f128Exp_f128Fmod_le hYInitFin hModExp hModNz (by omega)) (by decide)
    prog_steps_block
    simp only [BitVec.or_self]
    fs_v128_call (fsCalls_subtf3 symAddr fPtr bufPtr tp bs) => ySubV hySubRel
    have hySubExp : (f128Exp (f128Sub _ _)).toNat ≤ 16532 :=
      f128Exp_f128Sub_le hyInitExp (Nat.le_trans hRemExp (by decide)) (by omega) (by omega)
    have hySubEq : ySubV = f128Sub _ _ :=
      f128ResultEq_eq_of_not_nan hySubRel
        (f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega)))
    subst hySubEq
    prog_steps_block
    fs_v128_call (fsCalls_addtf3 symAddr fPtr bufPtr tp bs) => yPreV hyPreRel
    have hBiasExp :
        (f128Exp (f128Copysign
          (f64ToF128 (scalbnF64Model f64One (225#32 -
            (if ((e2 + 113#32) - emin).toInt < bits.toInt then
              (if ((e2 + 113#32) - emin).msb then 0#32 else (e2 + 113#32) - emin) else bits))))
          (f128Mul (f128Add (f128Mul f128OneE9 y2) (f128OfUInt32 (ringGet arr3 ((a + 3) % 2048))))
            (f128OfInt32 sign)))).toNat ≤ 16608 := by
      rw [f128Exp_copysign]; exact scalbn_225_sub_exp_le hBpNat
    have hyPreExp : (f128Exp (f128Add _ _)).toNat ≤ 16611 :=
      f128Exp_f128Add_le (Nat.le_trans hySubExp (by decide)) hBiasExp (by omega) (by omega)
    have hyPreEq : yPreV = f128Add _ _ :=
      f128ResultEq_eq_of_not_nan hyPreRel
        (f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega)))
    subst hyPreEq
    prog_steps_block
    simp only [BitVec.or_self]
    dsimp only [decfloatFromB261]
    simp only [hBpLt, ↓reduceIte]
    refine Entails.trans ?_ (wp_b264_tail onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
      ((e2 + 113#32) - emin)
      (if ((e2 + 113#32) - emin).toInt < bits.toInt then
        (if ((e2 + 113#32) - emin).msb then 0#32 else (e2 + 113#32) - emin) else bits)
      (decide (((e2 + 113#32) - emin).toInt < bits.toInt))
      _ _ _
      (f128Mul (f128Add (f128Mul f128OneE9 y2) (f128OfUInt32 (ringGet arr3 ((a + 3) % 2048)))) (f128OfInt32 sign))
      (f128Fmod
        (f128Mul (f128Add (f128Mul f128OneE9 y2) (f128OfUInt32 (ringGet arr3 ((a + 3) % 2048)))) (f128OfInt32 sign))
        (f64ToF128 (scalbnF64Model f64One (113#32 -
          (if ((e2 + 113#32) - emin).toInt < bits.toInt then
            (if ((e2 + 113#32) - emin).msb then 0#32 else (e2 + 113#32) - emin) else bits)))))
      arr3 (pad68 := pad68) a z3
      e2_64 ((e2 + 113#32).zeroExtend 64) _ sign_64
      (((e2 + 113#32) - emin).zeroExtend 64) _ z3_64 bits_64 a_64
      hBound hLen haLt hz3Lt hValid he2Lo he2Hi he2
      (by rw [bv32_trunc_zext64]) (by rw [bv32_trunc_zext64]) rfl hsign
      (by rw [bv32_trunc_zext64]) (by rw [bv32_trunc_zext64]) hz3 hbits ha
      hbpLe (by omega) (by omega) (by omega))
    unfold roundWorkStack; sep_perm
  · -- ¬ bits' < 113 → b263
    simp only [hBpLt, decide_false, Bool.not_false, ↓reduceIte]
    prog_steps_block
    dsimp only [decfloatFromB261]
    simp only [hBpLt, ↓reduceIte]
    refine Entails.trans ?_ (wp_b264_tail onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
      ((e2 + 113#32) - emin)
      (if ((e2 + 113#32) - emin).toInt < bits.toInt then
        (if ((e2 + 113#32) - emin).msb then 0#32 else (e2 + 113#32) - emin) else bits)
      (decide (((e2 + 113#32) - emin).toInt < bits.toInt))
      _ f128Zero f128Zero
      (f128Add (f128Mul f128OneE9 y2) (f128OfUInt32 (ringGet arr3 ((a + 3) % 2048))))
      f128Zero arr3 (pad68 := pad68) a z3
      e2_64 ((e2 + 113#32).zeroExtend 64) _ sign_64
      (((e2 + 113#32) - emin).zeroExtend 64) _ z3_64 bits_64 a_64
      hBound hLen haLt hz3Lt hValid he2Lo he2Hi he2
      (by rw [bv32_trunc_zext64]) (by rw [bv32_trunc_zext64]) rfl hsign
      (by rw [bv32_trunc_zext64]) (by rw [bv32_trunc_zext64]) hz3 hbits ha
      hbpLe (by omega) (by have := f128Zero_exp_le; omega) (by have := f128Zero_exp_le; omega))
    unfold roundWorkStack; sep_perm

/-- Pure suffix of `decfloatRound` starting from `b259` (with `y1`, `arr2`, `z2` ready). -/
private def decfloatFromB259 (arr2 : List (BitVec 32)) (a z2 : Nat)
    (bits emin sign e2 : BitVec 32) (y1 : BitVec 128) : BitVec 128 × Option (BitVec 32) :=
  let i2 := (a + 2) % 2048
  let y2 := f128Add (f128Mul f128OneE9 y1) (f128OfUInt32 (ringGet arr2 i2))
  let i3 := (a + 3) % 2048
  let (arr3, z3) := if i3 = z2 then (ringSet arr2 z2 0#32, (z2 + 1) % 2048) else (arr2, z2)
  decfloatFromB261 arr3 a z3 bits emin sign e2 y2

private theorem wp_b259_limb2
    (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) {retPost : List Val → SepProp}
    (oldErrno bits emin sign e2 : BitVec 32)
    (s16 : BitVec 128) (arr2 : List (BitVec 32)) {pad68 : Option (BitVec 32)}
    (a z2 : Nat) (y1 : BitVec 128)
    (e2_64 sign_64 i2_64 z2_64 bits_64 a_64 : BitVec 64)
    (hBound : (ab 0).toNat + 8272 ≤ 2 ^ 64) (hLen : arr2.length = 2048)
    (hSafe : Pad2047Safe arr2 a z2) (hPad68 : z2 = 2047 → pad68 = none)
    (hValid : HexfloatArgsValid bits emin sign)
    (he2Lo : -200000 ≤ e2.toInt) (he2Hi : e2.toInt ≤ 200000)
    (he2 : e2_64.truncate 32 = e2) (hsign : sign_64.truncate 32 = sign)
    (hi2 : i2_64.truncate 32 = BitVec.ofNat 32 ((a + 2) % 2048))
    (hz2 : z2_64.truncate 32 = BitVec.ofNat 32 z2)
    (hbits : bits_64.truncate 32 = bits) (ha : a_64.truncate 32 = BitVec.ofNat 32 a)
    (hy1 : (f128Exp y1).toNat ≤ 16453) :
    (roundWorkStack (ab 0) bits emin s16 f128OneE9 f128Zero arr2 pad68 ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno) ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost
      259 [Val.int .w64 e2_64, Val.int .w64 (ab 0 + 72#64), Val.int .w64 sign_64,
           Val.int .w64 i2_64, Val.int .w64 z2_64, Val.int .w64 bits_64,
           Val.int .w64 a_64, Val.v128 y1]
      (roundResPost tp oldErrno (decfloatFromB259 arr2 a z2 bits emin sign e2 y1)) := by
  have haLt : a < 2048 := hSafe.1
  have hz2Lt : z2 < 2048 := hSafe.2.1
  have hi3Lt : (a + 3) % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hI3Eq : ((a_64.truncate 32) + 3#32) &&& 0x7ff#32 = BitVec.ofNat 32 ((a + 3) % 2048) := by
    rw [ha, bv32_add_ofNat, bv32_and_7ff_eq]
  have hI4Eq : ((a_64.truncate 32) + 4#32) &&& 0x7ff#32 = BitVec.ofNat 32 ((a + 4) % 2048) := by
    rw [ha, bv32_add_ofNat, bv32_and_7ff_eq]
  unfold roundWorkStack
  prog_steps_block
  fs_v128_call (fsCalls_multf3 symAddr fPtr bufPtr tp bs) => p2V hp2Rel
  have hp2Dom : FsMulDomain f128OneE9 y1 := Or.inl f128OneE9_lo64
  have hp2Exp : (f128Exp (f128Mul f128OneE9 y1)).toNat ≤ 16486 :=
    Nat.le_trans (f128Exp_f128Mul_le f128OneE9_exp_le hy1 (by omega) (by omega) (by decide)) (by decide)
  have hp2Eq : p2V = f128Mul f128OneE9 y1 :=
    f128ResultEq_eq_of_not_nan (hp2Rel hp2Dom)
      (f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega)))
  subst hp2Eq
  prog_steps_block
  have hFocus := ptsToWords32_ring_focus_ro (base := ab 0 + 72#64) (arr := arr2) hLen (a + 2) rfl
  ipm enter
  ipm have [_hElem, _hWand] by hFocus
  ipm exit
  try refine Entails.trans (sepConj_mono (pers_elim _) (Entails.refl _)) ?_
  rw [hi2, ring_idx_addr (ab 0) (a + 2)]
  prog_steps_block
  refine Entails.trans (Entails.trans (by sep_perm)
    (sepConj_mono (ring_unfocus_ro (ab 0 + 72#64) ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * ((a + 2) % 2048))) arr2 (a + 2))
      (Entails.refl _))) ?_
  fs_v128_call (fsCalls_floatunsitf symAddr fPtr bufPtr tp bs) => x2V hx2V
  subst hx2V
  rw [bv32_trunc_zext64]
  have hRing2 : ringGet arr2 (a + 2) = ringGet arr2 ((a + 2) % 2048) := by simp [ringGet]
  rw [hRing2]
  prog_steps_block
  simp only [BitVec.or_self]
  fs_v128_call (fsCalls_addtf3 symAddr fPtr bufPtr tp bs) => y2V hy2Rel
  have hx2Exp : (f128Exp (f128OfUInt32 (ringGet arr2 ((a + 2) % 2048)))).toNat ≤ 16414 :=
    f128Exp_ofUInt32_le _
  have hy2Exp : (f128Exp (f128Add (f128Mul f128OneE9 y1) (f128OfUInt32 (ringGet arr2 ((a + 2) % 2048))))).toNat ≤ 16489 :=
    f128Exp_f128Add_le hp2Exp (by omega) (by omega) (by omega)
  have hy2Eq : y2V = f128Add (f128Mul f128OneE9 y1) (f128OfUInt32 (ringGet arr2 ((a + 2) % 2048))) :=
    f128ResultEq_eq_of_not_nan hy2Rel
      (f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega)))
  subst hy2Eq
  prog_steps_block
  simp only [BitVec.or_self]
  rw [hI3Eq, hz2, bv32_ne_ofNat_lt2048 hi3Lt hz2Lt]
  by_cases hi3 : (a + 3) % 2048 = z2
  · -- i3 = z2 → b260 (zero-pad at z2) → b261
    simp only [hi3, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hNextEq : (a + 4) % 2048 = (z2 + 1) % 2048 := by omega
    have hPad := pad2047Safe_step hSafe hLen (by omega) (by omega) hi3
    prog_enter; repeat prog_pure
    rw [hI4Eq, hNextEq]
    by_cases hz2047 : z2 = 2047
    · -- z2 = 2047: store 0 into ab 0 + 68 scratch slot, ringSet arr2 2047 0 = arr2
      subst hz2047
      have hp68 : pad68 = none := hPad68 rfl
      subst hp68
      dsimp only [pad68Res]
      rw [ring_pad_addr_2047 (ab 0)]
      prog_steps_block
      have hNoop : ringSet arr2 2047 0#32 = arr2 := hPad.2 rfl
      dsimp only [decfloatFromB259]
      simp only [hi3, ↓reduceIte, hNoop]
      refine Entails.trans ?_ (wp_b261_denorm_bias onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
        (f128Mul f128OneE9 y1) arr2 (pad68 := some 0#32) a ((2047 + 1) % 2048) _
        e2_64 ((BitVec.ofNat 32 2047).zeroExtend 64) sign_64
        ((BitVec.ofNat 32 ((2047 + 1) % 2048)).zeroExtend 64) bits_64 a_64
        hBound hLen haLt (Nat.mod_lt _ (by omega)) hValid he2Lo he2Hi he2
        (by rw [bv32_trunc_zext64, hi3]) hsign (by rw [bv32_trunc_zext64]) hbits ha (by omega))
      unfold roundWorkStack pad68Res; ipm enter; ipm frame!
    · -- z2 < 2047: store 0 into arr2[z2]
      have hzLt : z2 < 2047 := by omega
      rw [ring_pad_addr_lt2047 hzLt (ab 0)]
      have hFocusW := ptsToWords32_ring_focus_rw (base := ab 0 + 72#64) (arr := arr2) hLen z2 rfl
      ipm enter
      ipm have [_hElemW, _hWandW] by hFocusW
      ipm exit
      try refine Entails.trans (sepConj_mono (pers_elim _) (Entails.refl _)) ?_
      prog_steps_block
      refine Entails.trans (Entails.trans (by sep_perm)
        (sepConj_mono (ring_unfocus_rw (ab 0 + 72#64) ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * (z2 % 2048))) arr2 z2 0#32)
          (Entails.refl _))) ?_
      dsimp only [decfloatFromB259]
      simp only [hi3, ↓reduceIte]
      refine Entails.trans ?_ (wp_b261_denorm_bias onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
        (f128Mul f128OneE9 y1) (ringSet arr2 z2 0#32) (pad68 := pad68) a ((z2 + 1) % 2048) _
        e2_64 ((BitVec.ofNat 32 z2).zeroExtend 64) sign_64
        ((BitVec.ofNat 32 ((z2 + 1) % 2048)).zeroExtend 64) bits_64 a_64
        hBound (by rw [ringSet_length, hLen]) haLt (Nat.mod_lt _ (by omega)) hValid he2Lo he2Hi he2
        (by rw [bv32_trunc_zext64, hi3]) hsign (by rw [bv32_trunc_zext64]) hbits ha (by omega))
      unfold roundWorkStack; sep_perm
  · -- i3 ≠ z2 → b261 directly
    simp only [hi3, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    dsimp only [decfloatFromB259]
    simp only [hi3, ↓reduceIte]
    refine Entails.trans ?_ (wp_b261_denorm_bias onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
      (f128Mul f128OneE9 y1) arr2 (pad68 := pad68) a z2 _
      e2_64 ((BitVec.ofNat 32 ((a + 3) % 2048)).zeroExtend 64) sign_64 z2_64 bits_64 a_64
      hBound hLen haLt hz2Lt hValid he2Lo he2Hi he2
      (by rw [bv32_trunc_zext64]) hsign hz2 hbits ha (by omega))
    unfold roundWorkStack; sep_perm

/-- Pure suffix of `decfloatRound` starting from `b257` (with `y0`, `arr1`, `z1` ready). -/
private def decfloatFromB257 (arr1 : List (BitVec 32)) (a z1 : Nat)
    (bits emin sign e2 : BitVec 32) (y0 : BitVec 128) : BitVec 128 × Option (BitVec 32) :=
  let i1 := (a + 1) % 2048
  let y1 := f128Add (f128Mul f128OneE9 y0) (f128OfUInt32 (ringGet arr1 i1))
  let i2 := (a + 2) % 2048
  let (arr2, z2) := if i2 = z1 then (ringSet arr1 z1 0#32, (z1 + 1) % 2048) else (arr1, z1)
  decfloatFromB259 arr2 a z2 bits emin sign e2 y1

private theorem wp_b257_limb1
    (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) {retPost : List Val → SepProp}
    (oldErrno bits emin sign e2 : BitVec 32)
    (s16 : BitVec 128) (arr1 : List (BitVec 32)) {pad68 : Option (BitVec 32)}
    (a z1 : Nat) (y0 : BitVec 128)
    (e2_64 sign_64 i1_64 z1_64 bits_64 a_64 : BitVec 64)
    (hBound : (ab 0).toNat + 8272 ≤ 2 ^ 64) (hLen : arr1.length = 2048)
    (hSafe : Pad2047Safe arr1 a z1) (hPad68 : 2046 ≤ z1 → pad68 = none)
    (hValid : HexfloatArgsValid bits emin sign)
    (he2Lo : -200000 ≤ e2.toInt) (he2Hi : e2.toInt ≤ 200000)
    (he2 : e2_64.truncate 32 = e2) (hsign : sign_64.truncate 32 = sign)
    (hi1 : i1_64.truncate 32 = BitVec.ofNat 32 ((a + 1) % 2048))
    (hz1 : z1_64.truncate 32 = BitVec.ofNat 32 z1)
    (hbits : bits_64.truncate 32 = bits) (ha : a_64.truncate 32 = BitVec.ofNat 32 a)
    (hy0 : (f128Exp y0).toNat ≤ 16417) :
    (roundWorkStack (ab 0) bits emin s16 f128OneE9 f128Zero arr1 pad68 ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno) ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost
      257 [Val.int .w64 e2_64, Val.int .w64 sign_64, Val.int .w64 i1_64,
           Val.int .w64 z1_64, Val.int .w64 bits_64, Val.int .w64 a_64, Val.v128 y0]
      (roundResPost tp oldErrno (decfloatFromB257 arr1 a z1 bits emin sign e2 y0)) := by
  have hz1Lt : z1 < 2048 := hSafe.2.1
  have hi2Lt : (a + 2) % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hI2Eq : ((a_64.truncate 32) + 2#32) &&& 0x7ff#32 = BitVec.ofNat 32 ((a + 2) % 2048) := by
    rw [ha, bv32_add_ofNat, bv32_and_7ff_eq]
  have hI3Eq : ((a_64.truncate 32) + 3#32) &&& 0x7ff#32 = BitVec.ofNat 32 ((a + 3) % 2048) := by
    rw [ha, bv32_add_ofNat, bv32_and_7ff_eq]
  unfold roundWorkStack
  prog_steps_block
  fs_v128_call (fsCalls_multf3 symAddr fPtr bufPtr tp bs) => p1V hp1Rel
  have hp1Dom : FsMulDomain f128OneE9 y0 := Or.inl f128OneE9_lo64
  have hp1Exp : (f128Exp (f128Mul f128OneE9 y0)).toNat ≤ 16450 :=
    Nat.le_trans (f128Exp_f128Mul_le f128OneE9_exp_le hy0 (by omega) (by omega) (by decide)) (by decide)
  have hp1Eq : p1V = f128Mul f128OneE9 y0 :=
    f128ResultEq_eq_of_not_nan (hp1Rel hp1Dom)
      (f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega)))
  subst hp1Eq
  prog_steps_block
  have hFocus := ptsToWords32_ring_focus_ro (base := ab 0 + 72#64) (arr := arr1) hLen (a + 1) rfl
  ipm enter
  ipm have [_hElem, _hWand] by hFocus
  ipm exit
  try refine Entails.trans (sepConj_mono (pers_elim _) (Entails.refl _)) ?_
  rw [hi1, ring_idx_addr (ab 0) (a + 1)]
  prog_steps_block
  refine Entails.trans (Entails.trans (by sep_perm)
    (sepConj_mono (ring_unfocus_ro (ab 0 + 72#64) ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * ((a + 1) % 2048))) arr1 (a + 1))
      (Entails.refl _))) ?_
  fs_v128_call (fsCalls_floatunsitf symAddr fPtr bufPtr tp bs) => x1V hx1V
  subst hx1V
  rw [bv32_trunc_zext64]
  have hRing1 : ringGet arr1 (a + 1) = ringGet arr1 ((a + 1) % 2048) := by simp [ringGet]
  rw [hRing1]
  prog_steps_block
  simp only [BitVec.or_self]
  fs_v128_call (fsCalls_addtf3 symAddr fPtr bufPtr tp bs) => y1V hy1Rel
  have hx1Exp : (f128Exp (f128OfUInt32 (ringGet arr1 ((a + 1) % 2048)))).toNat ≤ 16414 :=
    f128Exp_ofUInt32_le _
  have hy1Exp : (f128Exp (f128Add (f128Mul f128OneE9 y0) (f128OfUInt32 (ringGet arr1 ((a + 1) % 2048))))).toNat ≤ 16453 :=
    f128Exp_f128Add_le hp1Exp (by omega) (by omega) (by omega)
  have hy1Eq : y1V = f128Add (f128Mul f128OneE9 y0) (f128OfUInt32 (ringGet arr1 ((a + 1) % 2048))) :=
    f128ResultEq_eq_of_not_nan hy1Rel
      (f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega)))
  subst hy1Eq
  prog_steps_block
  simp only [BitVec.or_self]
  rw [hI2Eq, hz1, bv32_ne_ofNat_lt2048 hi2Lt hz1Lt]
  by_cases hi2 : (a + 2) % 2048 = z1
  · -- i2 = z1 → b258 (zero-pad at z1) → b259
    simp only [hi2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hNextEq : (a + 3) % 2048 = (z1 + 1) % 2048 := by omega
    have hPad := pad2047Safe_step hSafe hLen (by omega) (by omega) hi2
    prog_enter; repeat prog_pure
    rw [hI3Eq, hNextEq]
    by_cases hz2047 : z1 = 2047
    · subst hz2047
      have hp68 : pad68 = none := hPad68 (by omega)
      subst hp68
      dsimp only [pad68Res]
      rw [ring_pad_addr_2047 (ab 0)]
      prog_steps_block
      have hNoop : ringSet arr1 2047 0#32 = arr1 := hPad.2 rfl
      have hSafeNext : Pad2047Safe arr1 a ((2047 + 1) % 2048) := hNoop ▸ hPad.1
      dsimp only [decfloatFromB257]
      simp only [hi2, ↓reduceIte, hNoop]
      refine Entails.trans ?_ (wp_b259_limb2 onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
        (f128Mul f128OneE9 y0) arr1 (pad68 := some 0#32) a ((2047 + 1) % 2048) _
        e2_64 sign_64 ((BitVec.ofNat 32 2047).zeroExtend 64)
        ((BitVec.ofNat 32 ((2047 + 1) % 2048)).zeroExtend 64) bits_64 a_64
        hBound hLen hSafeNext (fun h => by omega) hValid he2Lo he2Hi he2 hsign
        (by rw [bv32_trunc_zext64, hi2]) (by rw [bv32_trunc_zext64]) hbits ha (by omega))
      unfold roundWorkStack pad68Res; ipm enter; ipm frame!
    · have hzLt : z1 < 2047 := by omega
      rw [ring_pad_addr_lt2047 hzLt (ab 0)]
      have hFocusW := ptsToWords32_ring_focus_rw (base := ab 0 + 72#64) (arr := arr1) hLen z1 rfl
      ipm enter
      ipm have [_hElemW, _hWandW] by hFocusW
      ipm exit
      try refine Entails.trans (sepConj_mono (pers_elim _) (Entails.refl _)) ?_
      prog_steps_block
      refine Entails.trans (Entails.trans (by sep_perm)
        (sepConj_mono (ring_unfocus_rw (ab 0 + 72#64) ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * (z1 % 2048))) arr1 z1 0#32)
          (Entails.refl _))) ?_
      dsimp only [decfloatFromB257]
      simp only [hi2, ↓reduceIte]
      have hPad68Next : (z1 + 1) % 2048 = 2047 → pad68 = none := fun hEq => hPad68 (by omega)
      refine Entails.trans ?_ (wp_b259_limb2 onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
        (f128Mul f128OneE9 y0) (ringSet arr1 z1 0#32) (pad68 := pad68) a ((z1 + 1) % 2048) _
        e2_64 sign_64 ((BitVec.ofNat 32 z1).zeroExtend 64)
        ((BitVec.ofNat 32 ((z1 + 1) % 2048)).zeroExtend 64) bits_64 a_64
        hBound (by rw [ringSet_length, hLen]) hPad.1 hPad68Next hValid he2Lo he2Hi he2 hsign
        (by rw [bv32_trunc_zext64, hi2]) (by rw [bv32_trunc_zext64]) hbits ha (by omega))
      unfold roundWorkStack; sep_perm
  · -- i2 ≠ z1 → b259 directly
    simp only [hi2, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    dsimp only [decfloatFromB257]
    simp only [hi2, ↓reduceIte]
    refine Entails.trans ?_ (wp_b259_limb2 onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2
      (f128Mul f128OneE9 y0) arr1 (pad68 := pad68) a z1 _
      e2_64 sign_64 ((BitVec.ofNat 32 ((a + 2) % 2048)).zeroExtend 64) z1_64 bits_64 a_64
      hBound hLen hSafe (fun h => hPad68 (by omega)) hValid he2Lo he2Hi he2 hsign
      (by rw [bv32_trunc_zext64]) hz1 hbits ha (by omega))
    unfold roundWorkStack; sep_perm

private theorem roundResPost_eq_decfloatRoundPost
    (tp : BitVec 64) (oldErrno : BitVec 32)
    (arr : List (BitVec 32)) (a z : Nat) (bits emin sign e2 : BitVec 32) :
    roundResPost tp oldErrno (decfloatRound muslF128Ops arr a z bits emin sign e2) =
      fun rets => |==> decfloatRoundPost tp oldErrno arr a z bits emin sign e2 rets := by
  funext rets
  match rets with
  | [Val.v128 _] | [] | [.int _ _] | [.bool _] | _ :: _ :: _ => rfl

private theorem decfloatRound_eq_fromB257 {arr : List (BitVec 32)} {a z : Nat}
    (hInv : Ring2047Inv arr a z) (bits emin sign e2 : BitVec 32) :
    decfloatRound muslF128Ops arr a z bits emin sign e2 =
      let y0 := f128Add (f128Mul f128OneE9 f128Zero) (f128OfUInt32 (ringGet arr a))
      let (arr1, z1) := if (a + 1) % 2048 = z then (ringSet arr z 0#32, (z + 1) % 2048) else (arr, z)
      decfloatFromB257 arr1 a z1 bits emin sign e2 y0 := by
  rcases hInv with ⟨ha, hz, hne, _⟩
  have haMod : a % 2048 = a := Nat.mod_eq_of_lt ha
  have hzMod : z % 2048 = z := Nat.mod_eq_of_lt hz
  unfold decfloatRound decfloatFromB257 decfloatFromB259 decfloatFromB261 decfloatFinalizePure
  dsimp only [muslF128Ops]
  simp only [haMod, hzMod, hne, ↓reduceIte]
  by_cases hc : ((e2 + 113#32) - emin).toInt < bits.toInt
  · simp only [hc, ↓reduceIte, decide_true]
  · simp only [hc, ↓reduceIte, decide_false]

end AssembleAndTop

/-! ## 6. Exported Phase 3 Theorem (`bAssemble4 = 254` → `bScalbnlTail = 290`) -/

public section

/-- Phase 3 (`DecfloatRound`) machine-code proof for musl `__floatscan`:
    from the Phase 2 → Phase 3 handoff block `bAssemble4 = 254` through the tail call
    to `scalbnl` at `bScalbnlTail = 290`, reclaims the `8272`-byte local stack frame and
    produces the exact `decfloatRoundPost` matching `decfloatRound muslF128Ops`. -/
theorem wp_decfloatRound_bAssemble4
    (onExit : ProcessOutcome → Prop) (symAddr : SymId → BitVec 64)
    (fPtr bufPtr tp : BitVec 64) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) {retPost : List Val → SepProp}
    (oldErrno : BitVec 32)
    (arrR : List (BitVec 32)) (aR zR : Nat) (bits emin sign e2R : BitVec 32)
    (e2_64 xa_64 z_64 bits_64 a_64 : BitVec 64)
    (hPre : DecfloatPhase3Pre arrR aR zR bits emin sign e2R)
    (he2 : e2_64.truncate 32 = e2R)
    (hxa : xa_64.truncate 32 = ringGet arrR aR)
    (hz : z_64.truncate 32 = BitVec.ofNat 32 zR)
    (hbits : bits_64.truncate 32 = bits)
    (ha : a_64.truncate 32 = BitVec.ofNat 32 aR) :
    (decfloatHandoffStack (ab 0) bits emin sign arrR ∗
     floatscanRodataMem symAddr ∗
     tpidrOwn .discarded tp ∗
     ptsToU32 (tp - 0xa4#64) .full oldErrno ∗
     ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝) ⊢
    FloatscanWpBlk onExit symAddr fPtr bufPtr tp bs ab retPost
      bAssemble4 [Val.int .w64 e2_64, Val.int .w64 xa_64, Val.int .w64 z_64,
                  Val.int .w64 bits_64, Val.int .w64 a_64]
      (fun rets => |==> decfloatRoundPost tp oldErrno arrR aR zR bits emin sign e2R rets) := by
  refine Entails.trans (by sep_perm :
    (_ ∗ _ ∗ _ ∗ _ ∗ ⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝) ⊢
    (⌜(ab 0).toNat + 8272 ≤ 2 ^ 64⌝ ∗ (decfloatHandoffStack (ab 0) bits emin sign arrR ∗
      floatscanRodataMem symAddr ∗ tpidrOwn .discarded tp ∗
      ptsToU32 (tp - 0xa4#64) .full oldErrno))) ?_
  refine pure_sepConj_elim_left fun hBound => ?_
  rw [← roundResPost_eq_decfloatRoundPost]
  rcases hPre with ⟨hLen, hInv, _, hValid, he2Lo, he2Hi⟩
  have hSafe : Pad2047Safe arrR aR zR := pad2047Safe_of_ring2047Inv hInv
  have hzLt : zR < 2048 := hInv.2.1
  have hi1Lt : (aR + 1) % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hI1Eq : ((a_64.truncate 32) + 1#32) &&& 0x7ff#32 = BitVec.ofNat 32 ((aR + 1) % 2048) := by
    rw [ha, bv32_add_ofNat, bv32_and_7ff_eq]
  have hI2Eq : ((a_64.truncate 32) + 2#32) &&& 0x7ff#32 = BitVec.ofNat 32 ((aR + 2) % 2048) := by
    rw [ha, bv32_add_ofNat, bv32_and_7ff_eq]
  rw [decfloatRound_eq_fromB257 hInv]
  unfold decfloatHandoffStack decfloatScaleStack decfloatRoundCarryStack bAssemble4
  -- b254: __floatsitf(0) = f128Zero → b255
  prog_steps_block
  fs_v128_call (fsCalls_floatsitf symAddr fPtr bufPtr tp bs) => z0V hz0V
  subst hz0V
  have hZ0Eq : BitVec.truncate 32 0#64 = 0#32 := rfl
  rw [hZ0Eq, f128OfInt32_zero_eq]
  prog_steps_block
  simp only [BitVec.or_self]
  -- b255: load sign from +32, pull f128OneE9 from sym 14, merge +32/+36 into uninit 16, store f128OneE9
  fs_rodata_pull (floatscanRodataMem_oneE9 symAddr)
  refine Entails.trans (Entails.trans (by sep_perm)
    (ProofLib.Arm64.V5.bupd_sep_pair (merge32_to_uninit16 (ab 0) sign) (bupd_intro _)))
    (Entails.trans (bupd_mono ?_) wpOps_store_absorb_bupd)
  prog_steps_block
  fs_v128_call (fsCalls_multf3 symAddr fPtr bufPtr tp bs) => p0V hp0Rel
  have hp0Dom : FsMulDomain f128OneE9 f128Zero := Or.inl f128OneE9_lo64
  have hp0Exp : (f128Exp (f128Mul f128OneE9 f128Zero)).toNat ≤ 16414 := by decide +kernel
  have hp0Eq : p0V = f128Mul f128OneE9 f128Zero :=
    f128ResultEq_eq_of_not_nan (hp0Rel hp0Dom)
      (f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega)))
  subst hp0Eq
  prog_steps_block
  fs_v128_call (fsCalls_floatunsitf symAddr fPtr bufPtr tp bs) => xaV hxaV
  subst hxaV
  rw [bv32_trunc_zext64, hxa]
  prog_steps_block
  simp only [BitVec.or_self]
  have hDecP0 :
      Val.decodeLE MemW.w128
        (List.take MemW.w128.bytes (List.drop 0 (Val.encodeLE MemW.w128 (Val.v128 (f128Mul f128OneE9 f128Zero))))) =
      Val.v128 (f128Mul f128OneE9 f128Zero) := by decide +kernel
  rw [hDecP0]
  fs_v128_call (fsCalls_addtf3 symAddr fPtr bufPtr tp bs) => y0V hy0Rel
  have hxaExp : (f128Exp (f128OfUInt32 (ringGet arrR aR))).toNat ≤ 16414 := f128Exp_ofUInt32_le _
  have hy0Exp : (f128Exp (f128Add (f128Mul f128OneE9 f128Zero) (f128OfUInt32 (ringGet arrR aR)))).toNat ≤ 16417 :=
    f128Exp_f128Add_le hp0Exp hxaExp (by omega) (by omega)
  have hy0Eq : y0V = f128Add (f128Mul f128OneE9 f128Zero) (f128OfUInt32 (ringGet arrR aR)) :=
    f128ResultEq_eq_of_not_nan hy0Rel
      (f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt (by omega)))
  subst hy0Eq
  prog_steps_block
  simp only [BitVec.or_self]
  rw [hI1Eq, hz, bv32_ne_ofNat_lt2048 hi1Lt hzLt]
  by_cases hi1 : (aR + 1) % 2048 = zR
  · -- i1 = zR → b256 (zero-pad at zR) → b257
    simp only [hi1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hNextEq : (aR + 2) % 2048 = (zR + 1) % 2048 := by omega
    have hPad := pad2047Safe_step hSafe hLen (by omega) (by omega) hi1
    prog_enter; repeat prog_pure
    rw [hI2Eq, hNextEq]
    by_cases hz2047 : zR = 2047
    · subst hz2047
      rw [ring_pad_addr_2047 (ab 0)]
      prog_steps_block
      have hNoop : ringSet arrR 2047 0#32 = arrR := hPad.2 rfl
      have hSafeNext : Pad2047Safe arrR aR ((2047 + 1) % 2048) := hNoop ▸ hPad.1
      simp only [hNoop]
      refine Entails.trans ?_ (wp_b257_limb1 onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2R
        (f128Mul f128OneE9 f128Zero) arrR (pad68 := some 0#32) aR ((2047 + 1) % 2048) _
        e2_64 (sign.zeroExtend 64) ((BitVec.ofNat 32 2047).zeroExtend 64)
        ((BitVec.ofNat 32 ((2047 + 1) % 2048)).zeroExtend 64) bits_64 a_64
        hBound hLen hSafeNext (fun h => by omega) hValid he2Lo he2Hi he2 (by rw [bv32_trunc_zext64])
        (by rw [bv32_trunc_zext64, hi1]) (by rw [bv32_trunc_zext64]) hbits ha hy0Exp)
      unfold roundWorkStack pad68Res; ipm enter; ipm frame!
    · have hzLt' : zR < 2047 := by omega
      rw [ring_pad_addr_lt2047 hzLt' (ab 0)]
      have hFocusW := ptsToWords32_ring_focus_rw (base := ab 0 + 72#64) (arr := arrR) hLen zR rfl
      ipm enter
      ipm have [_hElemW, _hWandW] by hFocusW
      ipm exit
      try refine Entails.trans (sepConj_mono (pers_elim _) (Entails.refl _)) ?_
      prog_steps_block
      refine Entails.trans (Entails.trans (by sep_perm)
        (sepConj_mono (ring_unfocus_rw (ab 0 + 72#64) ((ab 0 + 72#64) + BitVec.ofNat 64 (4 * (zR % 2048))) arrR zR 0#32)
          (Entails.refl _))) ?_
      refine Entails.trans ?_ (wp_b257_limb1 onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2R
        (f128Mul f128OneE9 f128Zero) (ringSet arrR zR 0#32) (pad68 := none) aR ((zR + 1) % 2048) _
        e2_64 (sign.zeroExtend 64) ((BitVec.ofNat 32 zR).zeroExtend 64)
        ((BitVec.ofNat 32 ((zR + 1) % 2048)).zeroExtend 64) bits_64 a_64
        hBound (by rw [ringSet_length, hLen]) hPad.1 (fun _ => rfl) hValid he2Lo he2Hi he2 (by rw [bv32_trunc_zext64])
        (by rw [bv32_trunc_zext64, hi1]) (by rw [bv32_trunc_zext64]) hbits ha hy0Exp)
      unfold roundWorkStack pad68Res; ipm enter; ipm frame!
  · -- i1 ≠ zR → b257 directly
    simp only [hi1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    refine Entails.trans ?_ (wp_b257_limb1 onExit symAddr fPtr bufPtr tp bs ab oldErrno bits emin sign e2R
      (f128Mul f128OneE9 f128Zero) arrR (pad68 := none) aR zR _
      e2_64 (sign.zeroExtend 64) ((BitVec.ofNat 32 ((aR + 1) % 2048)).zeroExtend 64) z_64 bits_64 a_64
      hBound hLen hSafe (fun _ => rfl) hValid he2Lo he2Hi he2 (by rw [bv32_trunc_zext64])
      (by rw [bv32_trunc_zext64]) hz hbits ha hy0Exp)
    unfold roundWorkStack pad68Res; ipm enter; ipm frame!

end

end VerifiedLibraries.Musl.Floatscan
