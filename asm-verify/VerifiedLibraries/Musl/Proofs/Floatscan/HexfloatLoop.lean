/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Floatscan.Defs
public import VerifiedLibraries.Musl.Proofs.Floatscan.RodataAtoms

import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics

/-!
# Pure Domain, Exponent-Bound, & Stream Helpers for `hexfloat` (`VerifiedLibraries.Musl.Proofs.Floatscan.HexfloatLoop`)

Pure IEEE-754 `binary128` finiteness/exponent-bound lemmas, `hexScale` (`2^(-4k)`) division and
`FsDivNoUnderflow`/`FsMulDomain` proofs, ASCII hex-digit classification/decoding equivalences,
buffer-cursor bounds for `decfloatSkipZeros`/`decfloatSkipFracZeros`/`hexfloatDigits`, and
`.rodata` `ptsTo` projections used by `VerifiedLibraries.Musl.Proofs.Floatscan.Hexfloat`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 AtomSep AtomSep.ObjLink
open VerifiedLibraries.Musl.Pure

public section

/-! ## 1. IEEE-754 `binary128` Exponent Bounds & Finiteness -/

theorem f128IsFinite_of_exp_lt {x : BitVec 128} (h : (f128Exp x).toNat < 0x7fff) :
    f128IsFinite x = true := by
  unfold f128IsFinite
  simp only [bne_iff_ne, ne_eq]
  intro heq
  have hto := congrArg BitVec.toNat heq
  have h32767 : (0x7fff#15 : BitVec 15).toNat = 32767 := rfl
  omega

theorem f128IsNaN_of_exp_lt {x : BitVec 128} (h : (f128Exp x).toNat < 0x7fff) :
    f128IsNaN x = false :=
  f128IsNaN_of_isFinite (f128IsFinite_of_exp_lt h)

theorem f128Exp_neg (x : BitVec 128) : f128Exp (f128Neg x) = f128Exp x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold f128Exp f128Neg
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_append]
  have hge : ¬ (112 + i < 64) := by omega
  simp only [hge, ↓reduceIte]
  have hhi : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := rfl
  rw [hhi, BitVec.getLsbD_shiftLeft]
  have hlt : 112 + i - 64 < 63 := by omega
  simp [hlt]

theorem f128Exp_abs (x : BitVec 128) : f128Exp (f128Abs x) = f128Exp x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold f128Exp f128Abs
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_and]
  have hmask : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128) =
      (0x7fffffffffffffff#64 ++ 0xffffffffffffffff#64) := rfl
  rw [hmask, BitVec.getLsbD_append]
  have hge : ¬ (112 + i < 64) := by omega
  simp only [hge, ↓reduceIte]
  have hhi : (0x7fffffffffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 63 - 1) := rfl
  rw [hhi, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  have hlt1 : 112 + i - 64 < 63 := by omega
  have hlt2 : 112 + i - 64 < 64 := by omega
  simp [hlt1, hlt2]

theorem f128Exp_copysign (x y : BitVec 128) : f128Exp (f128Copysign x y) = f128Exp x := by
  unfold f128Copysign
  have hEq : f128Exp (f128Abs x ||| (y &&& 0x80000000000000000000000000000000#128)) =
      f128Exp (f128Abs x) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold f128Exp
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_and]
    have hmask : (0x80000000000000000000000000000000#128 : BitVec 128) =
        (0x8000000000000000#64 ++ 0#64) := rfl
    rw [hmask, BitVec.getLsbD_append]
    have hge : ¬ (112 + i < 64) := by omega
    simp only [hge, ↓reduceIte]
    have hhi : (0x8000000000000000#64 : BitVec 64) = 1#64 <<< 63 := rfl
    rw [hhi, BitVec.getLsbD_shiftLeft]
    have hlt : 112 + i - 64 < 63 := by omega
    simp [hlt]
  rw [hEq, f128Exp_abs]

end -- public section

private theorem f128Exp_packNat (sign : Bool) (exp frac : Nat) (hexp : exp < 0x8000) :
    (f128Exp (BitVec.ofNat 128 (fpFormat128.packNat sign exp frac))).toNat = exp := by
  have hexpEq : f128Exp (BitVec.ofNat 128 (fpFormat128.packNat sign exp frac)) =
      BitVec.ofNat 15 exp := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold f128Exp AsmCore.FpFormat.packNat fpFormat128
    have hs : Nat.testBit (if sign then 1 <<< (15 + 112) else 0) (112 + i) = false := by
      cases sign
      · exact Nat.zero_testBit _
      · simp only [↓reduceIte]
        rw [Nat.testBit_shiftLeft]
        have hlt127 : ¬ (112 + i ≥ 15 + 112) := by omega
        simp [hlt127]
    have hm : Nat.testBit (frac % (1 <<< 112)) (112 + i) = false := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 112))
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have he : Nat.testBit ((exp % (1 <<< 15)) <<< 112) (112 + i) = Nat.testBit exp i := by
      rw [Nat.testBit_shiftLeft]
      have hge112 : 112 + i ≥ 112 := by omega
      have hsub112 : 112 + i - 112 = i := by omega
      rw [decide_eq_true hge112, Bool.true_and, hsub112, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (by omega)]
    have hlt128 : 112 + i < 128 := by omega
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and,
      BitVec.getLsbD_ofNat, decide_eq_true hlt128, Bool.true_and,
      BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
      Nat.testBit_or, Nat.testBit_or, hs, he, hm]
    simp
  rw [hexpEq, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem f128Exp_packZero (sign : Bool) :
    (f128Exp (BitVec.ofNat 128 (fpFormat128.packZero sign))).toNat = 0 :=
  f128Exp_packNat sign 0 0 (by decide)

private theorem unpackFp_of_raw_normal (fmt : AsmCore.FpFormat) (x : BitVec fmt.width)
    (s : Bool) (e m : Nat) (hraw : fmt.unpackRaw x.toNat = (s, e, m))
    (hneMax : (e == fmt.maxExp) = false) (hne0 : (e == 0) = false) :
    fmt.unpackFp x = .finite s ((1 <<< fmt.fracBits) ||| m)
      (Int.ofNat e - fmt.bias - Int.ofNat fmt.fracBits) := by
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite
  dsimp only
  rw [hraw]; dsimp only
  simp only [hneMax, hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem unpackFp_not_inf_nan_of_exp_ne_max (fmt : AsmCore.FpFormat) (x : BitVec fmt.width)
    (h : ((fmt.unpackRaw x.toNat).2.1 == fmt.maxExp) = false) :
    (∀ s, fmt.unpackFp x ≠ .inf s) ∧ (∀ sn, fmt.unpackFp x ≠ .nan sn) := by
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite
  dsimp only
  rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro s hEq; split at hEq <;> (try split at hEq) <;> cases hEq
  · intro sn hEq; split at hEq <;> (try split at hEq) <;> cases hEq

private theorem unpackFp_finite_of_exp_ne_max (fmt : AsmCore.FpFormat) (x : BitVec fmt.width)
    (h : ((fmt.unpackRaw x.toNat).2.1 == fmt.maxExp) = false)
    {s : Bool} {sig : Nat} {exp : Int} (hu : fmt.unpackFp x = .finite s sig exp) :
    ((fmt.unpackRaw x.toNat).2.1 = 0 ∧ sig = (fmt.unpackRaw x.toNat).2.2 ∧ exp = fmt.minExp2) ∨
    ((fmt.unpackRaw x.toNat).2.1 ≠ 0 ∧ sig = (1 <<< fmt.fracBits) ||| (fmt.unpackRaw x.toNat).2.2 ∧
      exp = Int.ofNat (fmt.unpackRaw x.toNat).2.1 - fmt.bias - Int.ofNat fmt.fracBits) := by
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite at hu
  dsimp only at hu
  rw [h] at hu; simp only [Bool.false_eq_true, ↓reduceIte] at hu
  by_cases h0 : (fmt.unpackRaw x.toNat).2.1 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte] at hu
    split at hu
    · cases hu
    · injection hu with _ hsig hexp
      exact Or.inl ⟨h0, hsig.symm, hexp.symm⟩
  · have hne0 : ((fmt.unpackRaw x.toNat).2.1 == 0) = false := beq_false_of_ne h0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hu
    injection hu with _ hsig hexp
    exact Or.inr ⟨h0, hsig.symm, hexp.symm⟩

private theorem f128_unpackRaw_exp (x : BitVec 128) :
    (fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width x)).2.1 = (f128Exp x).toNat := by
  change (fpFormat128.unpackRaw x.toNat).2.1 = (f128Exp x).toNat
  unfold AsmCore.FpFormat.unpackRaw f128Exp fpFormat128
  simp only [BitVec.extractLsb'_toNat]
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

private theorem f128_unpackFp_not_inf_nan {x : BitVec 128} (hx : (f128Exp x).toNat < 0x7fff) :
    (∀ s, fpFormat128.unpackFp x ≠ .inf s) ∧ (∀ sn, fpFormat128.unpackFp x ≠ .nan sn) := by
  refine unpackFp_not_inf_nan_of_exp_ne_max fpFormat128 x ?_
  rw [f128_unpackRaw_exp]
  exact beq_false_of_ne (by change (f128Exp x).toNat ≠ 32767; omega)

private theorem f128_fpProcessNaNs2_none {a b : BitVec 128}
    (ha : (f128Exp a).toNat < 0x7fff) (hb : (f128Exp b).toNat < 0x7fff) :
    fpProcessNaNs2 fpFormat128 a b = none := by
  unfold fpProcessNaNs2
  cases hua : fpFormat128.unpackFp a with
  | nan sn => exact False.elim ((f128_unpackFp_not_inf_nan ha).2 sn hua)
  | _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim ((f128_unpackFp_not_inf_nan hb).2 sn hub)
    | _ => rfl

private theorem unpackFp_finite_bounds {x : BitVec 128} {E : Nat}
    (hE : (f128Exp x).toNat ≤ E) (hElt : E < 0x7fff)
    {s : Bool} {sig : Nat} {exp : Int}
    (hu : fpFormat128.unpackFp x = .finite s sig exp) :
    sig < 2 ^ 113 ∧ exp ≤ (E : Int) - 16494 := by
  have hexpRaw := f128_unpackRaw_exp x
  have hfracRaw : (fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width x)).2.2 =
      (f128Mant x).toNat := by
    change (fpFormat128.unpackRaw x.toNat).2.2 = (f128Mant x).toNat
    unfold AsmCore.FpFormat.unpackRaw f128Mant fpFormat128
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  have hneMax : ((fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width x)).2.1 == fpFormat128.maxExp) = false := by
    rw [hexpRaw]; exact beq_false_of_ne (by change (f128Exp x).toNat ≠ 32767; omega)
  have hm : (f128Mant x).toNat < 2 ^ 112 := (f128Mant x).isLt
  have hmin : fpFormat128.minExp2 = -16494 := by decide
  have hbias : fpFormat128.bias = 16383 := by decide
  have hfrac : fpFormat128.fracBits = 112 := rfl
  rcases unpackFp_finite_of_exp_ne_max fpFormat128 x hneMax hu with ⟨_, hsig, hexp⟩ | ⟨_, hsig, hexp⟩
  · rw [hsig, hexp, hfracRaw, hmin]
    exact ⟨Nat.lt_trans hm (Nat.pow_lt_pow_right (by omega) (by omega)), by omega⟩
  · rw [hsig, hexp, hexpRaw, hfracRaw, hfrac, hbias]
    refine ⟨?_, ?_⟩
    · exact Nat.or_lt_two_pow
        (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega))
        (Nat.lt_trans hm (Nat.pow_lt_pow_right (by omega) (by omega)))
    · simp only [Int.ofNat_eq_natCast]; omega

private theorem f128Exp_fpRoundDyadicRN_le (sign : Bool) (sig : Nat) (exp2 : Int)
    (stickyIn : Bool) (B E : Nat)
    (hsig : sig < 2 ^ B) (hE2 : 2 ≤ E) (hElt : E < 0x7fff)
    (hBound : exp2 + (B : Int) + 16383 ≤ (E : Int)) :
    (f128Exp (BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sign sig exp2 stickyIn))).toNat ≤ E := by
  unfold fpRoundDyadicRN
  split
  · rw [f128Exp_packZero]; omega
  · dsimp only
    have hbits : (if (sig == 0) = true then 0 else Nat.log2 sig + 1) ≤ B := by
      split
      · omega
      · rename_i hne
        have hsig0 : sig ≠ 0 := by simpa using hne
        have hlt : Nat.log2 sig < B := (Nat.log2_lt hsig0).mpr hsig
        omega
    have hmin : fpFormat128.minExp2 = -16494 := by decide
    have hmax : fpFormat128.maxExp2 = 16271 := by decide
    have hfrac : fpFormat128.fracBits = 112 := rfl
    have hAux : ∀ (qFinal : Nat) (ulpExp2Final : Int),
        ulpExp2Final ≤ (E : Int) - 16495 →
        (f128Exp (BitVec.ofNat 128
          (if ulpExp2Final > fpFormat128.maxExp2 then fpFormat128.packInf sign
           else if qFinal < 1 <<< fpFormat128.fracBits then fpFormat128.packNat sign 0 qFinal
           else fpFormat128.packNat sign (ulpExp2Final - fpFormat128.minExp2 + 1).toNat
                  (qFinal - (1 <<< fpFormat128.fracBits))))).toNat ≤ E := by
      intro qFinal ulpExp2Final hfinalLe
      have hnotGt : ¬ (ulpExp2Final > fpFormat128.maxExp2) := by rw [hmax]; omega
      simp only [hnotGt, ↓reduceIte]
      split
      · rw [f128Exp_packNat sign 0 _ (by decide)]; omega
      · have hbLe : (ulpExp2Final - fpFormat128.minExp2 + 1).toNat ≤ E := by rw [hmin]; omega
        rw [f128Exp_packNat sign _ _ (by omega)]
        exact hbLe
    refine hAux _ _ ?_
    have hStep : ∀ (qRounded : Nat) (ulpExp2 : Int),
        ulpExp2 ≤ (E : Int) - 16496 →
        (if qRounded ≥ 1 <<< (fpFormat128.fracBits + 1) then (qRounded >>> 1, ulpExp2 + 1) else (qRounded, ulpExp2)).2 ≤
          (E : Int) - 16495 := by
      intro qRounded ulpExp2 hle
      by_cases hq : qRounded ≥ 1 <<< (fpFormat128.fracBits + 1) <;>
        simp only [hq, ↓reduceIte] <;> omega
    refine hStep _ _ ?_
    rw [hmin, hfrac]
    have hbits' := hbits
    generalize (if (sig == 0) = true then 0 else Nat.log2 sig + 1) = nb at hbits' ⊢
    simp only [Int.ofNat_eq_natCast]
    split <;> omega

private theorem f128Exp_fpAddFiniteDyadicRN_le (sA sB : Bool) (sigA sigB : Nat)
    (expA expB : Int) (E : Nat)
    (hSigA : sigA < 2 ^ 113) (hSigB : sigB < 2 ^ 113)
    (hExpA : expA ≤ (E : Int) - 16494) (hExpB : expB ≤ (E : Int) - 16494)
    (hE1 : 1 ≤ E) (hElt : E + 3 < 0x7fff) :
    (f128Exp (BitVec.ofNat 128
      (fpAddFiniteDyadicRN fpFormat128 sA sigA expA sB sigB expB))).toNat ≤ E + 3 := by
  unfold fpAddFiniteDyadicRN
  have hStep : ∀ (s1 s2 : Bool) (m1 m2 : Nat) (e1 e2 : Int),
      m1 < 2 ^ 113 → m2 < 2 ^ 113 → e1 ≤ (E : Int) - 16494 → e2 ≤ e1 →
      (f128Exp (BitVec.ofNat 128 (
        let diff : Nat := (e1 - e2).toNat
        let maxShift : Nat := 2 * fpFormat128.fracBits + 6
        let (m1Aligned, m2Aligned, expAligned, sticky) : Nat × Nat × Int × Bool :=
          if diff ≤ maxShift then (m1 <<< diff, m2, e2, false)
          else
            let rshift := diff - maxShift
            let m2Shifted := if rshift > 256 then 0 else m2 >>> rshift
            let st := if rshift > 256 then (m2 != 0) else (m2 &&& ((1 <<< rshift) - 1)) != 0
            (m1 <<< maxShift, m2Shifted, e1 - Int.ofNat maxShift, st)
        if s1 == s2 then fpRoundDyadicRN fpFormat128 s1 (m1Aligned + m2Aligned) expAligned sticky
        else if !sticky then
          if m1Aligned == m2Aligned then fpFormat128.packZero false
          else if m1Aligned > m2Aligned then
            fpRoundDyadicRN fpFormat128 s1 (m1Aligned - m2Aligned) expAligned false
          else fpRoundDyadicRN fpFormat128 s2 (m2Aligned - m1Aligned) expAligned false
        else fpRoundDyadicRN fpFormat128 s1 (m1Aligned - m2Aligned - 1) expAligned true
      ))).toNat ≤ E + 3 := by
    intro s1 s2 m1 m2 e1 e2 hm1 hm2 he1 he2
    dsimp only
    let diff := (e1 - e2).toNat
    let maxShift := 2 * fpFormat128.fracBits + 6
    have hPair : ∃ (k : Nat) (m1A m2A : Nat) (expA' : Int) (st : Bool),
        (if diff ≤ maxShift then (m1 <<< diff, m2, e2, false)
         else
           let rshift := diff - maxShift
           let m2Shifted := if rshift > 256 then 0 else m2 >>> rshift
           let st' := if rshift > 256 then (m2 != 0) else (m2 &&& ((1 <<< rshift) - 1)) != 0
           (m1 <<< maxShift, m2Shifted, e1 - Int.ofNat maxShift, st')) =
          (m1A, m2A, expA', st) ∧
        m1A + m2A < 2 ^ (114 + k) ∧
        expA' + ((114 + k : Nat) : Int) + 16383 ≤ ((E + 3 : Nat) : Int) := by
      by_cases hd : diff ≤ maxShift
      · refine ⟨diff, m1 <<< diff, m2, e2, false, by simp [hd], ?_, ?_⟩
        · rw [Nat.shiftLeft_eq]
          have h1 : m1 * 2 ^ diff < 2 ^ 113 * 2 ^ diff :=
            Nat.mul_lt_mul_of_pos_right hm1 (Nat.two_pow_pos _)
          have h2 : m2 < 2 ^ 113 * 2 ^ diff :=
            Nat.lt_of_lt_of_le hm2 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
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
          by simp [hd], ?_, ?_⟩
        · rw [Nat.shiftLeft_eq]
          have h1 : m1 * 2 ^ maxShift < 2 ^ 113 * 2 ^ maxShift :=
            Nat.mul_lt_mul_of_pos_right hm1 (Nat.two_pow_pos _)
          have hm2s : (if diff - maxShift > 256 then 0 else m2 >>> (diff - maxShift)) < 2 ^ 113 := by
            split
            · exact Nat.two_pow_pos 113
            · rw [Nat.shiftRight_eq_div_pow]
              exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm2
          have h2 : (if diff - maxShift > 256 then 0 else m2 >>> (diff - maxShift)) <
              2 ^ 113 * 2 ^ maxShift :=
            Nat.lt_of_lt_of_le hm2s (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
          have hpow : 2 ^ (114 + maxShift) = 2 ^ 113 * 2 ^ maxShift + 2 ^ 113 * 2 ^ maxShift := by
            rw [show 114 + maxShift = (113 + maxShift) + 1 by omega, Nat.pow_succ, Nat.pow_add]
            omega
          omega
        · simp only [Int.ofNat_eq_natCast]; omega
    rcases hPair with ⟨k, m1A, m2A, expA', st, hEq, hSum, hBnd⟩
    rw [hEq]
    dsimp only
    split
    · exact f128Exp_fpRoundDyadicRN_le s1 (m1A + m2A) expA' st (114 + k) (E + 3)
        hSum (by omega) hElt hBnd
    · split
      · split
        · rw [f128Exp_packZero]; omega
        · split
          · exact f128Exp_fpRoundDyadicRN_le s1 (m1A - m2A) expA' false (114 + k) (E + 3)
              (by omega) (by omega) hElt hBnd
          · exact f128Exp_fpRoundDyadicRN_le s2 (m2A - m1A) expA' false (114 + k) (E + 3)
              (by omega) (by omega) hElt hBnd
      · exact f128Exp_fpRoundDyadicRN_le s1 (m1A - m2A - 1) expA' true (114 + k) (E + 3)
          (by omega) (by omega) hElt hBnd
  by_cases hge : expA ≥ expB
  · simp only [hge, ↓reduceIte]
    exact hStep sA sB sigA sigB expA expB hSigA hSigB hExpA (by omega)
  · simp only [hge, ↓reduceIte]
    exact hStep sB sA sigB sigA expB expA hSigB hSigA hExpB (by omega)

public section

theorem f128Exp_f128Add_le {a b : BitVec 128} {E : Nat}
    (ha : (f128Exp a).toNat ≤ E) (hb : (f128Exp b).toNat ≤ E)
    (hE1 : 1 ≤ E) (hElt : E + 3 < 0x7fff) :
    (f128Exp (f128Add a b)).toNat ≤ E + 3 := by
  unfold f128Add fpAddRN
  rw [f128_fpProcessNaNs2_none (by omega) (by omega)]
  cases hua : fpFormat128.unpackFp a with
  | nan sn => exact False.elim ((f128_unpackFp_not_inf_nan (by omega)).2 sn hua)
  | inf s => exact False.elim ((f128_unpackFp_not_inf_nan (by omega)).1 s hua)
  | zero sA =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim ((f128_unpackFp_not_inf_nan (by omega)).2 sn hub)
    | inf s => exact False.elim ((f128_unpackFp_not_inf_nan (by omega)).1 s hub)
    | zero sB =>
      change (f128Exp (BitVec.ofNat 128 (fpFormat128.packZero (sA && sB)))).toNat ≤ E + 3
      rw [f128Exp_packZero]; omega
    | finite _ _ _ => exact Nat.le_trans hb (by omega)
  | finite sA sigA expA =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim ((f128_unpackFp_not_inf_nan (by omega)).2 sn hub)
    | inf s => exact False.elim ((f128_unpackFp_not_inf_nan (by omega)).1 s hub)
    | zero _ => exact Nat.le_trans ha (by omega)
    | finite sB sigB expB =>
      have hA := unpackFp_finite_bounds ha (by omega) hua
      have hB := unpackFp_finite_bounds hb (by omega) hub
      exact f128Exp_fpAddFiniteDyadicRN_le sA sB sigA sigB expA expB E
        hA.1 hB.1 hA.2 hB.2 hE1 hElt

theorem f128Exp_f128Sub_le {a b : BitVec 128} {E : Nat}
    (ha : (f128Exp a).toNat ≤ E) (hb : (f128Exp b).toNat ≤ E)
    (hE1 : 1 ≤ E) (hElt : E + 3 < 0x7fff) :
    (f128Exp (f128Sub a b)).toNat ≤ E + 3 := by
  have hnegEq : fpNegPure fpFormat128 b = f128Neg b := by
    unfold fpNegPure f128Neg fpFormat128; congr 1
  have hnb : (f128Exp (f128Neg b)).toNat ≤ E := by rw [f128Exp_neg]; exact hb
  unfold f128Sub fpSubRN
  rw [f128_fpProcessNaNs2_none (by omega) (by omega), hnegEq]
  exact f128Exp_f128Add_le ha hnb hE1 hElt

theorem f128Exp_f128Mul_le {a b : BitVec 128} {E1 E2 : Nat}
    (ha : (f128Exp a).toNat ≤ E1) (hb : (f128Exp b).toNat ≤ E2)
    (h1 : E1 < 0x7fff) (h2 : E2 < 0x7fff) (hSum : Nat.max 2 (E1 + E2 - 16379) < 0x7fff) :
    (f128Exp (f128Mul a b)).toNat ≤ Nat.max 2 (E1 + E2 - 16379) := by
  unfold f128Mul fpMulRN
  rw [f128_fpProcessNaNs2_none (by omega) (by omega)]
  dsimp only
  cases hua : fpFormat128.unpackFp a with
  | nan sn => exact False.elim ((f128_unpackFp_not_inf_nan (by omega)).2 sn hua)
  | inf s => exact False.elim ((f128_unpackFp_not_inf_nan (by omega)).1 s hua)
  | zero _ =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim ((f128_unpackFp_not_inf_nan (by omega)).2 sn hub)
    | inf s => exact False.elim ((f128_unpackFp_not_inf_nan (by omega)).1 s hub)
    | zero _ =>
      change (f128Exp (BitVec.ofNat 128 (fpFormat128.packZero _))).toNat ≤ _
      rw [f128Exp_packZero]; omega
    | finite _ _ _ =>
      change (f128Exp (BitVec.ofNat 128 (fpFormat128.packZero _))).toNat ≤ _
      rw [f128Exp_packZero]; omega
  | finite sA sigA expA =>
    cases hub : fpFormat128.unpackFp b with
    | nan sn => exact False.elim ((f128_unpackFp_not_inf_nan (by omega)).2 sn hub)
    | inf s => exact False.elim ((f128_unpackFp_not_inf_nan (by omega)).1 s hub)
    | zero _ =>
      change (f128Exp (BitVec.ofNat 128 (fpFormat128.packZero _))).toNat ≤ _
      rw [f128Exp_packZero]; omega
    | finite sB sigB expB =>
      have hA := unpackFp_finite_bounds ha h1 hua
      have hB := unpackFp_finite_bounds hb h2 hub
      have hProd : sigA * sigB < 2 ^ 226 := by
        calc sigA * sigB < 2 ^ 113 * 2 ^ 113 := Nat.mul_lt_mul'' hA.1 hB.1
          _ = 2 ^ 226 := (Nat.pow_add 2 113 113).symm
      have hE12 : 2 ≤ Nat.max 2 (E1 + E2 - 16379) := Nat.le_max_left _ _
      have hBnd : expA + expB + (226 : Int) + 16383 ≤ ((Nat.max 2 (E1 + E2 - 16379) : Nat) : Int) := by
        have h1' := hA.2; have h2' := hB.2
        have hM : E1 + E2 - 16379 ≤ Nat.max 2 (E1 + E2 - 16379) := Nat.le_max_right _ _
        omega
      exact f128Exp_fpRoundDyadicRN_le _ (sigA * sigB) (expA + expB) false 226
        (Nat.max 2 (E1 + E2 - 16379)) hProd hE12 hSum hBnd

theorem f128Exp_ofUInt32_le (u : BitVec 32) : (f128Exp (f128OfUInt32 u)).toNat ≤ 16414 := by
  unfold f128OfUInt32
  split
  · decide
  · rename_i hne
    have huNe : u ≠ 0#32 := by simpa using hne
    have huNe0 : u.toNat ≠ 0 := fun h0 => huNe (BitVec.eq_of_toNat_eq (by simpa using h0))
    have hlog : Nat.log2 u.toNat < 32 := (Nat.log2_lt huNe0).mpr u.isLt
    have hlt2 : u.toNat < 2 ^ (Nat.log2 u.toNat + 1) := Nat.lt_log2_self
    have h1 : u.toNat - 2 ^ Nat.log2 u.toNat < 2 ^ Nat.log2 u.toNat := by
      rw [Nat.pow_succ] at hlt2; omega
    have hrem : (u.toNat - 2 ^ Nat.log2 u.toNat) * 2 ^ (112 - Nat.log2 u.toNat) < 2 ^ 112 :=
      calc (u.toNat - 2 ^ Nat.log2 u.toNat) * 2 ^ (112 - Nat.log2 u.toNat)
          < 2 ^ Nat.log2 u.toNat * 2 ^ (112 - Nat.log2 u.toNat) :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        _ = 2 ^ 112 := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hlt128 : (16383 + Nat.log2 u.toNat) * 2 ^ 112 +
        (u.toNat - 2 ^ Nat.log2 u.toNat) * 2 ^ (112 - Nat.log2 u.toNat) < 2 ^ 128 := by
      have h16 : (16383 + Nat.log2 u.toNat + 1) * 2 ^ 112 ≤ 2 ^ 16 * 2 ^ 112 :=
        Nat.mul_le_mul_right _ (by omega)
      have hpow : 2 ^ 16 * 2 ^ 112 = 2 ^ 128 := (Nat.pow_add 2 16 112).symm
      rw [Nat.add_mul, Nat.one_mul] at h16
      omega
    unfold f128Exp
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128,
        Nat.shiftRight_eq_div_pow, Nat.mul_comm (16383 + Nat.log2 u.toNat),
        Nat.mul_add_div (Nat.two_pow_pos 112), Nat.div_eq_of_lt hrem, Nat.add_zero,
        Nat.mod_eq_of_lt (by omega)]
    omega

theorem f128Exp_ofInt32_le (s : BitVec 32) :
    (f128Exp (f128OfInt32 s)).toNat ≤ 16414 := by
  unfold f128OfInt32
  split
  · decide
  · split
    · have hEq : f128Exp (1#128 <<< 127 ||| f128OfUInt32 (-s)) = f128Exp (f128OfUInt32 (-s)) := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        unfold f128Exp
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft]
        have hlt : 112 + i < 127 := by omega
        simp [hlt]
      rw [hEq]
      exact f128Exp_ofUInt32_le (-s)
    · simpa using f128Exp_ofUInt32_le s

theorem f128Exp_ofInt32_sign {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    (f128Exp (f128OfInt32 sign)).toNat = 16383 := by
  have h1 : (f128Exp (f128OfUInt32 1#32)).toNat = 16383 := by decide
  have hOr : ∀ (x : BitVec 128), f128Exp (1#128 <<< 127 ||| x) = f128Exp x := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold f128Exp
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    have hlt : 112 + i < 127 := by omega
    simp [hlt]
  rcases hs with rfl | rfl
  · unfold f128OfInt32
    have hne : (1#32 == 0#32) = false := rfl
    have hmsb : (1#32 : BitVec 32).msb = false := rfl
    simp only [hne, hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.zero_or]
    exact h1
  · unfold f128OfInt32
    have hne : (-1#32 == 0#32) = false := rfl
    have hmsb : (-1#32 : BitVec 32).msb = true := rfl
    have hneg : -(-1#32 : BitVec 32) = 1#32 := rfl
    simp only [hne, hmsb, hneg, Bool.false_eq_true, ↓reduceIte, hOr]
    exact h1

private theorem f128Exp_f64ToF128_le {d : BitVec 64}
    (hd : (d.extractLsb' 52 11).toNat < 2047) :
    (f128Exp (f64ToF128 d)).toNat ≤ 17406 := by
  have hOrSign : ∀ (s : Bool) (v : BitVec 128),
      f128Exp ((if s then (1#128 <<< 127) else 0#128) ||| v) = f128Exp v := by
    intro s v
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold f128Exp
    cases s
    · simp [hi]
    · simp only [↓reduceIte, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      have hlt : 112 + i < 127 := by omega
      simp [hlt]
  have hPackExp : ∀ (e m : Nat), e < 0x7fff → m < 2 ^ 112 →
      (f128Exp (BitVec.ofNat 128 (e * 2 ^ 112 + m))).toNat = e := by
    intro e m he hm
    have hlt128 : e * 2 ^ 112 + m < 2 ^ 128 := by
      have h1 : (e + 1) * 2 ^ 112 ≤ 2 ^ 16 * 2 ^ 112 := Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 ^ 16 * 2 ^ 112 = 2 ^ 128 := (Nat.pow_add 2 16 112).symm
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    unfold f128Exp
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128,
        Nat.shiftRight_eq_div_pow, Nat.mul_comm e, Nat.mul_add_div (Nat.two_pow_pos 112),
        Nat.div_eq_of_lt hm, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  unfold f64ToF128
  dsimp only
  by_cases h0 : (d.extractLsb' 52 11).toNat = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    by_cases hm0 : (d.extractLsb' 0 52).toNat = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte]
      cases d.msb <;> decide
    · have hmne : ((d.extractLsb' 0 52).toNat == 0) = false := beq_false_of_ne hm0
      simp only [hmne, Bool.false_eq_true, ↓reduceIte]
      rw [hOrSign]
      have hmLt : (d.extractLsb' 0 52).toNat < 2 ^ 52 := (d.extractLsb' 0 52).isLt
      have hlog : Nat.log2 (d.extractLsb' 0 52).toNat < 52 := (Nat.log2_lt hm0).mpr hmLt
      have hlt2 := Nat.lt_log2_self (n := (d.extractLsb' 0 52).toNat)
      have hsub : (d.extractLsb' 0 52).toNat - 2 ^ Nat.log2 (d.extractLsb' 0 52).toNat <
          2 ^ Nat.log2 (d.extractLsb' 0 52).toNat := by rw [Nat.pow_succ] at hlt2; omega
      have hrem : ((d.extractLsb' 0 52).toNat - 2 ^ Nat.log2 (d.extractLsb' 0 52).toNat) *
          2 ^ (112 - Nat.log2 (d.extractLsb' 0 52).toNat) < 2 ^ 112 :=
        calc _ < 2 ^ Nat.log2 (d.extractLsb' 0 52).toNat *
                2 ^ (112 - Nat.log2 (d.extractLsb' 0 52).toNat) :=
              Nat.mul_lt_mul_of_pos_right hsub (Nat.two_pow_pos _)
          _ = 2 ^ 112 := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hPackExp _ _ (by omega) hrem]; omega
  · have hne0 : ((d.extractLsb' 52 11).toNat == 0) = false := beq_false_of_ne h0
    have hne2047 : ((d.extractLsb' 52 11).toNat == 2047) = false := beq_false_of_ne (by omega)
    simp only [hne0, hne2047, Bool.false_eq_true, ↓reduceIte]
    rw [hOrSign]
    have hmLt : (d.extractLsb' 0 52).toNat * 2 ^ 60 < 2 ^ 112 :=
      calc (d.extractLsb' 0 52).toNat * 2 ^ 60 < 2 ^ 52 * 2 ^ 60 :=
            Nat.mul_lt_mul_of_pos_right (d.extractLsb' 0 52).isLt (Nat.two_pow_pos _)
        _ = 2 ^ 112 := (Nat.pow_add 2 52 60).symm
    rw [hPackExp _ _ (by omega) hmLt]; omega

private theorem unpackFp64_finite_bounds {x : BitVec 64} {E : Nat}
    (hE : (x.extractLsb' 52 11).toNat ≤ E) (hElt : E < 2047)
    {s : Bool} {sig : Nat} {exp : Int}
    (hu : AsmCore.fpFormat64.unpackFp x = .finite s sig exp) :
    sig < 2 ^ 53 ∧ exp ≤ (E : Int) - 1074 := by
  have hraw : (AsmCore.fpFormat64.unpackRaw (@BitVec.toNat AsmCore.fpFormat64.width x)).2.1 =
      (x.extractLsb' 52 11).toNat := by
    change (AsmCore.fpFormat64.unpackRaw x.toNat).2.1 = (x.extractLsb' 52 11).toNat
    unfold AsmCore.FpFormat.unpackRaw AsmCore.fpFormat64
    simp only [BitVec.extractLsb'_toNat]
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  have hfracLt : (AsmCore.fpFormat64.unpackRaw (@BitVec.toNat AsmCore.fpFormat64.width x)).2.2 < 2 ^ 52 := by
    change (AsmCore.fpFormat64.unpackRaw x.toNat).2.2 < 2 ^ 52
    unfold AsmCore.FpFormat.unpackRaw AsmCore.fpFormat64
    dsimp only
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos 52)
  have hmax : AsmCore.fpFormat64.maxExp = 2047 := rfl
  have hbias : AsmCore.fpFormat64.bias = 1023 := by decide
  have hmin : AsmCore.fpFormat64.minExp2 = -1074 := by decide
  have hfb : AsmCore.fpFormat64.fracBits = 52 := rfl
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite at hu
  dsimp only at hu
  rw [hraw, hmax] at hu
  have hneMax : ((x.extractLsb' 52 11).toNat == 2047) = false := beq_false_of_ne (by omega)
  simp only [hneMax, Bool.false_eq_true, ↓reduceIte] at hu
  by_cases h0 : (x.extractLsb' 52 11).toNat = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte] at hu
    split at hu
    · cases hu
    · injection hu with _ hsig hexp
      rw [← hsig, ← hexp, hmin]
      exact ⟨Nat.lt_trans hfracLt (Nat.pow_lt_pow_right (by omega) (by omega)), by omega⟩
  · have hne0 : ((x.extractLsb' 52 11).toNat == 0) = false := beq_false_of_ne h0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hu
    injection hu with _ hsig hexp
    rw [← hsig, ← hexp, hbias, hfb]
    refine ⟨?_, ?_⟩
    · rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by omega) (by omega))
        (Nat.lt_trans hfracLt (Nat.pow_lt_pow_right (by omega) (by omega)))
    · simp only [Int.ofNat_eq_natCast]; omega

private theorem f64Exp_packNat (sign : Bool) (exp frac : Nat) (hexp : exp < 2048) :
    ((BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign exp frac)).extractLsb' 52 11).toNat = exp := by
  have hexpEq : (BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign exp frac)).extractLsb' 52 11 =
      BitVec.ofNat 11 exp := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold AsmCore.FpFormat.packNat AsmCore.fpFormat64
    have hs : Nat.testBit (if sign then 1 <<< (11 + 52) else 0) (52 + i) = false := by
      cases sign
      · exact Nat.zero_testBit _
      · simp only [↓reduceIte]; rw [Nat.testBit_shiftLeft]
        have hlt : ¬ (52 + i ≥ 11 + 52) := by omega
        simp [hlt]
    have hm : Nat.testBit (frac % (1 <<< 52)) (52 + i) = false := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos 52))
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have he : Nat.testBit ((exp % (1 <<< 11)) <<< 52) (52 + i) = Nat.testBit exp i := by
      rw [Nat.testBit_shiftLeft]
      have hge : 52 + i ≥ 52 := by omega
      have hsub : 52 + i - 52 = i := by omega
      rw [decide_eq_true hge, Bool.true_and, hsub, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (by omega)]
    have hlt64 : 52 + i < 64 := by omega
    rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and,
      BitVec.getLsbD_ofNat, decide_eq_true hlt64, Bool.true_and,
      BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and,
      Nat.testBit_or, Nat.testBit_or, hs, he, hm]
    simp
  rw [hexpEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem f64Exp_fpRoundDyadicRN_le (sign : Bool) (sig : Nat) (exp2 : Int)
    (stickyIn : Bool) (B E : Nat)
    (hsig : sig < 2 ^ B) (hE2 : 2 ≤ E) (hElt : E < 2047)
    (hBound : exp2 + (B : Int) + 1023 ≤ (E : Int)) :
    ((BitVec.ofNat 64 (fpRoundDyadicRN AsmCore.fpFormat64 sign sig exp2 stickyIn)).extractLsb' 52 11).toNat ≤ E := by
  unfold fpRoundDyadicRN
  split
  · unfold AsmCore.FpFormat.packZero; rw [f64Exp_packNat sign 0 0 (by decide)]; omega
  · dsimp only
    have hbits : (if (sig == 0) = true then 0 else Nat.log2 sig + 1) ≤ B := by
      split
      · omega
      · rename_i hne
        have hsig0 : sig ≠ 0 := by simpa using hne
        have hlt : Nat.log2 sig < B := (Nat.log2_lt hsig0).mpr hsig
        omega
    have hmin : AsmCore.fpFormat64.minExp2 = -1074 := by decide
    have hmax : AsmCore.fpFormat64.maxExp2 = 971 := by decide
    have hfrac : AsmCore.fpFormat64.fracBits = 52 := rfl
    have hAux : ∀ (qFinal : Nat) (ulpExp2Final : Int),
        ulpExp2Final ≤ (E : Int) - 1075 →
        ((BitVec.ofNat 64
          (if ulpExp2Final > AsmCore.fpFormat64.maxExp2 then AsmCore.fpFormat64.packInf sign
           else if qFinal < 1 <<< AsmCore.fpFormat64.fracBits then AsmCore.fpFormat64.packNat sign 0 qFinal
           else AsmCore.fpFormat64.packNat sign (ulpExp2Final - AsmCore.fpFormat64.minExp2 + 1).toNat
                  (qFinal - (1 <<< AsmCore.fpFormat64.fracBits)))).extractLsb' 52 11).toNat ≤ E := by
      intro qFinal ulpExp2Final hfinalLe
      have hnotGt : ¬ (ulpExp2Final > AsmCore.fpFormat64.maxExp2) := by rw [hmax]; omega
      simp only [hnotGt, ↓reduceIte]
      split
      · rw [f64Exp_packNat sign 0 _ (by decide)]; omega
      · have hbLe : (ulpExp2Final - AsmCore.fpFormat64.minExp2 + 1).toNat ≤ E := by rw [hmin]; omega
        rw [f64Exp_packNat sign _ _ (by omega)]
        exact hbLe
    refine hAux _ _ ?_
    have hStep : ∀ (qRounded : Nat) (ulpExp2 : Int),
        ulpExp2 ≤ (E : Int) - 1076 →
        (if qRounded ≥ 1 <<< (AsmCore.fpFormat64.fracBits + 1) then (qRounded >>> 1, ulpExp2 + 1) else (qRounded, ulpExp2)).2 ≤
          (E : Int) - 1075 := by
      intro qRounded ulpExp2 hle
      by_cases hq : qRounded ≥ 1 <<< (AsmCore.fpFormat64.fracBits + 1) <;>
        simp only [hq, ↓reduceIte] <;> omega
    refine hStep _ _ ?_
    rw [hmin, hfrac]
    have hbits' := hbits
    generalize (if (sig == 0) = true then 0 else Nat.log2 sig + 1) = nb at hbits' ⊢
    simp only [Int.ofNat_eq_natCast]
    split <;> omega

private theorem f64Exp_f64MulArm_le {a b : BitVec 64} {E1 E2 : Nat}
    (ha : (a.extractLsb' 52 11).toNat ≤ E1) (hb : (b.extractLsb' 52 11).toNat ≤ E2)
    (h1 : E1 < 2047) (h2 : E2 < 2047) (hSum : Nat.max 2 (E1 + E2 - 1019) < 2047) :
    ((f64MulArm a b).extractLsb' 52 11).toNat ≤ Nat.max 2 (E1 + E2 - 1019) := by
  have hNotInfNan : ∀ (x : BitVec 64), (x.extractLsb' 52 11).toNat < 2047 →
      (∀ s, AsmCore.fpFormat64.unpackFp x ≠ .inf s) ∧ (∀ sn, AsmCore.fpFormat64.unpackFp x ≠ .nan sn) := by
    intro x hx
    have hraw : (AsmCore.fpFormat64.unpackRaw (@BitVec.toNat AsmCore.fpFormat64.width x)).2.1 =
        (x.extractLsb' 52 11).toNat := by
      change (AsmCore.fpFormat64.unpackRaw x.toNat).2.1 = (x.extractLsb' 52 11).toNat
      unfold AsmCore.FpFormat.unpackRaw AsmCore.fpFormat64
      simp only [BitVec.extractLsb'_toNat]
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
    have hmax : AsmCore.fpFormat64.maxExp = 2047 := rfl
    have hneMax : ((x.extractLsb' 52 11).toNat == 2047) = false := beq_false_of_ne (by omega)
    constructor
    · intro s h; unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite at h; dsimp only at h
      rw [hraw, hmax] at h; simp only [hneMax, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> (try split at h) <;> cases h
    · intro sn h; unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite at h; dsimp only at h
      rw [hraw, hmax] at h; simp only [hneMax, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> (try split at h) <;> cases h
  have hProcess : fpProcessNaNs2 AsmCore.fpFormat64 a b = none := by
    unfold fpProcessNaNs2
    cases hua : AsmCore.fpFormat64.unpackFp a with
    | nan sn => exact False.elim ((hNotInfNan a (by omega)).2 sn hua)
    | _ =>
      cases hub : AsmCore.fpFormat64.unpackFp b with
      | nan sn => exact False.elim ((hNotInfNan b (by omega)).2 sn hub)
      | _ => rfl
  unfold f64MulArm fpMulRN
  rw [hProcess]
  dsimp only
  cases hua : AsmCore.fpFormat64.unpackFp a with
  | nan sn => exact False.elim ((hNotInfNan a (by omega)).2 sn hua)
  | inf s => exact False.elim ((hNotInfNan a (by omega)).1 s hua)
  | zero _ =>
    cases hub : AsmCore.fpFormat64.unpackFp b with
    | nan sn => exact False.elim ((hNotInfNan b (by omega)).2 sn hub)
    | inf s => exact False.elim ((hNotInfNan b (by omega)).1 s hub)
    | zero _ =>
      change ((BitVec.ofNat 64 (AsmCore.fpFormat64.packZero _)).extractLsb' 52 11).toNat ≤ _
      unfold AsmCore.FpFormat.packZero; rw [f64Exp_packNat _ 0 0 (by decide)]; omega
    | finite _ _ _ =>
      change ((BitVec.ofNat 64 (AsmCore.fpFormat64.packZero _)).extractLsb' 52 11).toNat ≤ _
      unfold AsmCore.FpFormat.packZero; rw [f64Exp_packNat _ 0 0 (by decide)]; omega
  | finite sA sigA expA =>
    cases hub : AsmCore.fpFormat64.unpackFp b with
    | nan sn => exact False.elim ((hNotInfNan b (by omega)).2 sn hub)
    | inf s => exact False.elim ((hNotInfNan b (by omega)).1 s hub)
    | zero _ =>
      change ((BitVec.ofNat 64 (AsmCore.fpFormat64.packZero _)).extractLsb' 52 11).toNat ≤ _
      unfold AsmCore.FpFormat.packZero; rw [f64Exp_packNat _ 0 0 (by decide)]; omega
    | finite sB sigB expB =>
      have hA := unpackFp64_finite_bounds ha h1 hua
      have hB := unpackFp64_finite_bounds hb h2 hub
      have hProd : sigA * sigB < 2 ^ 106 := by
        calc sigA * sigB < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul'' hA.1 hB.1
          _ = 2 ^ 106 := (Nat.pow_add 2 53 53).symm
      have hE12 : 2 ≤ Nat.max 2 (E1 + E2 - 1019) := Nat.le_max_left _ _
      have hBnd : expA + expB + (106 : Int) + 1023 ≤ ((Nat.max 2 (E1 + E2 - 1019) : Nat) : Int) := by
        have h1' := hA.2; have h2' := hB.2
        have hM : E1 + E2 - 1019 ≤ Nat.max 2 (E1 + E2 - 1019) := Nat.le_max_right _ _
        omega
      exact f64Exp_fpRoundDyadicRN_le _ (sigA * sigB) (expA + expB) false 106
        (Nat.max 2 (E1 + E2 - 1019)) hProd hE12 hSum hBnd

private theorem f64MulArm_one_pow2_exp_lt (e : Nat) (he1 : 1 ≤ e) (he2 : e ≤ 1200) :
    ((f64MulArm f64One (BitVec.ofNat 64 (e * 2 ^ 52))).extractLsb' 52 11).toNat < 2047 := by
  have ha : (f64One.extractLsb' 52 11).toNat ≤ 1023 := by decide
  have hb : ((BitVec.ofNat 64 (e * 2 ^ 52)).extractLsb' 52 11).toNat ≤ 1200 := by
    have hlt64 : e * 2 ^ 52 < 2 ^ 64 :=
      calc e * 2 ^ 52 < 2 ^ 12 * 2 ^ 52 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
        _ = 2 ^ 64 := (Nat.pow_add 2 12 52).symm
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
        Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos 52),
        Nat.mod_eq_of_lt (by omega)]
    exact he2
  exact Nat.lt_of_le_of_lt
    (f64Exp_f64MulArm_le ha hb (by omega) (by omega) (by decide)) (by decide)

theorem f128Exp_bias_le {bits' sign : BitVec 32} (hb : bits'.toNat < 113) :
    (f128Exp (f128Copysign (f64ToF128 (scalbnF64Model f64One (144#32 - bits')))
      (f128OfInt32 sign))).toNat ≤ 17406 := by
  rw [f128Exp_copysign]
  refine f128Exp_f64ToF128_le ?_
  have hnToNat : (144#32 - bits').toNat = 144 - bits'.toNat := by
    rw [BitVec.toNat_sub]; have : (144#32 : BitVec 32).toNat = 144 := rfl; omega
  have hnToInt : (144#32 - bits').toInt = ((144 - bits'.toNat : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hnToNat]; split <;> omega
  unfold scalbnF64Model scalbnF64ModelOf
  have h1 : ¬ (1023 < (144#32 - bits').toInt) := by omega
  have h2 : -1022 ≤ (144#32 - bits').toInt := by omega
  simp only [h1, h2, ↓reduceIte]
  have hpow : pow2F64Bits (144#32 - bits' + 1023#32) =
      BitVec.ofNat 64 ((1167 - bits'.toNat) * 2 ^ 52) := by
    apply BitVec.eq_of_toNat_eq
    unfold pow2F64Bits
    have hadd : (144#32 - bits' + 1023#32).toNat = 1167 - bits'.toNat := by
      rw [BitVec.toNat_add, hnToNat]
      have h1023 : (1023#32 : BitVec 32).toNat = 1023 := rfl
      rw [h1023, Nat.mod_eq_of_lt (by omega)]
      omega
    have hlt1 : 1167 - bits'.toNat < 2 ^ 64 := by omega
    have hlt64 : (1167 - bits'.toNat) * 2 ^ 52 < 2 ^ 64 :=
      calc (1167 - bits'.toNat) * 2 ^ 52 < 2 ^ 12 * 2 ^ 52 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
        _ = 2 ^ 64 := (Nat.pow_add 2 12 52).symm
    rw [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth, hadd, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64]
  rw [hpow]
  exact f64MulArm_one_pow2_exp_lt (1167 - bits'.toNat) (by omega) (by omega)

/-! ## 2. Exact `hexScale` (`2^(-4k)`) & Overflow/Underflow/Zero Domain Lemmas -/

/-- Exact IEEE-754 `binary128` power `2^(-4 * k)` for `k ≤ 22` (`hexfloat`'s `scale`). -/
@[expose] def hexScale (k : Nat) : BitVec 128 :=
  BitVec.ofNat 128 ((16383 - 4 * k) * 2 ^ 112)

theorem hexScale_zero : hexScale 0 = f128One := by decide

theorem hexScale_lo64_zero {k : Nat} (hk : k ≤ 22) :
    (hexScale k).extractLsb' 0 64 = 0#64 := by
  have hall : (List.range 23).all (fun j => (hexScale j).extractLsb' 0 64 == 0#64) = true := by
    decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hall k (List.mem_range.mpr (by omega)))

theorem hexScale_exp_le {k : Nat} (hk : k ≤ 22) :
    (f128Exp (hexScale k)).toNat ≤ 16383 := by
  have hall : (List.range 23).all (fun j => decide ((f128Exp (hexScale j)).toNat ≤ 16383)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall k (List.mem_range.mpr (by omega)))

private theorem unpackFp_pow2_normal (e : Nat) (he1 : 1 ≤ e) (he2 : e < 0x7fff) :
    fpFormat128.unpackFp (BitVec.ofNat 128 (e * 2 ^ 112)) =
      .finite false (2 ^ 112) ((e : Int) - 16495) := by
  have hlt128 : e * 2 ^ 112 < 2 ^ 128 :=
    calc e * 2 ^ 112 < 2 ^ 16 * 2 ^ 112 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ = 2 ^ 128 := (Nat.pow_add 2 16 112).symm
  have htoNat : (@BitVec.toNat fpFormat128.width (BitVec.ofNat 128 (e * 2 ^ 112))) = e * 2 ^ 112 := by
    change (BitVec.ofNat 128 (e * 2 ^ 112)).toNat = e * 2 ^ 112
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128]
  have hraw : fpFormat128.unpackRaw (e * 2 ^ 112) = (false, e, 0) := by
    unfold AsmCore.FpFormat.unpackRaw fpFormat128
    dsimp only
    have hs : ((e * 2 ^ 112) >>> (15 + 112)) &&& 1 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      have hlt : e * 2 ^ 112 < 2 ^ (15 + 112) :=
        calc e * 2 ^ 112 < 2 ^ 15 * 2 ^ 112 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
          _ = 2 ^ (15 + 112) := (Nat.pow_add 2 15 112).symm
      rw [Nat.div_eq_of_lt hlt]; rfl
    have he : ((e * 2 ^ 112) >>> 112) &&& ((1 <<< 15) - 1) = e := by
      rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos 112),
          Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hf : (e * 2 ^ 112) &&& ((1 <<< 112) - 1) = 0 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_mod_left]
    rw [hs, he, hf]; rfl
  have hraw' : fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width (BitVec.ofNat 128 (e * 2 ^ 112))) =
      (false, e, 0) := by
    rw [htoNat]; exact hraw
  have hmax : fpFormat128.maxExp = 32767 := rfl
  have hneMax : (e == fpFormat128.maxExp) = false := by rw [hmax]; exact beq_false_of_ne (by omega)
  have hne0 : (e == 0) = false := beq_false_of_ne (by omega)
  rw [unpackFp_of_raw_normal fpFormat128 (BitVec.ofNat 128 (e * 2 ^ 112)) false e 0 hraw' hneMax hne0]
  have hbias : fpFormat128.bias = 16383 := by decide
  have hfrac : fpFormat128.fracBits = 112 := rfl
  rw [hbias, hfrac, Nat.shiftLeft_eq, Nat.one_mul, Nat.or_zero]
  congr 1
  simp only [Int.ofNat_eq_natCast]; omega

private theorem fpRoundDyadicRN_exact_normal (sign : Bool) (q r e : Nat)
    (hqLo : 2 ^ 112 ≤ q) (hqHi : q < 2 ^ 113) (hr : 1 ≤ r)
    (he1 : 1 ≤ e) (he2 : e < 0x7fff) :
    fpRoundDyadicRN fpFormat128 sign (q * 2 ^ r) ((e : Int) - 16495 - (r : Int)) false =
      fpFormat128.packNat sign e (q - 2 ^ 112) := by
  have hpos : 0 < q * 2 ^ r := Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.two_pow_pos 112) hqLo) (Nat.two_pow_pos r)
  have hne0 : (q * 2 ^ r == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  have hlog : Nat.log2 (q * 2 ^ r) = 112 + r := by
    have hlo : 2 ^ (112 + r) ≤ q * 2 ^ r := by
      rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hqLo
    have hhi : q * 2 ^ r < 2 ^ (113 + r) := by
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hqHi (Nat.two_pow_pos r)
    have h1 : 112 + r ≤ Nat.log2 (q * 2 ^ r) := (Nat.le_log2 (Nat.ne_of_gt hpos)).mpr hlo
    have h2 : Nat.log2 (q * 2 ^ r) < 113 + r := (Nat.log2_lt (Nat.ne_of_gt hpos)).mpr hhi
    omega
  have hmin : fpFormat128.minExp2 = -16494 := by decide
  have hmax : fpFormat128.maxExp2 = 16271 := by decide
  have hfrac : fpFormat128.fracBits = 112 := rfl
  unfold fpRoundDyadicRN
  simp only [hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hlog]
  rw [hmin, hmax, hfrac]
  have hexpNorm : ((e : Int) - 16495 - (r : Int)) + Int.ofNat (112 + r + 1) - Int.ofNat (112 + 1) =
      (e : Int) - 16495 := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [hexpNorm]
  have hnotTiny : decide ((e : Int) - 16495 < -16494) = false := decide_eq_false (by omega)
  simp only [hnotTiny, Bool.false_eq_true, ↓reduceIte]
  have hshNeg : ¬ (((e : Int) - 16495 - (r : Int)) - ((e : Int) - 16495) ≥ 0) := by omega
  have hshVal : (-(((e : Int) - 16495 - (r : Int)) - ((e : Int) - 16495))).toNat = r := by omega
  simp only [hshNeg, ↓reduceIte, hshVal]
  have hrs : fpRshiftWithRoundSticky (112 + r + 1 + 1) (q * 2 ^ r) r false = (q, false, false) := by
    unfold fpRshiftWithRoundSticky
    have hle : ¬ (r > 112 + r + 1 + 1) := by omega
    simp only [hle, ↓reduceIte]
    have hq : (q * 2 ^ r) >>> r = q := by
      rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos r)]
    have hr1 : 2 ^ r = 2 * 2 ^ (r - 1) := by
      have heq : r = (r - 1) + 1 := by omega
      calc 2 ^ r = 2 ^ ((r - 1) + 1) := congrArg (2 ^ ·) heq
        _ = 2 * 2 ^ (r - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hrBit : (((q * 2 ^ r) >>> (r - 1)) &&& 1) = 0 := by
      rw [Nat.shiftRight_eq_div_pow, hr1, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.and_one_is_mod, Nat.mul_mod_left]
    have hsBit : ((q * 2 ^ r) &&& ((1 <<< (r - 1)) - 1)) = 0 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
          hr1, ← Nat.mul_assoc, Nat.mul_mod_left]
    simp only [hq, hrBit, hsBit]; rfl
  rw [hrs]; dsimp only
  have hnotGe : ¬ (q ≥ 1 <<< (112 + 1)) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.not_le_of_lt hqHi
  have hnotOv : ¬ ((e : Int) - 16495 > 16271) := by omega
  have hnotSub : ¬ (q < 1 <<< 112) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.not_lt_of_ge hqLo
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotGe, hnotOv, hnotSub]
  have hbExp : ((e : Int) - 16495 - -16494 + 1).toNat = e := by omega
  have h1sh : (1 <<< 112 : Nat) = 2 ^ 112 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hbExp, h1sh]

private theorem f128OfInt32_16_eq :
    f128OfInt32 16#32 = BitVec.ofNat 128 (16387 * 2 ^ 112) := by
  unfold f128OfInt32
  have hne : (16#32 == 0#32) = false := rfl
  have hmsb : (16#32 : BitVec 32).msb = false := rfl
  simp only [hne, hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.zero_or]
  decide

private theorem fpMulRN_finite_eq (fmt : AsmCore.FpFormat) (a b : BitVec fmt.width)
    {sA sB : Bool} {sigA sigB : Nat} {expA expB : Int}
    (ha : fmt.unpackFp a = .finite sA sigA expA)
    (hb : fmt.unpackFp b = .finite sB sigB expB) :
    fpMulRN fmt a b =
      BitVec.ofNat fmt.width (fpRoundDyadicRN fmt (a.msb != b.msb) (sigA * sigB) (expA + expB) false) := by
  unfold fpMulRN fpProcessNaNs2
  rw [ha, hb]

private theorem fpDivRN_finite_eq (fmt : AsmCore.FpFormat) (a b : BitVec fmt.width)
    {sA sB : Bool} {sigA sigB : Nat} {expA expB : Int}
    (ha : fmt.unpackFp a = .finite sA sigA expA)
    (hb : fmt.unpackFp b = .finite sB sigB expB) :
    fpDivRN fmt a b =
      let shift : Nat := 2 * fmt.fracBits + 4
      let num : Nat := sigA <<< shift
      BitVec.ofNat fmt.width
        (fpRoundDyadicRN fmt (a.msb != b.msb) (num / sigB) (expA - expB - Int.ofNat shift) (num % sigB != 0)) := by
  unfold fpDivRN fpProcessNaNs2
  rw [ha, hb]

theorem hexScale_div16 {k : Nat} (hk : k < 22) :
    f128Div (hexScale k) (f128OfInt32 16#32) = hexScale (k + 1) := by
  have huA : fpFormat128.unpackFp (hexScale k) =
      .finite false (2 ^ 112) (((16383 - 4 * k : Nat) : Int) - 16495) :=
    unpackFp_pow2_normal (16383 - 4 * k) (by omega) (by omega)
  have huB : fpFormat128.unpackFp (f128OfInt32 16#32) =
      .finite false (2 ^ 112) (((16387 : Nat) : Int) - 16495) := by
    rw [f128OfInt32_16_eq]; exact unpackFp_pow2_normal 16387 (by omega) (by omega)
  have hmsbA : (hexScale k).msb = false := by
    have hall : (List.range 22).all (fun j => !(hexScale j).msb) = true := by decide
    have h := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
    simpa using h
  have hmsbB : (f128OfInt32 16#32).msb = false := by decide
  change fpDivRN fpFormat128 (hexScale k) (f128OfInt32 16#32) = hexScale (k + 1)
  rw [fpDivRN_finite_eq fpFormat128 (hexScale k) (f128OfInt32 16#32) huA huB]
  dsimp only
  apply congrArg (BitVec.ofNat 128)
  have hsign0 : (@BitVec.msb fpFormat128.width (hexScale k) !=
      @BitVec.msb fpFormat128.width (f128OfInt32 16#32)) = false := by
    change ((hexScale k).msb != (f128OfInt32 16#32).msb) = false
    rw [hmsbA, hmsbB]; rfl
  have hshift : 2 * fpFormat128.fracBits + 4 = 228 := rfl
  rw [hsign0, hshift]
  have hnumDiv : (2 ^ 112 <<< 228) / 2 ^ 112 = 2 ^ 112 * 2 ^ 116 := by
    rw [Nat.shiftLeft_eq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos 112),
        show (228 : Nat) = 112 + 116 by rfl, Nat.pow_add]
  have hnumMod : (2 ^ 112 <<< 228) % 2 ^ 112 = 0 := by
    rw [Nat.shiftLeft_eq, Nat.mul_mod_right]
  have hexpEq : (((16383 - 4 * k : Nat) : Int) - 16495) - (((16387 : Nat) : Int) - 16495) -
      Int.ofNat 228 = (((16383 - 4 * (k + 1) : Nat) : Int) - 16495 - ((116 : Nat) : Int)) := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [hnumDiv, hnumMod, hexpEq]
  have hrem0 : (0 != 0) = false := rfl
  rw [hrem0]
  rw [fpRoundDyadicRN_exact_normal false (2 ^ 112) 116 (16383 - 4 * (k + 1))
        (Nat.le_refl _) (Nat.pow_lt_pow_right (by omega) (by omega)) (by omega) (by omega) (by omega)]
  rw [Nat.sub_self]
  unfold AsmCore.FpFormat.packNat fpFormat128
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mod, Nat.zero_or, Nat.or_zero,
    Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt (show 16383 - 4 * (k + 1) < 2 ^ 15 by omega)]

private theorem fsDivNoUnderflow_of_finite {a b : BitVec 128}
    {sA sB : Bool} {sigA sigB : Nat} {expA expB : Int}
    (ha : fpFormat128.unpackFp a = .finite sA sigA expA)
    (hb : fpFormat128.unpackFp b = .finite sB sigB expB)
    (hge : 0 ≤ expA - expB + 16382) (hsig : sigB ≤ sigA) :
    FsDivNoUnderflow a b := by
  unfold FsDivNoUnderflow
  rw [ha, hb]
  dsimp only
  simp only [hge, ↓reduceIte]
  exact Nat.le_trans hsig (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

theorem hexScale_div_noUnderflow {k : Nat} (hk : k < 22) :
    FsDivNoUnderflow (hexScale k) (f128OfInt32 16#32) := by
  have huA : fpFormat128.unpackFp (hexScale k) =
      .finite false (2 ^ 112) (((16383 - 4 * k : Nat) : Int) - 16495) :=
    unpackFp_pow2_normal (16383 - 4 * k) (by omega) (by omega)
  have huB : fpFormat128.unpackFp (f128OfInt32 16#32) =
      .finite false (2 ^ 112) (((16387 : Nat) : Int) - 16495) := by
    rw [f128OfInt32_16_eq]; exact unpackFp_pow2_normal 16387 (by omega) (by omega)
  exact fsDivNoUnderflow_of_finite huA huB (by omega) (Nat.le_refl _)

theorem hexScale_div_not_nan {k : Nat} (hk : k < 22) :
    f128IsNaN (f128Div (hexScale k) (f128OfInt32 16#32)) = false := by
  rw [hexScale_div16 hk]
  exact f128IsNaN_of_exp_lt (Nat.lt_of_le_of_lt (hexScale_exp_le (by omega)) (by decide))

theorem f128Half_lo64_zero : f128Half.extractLsb' 0 64 = 0#64 := by decide

theorem f128Half_exp_le : (f128Exp f128Half).toNat ≤ 16383 := by decide

theorem f128Half_eq_extend : f64ToF128 0x3fe0000000000000#64 = f128Half := by decide

theorem f128One_exp_le : (f128Exp f128One).toNat ≤ 16383 := by decide

theorem f128Zero_exp_le : (f128Exp f128Zero).toNat ≤ 16383 := by decide

theorem f128OfInt32_zero : f128OfInt32 0#32 = f128Zero := rfl

theorem f128OfInt32_one : f128OfInt32 1#32 = f128One := by
  unfold f128OfInt32
  have hne : (1#32 == 0#32) = false := rfl
  have hmsb : (1#32 : BitVec 32).msb = false := rfl
  simp only [hne, hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.zero_or]
  decide

private theorem f128Neg_ofNat_lt {n : Nat} (hn : n < 2 ^ 127) :
    f128Neg (BitVec.ofNat 128 n) = BitVec.ofNat 128 (2 ^ 127 + n) := by
  unfold f128Neg
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : (0x8000000000000000#64 ++ 0#64 : BitVec 128).getLsbD i = decide (i = 127) := by
    rw [BitVec.getLsbD_append]
    by_cases h64 : i < 64
    · have hne : i ≠ 127 := by omega
      simp [h64, hne]
    · simp only [h64, ↓reduceIte]
      have h63 : (0x8000000000000000#64 : BitVec 64).getLsbD (i - 64) = decide (i - 64 = 63) := by
        have hpow : (0x8000000000000000#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 63) := by decide
        rw [hpow, BitVec.getLsbD_ofNat, decide_eq_true (by omega), Bool.true_and, Nat.testBit_two_pow]
        by_cases h : i - 64 = 63
        · rw [h]
        · rw [decide_eq_false (Ne.symm h), decide_eq_false h]
      rw [h63]
      by_cases h : i = 127
      · rw [h]; rfl
      · rw [decide_eq_false h, decide_eq_false (by omega)]
  rw [BitVec.getLsbD_xor, hmask, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      decide_eq_true hi, Bool.true_and, Bool.true_and]
  by_cases h127 : i = 127
  · subst h127
    rw [decide_eq_true rfl, Nat.testBit_lt_two_pow hn, Bool.false_xor,
        Nat.testBit_eq_decide_div_mod_eq, Nat.add_comm,
        Nat.add_div_right _ (Nat.two_pow_pos 127), Nat.div_eq_of_lt hn]; rfl
  · rw [decide_eq_false h127, Bool.xor_false, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq,
        show 2 ^ 127 = 2 ^ (127 - i) * 2 ^ i by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)],
        Nat.mul_comm (2 ^ (127 - i)), Nat.mul_add_div (Nat.two_pow_pos i),
        show 127 - i = (126 - i) + 1 by omega, Nat.pow_succ, Nat.mul_comm _ 2,
        Nat.mul_add_mod_self_left]

private theorem f128OfInt32_negOne : f128OfInt32 (-1#32) = f128Neg f128One := by
  have h1 : f128OfUInt32 1#32 = f128One := by decide
  have h1n : f128One = BitVec.ofNat 128 (16383 * 2 ^ 112) := by decide
  unfold f128OfInt32
  have hne : (-1#32 == 0#32) = false := rfl
  have hmsb : (-1#32 : BitVec 32).msb = true := rfl
  have hneg : -(-1#32 : BitVec 32) = 1#32 := rfl
  simp only [hne, hmsb, hneg, Bool.false_eq_true, ↓reduceIte, h1]
  have hlt127 : 16383 * 2 ^ 112 < 2 ^ 127 := by
    calc 16383 * 2 ^ 112 < 2 ^ 15 * 2 ^ 112 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ = 2 ^ 127 := (Nat.pow_add 2 15 112).symm
  rw [h1n, f128Neg_ofNat_lt hlt127]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
  by_cases h127 : i = 127
  · subst h127
    have hsh : (!decide (127 < 127) && (1#128 : BitVec 128).getLsbD (127 - 127)) = true := rfl
    rw [hsh, Bool.true_or, BitVec.getLsbD_ofNat, decide_eq_true (by omega), Bool.true_and,
        Nat.testBit_eq_decide_div_mod_eq, Nat.add_comm,
        Nat.add_div_right _ (Nat.two_pow_pos 127), Nat.div_eq_of_lt hlt127]; rfl
  · have hlt : i < 127 := by omega
    have hpow : 2 ^ (127 - i) = 2 * 2 ^ (126 - i) := by
      calc 2 ^ (127 - i) = 2 ^ ((126 - i) + 1) := congrArg (2 ^ ·) (by omega)
        _ = 2 * 2 ^ (126 - i) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [decide_eq_true hlt, Bool.not_true, Bool.false_and, Bool.false_or,
        BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, Bool.true_and,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        show 2 ^ 127 = 2 ^ (127 - i) * 2 ^ i by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)],
        Nat.mul_comm (2 ^ (127 - i)), Nat.mul_add_div (Nat.two_pow_pos i),
        hpow, Nat.mul_add_mod_self_left]

private theorem packNat128_eq (s : Bool) (e m : Nat) (he : e < 2 ^ 15) (hm : m < 2 ^ 112) :
    fpFormat128.packNat s e m = (if s then 2 ^ 127 else 0) + e * 2 ^ 112 + m := by
  unfold AsmCore.FpFormat.packNat fpFormat128
  dsimp only
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hm]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_or]
  have h127 : 15 + 112 = 127 := rfl
  have hlt127 : e * 2 ^ 112 + m < 2 ^ 127 := by
    have h1 : (e + 1) * 2 ^ 112 ≤ 2 ^ 15 * 2 ^ 112 := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ 15 * 2 ^ 112 = 2 ^ 127 := (Nat.pow_add 2 15 112).symm
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hlow : ∀ (a b k : Nat), b < 2 ^ k →
      Nat.testBit (a * 2 ^ k + b) i = if i < k then Nat.testBit b i else Nat.testBit a (i - k) := by
    intro a b k hb
    by_cases hi : i < k
    · simp only [hi, ↓reduceIte]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          show 2 ^ k = 2 ^ (k - i) * 2 ^ i by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)],
          ← Nat.mul_assoc, Nat.mul_comm (a * 2 ^ (k - i)), Nat.mul_add_div (Nat.two_pow_pos i),
          show k - i = (k - 1 - i) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc,
          Nat.mul_comm _ 2, Nat.mul_add_mod_self_left]
    · simp only [hi, ↓reduceIte]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          show 2 ^ i = 2 ^ k * 2 ^ (i - k) by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)],
          ← Nat.div_div_eq_div_mul, Nat.mul_comm a, Nat.mul_add_div (Nat.two_pow_pos k),
          Nat.div_eq_of_lt hb, Nat.add_zero]
  rw [Nat.add_assoc, show (if s then 2 ^ 127 else 0) = (if s then 1 else 0) * 2 ^ 127 by cases s <;> simp,
      hlow _ _ 127 hlt127, hlow _ _ 112 hm]
  by_cases h112 : i < 112
  · have h127' : i < 127 := by omega
    have hs0 : Nat.testBit ((if s then 1 else 0) * 2 ^ 127) i = false := by
      have := hlow (if s then 1 else 0) 0 127 (Nat.two_pow_pos 127)
      rw [Nat.add_zero] at this
      simp only [h127', ↓reduceIte, Nat.zero_testBit] at this
      exact this
    have he0 : Nat.testBit (e * 2 ^ 112) i = false := by
      have := hlow e 0 112 (Nat.two_pow_pos 112)
      rw [Nat.add_zero] at this
      simp only [h112, ↓reduceIte, Nat.zero_testBit] at this
      exact this
    simp [h112, h127', hs0, he0]
  · by_cases h127' : i < 127
    · have hs0 : Nat.testBit ((if s then 1 else 0) * 2 ^ 127) i = false := by
        have := hlow (if s then 1 else 0) 0 127 (Nat.two_pow_pos 127)
        rw [Nat.add_zero] at this
        simp only [h127', ↓reduceIte, Nat.zero_testBit] at this
        exact this
      have hm0 : Nat.testBit m i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
      have he1 : Nat.testBit (e * 2 ^ 112) i = Nat.testBit e (i - 112) := by
        have := hlow e 0 112 (Nat.two_pow_pos 112)
        rw [Nat.add_zero] at this
        simp only [h112, ↓reduceIte] at this
        exact this
      simp [h112, h127', hs0, hm0, he1]
    · have hm0 : Nat.testBit m i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
      have heLt127 : e * 2 ^ 112 < 2 ^ 127 := by
        calc e * 2 ^ 112 < 2 ^ 15 * 2 ^ 112 := Nat.mul_lt_mul_of_pos_right he (Nat.two_pow_pos _)
          _ = 2 ^ 127 := (Nat.pow_add 2 15 112).symm
      have he0 : Nat.testBit (e * 2 ^ 112) i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le heLt127 (Nat.pow_le_pow_right (by omega) (by omega)))
      have hs1 : Nat.testBit ((if s then 1 else 0) * 2 ^ 127) i =
          Nat.testBit (if s then 1 else 0) (i - 127) := by
        have := hlow (if s then 1 else 0) 0 127 (Nat.two_pow_pos 127)
        rw [Nat.add_zero] at this
        simp only [h127', ↓reduceIte] at this
        exact this
      simp [h127', hm0, he0, hs1]

private theorem unpackFp128_signOne (s : Bool) :
    fpFormat128.unpackFp (if s then f128Neg f128One else f128One) =
      .finite s (2 ^ 112) (-112) := by
  cases s
  · have h1 : f128One = BitVec.ofNat 128 (16383 * 2 ^ 112) := by decide
    simp only [Bool.false_eq_true, ↓reduceIte, h1]
    simpa using unpackFp_pow2_normal 16383 (by omega) (by omega)
  · have h1 : f128One = BitVec.ofNat 128 (16383 * 2 ^ 112) := by decide
    have hlt127 : 16383 * 2 ^ 112 < 2 ^ 127 := by
      calc 16383 * 2 ^ 112 < 2 ^ 15 * 2 ^ 112 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
        _ = 2 ^ 127 := (Nat.pow_add 2 15 112).symm
    have hneg : f128Neg f128One = BitVec.ofNat 128 (2 ^ 127 + 16383 * 2 ^ 112) := by
      rw [h1, f128Neg_ofNat_lt hlt127]
    simp only [↓reduceIte, hneg]
    have hlt : 2 ^ 127 + 16383 * 2 ^ 112 < 2 ^ 128 := by
      have h3 : 2 ^ 127 + 2 ^ 127 = 2 ^ 128 := by rw [Nat.pow_succ, Nat.mul_two]
      omega
    have hto : (@BitVec.toNat fpFormat128.width (BitVec.ofNat 128 (2 ^ 127 + 16383 * 2 ^ 112))) =
        2 ^ 127 + 16383 * 2 ^ 112 := by
      change (BitVec.ofNat 128 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hraw : fpFormat128.unpackRaw (2 ^ 127 + 16383 * 2 ^ 112) = (true, 16383, 0) := by
      unfold AsmCore.FpFormat.unpackRaw fpFormat128
      dsimp only
      have hs : ((2 ^ 127 + 16383 * 2 ^ 112) >>> (15 + 112)) &&& 1 = 1 := by
        rw [Nat.shiftRight_eq_div_pow, show (15 + 112 : Nat) = 127 by rfl,
            Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos 127), Nat.div_eq_of_lt hlt127]; rfl
      have he : ((2 ^ 127 + 16383 * 2 ^ 112) >>> 112) &&& ((1 <<< 15) - 1) = 16383 := by
        rw [Nat.shiftRight_eq_div_pow, show (2 ^ 127 : Nat) = 2 ^ 15 * 2 ^ 112 by rw [← Nat.pow_add],
            ← Nat.add_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos 112),
            Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hf : (2 ^ 127 + 16383 * 2 ^ 112) &&& ((1 <<< 112) - 1) = 0 := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
            show (2 ^ 127 : Nat) = 2 ^ 15 * 2 ^ 112 by rw [← Nat.pow_add],
            ← Nat.add_mul, Nat.mul_mod_left]
      rw [hs, he, hf]; rfl
    have hraw' : fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width (BitVec.ofNat 128 (2 ^ 127 + 16383 * 2 ^ 112))) =
        (true, 16383, 0) := by
      rw [hto]; exact hraw
    have hmax : fpFormat128.maxExp = 32767 := rfl
    have hneMax : (16383 == fpFormat128.maxExp) = false := by rw [hmax]; exact beq_false_of_ne (by omega)
    have hne0 : (16383 == 0) = false := beq_false_of_ne (by omega)
    rw [unpackFp_of_raw_normal fpFormat128 (BitVec.ofNat 128 (2 ^ 127 + 16383 * 2 ^ 112)) true 16383 0 hraw' hneMax hne0]
    have hbias : fpFormat128.bias = 16383 := by decide
    have hfrac : fpFormat128.fracBits = 112 := rfl
    rw [hbias, hfrac, Nat.shiftLeft_eq, Nat.one_mul, Nat.or_zero]
    congr 1

private theorem one_shl_112_or_eq (m : Nat) (hm : m < 2 ^ 112) :
    (1 <<< 112 ||| m) = 2 ^ 112 + m := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 112
  · have h2 : Nat.testBit (2 ^ 112) i = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    have hadd : Nat.testBit (2 ^ 112 + m) i = Nat.testBit m i := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          show 2 ^ 112 = 2 ^ (112 - i) * 2 ^ i by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)],
          Nat.mul_comm (2 ^ (112 - i)), Nat.mul_add_div (Nat.two_pow_pos i),
          show 112 - i = (111 - i) + 1 by omega, Nat.pow_succ, Nat.mul_comm _ 2,
          Nat.mul_add_mod_self_left]
    rw [h2, Bool.false_or, hadd]
  · have hm0 : Nat.testBit m i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hm0, Bool.or_false]
    by_cases heq : i = 112
    · subst heq
      rw [Nat.testBit_two_pow, decide_eq_true rfl, Nat.testBit_eq_decide_div_mod_eq,
          Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos 112), Nat.div_eq_of_lt hm]; rfl
    · rw [Nat.testBit_two_pow, decide_eq_false (by omega)]
      have hlt : 2 ^ 112 + m < 2 ^ i := by
        have h1 : 2 ^ 112 + 2 ^ 112 = 2 ^ 113 := by rw [Nat.pow_succ, Nat.mul_two]
        have h2 : 2 ^ 113 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hm (2 ^ 112)) h1) h2
      exact (Nat.testBit_lt_two_pow hlt).symm

private theorem unpackRaw128_normal (e m : Nat) (he2 : e < 0x7fff) (hm : m < 2 ^ 112) :
    fpFormat128.unpackRaw (e * 2 ^ 112 + m) = (false, e, m) := by
  unfold AsmCore.FpFormat.unpackRaw fpFormat128
  dsimp only
  have hs : ((e * 2 ^ 112 + m) >>> (15 + 112)) &&& 1 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hlt : e * 2 ^ 112 + m < 2 ^ (15 + 112) := by
      have h1 : (e + 1) * 2 ^ 112 ≤ 2 ^ 15 * 2 ^ 112 := Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 ^ 15 * 2 ^ 112 = 2 ^ (15 + 112) := (Nat.pow_add 2 15 112).symm
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm (e * 2 ^ 112)) (h2 ▸ h1)
    rw [Nat.div_eq_of_lt hlt]; rfl
  have he : ((e * 2 ^ 112 + m) >>> 112) &&& ((1 <<< 15) - 1) = e := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm e, Nat.mul_add_div (Nat.two_pow_pos 112),
        Nat.div_eq_of_lt hm, Nat.add_zero, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hf : (e * 2 ^ 112 + m) &&& ((1 <<< 112) - 1) = m := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hm]
  rw [hs, he, hf]; rfl

private theorem unpackFp128_normal (e m : Nat) (he1 : 1 ≤ e) (he2 : e < 0x7fff)
    (hm : m < 2 ^ 112) :
    fpFormat128.unpackFp (BitVec.ofNat 128 (e * 2 ^ 112 + m)) =
      .finite false (2 ^ 112 + m) ((e : Int) - 16495) := by
  have hlt128 : e * 2 ^ 112 + m < 2 ^ 128 := by
    have h1 : (e + 1) * 2 ^ 112 ≤ 2 ^ 16 * 2 ^ 112 := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ 16 * 2 ^ 112 = 2 ^ 128 := (Nat.pow_add 2 16 112).symm
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm (e * 2 ^ 112)) (h2 ▸ h1)
  have hto : (@BitVec.toNat fpFormat128.width (BitVec.ofNat 128 (e * 2 ^ 112 + m))) = e * 2 ^ 112 + m := by
    change (BitVec.ofNat 128 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128]
  have hraw : fpFormat128.unpackRaw (@BitVec.toNat fpFormat128.width (BitVec.ofNat 128 (e * 2 ^ 112 + m))) =
      (false, e, m) := by
    rw [hto]; exact unpackRaw128_normal e m he2 hm
  have hmax : fpFormat128.maxExp = 32767 := rfl
  have hneMax : (e == fpFormat128.maxExp) = false := by rw [hmax]; exact beq_false_of_ne (by omega)
  have hne0 : (e == 0) = false := beq_false_of_ne (by omega)
  rw [unpackFp_of_raw_normal fpFormat128 (BitVec.ofNat 128 (e * 2 ^ 112 + m)) false e m hraw hneMax hne0]
  have hbias : fpFormat128.bias = 16383 := by decide
  have hfrac : fpFormat128.fracBits = 112 := rfl
  rw [hbias, hfrac, one_shl_112_or_eq m hm]
  congr 1; simp only [Int.ofNat_eq_natCast]; omega

private theorem f128Mul_signOne_normal (s : Bool) (e m : Nat) (he1 : 1 ≤ e) (he2 : e < 0x7fff)
    (hm : m < 2 ^ 112) :
    f128Mul (if s then f128Neg f128One else f128One) (BitVec.ofNat 128 (e * 2 ^ 112 + m)) =
      BitVec.ofNat 128 (fpFormat128.packNat s e m) := by
  have hlt128 : e * 2 ^ 112 + m < 2 ^ 128 := by
    have h1 : (e + 1) * 2 ^ 112 ≤ 2 ^ 16 * 2 ^ 112 := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ 16 * 2 ^ 112 = 2 ^ 128 := (Nat.pow_add 2 16 112).symm
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hu1 := unpackFp128_signOne s
  have hu2 := unpackFp128_normal e m he1 he2 hm
  have hmsb1 : (if s then f128Neg f128One else f128One).msb = s := by
    cases s
    · decide
    · simp only [↓reduceIte]
      have h1 : f128One = BitVec.ofNat 128 (16383 * 2 ^ 112) := by decide
      have hlt127 : 16383 * 2 ^ 112 < 2 ^ 127 := by
        calc 16383 * 2 ^ 112 < 2 ^ 15 * 2 ^ 112 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
          _ = 2 ^ 127 := (Nat.pow_add 2 15 112).symm
      have hlt128' : 2 ^ 127 + 16383 * 2 ^ 112 < 2 ^ 128 := by
        have : 2 ^ 127 + 2 ^ 127 = 2 ^ 128 := by rw [Nat.pow_succ, Nat.mul_two]
        omega
      rw [h1, f128Neg_ofNat_lt hlt127, BitVec.msb_eq_decide, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt128']
      exact decide_eq_true (by omega)
  have hmsb2 : (BitVec.ofNat 128 (e * 2 ^ 112 + m)).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128]
    have hlt127 : e * 2 ^ 112 + m < 2 ^ 127 := by
      have h1 : (e + 1) * 2 ^ 112 ≤ 2 ^ 15 * 2 ^ 112 := Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 ^ 15 * 2 ^ 112 = 2 ^ 127 := (Nat.pow_add 2 15 112).symm
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact decide_eq_false (by omega)
  have hsignOut : (@BitVec.msb fpFormat128.width (if s then f128Neg f128One else f128One) !=
      @BitVec.msb fpFormat128.width (BitVec.ofNat 128 (e * 2 ^ 112 + m))) = s := by
    change ((if s then f128Neg f128One else f128One).msb !=
      (BitVec.ofNat 128 (e * 2 ^ 112 + m)).msb) = s
    rw [hmsb1, hmsb2, Bool.bne_false]
  change fpMulRN fpFormat128 (if s then f128Neg f128One else f128One)
    (BitVec.ofNat 128 (e * 2 ^ 112 + m)) = _
  rw [fpMulRN_finite_eq fpFormat128 _ _ hu1 hu2]
  apply congrArg (BitVec.ofNat 128)
  rw [hsignOut]
  have hcomm : 2 ^ 112 * (2 ^ 112 + m) = (2 ^ 112 + m) * 2 ^ 112 := Nat.mul_comm _ _
  have hexp : (-112 : Int) + ((e : Int) - 16495) = (e : Int) - 16495 - ((112 : Nat) : Int) := by
    omega
  have hlt113 : 2 ^ 112 + m < 2 ^ 113 := by
    have h2 : 2 ^ 112 + 2 ^ 112 = 2 ^ 113 := by rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hm (2 ^ 112)) h2
  rw [hcomm, hexp,
      fpRoundDyadicRN_exact_normal s (2 ^ 112 + m) 112 e (Nat.le_add_right _ _)
        hlt113 (by omega) he1 he2]
  rw [Nat.add_sub_cancel_left]

private theorem f128Mul_one_ldblMax : f128Mul (f128OfInt32 1#32) f128LdblMax = f128LdblMax := by
  have h1 : f128OfInt32 1#32 = if false then f128Neg f128One else f128One := f128OfInt32_one
  have h2 : f128LdblMax = BitVec.ofNat 128 (0x7ffe * 2 ^ 112 + (2 ^ 112 - 1)) := by decide
  rw [h1, h2, f128Mul_signOne_normal false 0x7ffe (2 ^ 112 - 1) (by omega) (by omega) (by omega),
      packNat128_eq false 0x7ffe (2 ^ 112 - 1) (by omega) (by omega)]
  simp

private theorem f128Mul_negOne_ldblMax :
    f128Mul (f128OfInt32 (-1#32)) f128LdblMax = f128Neg f128LdblMax := by
  have h1 : f128OfInt32 (-1#32) = if true then f128Neg f128One else f128One := f128OfInt32_negOne
  have h2 : f128LdblMax = BitVec.ofNat 128 (0x7ffe * 2 ^ 112 + (2 ^ 112 - 1)) := by decide
  have hlt127 : 0x7ffe * 2 ^ 112 + (2 ^ 112 - 1) < 2 ^ 127 := by
    have h1' : (0x7ffe + 1) * 2 ^ 112 ≤ 2 ^ 15 * 2 ^ 112 := Nat.mul_le_mul_right _ (by omega)
    have h2' : 2 ^ 15 * 2 ^ 112 = 2 ^ 127 := (Nat.pow_add 2 15 112).symm
    rw [Nat.add_mul, Nat.one_mul] at h1'; omega
  rw [h1, h2, f128Mul_signOne_normal true 0x7ffe (2 ^ 112 - 1) (by omega) (by omega) (by omega),
      packNat128_eq true 0x7ffe (2 ^ 112 - 1) (by omega) (by omega), f128Neg_ofNat_lt hlt127]
  simp only [↓reduceIte, Nat.add_assoc]

theorem hexfloat_overflow_mul_ok {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    FsMulDomain (f128OfInt32 sign) f128LdblMax ∧
    f128IsNaN (f128Mul (f128OfInt32 sign) f128LdblMax) = false ∧
    FsMulDomain (f128Mul (f128OfInt32 sign) f128LdblMax) f128LdblMax ∧
    f128IsNaN (f128Mul (f128Mul (f128OfInt32 sign) f128LdblMax) f128LdblMax) = false := by
  have hFinMax : f128IsFinite f128LdblMax = true := by decide
  have hFinNegMax : f128IsFinite (f128Neg f128LdblMax) = true := by
    rw [f128IsFinite_neg]; exact hFinMax
  rcases hs with rfl | rfl
  · refine ⟨Or.inl (f128OfInt32_lo64_zero _),
      f128IsNaN_f128Mul_of_finite (f128IsFinite_ofInt32 _) hFinMax,
      Or.inr (Or.inr ⟨Or.inl f128Mul_one_ldblMax, rfl⟩),
      by rw [f128Mul_one_ldblMax]; exact f128IsNaN_f128Mul_of_finite hFinMax hFinMax⟩
  · refine ⟨Or.inl (f128OfInt32_lo64_zero _),
      f128IsNaN_f128Mul_of_finite (f128IsFinite_ofInt32 _) hFinMax,
      Or.inr (Or.inr ⟨Or.inr f128Mul_negOne_ldblMax, rfl⟩),
      by rw [f128Mul_negOne_ldblMax]; exact f128IsNaN_f128Mul_of_finite hFinNegMax hFinMax⟩

theorem hexfloat_underflow_mul_ok {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    FsMulDomain (f128OfInt32 sign) f128LdblMin ∧
    f128IsNaN (f128Mul (f128OfInt32 sign) f128LdblMin) = false ∧
    FsMulDomain (f128Mul (f128OfInt32 sign) f128LdblMin) f128LdblMin ∧
    f128IsNaN (f128Mul (f128Mul (f128OfInt32 sign) f128LdblMin) f128LdblMin) = false := by
  have hFinMin : f128IsFinite f128LdblMin = true := by decide
  have hExpMin : (f128Exp f128LdblMin).toNat ≤ 1 := by decide
  have hLoMin : f128LdblMin.extractLsb' 0 64 = 0#64 := by decide
  have hExpSign : (f128Exp (f128OfInt32 sign)).toNat ≤ 16383 := by
    rw [f128Exp_ofInt32_sign hs]; exact Nat.le_refl _
  have hExpProd : (f128Exp (f128Mul (f128OfInt32 sign) f128LdblMin)).toNat < 0x7fff :=
    Nat.lt_of_le_of_lt (f128Exp_f128Mul_le hExpSign hExpMin (by omega) (by omega) (by decide)) (by decide)
  exact ⟨Or.inl (f128OfInt32_lo64_zero _),
    f128IsNaN_f128Mul_of_finite (f128IsFinite_ofInt32 _) hFinMin,
    Or.inr (Or.inl hLoMin),
    f128IsNaN_f128Mul_of_finite (f128IsFinite_of_exp_lt hExpProd) hFinMin⟩

theorem hexfloat_sign_zero_f64 {sign : BitVec 32} (hs : sign = 1#32 ∨ sign = -1#32) :
    f64ToF128 (Arm64.evalFp2Op64 0b0000#4 (Arm64.evalIntToFp64_32 false sign) 0#64) =
    f128SignMulF64 sign 0#64 := by
  rcases hs with rfl | rfl <;> decide

theorem hexfloat_scvtf_one :
    Arm64.evalIntToFp64_32 false (1#32 : BitVec 32) = f64One := by
  decide

/-! ## 3. ASCII Hex Digit Classification, Decoding, & Cursor Bounds -/

theorem asciiHex_digit_case (b : BitVec 8)
    (h : BitVec.zeroExtend 32 b - 0x30#32 < 10#32) :
    isAsciiHexByte b = true ∧ b ≠ 0x2e#8 ∧
    ¬ BitVec.slt 0x39#32 (BitVec.zeroExtend 32 b) ∧
    asciiHexVal b = BitVec.zeroExtend 32 b - 0x30#32 ∧
    (asciiHexVal b).toNat ≤ 15 := by
  revert b h; decide

theorem asciiHex_alpha_case (b : BitVec 8)
    (hNotDig : ¬ (BitVec.zeroExtend 32 b - 0x30#32 < 10#32))
    (hNeDot : b ≠ 0x2e#8)
    (hAlpha : (BitVec.zeroExtend 32 b ||| 0x20#32) - 0x61#32 ≤ 5#32) :
    isAsciiHexByte b = true ∧
    BitVec.slt 0x39#32 (BitVec.zeroExtend 32 b) ∧
    asciiHexVal b = (BitVec.zeroExtend 32 b ||| 0x20#32) - 0x57#32 ∧
    (asciiHexVal b).toNat ≤ 15 := by
  revert b hNotDig hNeDot hAlpha; decide

theorem asciiHex_none_case (b : BitVec 8)
    (hNotDig : ¬ (BitVec.zeroExtend 32 b - 0x30#32 < 10#32))
    (hNeDot : b ≠ 0x2e#8)
    (hNotAlpha : ¬ ((BitVec.zeroExtend 32 b ||| 0x20#32) - 0x61#32 ≤ 5#32)) :
    isAsciiHexByte b = false := by
  revert b hNotDig hNeDot hNotAlpha; decide

theorem isAsciiHexByte_zero : isAsciiHexByte 0#8 = false := rfl

theorem isPByte_iff (b : BitVec 8) :
    ((BitVec.zeroExtend 32 b &&& 0xffffffdf#32) = 0x50#32) ↔ ((b ||| 0x20#8) = 0x70#8) := by
  revert b; decide

theorem decfloatSkipZeros_consumed_lt (c : BitVec 8) (gd : Bool) :
    ∀ (rest : List (BitVec 8)), (c :: rest).getLast? = some 0#8 →
      (decfloatSkipZeros c gd rest).2.1 ≤ rest.length ∧
      ((decfloatSkipZeros c gd rest).2.1 = rest.length → (decfloatSkipZeros c gd rest).1 = 0#8)
  | [], h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h; simp [decfloatSkipZeros]
  | b :: bs, h => by
    have hlast : (b :: bs).getLast? = some 0#8 := by simpa using h
    unfold decfloatSkipZeros
    split
    · have ih := decfloatSkipZeros_consumed_lt b true bs hlast
      simp only [List.length_cons]
      constructor
      · exact Nat.succ_le_succ ih.1
      · intro h0; exact ih.2 (Nat.add_right_cancel h0)
    · simp only [List.length_cons]
      constructor
      · omega
      · intro h0; omega

theorem decfloatSkipFracZeros_consumed_lt (c : BitVec 8) (rp : BitVec 64) (gd : Bool) :
    ∀ (rest : List (BitVec 8)), (c :: rest).getLast? = some 0#8 →
      (decfloatSkipFracZeros c rp gd rest).2.1 ≤ rest.length ∧
      ((decfloatSkipFracZeros c rp gd rest).2.1 = rest.length →
        (decfloatSkipFracZeros c rp gd rest).1 = 0#8)
  | [], h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h; simp [decfloatSkipFracZeros]
  | b :: bs, h => by
    have hlast : (b :: bs).getLast? = some 0#8 := by simpa using h
    unfold decfloatSkipFracZeros
    split
    · have ih := decfloatSkipFracZeros_consumed_lt b (rp - 1#64) true bs hlast
      simp only [List.length_cons]
      constructor
      · exact Nat.succ_le_succ ih.1
      · intro h0; exact ih.2 (Nat.add_right_cancel h0)
    · simp only [List.length_cons]
      constructor
      · omega
      · intro h0; omega

theorem hexfloatDigits_consumed_bounds (ops : F128Ops) :
    ∀ (rest : List (BitVec 8)) (st : HexParseState),
      (st.c :: rest).getLast? = some 0#8 →
      st.consumed ≤ (hexfloatDigits ops st rest).consumed ∧
      (hexfloatDigits ops st rest).consumed ≤ st.consumed + rest.length ∧
      ((hexfloatDigits ops st rest).consumed = st.consumed + rest.length →
        (hexfloatDigits ops st rest).c = 0#8)
  | [], st, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    simp [hexfloatDigits, h]
  | b :: bs, st, h => by
    have hlast : (b :: bs).getLast? = some 0#8 := by simpa using h
    unfold hexfloatDigits
    by_cases hc : st.c = 0x2e#8
    · simp only [hc, ↓reduceIte]
      by_cases hgr : st.gotrad = true
      · simp only [hgr, ↓reduceIte, List.length_cons]
        exact ⟨Nat.le_refl _, by omega, fun h0 => by omega⟩
      · have hgrf : st.gotrad = false := by cases h' : st.gotrad <;> simp_all
        simp only [hgrf, Bool.false_eq_true, ↓reduceIte]
        have ih := hexfloatDigits_consumed_bounds ops bs
          { st with rp := st.dc, gotrad := true, c := b, consumed := st.consumed + 1 } hlast
        dsimp only at ih
        simp only [List.length_cons]
        exact ⟨Nat.le_trans (Nat.le_succ _) ih.1,
               Nat.le_trans ih.2.1 (by omega),
               fun heq => ih.2.2 (by omega)⟩
    · simp only [hc, ↓reduceIte]
      by_cases hhex : isAsciiHexByte st.c = true
      · simp only [hhex, ↓reduceIte]
        have hstep : ∀ (m : BitVec 32) (f sc : BitVec 128) (gt : Bool),
            st.consumed ≤ (hexfloatDigits ops
              { st with mant := m, frac := f, scale := sc, gottail := gt,
                        dc := st.dc + 1#64, gotdig := true, c := b, consumed := st.consumed + 1 } bs).consumed ∧
            (hexfloatDigits ops
              { st with mant := m, frac := f, scale := sc, gottail := gt,
                        dc := st.dc + 1#64, gotdig := true, c := b, consumed := st.consumed + 1 } bs).consumed ≤
              st.consumed + (b :: bs).length ∧
            ((hexfloatDigits ops
              { st with mant := m, frac := f, scale := sc, gottail := gt,
                        dc := st.dc + 1#64, gotdig := true, c := b, consumed := st.consumed + 1 } bs).consumed =
              st.consumed + (b :: bs).length →
              (hexfloatDigits ops
                { st with mant := m, frac := f, scale := sc, gottail := gt,
                          dc := st.dc + 1#64, gotdig := true, c := b, consumed := st.consumed + 1 } bs).c = 0#8) := by
          intro m f sc gt
          have ih := hexfloatDigits_consumed_bounds ops bs
            { st with mant := m, frac := f, scale := sc, gottail := gt,
                      dc := st.dc + 1#64, gotdig := true, c := b, consumed := st.consumed + 1 } hlast
          dsimp only at ih
          simp only [List.length_cons]
          exact ⟨Nat.le_trans (Nat.le_succ _) ih.1,
                 Nat.le_trans ih.2.1 (by omega),
                 fun heq => ih.2.2 (by omega)⟩
        exact hstep _ _ _ _
      · have hhexf : isAsciiHexByte st.c = false := by cases h' : isAsciiHexByte st.c <;> simp_all
        simp only [hhexf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact ⟨Nat.le_refl _, by omega, fun h0 => by omega⟩

theorem hexfloatDigits_gotrad_mono (ops : F128Ops) :
    ∀ (l : List (BitVec 8)) (s : HexParseState),
      s.gotrad = true → (hexfloatDigits ops s l).gotrad = true
  | [], s, hs => hs
  | x :: xs, s, hs => by
    unfold hexfloatDigits
    by_cases hc : s.c = 0x2e#8
    · simp only [hc, hs, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      by_cases hhex : isAsciiHexByte s.c = true
      · simp only [hhex, ↓reduceIte]
        exact hexfloatDigits_gotrad_mono ops xs _ hs
      · simp only [hhex]; exact hs

theorem hexfloatDigits_gotdig_mono (ops : F128Ops) :
    ∀ (l : List (BitVec 8)) (s : HexParseState),
      s.gotdig = true → (hexfloatDigits ops s l).gotdig = true
  | [], s, hs => hs
  | x :: xs, s, hs => by
    unfold hexfloatDigits
    by_cases hc : s.c = 0x2e#8
    · simp only [hc, ↓reduceIte]
      by_cases hgr : s.gotrad = true
      · simp only [hgr, ↓reduceIte]; exact hs
      · simp only [hgr]; exact hexfloatDigits_gotdig_mono ops xs _ hs
    · simp only [hc, ↓reduceIte]
      by_cases hhex : isAsciiHexByte s.c = true
      · simp only [hhex, ↓reduceIte]
        exact hexfloatDigits_gotdig_mono ops xs _ rfl
      · simp only [hhex]; exact hs

theorem hexfloatDigits_no_dig_consumed (ops : F128Ops) :
    ∀ (rest : List (BitVec 8)) (st : HexParseState),
      (hexfloatDigits ops st rest).gotdig = false →
      st.gotdig = false ∧
      (hexfloatDigits ops st rest).consumed =
        st.consumed + (if !st.gotrad ∧ (hexfloatDigits ops st rest).gotrad then 1 else 0)
  | [], st, h => by
    simp only [hexfloatDigits] at h ⊢
    refine ⟨h, ?_⟩
    by_cases hgr : st.gotrad = true <;> simp [hgr]
  | b :: bs, st, h => by
    unfold hexfloatDigits at h ⊢
    by_cases hc : st.c = 0x2e#8
    · simp only [hc, ↓reduceIte] at h ⊢
      by_cases hgr0 : st.gotrad = true
      · simp only [hgr0, ↓reduceIte] at h ⊢
        exact ⟨h, by simp []⟩
      · have hstf : st.gotrad = false := by cases hb : st.gotrad <;> simp_all
        simp only [hstf, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hgr : (hexfloatDigits ops
            { st with rp := st.dc, gotrad := true, c := b, consumed := st.consumed + 1 } bs).gotrad = true :=
          hexfloatDigits_gotrad_mono ops bs _ rfl
        have ih := hexfloatDigits_no_dig_consumed ops bs
          { st with rp := st.dc, gotrad := true, c := b, consumed := st.consumed + 1 } h
        dsimp only at ih
        simp only [Bool.not_true, Bool.false_eq_true] at ih
        simp only [hgr, Bool.not_false]
        exact ⟨ih.1, ih.2⟩
    · simp only [hc, ↓reduceIte] at h ⊢
      by_cases hhex : isAsciiHexByte st.c = true
      · simp only [hhex, ↓reduceIte] at h
        exfalso
        have htrue : ∀ (m : BitVec 32) (f sc : BitVec 128) (gt : Bool),
            (hexfloatDigits ops
              { st with mant := m, frac := f, scale := sc, gottail := gt,
                        dc := st.dc + 1#64, gotdig := true, c := b, consumed := st.consumed + 1 } bs).gotdig = true :=
          fun m f sc gt => hexfloatDigits_gotdig_mono ops bs _ rfl
        have h1 : (hexfloatDigits ops
          { st with
            mant := (if st.dc.toInt < 8 then ((st.mant <<< 4) + asciiHexVal st.c, st.frac, st.scale, st.gottail)
                     else if st.dc.toInt < 30 then
                       let sc' := ops.divFn st.scale (f128OfInt32 16#32)
                       (st.mant, ops.addFn st.frac (ops.mulFn (f128OfInt32 (asciiHexVal st.c)) sc'), sc', st.gottail)
                     else if asciiHexVal st.c ≠ 0#32 ∧ !st.gottail then
                       (st.mant, ops.addFn st.frac (ops.mulFn f128Half st.scale), st.scale, true)
                     else (st.mant, st.frac, st.scale, st.gottail)).1,
            frac := (if st.dc.toInt < 8 then ((st.mant <<< 4) + asciiHexVal st.c, st.frac, st.scale, st.gottail)
                     else if st.dc.toInt < 30 then
                       let sc' := ops.divFn st.scale (f128OfInt32 16#32)
                       (st.mant, ops.addFn st.frac (ops.mulFn (f128OfInt32 (asciiHexVal st.c)) sc'), sc', st.gottail)
                     else if asciiHexVal st.c ≠ 0#32 ∧ !st.gottail then
                       (st.mant, ops.addFn st.frac (ops.mulFn f128Half st.scale), st.scale, true)
                     else (st.mant, st.frac, st.scale, st.gottail)).2.1,
            scale := (if st.dc.toInt < 8 then ((st.mant <<< 4) + asciiHexVal st.c, st.frac, st.scale, st.gottail)
                     else if st.dc.toInt < 30 then
                       let sc' := ops.divFn st.scale (f128OfInt32 16#32)
                       (st.mant, ops.addFn st.frac (ops.mulFn (f128OfInt32 (asciiHexVal st.c)) sc'), sc', st.gottail)
                     else if asciiHexVal st.c ≠ 0#32 ∧ !st.gottail then
                       (st.mant, ops.addFn st.frac (ops.mulFn f128Half st.scale), st.scale, true)
                     else (st.mant, st.frac, st.scale, st.gottail)).2.2.1,
            gottail := (if st.dc.toInt < 8 then ((st.mant <<< 4) + asciiHexVal st.c, st.frac, st.scale, st.gottail)
                     else if st.dc.toInt < 30 then
                       let sc' := ops.divFn st.scale (f128OfInt32 16#32)
                       (st.mant, ops.addFn st.frac (ops.mulFn (f128OfInt32 (asciiHexVal st.c)) sc'), sc', st.gottail)
                     else if asciiHexVal st.c ≠ 0#32 ∧ !st.gottail then
                       (st.mant, ops.addFn st.frac (ops.mulFn f128Half st.scale), st.scale, true)
                     else (st.mant, st.frac, st.scale, st.gottail)).2.2.2,
            dc := st.dc + 1#64, gotdig := true, c := b, consumed := st.consumed + 1 } bs).gotdig = true :=
          htrue _ _ _ _
        rw [h1] at h
        cases h
      · simp only [hhex] at h ⊢
        refine ⟨h, ?_⟩
        by_cases hgr : st.gotrad = true <;> simp [hgr]

theorem hexfloatNorm_zero_fuel_of_msb (ops : F128Ops) (mant : BitVec 32)
    (frac : BitVec 128) (e2 : BitVec 64) (fuel : Nat) (hm : mant.msb = true) :
    hexfloatNorm ops mant frac e2 fuel = (mant, frac, e2) := by
  cases fuel with
  | zero => rfl
  | succ n => simp [hexfloatNorm, hm]

theorem hexfloatNorm_fuel_eq (ops : F128Ops) :
    ∀ (n : Nat) (mant : BitVec 32) (frac : BitVec 128) (e2 : BitVec 64),
      mant ≠ 0#32 → (31 - Nat.log2 mant.toNat) ≤ n →
      hexfloatNorm ops mant frac e2 n = hexfloatNorm ops mant frac e2 (31 - Nat.log2 mant.toNat)
  | 0, mant, frac, e2, hne, hle => by
    have hlog : Nat.log2 mant.toNat = 31 := by
      have : Nat.log2 mant.toNat < 32 := (Nat.log2_lt (fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0)))).mpr mant.isLt
      omega
    have hsub : 31 - Nat.log2 mant.toNat = 0 := by omega
    rw [hsub]
  | n + 1, mant, frac, e2, hne, hle => by
    by_cases hmsb : mant.msb = true
    · rw [hexfloatNorm_zero_fuel_of_msb _ _ _ _ _ hmsb,
          hexfloatNorm_zero_fuel_of_msb _ _ _ _ _ hmsb]
    · have hmsbf : mant.msb = false := by cases h : mant.msb <;> simp_all
      have hm0 : mant.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
      have hlt31 : mant.toNat < 2 ^ 31 := by
        rw [BitVec.msb_eq_decide] at hmsbf
        have hnotge : ¬ (2 ^ 31 ≤ mant.toNat) := by
          intro hge
          have : decide (2 ^ (32 - 1) ≤ mant.toNat) = true := decide_eq_true hge
          simp [this] at hmsbf
        omega
      have hlogLt : Nat.log2 mant.toNat < 31 := (Nat.log2_lt hm0).mpr hlt31
      have hsub : 31 - Nat.log2 mant.toNat = (30 - Nat.log2 mant.toNat) + 1 := by omega
      rw [hsub]
      simp only [hexfloatNorm, hmsbf, Bool.false_eq_true, ↓reduceIte]
      let geHalf := !(f128CmpGe frac f128Half).msb
      let mant1 := mant <<< 1
      let mant2 := if geHalf then mant1 + 1#32 else mant1
      have hm1Val : mant1.toNat = 2 * mant.toNat := by
        change (mant <<< 1).toNat = 2 * mant.toNat
        rw [BitVec.toNat_shiftLeft]
        have : 2 * mant.toNat < 2 ^ 32 := by omega
        rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt this]
      have hm2Val : mant2.toNat = 2 * mant.toNat + (if geHalf then 1 else 0) := by
        dsimp only [mant2]
        cases hg : geHalf
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hm1Val]
        · simp only [↓reduceIte]
          have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
          rw [BitVec.toNat_add, hm1Val, h1, Nat.mod_eq_of_lt (by omega)]
      have hm2Bnd : 2 * mant.toNat ≤ mant2.toNat ∧ mant2.toNat ≤ 2 * mant.toNat + 1 := by
        rw [hm2Val]; split <;> omega
      have hm2Ne : mant2 ≠ 0#32 := by
        intro h0; have := congrArg BitVec.toNat h0; simp at this; omega
      have hlog2 : Nat.log2 mant2.toNat = Nat.log2 mant.toNat + 1 := by
        have hlo : 2 ^ (Nat.log2 mant.toNat + 1) ≤ mant2.toNat := by
          have := Nat.log2_self_le hm0
          rw [Nat.pow_succ]; omega
        have hhi : mant2.toNat < 2 ^ (Nat.log2 mant.toNat + 2) := by
          have h1 := Nat.lt_log2_self (n := mant.toNat)
          have h2 : 2 ^ (Nat.log2 mant.toNat + 2) = 2 * 2 ^ (Nat.log2 mant.toNat + 1) := by
            rw [show Nat.log2 mant.toNat + 2 = (Nat.log2 mant.toNat + 1) + 1 by omega,
                Nat.pow_succ, Nat.mul_comm]
          omega
        have hge : Nat.log2 mant.toNat + 1 ≤ Nat.log2 mant2.toNat :=
          (Nat.le_log2 (by omega)).mpr hlo
        have hlt : Nat.log2 mant2.toNat < Nat.log2 mant.toNat + 2 :=
          (Nat.log2_lt (by omega)).mpr hhi
        omega
      let frac' := if geHalf then ops.addFn frac (ops.subFn frac f128One) else ops.addFn frac frac
      have h1 := hexfloatNorm_fuel_eq ops n mant2 frac' (e2 - 1#64) hm2Ne (by omega)
      have h2 := hexfloatNorm_fuel_eq ops (30 - Nat.log2 mant.toNat) mant2 frac' (e2 - 1#64) hm2Ne (by omega)
      dsimp only [mant2, frac'] at h1 h2
      cases hg : geHalf
      · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h1 h2
        have hg' : (!(f128CmpGe frac f128Half).msb) = false := hg
        simp only [hg', Bool.false_eq_true, ↓reduceIte]
        exact h1.trans h2.symm
      · simp only [hg, ↓reduceIte] at h1 h2
        have hg' : (!(f128CmpGe frac f128Half).msb) = true := hg
        simp only [hg', ↓reduceIte]
        exact h1.trans h2.symm

/-! ## 4. `.rodata` `ptsTo` Projections for `hexfloat` Constants -/

theorem roData_hexCst16Zero_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded hexCst16ZeroCanonAtom pl ⊢
      ptsTo (pl.atomAddr hexCst16ZeroCanonId) .discarded (leBytes128 f128Zero) := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := hexCst16ZeroCanonAtom) (pl := pl)
    (off := 0) (len := 16) rfl (by decide) (by decide)
  have hAdd : pl.atomAddr hexCst16ZeroCanonAtom.id + BitVec.ofNat 64 0 =
      pl.atomAddr hexCst16ZeroCanonId := BitVec.add_zero _
  have hTake : (hexCst16ZeroCanonAtom.bytes.drop 0).take 16 = leBytes128 f128Zero := by decide
  rw [hAdd, hTake] at h
  exact h

theorem roData_hexCst16LdblMin_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded hexCst16LdblMinCanonAtom pl ⊢
      ptsTo (pl.atomAddr hexCst16LdblMinCanonId) .discarded (leBytes128 f128LdblMin) := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := hexCst16LdblMinCanonAtom) (pl := pl)
    (off := 0) (len := 16) rfl (by decide) (by decide)
  have hAdd : pl.atomAddr hexCst16LdblMinCanonAtom.id + BitVec.ofNat 64 0 =
      pl.atomAddr hexCst16LdblMinCanonId := BitVec.add_zero _
  have hTake : (hexCst16LdblMinCanonAtom.bytes.drop 0).take 16 = leBytes128 f128LdblMin := by decide
  rw [hAdd, hTake] at h
  exact h

theorem roData_hexCst16LdblMax_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded hexCst16LdblMaxCanonAtom pl ⊢
      ptsTo (pl.atomAddr hexCst16LdblMaxCanonId) .discarded (leBytes128 f128LdblMax) := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := hexCst16LdblMaxCanonAtom) (pl := pl)
    (off := 0) (len := 16) rfl (by decide) (by decide)
  have hAdd : pl.atomAddr hexCst16LdblMaxCanonAtom.id + BitVec.ofNat 64 0 =
      pl.atomAddr hexCst16LdblMaxCanonId := BitVec.add_zero _
  have hTake : (hexCst16LdblMaxCanonAtom.bytes.drop 0).take 16 = leBytes128 f128LdblMax := by decide
  rw [hAdd, hTake] at h
  exact h

end

end VerifiedLibraries.Musl.Floatscan
