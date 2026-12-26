/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.F128.Atoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

import ProofLib.Arm64.V5
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.F128Divtf3V4
import VerifiedLibraries.Musl.Proofs.F128.DivPure

/-!
# IEEE-754 `binary128` Division (`VerifiedLibraries.Musl.Proofs.F128.Div`)

ProofLib V5 machine-code verification of Zig 0.17.1 `compiler_rt` `__divtf3` (`divtf3CanonAtom`,
`475` instructions, `1` `.rodata` relocation to `cst16QnanCanonAtom`).

`divtf3Spec` proves **unconditional memory safety and termination** (`pre := emp`) for all
`a, b : BitVec 128`, together with exact IEEE-754 `binary128` round-to-nearest-even (`f128Div`)
agreement on the maximal non-underflow domain `F128DivNoUnderflow a b` (all `NaN`, `±∞`, `±0`,
and all finite nonzero inputs — including subnormal inputs — whose exact quotient satisfies
`|a / b| ≥ 2^(-16382)`, covering all normal and overflow results).

## Documented Zig 0.17.1 `compiler_rt` `divtf3` Subnormal/Underflow Edge Cases

When both inputs are finite nonzero and `0 < |a / b| < 2^(-16382)` (`writtenExponent < 1`),
Zig 0.17.1 `compiler_rt`'s `divtf3` deviates from IEEE-754 `.RNE` in four ways:
1. `writtenExponent == 0`: clears the implicit significand bit without shifting right by `1`
   (e.g. `1.5 * 2^-16383 / 1.0` returns `1.0 * 2^-16383`; `(2^113 - 1) * 2^-16494 / 2.0`
   returns `maxSub` instead of `minNormal`).
2. `writtenExponent < 0`: narrows `1 - writtenExponent` to `u7` (`& 0x7f`), wrapping deep
   underflow shifts modulo `128` (e.g. `1.5 * 2^-16382 / 2^128` returns `2^-16383` instead of `0`).
3. `2 ≤ 1 - writtenExponent ≤ 112`: rounds at bit `0` and then truncates via logical right shift
   instead of rounding-to-nearest-even at the subnormal ULP (e.g. `3 * 2^-16494 / 4.0` returns `0`).
4. `1 - writtenExponent == 113`: unconditionally flushes to `±0` even when `|a / b| > 2^-16495`
   (e.g. `1.5 * 2^-16382 / 2^113` returns `0` instead of `2^-16494`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.F128

open AsmCore AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.F128Divtf3V4
open VerifiedLibraries.Musl.F128.DivPure

/-! ## 1. Public Domain Predicate, `AbiSpec` Contracts, & Frame Instances -/

public section

/-- Maximal IEEE-754 non-underflow domain for `binary128` division `a / b`:
    holds for all special inputs (`NaN`, `±∞`, `±0`) and for all finite nonzero `(a, b)`
    (including subnormal inputs) whose exact real quotient satisfies `|a / b| ≥ 2^(-16382)`
    (covering every normal and overflow result). -/
@[expose] def F128DivNoUnderflow (a b : BitVec 128) : Prop :=
  match fpFormat128.unpackFp a, fpFormat128.unpackFp b with
  | .finite _ sigA expA, .finite _ sigB expB =>
    let e := expA - expB + 16382
    if 0 ≤ e then sigB ≤ sigA * 2 ^ e.toNat
    else sigB * 2 ^ (-e).toNat ≤ sigA
  | _, _ => True

/-- Atom-ID remapping from canonical `(divtf3CanonId, cst16QnanCanonId)` to caller IDs. -/
@[expose] def divtf3IdMap (codeId qnanId : AtomId) (id : AtomId) : AtomId :=
  if id == divtf3CanonId then codeId
  else if id == cst16QnanCanonId then qnanId
  else id

/-- Unconditional `AbiSpec` for `__divtf3`:
    memory-safe and terminating for ALL `a, b : BitVec 128`, and exact IEEE-754 `binary128`
    `.RNE` division (`F128ResultEq (f128Div a b) r`) on `F128DivNoUnderflow a b`. -/
@[expose] def divtf3Spec : AbiSpec where
  stackNeed := 320
  pre _ := emp
  post rb rb' :=
    ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1 →
      F128ResultEq (f128Div rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-- Convenience precondition-guarded `AbiSpec` for callers already knowing `F128DivNoUnderflow`. -/
@[expose] def divtf3NoUnderflowSpec : AbiSpec where
  stackNeed := 320
  pre rb := ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1⌝
  post rb rb' := ⌜F128ResultEq (f128Div rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

#derive_abi_frames divtf3Spec
#derive_abi_frames divtf3NoUnderflowSpec

end

/-! ## 2. Public Sufficient Lemmas for `F128DivNoUnderflow` -/

private theorem f128_raw_sign (x : BitVec 128) :
    (((x.toNat >>> 127) &&& 1) != 0) = x.msb := by
  have hlt : x.toNat < 2 ^ 128 := x.isLt
  have hdiv : x.toNat >>> 127 = x.toNat / 2 ^ 127 := Nat.shiftRight_eq_div_pow _ _
  have hmsb : x.msb = decide (2 ^ 127 ≤ x.toNat) := BitVec.msb_eq_decide x
  rw [hdiv, hmsb]
  have h2 : x.toNat / 2 ^ 127 < 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 127)).mpr (by simpa using hlt)
  by_cases h : 2 ^ 127 ≤ x.toNat
  · have hq : x.toNat / 2 ^ 127 = 1 := by
      have hge : 1 ≤ x.toNat / 2 ^ 127 := (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 127)).mpr (by simpa using h)
      omega
    rw [hq, decide_eq_true h]; rfl
  · have hq : x.toNat / 2 ^ 127 = 0 := (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 127)).mpr (by omega)
    rw [hq, decide_eq_false h]; rfl

private theorem unpackFp_f128_eq (x : BitVec 128) :
    fpFormat128.unpackFp x =
      if (f128Exp x).toNat == 32767 then
        if (f128Mant x).toNat == 0 then .inf x.msb
        else .nan ((((f128Mant x).toNat >>> 111) &&& 1) == 0)
      else if (f128Exp x).toNat == 0 && (f128Mant x).toNat == 0 then
        .zero x.msb
      else if (f128Exp x).toNat == 0 then
        .finite x.msb (f128Mant x).toNat (-16494)
      else
        .finite x.msb (2 ^ 112 + (f128Mant x).toNat) (((f128Exp x).toNat : Int) - 16495) := by
  have hexp_eq : (x.toNat >>> 112 &&& 32767) = (f128Exp x).toNat := by
    unfold f128Exp
    rw [BitVec.extractLsb'_toNat, show 32767 = 2 ^ 15 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hmant_eq : (x.toNat &&& (2 ^ 112 - 1)) = (f128Mant x).toNat := by
    unfold f128Mant
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.and_two_pow_sub_one_eq_mod]
  have hmant_lt : (f128Mant x).toNat < 2 ^ 112 := (f128Mant x).isLt
  have hor_eq : (2 ^ 112 ||| (f128Mant x).toNat) = 2 ^ 112 + (f128Mant x).toNat := by
    have := Nat.shiftLeft_add_eq_or_of_lt (a := 1) hmant_lt
    rw [Nat.shiftLeft_eq, Nat.one_mul] at this; exact this.symm
  have hsign := f128_raw_sign x
  have hraw : @BitVec.toNat fpFormat128.width x = x.toNat := rfl
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite AsmCore.FpFormat.unpackRaw
  rw [hraw]
  simp only [show fpFormat128.expBits = 15 by decide, show fpFormat128.fracBits = 112 by decide,
    show fpFormat128.maxExp = 32767 by decide, show fpFormat128.bias = 16383 by decide,
    show fpFormat128.minExp2 = (-16494 : Int) by decide,
    show (1 <<< 15 - 1 : Nat) = 32767 by decide,
    show (1 <<< 112 : Nat) = 2 ^ 112 by decide, show (15 + 112 : Nat) = 127 by decide,
    show (112 - 1 : Nat) = 111 by decide, hexp_eq, hmant_eq, hsign, hor_eq]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · congr 1; simp only [Int.ofNat_eq_natCast]; omega

/-- `F128DivNoUnderflow a b` holds whenever either operand is `NaN`, `±∞`, or `±0`. -/
public theorem f128DivNoUnderflow_of_special {a b : BitVec 128}
    (h : f128IsNaN a = true ∨ f128IsNaN b = true ∨
         f128IsInf a = true ∨ f128IsInf b = true ∨
         f128IsZero a = true ∨ f128IsZero b = true) :
    F128DivNoUnderflow a b := by
  unfold F128DivNoUnderflow
  have hnotFin : ∀ x : BitVec 128,
      (f128IsNaN x = true ∨ f128IsInf x = true ∨ f128IsZero x = true) →
      ∀ s sig e, fpFormat128.unpackFp x ≠ .finite s sig e := by
    intro x hx s sig e hEq
    rw [unpackFp_f128_eq] at hEq
    unfold f128IsNaN f128IsInf f128IsZero at hx
    rcases hx with h1 | h1 | h1
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
      have he1 : ((f128Exp x).toNat == 32767) = true := beq_iff_eq.mpr (by rw [h1.1]; rfl)
      have hm1 : ((f128Mant x).toNat == 0) = false := beq_false_of_ne fun h0 =>
        h1.2 (BitVec.eq_of_toNat_eq (by simpa using h0))
      simp [he1, hm1] at hEq
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      have he1 : ((f128Exp x).toNat == 32767) = true := beq_iff_eq.mpr (by rw [h1.1]; rfl)
      have hm1 : ((f128Mant x).toNat == 0) = true := beq_iff_eq.mpr (by rw [h1.2]; rfl)
      simp [he1, hm1] at hEq
    · unfold f128Abs at h1
      have habs0 : (x &&& (BitVec.allOnes 128 >>> 1)) = 0#128 := by simpa [beq_iff_eq] using h1
      have hmod127 : x.toNat % 2 ^ 127 = 0 := by
        have h := congrArg BitVec.toNat habs0
        rw [BitVec.toNat_and, show (BitVec.allOnes 128 >>> 1).toNat = 2 ^ 127 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod] at h
        simpa using h
      have hexp0 : (f128Exp x).toNat = 0 := by
        unfold f128Exp
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        have hdiv : x.toNat = (x.toNat / 2 ^ 127) * 2 ^ 127 := by
          have := Nat.div_add_mod x.toNat (2 ^ 127); omega
        rw [hdiv, show (x.toNat / 2 ^ 127) * 2 ^ 127 = (x.toNat / 2 ^ 127 * 2 ^ 15) * 2 ^ 112 by
          rw [show (2 ^ 127 : Nat) = 2 ^ 15 * 2 ^ 112 by decide]; ac_rfl,
          Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 112), Nat.mul_mod_left]
      have hmant0 : (f128Mant x).toNat = 0 := by
        unfold f128Mant
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
        have hdvd : 2 ^ 112 ∣ 2 ^ 127 := ⟨2 ^ 15, by decide⟩
        rw [← Nat.mod_mod_of_dvd x.toNat hdvd, hmod127]
      simp [hexp0, hmant0] at hEq
  cases ha : fpFormat128.unpackFp a <;> cases hb : fpFormat128.unpackFp b <;> try trivial
  rcases h with h | h | h | h | h | h
  · exact absurd ha (hnotFin a (Or.inl h) _ _ _)
  · exact absurd hb (hnotFin b (Or.inl h) _ _ _)
  · exact absurd ha (hnotFin a (Or.inr (Or.inl h)) _ _ _)
  · exact absurd hb (hnotFin b (Or.inr (Or.inl h)) _ _ _)
  · exact absurd ha (hnotFin a (Or.inr (Or.inr h)) _ _ _)
  · exact absurd hb (hnotFin b (Or.inr (Or.inr h)) _ _ _)

/-- For normal finite `a` and `b` (`1 ≤ expA, expB ≤ 0x7ffe`), `F128DivNoUnderflow a b` holds
    whenever `(f128Exp a).toNat + 16381 ≥ (f128Exp b).toNat` (in particular whenever
    `f128Exp a ≥ f128Exp b`, or for any finite `binary64` values converted via `f64ToF128`). -/
public theorem f128DivNoUnderflow_of_normal_exp {a b : BitVec 128}
    (ha_lo : 1 ≤ (f128Exp a).toNat) (ha_hi : (f128Exp a).toNat < 32767)
    (hb_lo : 1 ≤ (f128Exp b).toNat) (hb_hi : (f128Exp b).toNat < 32767)
    (hdiff : (f128Exp b).toNat ≤ (f128Exp a).toNat + 16381) :
    F128DivNoUnderflow a b := by
  have hunpack : ∀ x : BitVec 128, 1 ≤ (f128Exp x).toNat → (f128Exp x).toNat < 32767 →
      fpFormat128.unpackFp x = .finite x.msb (2 ^ 112 + (f128Mant x).toNat)
        (((f128Exp x).toNat : Int) - 16495) := by
    intro x hlo hhi
    rw [unpackFp_f128_eq]
    have hne1 : ((f128Exp x).toNat == 32767) = false := beq_false_of_ne (by omega)
    have hne0 : ((f128Exp x).toNat == 0) = false := beq_false_of_ne (by omega)
    simp only [hne1, hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  unfold F128DivNoUnderflow
  rw [hunpack a ha_lo ha_hi, hunpack b hb_lo hb_hi]
  have hfB : (f128Mant b).toNat < 2 ^ 112 := (f128Mant b).isLt
  have he_pos : 0 ≤ (((f128Exp a).toNat : Int) - 16495) -
      (((f128Exp b).toNat : Int) - 16495) + 16382 := by omega
  have he_ge1 : 1 ≤ ((((f128Exp a).toNat : Int) - 16495) -
      (((f128Exp b).toNat : Int) - 16495) + 16382).toNat := by omega
  simp only [he_pos, ↓reduceIte]
  have hpow2 : 2 ≤ 2 ^ ((((f128Exp a).toNat : Int) - 16495) -
      (((f128Exp b).toNat : Int) - 16495) + 16382).toNat := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) he_ge1; simpa using this
  have h1 : 2 ^ 112 + (f128Mant b).toNat < 2 * 2 ^ 112 := by omega
  have h2 : 2 * 2 ^ 112 ≤ (2 ^ 112 + (f128Mant a).toNat) * 2 := by omega
  have h3 := Nat.mul_le_mul_left (2 ^ 112 + (f128Mant a).toNat) hpow2
  omega

/-- Every pair of `binary64` values widened via `f64ToF128` satisfies `F128DivNoUnderflow`
    (since finite nonzero `binary64` values have unbiased exponents in `[-1074, 1023]`, so their
    quotient has magnitude at least `2^(-2098) > 2^(-16382)`). -/
public theorem f128DivNoUnderflow_of_f64ToF128 (x y : BitVec 64) :
    F128DivNoUnderflow (f64ToF128 x) (f64ToF128 y) := by
  by_cases hs : f128IsNaN (f64ToF128 x) = true ∨ f128IsNaN (f64ToF128 y) = true ∨
      f128IsInf (f64ToF128 x) = true ∨ f128IsInf (f64ToF128 y) = true ∨
      f128IsZero (f64ToF128 x) = true ∨ f128IsZero (f64ToF128 y) = true
  · exact f128DivNoUnderflow_of_special hs
  · -- Both `f64ToF128 x` and `f64ToF128 y` are normal with `f128Exp ∈ [15309, 17406]`
    have hexp_range : ∀ d : BitVec 64,
        f128IsNaN (f64ToF128 d) = false → f128IsInf (f64ToF128 d) = false →
        f128IsZero (f64ToF128 d) = false →
        15309 ≤ (f128Exp (f64ToF128 d)).toNat ∧ (f128Exp (f64ToF128 d)).toNat ≤ 17406 := by
      intro d hnan hinf hzero
      have hexp_pack : ∀ (s : Bool) (e m : Nat), e < 2 ^ 15 → m < 2 ^ 112 →
          (f128Exp ((if s then (1#128 <<< 127) else 0#128) ||| BitVec.ofNat 128 (e * 2 ^ 112 + m))).toNat = e := by
        intro s e m he hm
        unfold f128Exp
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        have hlt127 : e * 2 ^ 112 + m < 2 ^ 127 := by omega
        have hlt128 : e * 2 ^ 112 + m < 2 ^ 128 := by omega
        have hbv : (BitVec.ofNat 128 (e * 2 ^ 112 + m)).toNat = e * 2 ^ 112 + m := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128]
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_or, hbv]
          rw [Nat.mul_comm e, Nat.mul_add_div (by decide : 0 < 2 ^ 112), Nat.div_eq_of_lt hm,
            Nat.add_zero, Nat.mod_eq_of_lt he]
        · simp only [↓reduceIte, BitVec.toNat_or, hbv, show ((1#128 : BitVec 128) <<< 127).toNat = 2 ^ 127 by decide]
          have hor : (2 ^ 127 ||| (e * 2 ^ 112 + m)) = 2 ^ 127 + (e * 2 ^ 112 + m) := by
            have := Nat.shiftLeft_add_eq_or_of_lt (a := 1) hlt127
            rw [Nat.shiftLeft_eq, Nat.one_mul] at this; exact this.symm
          rw [hor, show 2 ^ 127 + (e * 2 ^ 112 + m) = 2 ^ 112 * (2 ^ 15 + e) + m by omega,
            Nat.mul_add_div (by decide : 0 < 2 ^ 112), Nat.div_eq_of_lt hm, Nat.add_zero,
            Nat.add_mod_left, Nat.mod_eq_of_lt he]
      unfold f64ToF128 at hnan hinf hzero ⊢
      have hexp_lt : (d.extractLsb' 52 11).toNat < 2048 := (d.extractLsb' 52 11).isLt
      have hmant_lt : (d.extractLsb' 0 52).toNat < 2 ^ 52 := (d.extractLsb' 0 52).isLt
      by_cases h0 : (d.extractLsb' 52 11).toNat = 0
      · simp only [beq_iff_eq.mpr h0, ↓reduceIte] at hnan hinf hzero ⊢
        by_cases hm0 : (d.extractLsb' 0 52).toNat = 0
        · simp only [beq_iff_eq.mpr hm0, ↓reduceIte] at hzero
          cases hmsb : d.msb <;>
            (simp only [hmsb, Bool.false_eq_true, ↓reduceIte] at hzero; exact absurd hzero (by decide))
        · simp only [beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte]
          have hlog_lt : Nat.log2 (d.extractLsb' 0 52).toNat < 52 := (Nat.log2_lt hm0).mpr hmant_lt
          have hnorm_lt : ((d.extractLsb' 0 52).toNat - 2 ^ Nat.log2 (d.extractLsb' 0 52).toNat) *
              2 ^ (112 - Nat.log2 (d.extractLsb' 0 52).toNat) < 2 ^ 112 := by
            have h2 := (Nat.log2_lt hm0).mp (Nat.lt_succ_self _)
            have hsub : (d.extractLsb' 0 52).toNat - 2 ^ Nat.log2 (d.extractLsb' 0 52).toNat <
                2 ^ Nat.log2 (d.extractLsb' 0 52).toNat := by rw [Nat.pow_succ] at h2; omega
            have hmul := Nat.mul_lt_mul_of_pos_right hsub (Nat.two_pow_pos (112 - Nat.log2 (d.extractLsb' 0 52).toNat))
            rwa [← Nat.pow_add, show Nat.log2 (d.extractLsb' 0 52).toNat + (112 - Nat.log2 (d.extractLsb' 0 52).toNat) = 112 by omega] at hmul
          rw [hexp_pack d.msb _ _ (by omega) hnorm_lt]; omega
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hnan hinf hzero ⊢
        by_cases h2047 : (d.extractLsb' 52 11).toNat = 2047
        · simp only [beq_iff_eq.mpr h2047, ↓reduceIte] at hnan hinf
          exfalso
          have hexp_max : (f128Exp ((if d.msb then (1#128 <<< 127) else 0#128) |||
              BitVec.ofNat 128 (0x7fff * 2 ^ 112 + (d.extractLsb' 0 52).toNat * 2 ^ 60))).toNat = 32767 :=
            hexp_pack d.msb 0x7fff _ (by decide) (by omega)
          have hexp_eq : f128Exp ((if d.msb then (1#128 <<< 127) else 0#128) |||
              BitVec.ofNat 128 (0x7fff * 2 ^ 112 + (d.extractLsb' 0 52).toNat * 2 ^ 60)) = 0x7fff#15 :=
            BitVec.eq_of_toNat_eq (by rw [hexp_max]; rfl)
          unfold f128IsNaN at hnan
          unfold f128IsInf at hinf
          rw [hexp_eq] at hnan hinf
          simp only [beq_self_eq_true, Bool.true_and, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hnan hinf
          exact hinf hnan
        · simp only [beq_false_of_ne h2047, Bool.false_eq_true, ↓reduceIte]
          rw [hexp_pack d.msb _ _ (by omega) (by omega)]; omega
    have hnot : ∀ b : Bool, b ≠ true → b = false := by intro b hb; cases b <;> simp_all
    have ⟨hx1, hx2⟩ := hexp_range x
      (hnot _ fun h => hs (Or.inl h))
      (hnot _ fun h => hs (Or.inr (Or.inr (Or.inl h))))
      (hnot _ fun h => hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have ⟨hy1, hy2⟩ := hexp_range y
      (hnot _ fun h => hs (Or.inr (Or.inl h)))
      (hnot _ fun h => hs (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      (hnot _ fun h => hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    exact f128DivNoUnderflow_of_normal_exp (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## 3. Private Stack-Punning, `bvClz`, & BitVec Helpers -/

private theorem bvClz_go_eq {n : Nat} (v : BitVec n) (k : Nat)
    (hk : k ≤ n) (hlt : v.toNat < 2 ^ k) (hpos : 0 < v.toNat) :
    bvClz.go v k = n - 1 - Nat.log2 v.toNat := by
  induction k with
  | zero => simp at hlt; omega
  | succ k ih =>
    unfold bvClz.go
    have hlog_lt : Nat.log2 v.toNat < k + 1 := (Nat.log2_lt (Nat.ne_of_gt hpos)).mpr hlt
    by_cases hbit : v.getLsbD k = true
    · simp only [hbit, ↓reduceIte]
      have hge : 2 ^ k ≤ v.toNat := by
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at hbit
        have hmod : v.toNat / 2 ^ k % 2 = 1 := of_decide_eq_true hbit
        have hdiv_pos : 1 ≤ v.toNat / 2 ^ k := by generalize v.toNat / 2 ^ k = q at hmod ⊢; omega
        have := Nat.mul_div_le v.toNat (2 ^ k)
        have := Nat.mul_le_mul_left (2 ^ k) hdiv_pos
        omega
      have hlog_ge : k ≤ Nat.log2 v.toNat := (Nat.le_log2 (Nat.ne_of_gt hpos)).mpr hge
      omega
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      have hlt_k : v.toNat < 2 ^ k := by
        have hfalse : v.toNat.testBit k = false := by
          rw [BitVec.getLsbD] at hbit; cases h : v.toNat.testBit k <;> simp_all
        have hdiv : v.toNat / 2 ^ k = 0 := by
          have h1 : v.toNat / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hlt)
          have hmod_ne : v.toNat / 2 ^ k % 2 ≠ 1 := by
            intro h1'; rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true h1'] at hfalse
            exact Bool.noConfusion hfalse
          generalize v.toNat / 2 ^ k = q at h1 hmod_ne ⊢; omega
        exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)).mp hdiv
      exact ih (by omega) hlt_k

private theorem bvClz64_eq_sub_log2 {v : BitVec 64} (hv : v ≠ 0#64) :
    bvClz v = 63 - Nat.log2 v.toNat := by
  have hpos : 0 < v.toNat := Nat.pos_of_ne_zero fun h0 => hv (BitVec.eq_of_toNat_eq (by simpa using h0))
  exact bvClz_go_eq v 64 (Nat.le_refl 64) v.isLt hpos

private theorem ptsTo_w128_split (a : BitVec 64) (v : BitVec 128) :
    ptsTo a .full (leBytes128 v) =
      ptsTo a .full (leBytes64 (v.extractLsb' 0 64)) ∗
      ptsTo (a + 8#64) .full (leBytes64 (v.extractLsb' 64 64)) := by
  have hv : v = v.extractLsb' 64 64 ++ v.extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h64 : i < 64
    · simp [h64]
    · simp [h64, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
  calc ptsTo a .full (leBytes128 v)
      = ptsTo a .full (leBytes64 (v.extractLsb' 0 64) ++ leBytes64 (v.extractLsb' 64 64)) := by
          rw [← AtomSep.Pure.leBytes128_append_64, ← hv]
    _ = ptsTo a .full (leBytes64 (v.extractLsb' 0 64)) ∗
          ptsTo (a + 8#64) .full (leBytes64 (v.extractLsb' 64 64)) := by
          simpa using ptsTo_append (addr := a) (dq := .full)
            (bs1 := leBytes64 (v.extractLsb' 0 64)) (bs2 := leBytes64 (v.extractLsb' 64 64)) (by simp)

private theorem ptsTo_pair64_merge (a : BitVec 64) (lo hi : BitVec 64) :
    ptsTo a .full (leBytes64 lo) ∗ ptsTo (a + 8#64) .full (leBytes64 hi) =
      ptsTo a .full (leBytes128 (hi ++ lo)) := by
  rw [AtomSep.Pure.leBytes128_append_64]
  simpa using (ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 lo) (bs2 := leBytes64 hi) (by simp)).symm

private theorem ptsTo_pair64_merge_enc (a a8 : BitVec 64) (h8 : a8 = a + 8#64)
    (lo hi : BitVec 64) (R : SepProp) :
    ptsTo a8 .full (Val.encodeLE .w64 (.int .w64 hi)) ∗
      ptsTo a .full (Val.encodeLE .w64 (.int .w64 lo)) ∗ R =
      ptsTo a .full (Val.encodeLE .w128 (.v128 (hi ++ lo))) ∗ R := by
  subst h8
  rw [show ptsTo (a + 8#64) .full (Val.encodeLE .w64 (.int .w64 hi)) ∗
      ptsTo a .full (Val.encodeLE .w64 (.int .w64 lo)) ∗ R =
      (ptsTo a .full (leBytes64 lo) ∗ ptsTo (a + 8#64) .full (leBytes64 hi)) ∗ R by sep_perm]
  rw [ptsTo_pair64_merge a lo hi]
  rfl

private theorem ptsTo_w128_split_enc (a a8 : BitVec 64) (h8 : a8 = a + 8#64) (v : BitVec 128) :
    ptsTo a .full (Val.encodeLE .w128 (.v128 v)) =
      ptsTo a .full (Val.encodeLE .w64 (.int .w64 (v.extractLsb' 0 64))) ∗
      ptsTo a8 .full (Val.encodeLE .w64 (.int .w64 (v.extractLsb' 64 64))) := by
  subst h8
  exact ptsTo_w128_split a v

/-! ## 4. ProofLib V5 (`MidProg`) Environment & Leaf Return Blocks -/

private def divEnvCtx (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := fun | 0 => pl.atomAddr cst16QnanCanonId | _ => pl.atomAddr divtf3CanonId
    callConvs := divtf3_ccTable
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False }

private def divMidProg : MidProg :=
  MidProg.add MidProg.empty 1 { fn := divtf3_l2, cc := 0 }

private def divV4Spec : V4CallSpec SepProp :=
  { cc := 0
    pre := fun args =>
      match args with
      | [.v128 _, .v128 _] => emp
      | _ => ⌜False⌝
    post := fun args rets =>
      match args, rets with
      | [.v128 a, .v128 b], [.v128 r] =>
          ⌜F128DivNoUnderflow a b → F128ResultEq (f128Div a b) r⌝
      | _, _ => ⌜False⌝ }

private abbrev divAlloca (ab : AllocaId → BitVec 64) : SepProp :=
  allocaRes divtf3_l2.allocas ab

private abbrev divMidCtx (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128) :
    MidBlockCtx arm64V4Arch .erased :=
  { prog := divMidProg
    ext := divEnvCtx pl
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := divtf3_l2
    ab := ab
    post := fun rets => |==> (allocaRes divtf3_l2.allocas ab ∗ divV4Spec.post [.v128 a, .v128 b] rets) }

private theorem rodata_qnan_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded cst16QnanCanonAtom pl ⊢
      ptsTo (pl.atomAddr cst16QnanCanonId) .discarded cst16QnanCanonAtom.bytes := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := cst16QnanCanonAtom) (pl := pl)
    (off := 0) (len := 16) (by decide) (by decide) (by decide)
  simpa [cst16QnanCanonAtom, cst16QnanCanonId] using h

private theorem decodeLE_qnan_bytes :
    Val.decodeLE .w128 (List.take MemW.w128.bytes (List.drop 0 cst16QnanCanonAtom.bytes)) =
      Val.v128 f128DefaultQNaN := by
  decide

private theorem f128IsNaN_of_quiet_bit {hi lo : BitVec 64}
    (hexp : (hi.extractLsb' 48 15) = 0x7fff#15) :
    f128IsNaN ((hi ||| 0x0000800000000000#64) ++ lo) = true := by
  unfold f128IsNaN f128Exp f128Mant
  have he : ((hi ||| 0x0000800000000000#64) ++ lo).extractLsb' 112 15 = 0x7fff#15 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_or,
      show ¬ (112 + i < 64) by omega, ↓reduceIte, show 112 + i - 64 = 48 + i by omega]
    have h0 : (0x0000800000000000#64 : BitVec 64).getLsbD (48 + i) = false := by
      rw [BitVec.getLsbD, show (0x0000800000000000#64 : BitVec 64).toNat = 2 ^ 47 by decide,
        Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    have h1 := congrArg (fun v : BitVec 15 => v.getLsbD i) hexp
    simp only [BitVec.getLsbD_extractLsb', hi_lt, decide_true, Bool.true_and] at h1
    simp [hi_lt, h0, h1]
  have hm : ((hi ||| 0x0000800000000000#64) ++ lo).extractLsb' 0 112 ≠ 0#112 := by
    intro h0
    have hb := congrArg (fun v : BitVec 112 => v.getLsbD 111) h0
    simp only [BitVec.getLsbD_extractLsb', show 111 < 112 by decide, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_append, show ¬ (111 < 64) by decide, ↓reduceIte,
      show 111 - 64 = 47 by decide, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hb
    have h47 : (0x0000800000000000#64 : BitVec 64).getLsbD 47 = true := by decide
    rw [h47, Bool.or_true] at hb
    exact Bool.noConfusion hb
  simp [he, hm]

/-- `B20`: load canonical QNaN from `.rodata` (`cst16QnanCanonAtom`) and return. -/
private theorem div_B20_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (hRes : F128DivNoUnderflow a b → f128IsNaN (f128Div a b) = true) :
    (ptsTo (pl.atomAddr cst16QnanCanonId) .discarded cst16QnanCanonAtom.bytes ∗ divAlloca ab) ⊢
      (divMidCtx onExit pl ab a b).wpBlk 20 [] := by
  have hQnan : F128DivNoUnderflow a b → F128ResultEq (f128Div a b) f128DefaultQNaN := by
    intro hNoUdf
    unfold F128ResultEq
    simp [hRes hNoUdf, show f128IsNaN f128DefaultQNaN = true by decide]
  prog_steps_block
  have hsym : (progArch arm64V4Arch .erased (divMidCtx onExit pl ab a b).prog
      (divMidCtx onExit pl ab a b).ext (divMidCtx onExit pl ab a b).cfg
      (divMidCtx onExit pl ab a b).onExit).symAddr (divMidCtx onExit pl ab a b).ext 0 =
      pl.atomAddr cst16QnanCanonId := rfl
  rw [hsym]
  prog_steps_block
  rw [decodeLE_qnan_bytes]
  dsimp only [divMidCtx, divV4Spec, divAlloca]
  ipm enter
  ipm frame!

/-- `B14`: return signed infinity `(sign ||| 0x7fff000000000000) ++ 0`. -/
private theorem div_B14_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signHi : BitVec 64)
    (hRes : F128DivNoUnderflow a b →
      F128ResultEq (f128Div a b) ((signHi ||| 0x7fff000000000000#64) ++ 0#64)) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 14 [.int .w64 signHi] := by
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [96, 8, 8, 144]
  prog_steps_block
  rw [ptsTo_pair64_merge_enc (ab 0 + 96#64) (ab 0 + 104#64) (by bv_omega)]
  prog_steps_block
  dsimp only [divMidCtx, divV4Spec]
  prog_reclaim
  ipm enter
  ipm frame!

/-- `B22`: return signed zero `signHi ++ 0`. -/
private theorem div_B22_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signHi : BitVec 64)
    (hRes : F128DivNoUnderflow a b → F128ResultEq (f128Div a b) (signHi ++ 0#64)) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 22 [.int .w64 signHi] := by
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [48, 8, 8, 192]
  prog_steps_block
  rw [ptsTo_pair64_merge_enc (ab 0 + 48#64) (ab 0 + 56#64) (by bv_omega)]
  prog_steps_block
  dsimp only [divMidCtx, divV4Spec]
  prog_reclaim
  ipm enter
  ipm frame!

/-- `B26`: return signed infinity `(signHi ||| 0x7fff000000000000) ++ 0`. -/
private theorem div_B26_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signHi : BitVec 64)
    (hRes : F128DivNoUnderflow a b →
      F128ResultEq (f128Div a b) ((signHi ||| 0x7fff000000000000#64) ++ 0#64)) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 26 [.int .w64 signHi] := by
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [32, 8, 8, 208]
  prog_steps_block
  rw [ptsTo_pair64_merge_enc (ab 0 + 32#64) (ab 0 + 40#64) (by bv_omega)]
  prog_steps_block
  dsimp only [divMidCtx, divV4Spec]
  prog_reclaim
  ipm enter
  ipm frame!

/-- `B31`: return signed min-normal `(signHi ||| 0x0001000000000000) ++ 0`. -/
private theorem div_B31_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signHi : BitVec 64)
    (hRes : F128DivNoUnderflow a b →
      F128ResultEq (f128Div a b) ((signHi ||| 0x0001000000000000#64) ++ 0#64)) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 31 [.int .w64 signHi] := by
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [128, 8, 8, 112]
  prog_steps_block
  rw [ptsTo_pair64_merge_enc (ab 0 + 128#64) (ab 0 + 136#64) (by bv_omega)]
  prog_steps_block
  dsimp only [divMidCtx, divV4Spec]
  prog_reclaim
  ipm enter
  ipm frame!

/-- `B34`: return signed infinity `(signHi ||| 0x7fff000000000000) ++ 0`. -/
private theorem div_B34_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signHi : BitVec 64)
    (hRes : F128DivNoUnderflow a b →
      F128ResultEq (f128Div a b) ((signHi ||| 0x7fff000000000000#64) ++ 0#64)) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 34 [.int .w64 signHi] := by
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [80, 8, 8, 160]
  prog_steps_block
  rw [ptsTo_pair64_merge_enc (ab 0 + 80#64) (ab 0 + 88#64) (by bv_omega)]
  prog_steps_block
  dsimp only [divMidCtx, divV4Spec]
  prog_reclaim
  ipm enter
  ipm frame!

/-- `B12`: return quieted `a` NaN. -/
private theorem div_B12_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128) (aLo aHi : BitVec 64)
    (hexp : aHi.extractLsb' 48 15 = 0x7fff#15)
    (hRes : F128DivNoUnderflow a b → f128IsNaN (f128Div a b) = true) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 12 [.int .w64 aLo, .int .w64 aHi] := by
  have hEq : F128DivNoUnderflow a b →
      F128ResultEq (f128Div a b) ((aHi ||| 0x0000800000000000#64) ++ aLo) := by
    intro hNoUdf; unfold F128ResultEq
    simp [hRes hNoUdf, f128IsNaN_of_quiet_bit hexp]
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [8, 8, 240]
  prog_steps_block
  rw [ptsTo_pair64_merge_enc (ab 0) (ab 0 + 8#64) rfl]
  prog_steps_block
  dsimp only [divMidCtx, divV4Spec]
  prog_reclaim
  ipm enter
  ipm frame!

/-- `B16`: return quieted `b` NaN. -/
private theorem div_B16_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128) (bLo bHi : BitVec 64)
    (hexp : bHi.extractLsb' 48 15 = 0x7fff#15)
    (hRes : F128DivNoUnderflow a b → f128IsNaN (f128Div a b) = true) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 16 [.int .w64 bLo, .int .w64 bHi] := by
  have hEq : F128DivNoUnderflow a b →
      F128ResultEq (f128Div a b) ((bHi ||| 0x0000800000000000#64) ++ bLo) := by
    intro hNoUdf; unfold F128ResultEq
    simp [hRes hNoUdf, f128IsNaN_of_quiet_bit hexp]
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [16, 8, 8, 224]
  prog_steps_block
  rw [ptsTo_pair64_merge_enc (ab 0 + 16#64) (ab 0 + 24#64) (by bv_omega)]
  prog_steps_block
  dsimp only [divMidCtx, divV4Spec]
  prog_reclaim
  ipm enter
  ipm frame!

/-- `B10`: underflow flush path (memory-safe; postcondition holds vacuously from `hFail`). -/
private theorem div_B10_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128) (signHi : BitVec 64)
    (hFail : ¬ F128DivNoUnderflow a b) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 10 [.int .w64 signHi, .int .w64 (ab 0 + 256#64)] := by
  have hVac : ∀ r, F128DivNoUnderflow a b → F128ResultEq (f128Div a b) r :=
    fun _ h => False.elim (hFail h)
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [144, 8, 8, 96]
  prog_steps_block
  rw [ptsTo_pair64_merge_enc (ab 0 + 144#64) (ab 0 + 152#64) (by bv_omega)]
  prog_steps_block
  dsimp only [divMidCtx, divV4Spec]
  prog_reclaim
  ipm enter
  ipm frame!
  exact hVac _

/-- `B24`: underflow `exp == 0` no-carry path (memory-safe; postcondition vacuous from `hFail`). -/
private theorem div_B24_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (p0 p1 p2 : BitVec 64) (hFail : ¬ F128DivNoUnderflow a b) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 24 [.int .w64 p0, .int .w64 p1, .int .w64 p2] := by
  have hVac : ∀ r, F128DivNoUnderflow a b → F128ResultEq (f128Div a b) r :=
    fun _ h => False.elim (hFail h)
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [112, 8, 8, 128]
  prog_steps_block
  rw [ptsTo_pair64_merge_enc (ab 0 + 112#64) (ab 0 + 120#64) (by bv_omega)]
  prog_steps_block
  dsimp only [divMidCtx, divV4Spec]
  prog_reclaim
  ipm enter
  ipm frame!
  exact hVac _

/-- `B25`: underflow shift path (memory-safe; postcondition vacuous from `hFail`). -/
private theorem div_B25_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (p0 p1 p2 p3 p4 p5 p6 p7 p9 : BitVec 64) (hFail : ¬ F128DivNoUnderflow a b) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 25
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 p7, .int .w64 (ab 0 + 256#64), .int .w64 p9] := by
  have hVac : ∀ r, F128DivNoUnderflow a b → F128ResultEq (f128Div a b) r :=
    fun _ h => False.elim (hFail h)
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [160, 8, 8, 80]
  prog_steps_block
  rw [ptsTo_pair64_merge_enc (ab 0 + 160#64) (ab 0 + 168#64) (by bv_omega)]
  prog_steps_block
  dsimp only [divMidCtx, divV4Spec]
  prog_reclaim
  ipm enter
  ipm frame!
  exact hVac _

/-! ## 5. Stage 1: Rounding, Packing, Overflow, & Underflow (`B7`, `B8`, `B9`, `B17`, `B23`) -/

private theorem bv_append_congr {a1 a2 b1 b2 : BitVec 64} (ha : a1 = a2) (hb : b1 = b2) :
    a1 ++ b1 = a2 ++ b2 := by
  rw [ha, hb]

private theorem f128ResultEq_of_eq {exp act : BitVec 128} (h : act = exp) :
    F128ResultEq exp act := by
  subst h; unfold F128ResultEq; split
  · assumption
  · rfl

private theorem f128_packNat_eq_append (s : Bool) (e frac : Nat) (he : e < 2 ^ 15) (hf : frac < 2 ^ 112) :
    BitVec.ofNat 128 (fpFormat128.packNat s e frac) =
      (BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + e * 2 ^ 48 + frac / 2 ^ 64)) ++
      (BitVec.ofNat 64 (frac % 2 ^ 64)) := by
  have hlo : frac % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hhi_lt : (if s then 2 ^ 63 else 0) + e * 2 ^ 48 + frac / 2 ^ 64 < 2 ^ 64 := by
    have : frac / 2 ^ 64 < 2 ^ 48 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr (by omega)
    cases s <;> simp <;> omega
  have h127_mul : (2 ^ 127 : Nat) = 2 ^ 15 * 2 ^ 112 := by decide
  have hpack : fpFormat128.packNat s e frac =
      ((if s then 2 ^ 63 else 0) + e * 2 ^ 48 + frac / 2 ^ 64) * 2 ^ 64 + frac % 2 ^ 64 := by
    unfold AsmCore.FpFormat.packNat
    simp only [show fpFormat128.expBits = 15 by decide, show fpFormat128.fracBits = 112 by decide,
      show (1 <<< 15 : Nat) = 2 ^ 15 by decide, show (1 <<< 112 : Nat) = 2 ^ 112 by decide,
      show (1 <<< (15 + 112) : Nat) = 2 ^ 127 by decide,
      Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hf, Nat.shiftLeft_eq]
    have hor1 : (if s = true then 2 ^ 127 else 0) ||| e * 2 ^ 112 =
        (if s then 2 ^ 127 else 0) + e * 2 ^ 112 := by
      cases s
      · simp
      · have h1 : e * 2 ^ 112 < 2 ^ 127 := by
          rw [h127_mul]; exact Nat.mul_lt_mul_of_pos_right he (by decide)
        have := Nat.shiftLeft_add_eq_or_of_lt (a := 1) h1
        rw [Nat.shiftLeft_eq, Nat.one_mul] at this; simpa using this.symm
    have hor2 : ((if s then 2 ^ 127 else 0) + e * 2 ^ 112) ||| frac =
        (if s then 2 ^ 127 else 0) + e * 2 ^ 112 + frac := by
      have hdiv : (if s then 2 ^ 127 else 0) + e * 2 ^ 112 =
          ((if s then 2 ^ 15 else 0) + e) * 2 ^ 112 := by
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        · simp only [↓reduceIte]; rw [Nat.add_mul, h127_mul]
      rw [hdiv]
      have := Nat.shiftLeft_add_eq_or_of_lt (a := (if s then 2 ^ 15 else 0) + e) hf
      rw [Nat.shiftLeft_eq] at this; exact this.symm
    rw [hor1, hor2]
    have hdm := Nat.div_add_mod frac (2 ^ 64)
    have h112 : (2 ^ 112 : Nat) = 2 ^ 48 * 2 ^ 64 := by decide
    have h127 : (2 ^ 127 : Nat) = 2 ^ 63 * 2 ^ 64 := by decide
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
    · rw [Nat.add_mul, Nat.mul_assoc, ← h112]; omega
    · rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, ← h112, ← h127]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    hpack, Nat.mod_eq_of_lt hhi_lt, Nat.mod_eq_of_lt hlo, Nat.shiftLeft_eq]
  have hlt128 : ((if s then 2 ^ 63 else 0) + e * 2 ^ 48 + frac / 2 ^ 64) * 2 ^ 64 + frac % 2 ^ 64 < 2 ^ 128 := by
    have h64 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
    have h1 := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_sub_one_of_lt hhi_lt)
    rw [Nat.sub_mul, Nat.one_mul, ← h64] at h1
    omega
  rw [Nat.mod_eq_of_lt hlt128]
  have := Nat.shiftLeft_add_eq_or_of_lt (a := (if s then 2 ^ 63 else 0) + e * 2 ^ 48 + frac / 2 ^ 64) hlo
  rw [Nat.shiftLeft_eq] at this; exact this

private theorem bv64_sign_or_exp (s : Bool) (e : Nat) (he : e < 2 ^ 15) :
    ((if s then 0x8000000000000000#64 else 0#64) ||| BitVec.ofNat 64 (e * 2 ^ 48)) =
      BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + e * 2 ^ 48) := by
  have he_lt : e * 2 ^ 48 < 2 ^ 63 := by
    have h63 : (2 ^ 63 : Nat) = 2 ^ 15 * 2 ^ 48 := by decide
    rw [h63]; exact Nat.mul_lt_mul_of_pos_right he (by decide)
  apply BitVec.eq_of_toNat_eq
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_or, Nat.zero_add]
  · simp only [↓reduceIte, BitVec.toNat_or, BitVec.toNat_ofNat,
      show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 by decide,
      Nat.mod_eq_of_lt (show e * 2 ^ 48 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 ^ 63 + e * 2 ^ 48 < 2 ^ 64 by omega)]
    have := Nat.shiftLeft_add_eq_or_of_lt (a := 1) he_lt
    rw [Nat.shiftLeft_eq, Nat.one_mul] at this; exact this.symm

private theorem f128_packInf_eq_append (s : Bool) :
    BitVec.ofNat 128 (fpFormat128.packInf s) =
      ((if s then 0x8000000000000000#64 else 0#64) ||| 0x7fff000000000000#64) ++ 0#64 := by
  unfold AsmCore.FpFormat.packInf
  rw [show fpFormat128.maxExp = 32767 by decide, f128_packNat_eq_append s 32767 0 (by decide) (by decide)]
  refine bv_append_congr ?_ rfl
  rw [show (0x7fff000000000000#64 : BitVec 64) = BitVec.ofNat 64 (32767 * 2 ^ 48) by rfl,
    bv64_sign_or_exp s 32767 (by decide)]

private theorem f128_packZero_eq_append (s : Bool) :
    BitVec.ofNat 128 (fpFormat128.packZero s) =
      (if s then 0x8000000000000000#64 else 0#64) ++ 0#64 := by
  unfold AsmCore.FpFormat.packZero
  rw [f128_packNat_eq_append s 0 0 (by decide) (by decide)]
  refine bv_append_congr ?_ rfl
  cases s <;> rfl

private theorem f128_packMinNorm_eq_append (s : Bool) :
    BitVec.ofNat 128 (fpFormat128.packNat s 1 0) =
      ((if s then 0x8000000000000000#64 else 0#64) ||| 0x0001000000000000#64) ++ 0#64 := by
  rw [f128_packNat_eq_append s 1 0 (by decide) (by decide)]
  refine bv_append_congr ?_ rfl
  rw [show (0x0001000000000000#64 : BitVec 64) = BitVec.ofNat 64 (1 * 2 ^ 48) by rfl,
    bv64_sign_or_exp s 1 (by decide)]

private theorem fpProcessNaNs2_none_of_not_nan {a b : BitVec 128}
    (ha : ∀ sig, fpFormat128.unpackFp a ≠ .nan sig)
    (hb : ∀ sig, fpFormat128.unpackFp b ≠ .nan sig) :
    fpProcessNaNs2 fpFormat128 a b = none := by
  unfold fpProcessNaNs2
  cases ha' : fpFormat128.unpackFp a <;> cases hb' : fpFormat128.unpackFp b <;>
    first | rfl | exact absurd ha' (ha _) | exact absurd hb' (hb _)

private structure DivFinInv (a b : BitVec 128) where
  sA : Bool
  sigA : Nat
  expA : Int
  sB : Bool
  sigB : Nat
  expB : Int
  sa : Nat
  sb : Nat
  ha : fpFormat128.unpackFp a = .finite sA sigA expA
  hb : fpFormat128.unpackFp b = .finite sB sigB expB
  hsa : sa ≤ 112
  hsb : sb ≤ 112
  hA_lo : 2 ^ 112 ≤ sigA * 2 ^ sa
  hA_hi : sigA * 2 ^ sa < 2 ^ 113
  hB_lo : 2 ^ 112 ≤ sigB * 2 ^ sb
  hB_hi : sigB * 2 ^ sb < 2 ^ 113
  heA_lo : (-16494 : Int) ≤ expA
  heA_hi : expA ≤ 16271
  heB_lo : (-16494 : Int) ≤ expB
  heB_hi : expB ≤ 16271

private structure DivPostCoreInv (a b : BitVec 128) extends DivFinInv a b where
  q : Nat
  rem : Nat
  s : Nat
  expS : Int
  hs : s = 112 ∨ s = 113
  hq_lo : 2 ^ 112 ≤ q
  hq_hi : q < 2 ^ 113
  hrem_eq : q * (sigB * 2 ^ sb) + rem = (sigA * 2 ^ sa) * 2 ^ s
  hrem_hi : 2 * rem < 3 * (sigB * 2 ^ sb)
  hrem_ne : 2 * rem ≠ sigB * 2 ^ sb
  hexpS : expS = (expA - Int.ofNat sa) - (expB - Int.ofNat sb) + 112 - Int.ofNat s

private def DivPostCoreInv.signOut {a b : BitVec 128} (_inv : DivPostCoreInv a b) : Bool :=
  a.msb != b.msb

private def DivPostCoreInv.signHi {a b : BitVec 128} (inv : DivPostCoreInv a b) : BitVec 64 :=
  if inv.signOut then 0x8000000000000000#64 else 0#64

private def DivPostCoreInv.roundBit {a b : BitVec 128} (inv : DivPostCoreInv a b) : Nat :=
  if inv.sigB * 2 ^ inv.sb ≤ 2 * inv.rem then 1 else 0

private theorem DivPostCoreInv.expS_bounds {a b : BitVec 128} (inv : DivPostCoreInv a b) :
    (-32900 : Int) ≤ inv.expS ∧ inv.expS ≤ 32900 := by
  have := inv.hexpS; have := inv.hsa; have := inv.hsb; have := inv.hs
  have := inv.heA_lo; have := inv.heA_hi; have := inv.heB_lo; have := inv.heB_hi
  simp only [Int.ofNat_eq_natCast] at *; rcases inv.hs with h | h <;> omega

private theorem DivPostCoreInv.f128Div_spec {a b : BitVec 128} (inv : DivPostCoreInv a b)
    (hNoUdf : F128DivNoUnderflow a b) :
    (-16383 : Int) ≤ inv.expS ∧
    (inv.expS = -16383 → inv.q = 2 ^ 113 - 1 ∧ inv.sigB * 2 ^ inv.sb ≤ inv.rem) ∧
    f128Div a b = BitVec.ofNat 128
      (if 16384 ≤ inv.expS then
        fpFormat128.packInf inv.signOut
      else if inv.expS = -16383 then
        fpFormat128.packNat inv.signOut 1 0
      else if inv.q + inv.roundBit = 2 ^ 113 then
        if inv.expS = 16383 then fpFormat128.packInf inv.signOut
        else fpFormat128.packNat inv.signOut (inv.expS + 16384).toNat 0
      else
        fpFormat128.packNat inv.signOut (inv.expS + 16383).toNat (inv.q + inv.roundBit - 2 ^ 112)) := by
  unfold F128DivNoUnderflow at hNoUdf
  rw [inv.ha, inv.hb] at hNoUdf
  have hmain := DivPure.fpRoundDyadicRN_div_of_divCore (signOut := inv.signOut)
    inv.hsa inv.hsb inv.hs inv.hB_lo inv.hB_hi inv.hq_lo inv.hq_hi
    inv.hrem_eq inv.hrem_hi inv.hrem_ne inv.hexpS hNoUdf
  refine ⟨hmain.1, hmain.2.1, ?_⟩
  unfold f128Div fpDivRN
  have hpn : fpProcessNaNs2 fpFormat128 a b = none :=
    fpProcessNaNs2_none_of_not_nan (fun _ h => by rw [inv.ha] at h; exact AsmCore.UnpackedFp.noConfusion h)
      (fun _ h => by rw [inv.hb] at h; exact AsmCore.UnpackedFp.noConfusion h)
  rw [hpn, inv.ha, inv.hb]
  dsimp only [DivPostCoreInv.signOut, DivPostCoreInv.roundBit] at hmain ⊢
  simp only [show 2 * fpFormat128.fracBits + 4 = 228 by decide]
  exact congrArg (BitVec.ofNat 128) hmain.2.2

private theorem twoRem_pair_eq {remLo remHi : BitVec 64} {rem : Nat}
    (hRem : remHi.toNat * 2 ^ 64 + remLo.toNat = rem) (h2rem_lt : 2 * rem < 2 ^ 128) :
    ((remLo >>> 63) ||| (remHi <<< 1)).toNat * 2 ^ 64 + (remLo <<< 1).toNat = 2 * rem := by
  have hremLo : remLo.toNat < 2 ^ 64 := remLo.isLt
  have hremHi : remHi.toNat < 2 ^ 63 := by
    have h63 : (2 ^ 128 : Nat) = 2 * (2 ^ 63 * 2 ^ 64) := by decide
    omega
  have hlo : (remLo <<< 1).toNat = (2 * remLo.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  have hbit : (remLo >>> 63).toNat = remLo.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hhi1 : (remHi <<< 1).toNat = 2 * remHi.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hor : ((remLo >>> 63) ||| (remHi <<< 1)).toNat = 2 * remHi.toNat + remLo.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_or, Nat.or_comm, hhi1, hbit]
    have hb : remLo.toNat / 2 ^ 63 < 2 ^ 1 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 63)).mpr (by omega)
    have := Nat.shiftLeft_add_eq_or_of_lt (a := remHi.toNat) hb
    rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm] at this; omega
  rw [hor, hlo]
  have h64 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
  have hdm : 2 * remLo.toNat = (remLo.toNat / 2 ^ 63) * 2 ^ 64 + (2 * remLo.toNat) % 2 ^ 64 := by
    have h1 := Nat.div_add_mod remLo.toNat (2 ^ 63)
    have h2 := Nat.mod_lt remLo.toNat (by decide : 0 < 2 ^ 63)
    have h3 : (2 * remLo.toNat) % 2 ^ 64 = 2 * (remLo.toNat % 2 ^ 63) := by
      rw [h64, Nat.mul_mod_mul_left]
    rw [h3, h64]; omega
  calc (2 * remHi.toNat + remLo.toNat / 2 ^ 63) * 2 ^ 64 + (2 * remLo.toNat) % 2 ^ 64
      = 2 * (remHi.toNat * 2 ^ 64) + ((remLo.toNat / 2 ^ 63) * 2 ^ 64 + (2 * remLo.toNat) % 2 ^ 64) := by
          rw [Nat.add_mul]; ac_rfl
    _ = 2 * (remHi.toNat * 2 ^ 64 + remLo.toNat) := by rw [← hdm, Nat.mul_add]
    _ = 2 * rem := by rw [hRem]

private theorem sbbBorrow_pair_iff (aHi aLo bHi bLo : BitVec 64) :
    evalSbbBorrow .w64 aHi bHi (BitVec.ult aLo bLo) =
      decide (aHi.toNat * 2 ^ 64 + aLo.toNat < bHi.toNat * 2 ^ 64 + bLo.toNat) := by
  unfold evalSbbBorrow BitVec.ult
  have haLo : aLo.toNat < 2 ^ 64 := aLo.isLt
  have hbLo : bLo.toNat < 2 ^ 64 := bLo.isLt
  apply Bool.eq_iff_iff.mpr
  by_cases hlt : aLo.toNat < bLo.toNat <;> simp [hlt] <;> omega

/-- `B9`: `expS ≤ -16384` underflow branch (contradicts `F128DivNoUnderflow`). -/
private theorem div_B9_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (p0 p1 p2 p3 p4 p5 p6 p8 : BitVec 64) (hFail : ¬ F128DivNoUnderflow a b) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 9
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 p6, .int .w64 (ab 0 + 256#64), .int .w64 p8] := by
  prog_steps_block
  prog_branch
  · exact div_B25_ok onExit pl ab a b _ _ _ _ _ _ _ _ _ hFail
  · exact div_B10_ok onExit pl ab a b _ hFail

/-- `B23`: `writtenExponent == 0` (`expS = -16383`) boundary check. -/
private theorem div_B23_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (inv : DivPostCoreInv a b) (hexp : inv.expS = -16383)
    (sigBLo remLo remHi sigBHi qLo qHi : BitVec 64)
    (hSigB : sigBHi.toNat * 2 ^ 64 + sigBLo.toNat = inv.sigB * 2 ^ inv.sb)
    (hRem : remHi.toNat * 2 ^ 64 + remLo.toNat = inv.rem)
    (hQ : qHi.toNat * 2 ^ 64 + qLo.toNat = inv.q) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 23
      [.int .w64 inv.signHi, .int .w64 sigBLo, .int .w64 remLo, .int .w64 remHi,
       .int .w64 sigBHi, .int .w64 qLo, .int .w64 qHi] := by
  have h2rem_lt : 2 * inv.rem < 2 ^ 128 := by
    have := inv.hrem_hi; have := inv.hB_hi; omega
  have htwoRem := twoRem_pair_eq hRem h2rem_lt
  prog_steps_block
  by_cases hCarry :
      ((if (!evalOvfPred .addU .w64 qLo
            ((if (!evalSbbBorrow .w64 sigBHi ((remLo >>> 63) ||| (remHi <<< 1))
                (BitVec.ult sigBLo (remLo <<< 1))) = true then 0#32 else 1#32).zeroExtend 64)) = true
          then qHi &&& 0x0000ffffffffffff#64
          else (qHi &&& 0x0000ffffffffffff#64) + 1#64) >>> 48 != 0#64) = true
  · simp only [hCarry, ↓reduceIte]
    apply div_B31_ok
    intro hNoUdf
    have hspec := (inv.f128Div_spec hNoUdf).2.2
    rw [hexp] at hspec
    simp only [show ¬ (16384 ≤ (-16383 : Int)) by decide, ↓reduceIte] at hspec
    exact f128ResultEq_of_eq (by rw [hspec, f128_packMinNorm_eq_append]; rfl)
  · simp only [hCarry]
    have hFail : ¬ F128DivNoUnderflow a b := by
      intro hNoUdf
      have ⟨hq_top, hrem_ge⟩ := (inv.f128Div_spec hNoUdf).2.1 hexp
      have hqLo : qLo = BitVec.allOnes 64 := by
        apply BitVec.eq_of_toNat_eq
        have hqLo_lt : qLo.toNat < 2 ^ 64 := qLo.isLt
        rw [BitVec.toNat_allOnes]; omega
      have hqHi : (qHi &&& 0x0000ffffffffffff#64) = 0x0000ffffffffffff#64 := by
        apply BitVec.eq_of_toNat_eq
        have hqLo_lt : qLo.toNat < 2 ^ 64 := qLo.isLt
        rw [BitVec.toNat_and, show (0x0000ffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]
        have : qHi.toNat = 2 ^ 49 - 1 := by omega
        rw [this]
      have hsbb : evalSbbBorrow .w64 sigBHi ((remLo >>> 63) ||| (remHi <<< 1))
          (BitVec.ult sigBLo (remLo <<< 1)) = true := by
        rw [sbbBorrow_pair_iff, htwoRem, hSigB]
        have := inv.hB_lo
        exact decide_eq_true (by omega)
      simp only [hsbb, hqLo, hqHi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCarry
      exact hCarry (by decide)
    exact div_B24_ok onExit pl ab a b _ _ _ hFail

/-- `B8`: `expS ≤ -16383`, splits `writtenExponent == 0` (`B23`) vs `expS ≤ -16384` (`B9`). -/
private theorem div_B8_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (inv : DivPostCoreInv a b) (hexp_le : inv.expS ≤ -16383)
    (sigBLo remLo remHi sigBHi qLo qHi : BitVec 64)
    (hSigB : sigBHi.toNat * 2 ^ 64 + sigBLo.toNat = inv.sigB * 2 ^ inv.sb)
    (hRem : remHi.toNat * 2 ^ 64 + remLo.toNat = inv.rem)
    (hQ : qHi.toNat * 2 ^ 64 + qLo.toNat = inv.q) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 8
      [.int .w64 inv.signHi, .int .w64 sigBLo, .int .w64 remLo, .int .w64 remHi,
       .int .w64 sigBHi, .int .w64 ((BitVec.ofInt 32 inv.expS).zeroExtend 64),
       .int .w64 ((BitVec.ofInt 32 inv.expS + 0x3fff#32).zeroExtend 64),
       .int .w64 qLo, .int .w64 (ab 0 + 256#64), .int .w64 qHi] := by
  have ⟨hlo, hhi⟩ := inv.expS_bounds
  prog_steps_block
  split
  · rename_i hzero
    have hexp : inv.expS = -16383 := by
      have h1 : BitVec.ofInt 32 (inv.expS + 16383) = 0#32 := by
        simpa [BitVec.ofInt_add] using hzero
      have h2 := congrArg BitVec.toInt h1
      rw [BitVec.toInt_ofInt, show BitVec.toInt 0#32 = 0 by decide] at h2
      have hb : (inv.expS + 16383).bmod (2 ^ 32) = inv.expS + 16383 :=
        Int.bmod_eq_of_le (by omega) (by omega)
      omega
    exact div_B23_ok onExit pl ab a b inv hexp sigBLo remLo remHi sigBHi qLo qHi hSigB hRem hQ
  · rename_i hnz
    have hFail : ¬ F128DivNoUnderflow a b := by
      intro hNoUdf
      have hge := (inv.f128Div_spec hNoUdf).1
      have hexp : inv.expS = -16383 := by omega
      apply hnz
      rw [hexp]; decide
    exact div_B9_ok onExit pl ab a b _ _ _ _ _ _ _ _ hFail

private theorem div_B17_sum_hi {signOut : Bool} {we rb : Nat} {qLo qHi : BitVec 64}
    (hwe : we ≤ 32766) (hrb : rb ≤ 1) (hqHi_lo : 2 ^ 48 ≤ qHi.toNat) (hqHi_hi : qHi.toNat < 2 ^ 49) :
    (evalAdc .w64 (BitVec.ofNat 64 we <<< 48)
      ((qHi &&& 0x0000ffffffffffff#64) ||| (if signOut then 0x8000000000000000#64 else 0#64))
      (evalOvfPred .addU .w64 qLo (BitVec.ofNat 64 rb))).toNat =
      (if signOut then 2 ^ 63 else 0) + we * 2 ^ 48 + (qHi.toNat - 2 ^ 48) +
        (qLo.toNat + rb) / 2 ^ 64 := by
  have hqLo_lt : qLo.toNat < 2 ^ 64 := qLo.isLt
  have hqHi_mask : (qHi &&& 0x0000ffffffffffff#64).toNat = qHi.toNat - 2 ^ 48 := by
    rw [BitVec.toNat_and, show (0x0000ffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hrb_toNat : (BitVec.ofNat 64 rb).toNat = rb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hor_hi : ((qHi &&& 0x0000ffffffffffff#64) ||| (if signOut then 0x8000000000000000#64 else 0#64)).toNat =
      (if signOut then 2 ^ 63 else 0) + (qHi.toNat - 2 ^ 48) := by
    rw [BitVec.toNat_or, hqHi_mask]
    cases signOut
    · simp
    · simp only [↓reduceIte, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 by decide]
      rw [Nat.or_comm]
      have hlt63 : qHi.toNat - 2 ^ 48 < 2 ^ 63 := by omega
      have := Nat.shiftLeft_add_eq_or_of_lt (a := 1) hlt63
      rw [Nat.shiftLeft_eq, Nat.one_mul] at this; exact this.symm
  have hmul_le : we * 2 ^ 48 ≤ 32766 * 2 ^ 48 := Nat.mul_le_mul_right (2 ^ 48) hwe
  have hwExp_shl : (BitVec.ofNat 64 we <<< 48).toNat = we * 2 ^ 48 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  simp only [evalAdc, evalOvfPred, W.bits, BitVec.toNat_add, hwExp_shl, hor_hi, hrb_toNat, BitVec.toNat_ofNat]
  have hcarry : (if decide (2 ^ 64 ≤ qLo.toNat + rb) = true then 1 else 0) % 2 ^ 64 =
      (qLo.toNat + rb) / 2 ^ 64 := by
    by_cases hc : 2 ^ 64 ≤ qLo.toNat + rb
    · have hdiv : (qLo.toNat + rb) / 2 ^ 64 = 1 := by omega
      simp [hc, hdiv]
    · have hdiv : (qLo.toNat + rb) / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
      simp [hc, hdiv]
  rw [hcarry]
  have hdiv_le : (qLo.toNat + rb) / 2 ^ 64 ≤ 1 := by omega
  have htot_lt : we * 2 ^ 48 + ((if signOut then 2 ^ 63 else 0) + (qHi.toNat - 2 ^ 48)) +
      (qLo.toNat + rb) / 2 ^ 64 < 2 ^ 64 := by
    cases signOut <;> simp <;> omega
  have hmid_lt : we * 2 ^ 48 + ((if signOut then 2 ^ 63 else 0) + (qHi.toNat - 2 ^ 48)) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) htot_lt
  rw [Nat.mod_eq_of_lt hmid_lt, Nat.mod_eq_of_lt htot_lt,
    ← Nat.add_assoc (we * 2 ^ 48), Nat.add_comm (we * 2 ^ 48) (if signOut then 2 ^ 63 else 0)]

private theorem div_B17_carry_limbs {q rb : Nat} {qLo qHi : BitVec 64}
    (hq_hi : q < 2 ^ 113) (hrb : rb ≤ 1)
    (hQ : qHi.toNat * 2 ^ 64 + qLo.toNat = q) (htop : q + rb = 2 ^ 113) :
    qLo.toNat = 2 ^ 64 - 1 ∧ rb = 1 ∧ qHi.toNat = 2 ^ 49 - 1 := by
  have hqLo_lt : qLo.toNat < 2 ^ 64 := qLo.isLt
  have h113 : (2 ^ 113 : Nat) = 2 ^ 49 * 2 ^ 64 := by decide
  have hrb1 : rb = 1 := by omega
  have hq_eq : q = 2 ^ 49 * 2 ^ 64 - 1 := by rw [← h113]; omega
  have hqHi_lt : qHi.toNat < 2 ^ 49 := by
    have : qHi.toNat * 2 ^ 64 < 2 ^ 49 * 2 ^ 64 := by rw [← h113]; omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hqHi_eq : qHi.toNat = 2 ^ 49 - 1 := by
    apply Classical.byContradiction; intro hne
    have hle2 : qHi.toNat ≤ 2 ^ 49 - 2 := by omega
    have h2 := Nat.mul_le_mul_right (2 ^ 64) hle2
    rw [Nat.sub_mul, ← h113] at h2
    omega
  rw [hqHi_eq, Nat.sub_mul, Nat.one_mul, ← h113] at hQ
  refine ⟨by omega, hrb1, hqHi_eq⟩

private theorem f128_packNat_zero_eq_append (s : Bool) (e : Nat) (he : e < 2 ^ 15) :
    BitVec.ofNat 128 (fpFormat128.packNat s e 0) =
      (BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + e * 2 ^ 48)) ++ 0#64 := by
  rw [f128_packNat_eq_append s e 0 he (Nat.two_pow_pos 112)]
  exact bv_append_congr (congrArg (BitVec.ofNat 64) (by rw [Nat.zero_div, Nat.add_zero])) rfl

private theorem div_B17_pack_nat_carry {signOut : Bool} {we q rb : Nat} {qLo qHi : BitVec 64}
    (hwe_hi : we ≤ 32766)
    (hq_hi : q < 2 ^ 113) (hrb : rb ≤ 1)
    (hQ : qHi.toNat * 2 ^ 64 + qLo.toNat = q) (htop : q + rb = 2 ^ 113) :
    (evalAdc .w64 (BitVec.ofNat 64 we <<< 48)
      ((qHi &&& 0x0000ffffffffffff#64) ||| (if signOut then 0x8000000000000000#64 else 0#64))
      (evalOvfPred .addU .w64 qLo (BitVec.ofNat 64 rb)) ++ (qLo + BitVec.ofNat 64 rb)) =
      BitVec.ofNat 128
        (if we = 32766 then fpFormat128.packInf signOut
        else fpFormat128.packNat signOut (we + 1) 0) := by
  have ⟨hqLo, hrb1, hqHi⟩ := div_B17_carry_limbs hq_hi hrb hQ htop
  subst hrb1
  have hrhs : (if we = 32766 then fpFormat128.packInf signOut
      else fpFormat128.packNat signOut (we + 1) 0) = fpFormat128.packNat signOut (we + 1) 0 := by
    by_cases hmax : we = 32766
    · subst hmax; simp only [↓reduceIte]; rfl
    · simp only [hmax, ↓reduceIte]
  rw [hrhs, f128_packNat_zero_eq_append signOut (we + 1) (by omega)]
  have hsum_hi := div_B17_sum_hi (signOut := signOut) (we := we) (rb := 1) (qLo := qLo) (qHi := qHi)
    hwe_hi (by omega) (by omega) (by omega)
  have hcarry_val : (qHi.toNat - 2 ^ 48) + (qLo.toNat + 1) / 2 ^ 64 = 2 ^ 48 := by
    rw [hqHi, hqLo, Nat.sub_add_cancel (by decide : 1 ≤ 2 ^ 64), Nat.div_self (by decide : 0 < 2 ^ 64)]
  have hhi_eq : (evalAdc .w64 (BitVec.ofNat 64 we <<< 48)
      ((qHi &&& 0x0000ffffffffffff#64) ||| (if signOut then 0x8000000000000000#64 else 0#64))
      (evalOvfPred .addU .w64 qLo (BitVec.ofNat 64 1))).toNat =
      (if signOut then 2 ^ 63 else 0) + (we + 1) * 2 ^ 48 := by
    rw [hsum_hi, Nat.add_assoc _ (qHi.toNat - 2 ^ 48), hcarry_val, Nat.add_assoc, Nat.add_mul, Nat.one_mul]
  have hlo_eq : (qLo + BitVec.ofNat 64 1).toNat = 0 := by
    rw [BitVec.toNat_add, hqLo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
      Nat.sub_add_cancel (by decide : 1 ≤ 2 ^ 64), Nat.mod_self]
  have hhi_lt : (if signOut then 2 ^ 63 else 0) + (we + 1) * 2 ^ 48 < 2 ^ 64 := by
    have h1 : (we + 1) * 2 ^ 48 ≤ 32767 * 2 ^ 48 := Nat.mul_le_mul_right (2 ^ 48) (by omega)
    have h2 : 2 ^ 63 + 32767 * 2 ^ 48 < 2 ^ 64 := by decide
    have h0 : (if signOut then 2 ^ 63 else 0) ≤ 2 ^ 63 := by cases signOut <;> simp
    exact Nat.lt_of_le_of_lt (Nat.add_le_add h0 h1) h2
  refine bv_append_congr (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_)
  · refine hhi_eq.trans ?_
    rw [BitVec.toNat_ofNat (w := 64)]
    exact (Nat.mod_eq_of_lt hhi_lt).symm
  · exact hlo_eq.trans rfl

private theorem div_B17_pack_nat_normal {signOut : Bool} {we q rb : Nat} {qLo qHi : BitVec 64}
    (hwe_hi : we ≤ 32766)
    (hq_lo : 2 ^ 112 ≤ q) (hq_hi : q < 2 ^ 113) (hrb : rb ≤ 1)
    (hQ : qHi.toNat * 2 ^ 64 + qLo.toNat = q) (hnot : q + rb ≠ 2 ^ 113) :
    (evalAdc .w64 (BitVec.ofNat 64 we <<< 48)
      ((qHi &&& 0x0000ffffffffffff#64) ||| (if signOut then 0x8000000000000000#64 else 0#64))
      (evalOvfPred .addU .w64 qLo (BitVec.ofNat 64 rb)) ++ (qLo + BitVec.ofNat 64 rb)) =
      BitVec.ofNat 128 (fpFormat128.packNat signOut we (q + rb - 2 ^ 112)) := by
  have hqLo_lt : qLo.toNat < 2 ^ 64 := qLo.isLt
  have hqHi_bounds : 2 ^ 48 ≤ qHi.toNat ∧ qHi.toNat < 2 ^ 49 := by omega
  have hsum_hi := div_B17_sum_hi (signOut := signOut) (we := we) (rb := rb) (qLo := qLo) (qHi := qHi)
    hwe_hi hrb hqHi_bounds.1 hqHi_bounds.2
  have hsum_lo : (qLo + BitVec.ofNat 64 rb).toNat = (qLo.toNat + rb) % 2 ^ 64 := by
    have hrb_lt64 : rb < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrb_lt64]
  have hq_frac : q + rb - 2 ^ 112 = (qHi.toNat - 2 ^ 48) * 2 ^ 64 + (qLo.toNat + rb) := by
    have h112 : (2 ^ 112 : Nat) = 2 ^ 48 * 2 ^ 64 := by decide
    rw [← hQ, h112]
    have : qHi.toNat * 2 ^ 64 = 2 ^ 48 * 2 ^ 64 + (qHi.toNat - 2 ^ 48) * 2 ^ 64 := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hqHi_bounds.1]
    omega
  have hfrac_lt : q + rb - 2 ^ 112 < 2 ^ 112 := by omega
  rw [f128_packNat_eq_append signOut we (q + rb - 2 ^ 112) (by omega) hfrac_lt]
  refine bv_append_congr (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_)
  · rw [hsum_hi, BitVec.toNat_ofNat]
    have hdiv_frac : (q + rb - 2 ^ 112) / 2 ^ 64 = (qHi.toNat - 2 ^ 48) + (qLo.toNat + rb) / 2 ^ 64 := by
      rw [hq_frac, Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (by decide : 0 < 2 ^ 64)]
    rw [hdiv_frac]
    have hlt64 : (if signOut then 2 ^ 63 else 0) + we * 2 ^ 48 +
        ((qHi.toNat - 2 ^ 48) + (qLo.toNat + rb) / 2 ^ 64) < 2 ^ 64 := by
      have hlt48 : (qHi.toNat - 2 ^ 48) + (qLo.toNat + rb) / 2 ^ 64 < 2 ^ 48 := by
        rw [← hdiv_frac]; exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr (by omega)
      have h2 : we * 2 ^ 48 ≤ 32766 * 2 ^ 48 := Nat.mul_le_mul_right (2 ^ 48) hwe_hi
      have h3 : 2 ^ 63 + 32766 * 2 ^ 48 + 2 ^ 48 ≤ 2 ^ 64 := by decide
      have h4 : (if signOut then 2 ^ 63 else 0) ≤ 2 ^ 63 := by cases signOut <;> simp
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt48 _)
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h4 h2) _) h3)
    rw [Nat.mod_eq_of_lt hlt64, Nat.add_assoc]
  · rw [hsum_lo, BitVec.toNat_ofNat, hq_frac, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 64))]

private theorem div_B17_pack_nat {signOut : Bool} {we q rb : Nat} {qLo qHi : BitVec 64}
    (_hwe_lo : 1 ≤ we) (hwe_hi : we ≤ 32766)
    (hq_lo : 2 ^ 112 ≤ q) (hq_hi : q < 2 ^ 113) (hrb : rb ≤ 1)
    (hQ : qHi.toNat * 2 ^ 64 + qLo.toNat = q) :
    (evalAdc .w64 (BitVec.ofNat 64 we <<< 48)
      ((qHi &&& 0x0000ffffffffffff#64) ||| (if signOut then 0x8000000000000000#64 else 0#64))
      (evalOvfPred .addU .w64 qLo (BitVec.ofNat 64 rb)) ++ (qLo + BitVec.ofNat 64 rb)) =
      BitVec.ofNat 128
        (if q + rb = 2 ^ 113 then
          if we = 32766 then fpFormat128.packInf signOut
          else fpFormat128.packNat signOut (we + 1) 0
        else
          fpFormat128.packNat signOut we (q + rb - 2 ^ 112)) := by
  by_cases htop : q + rb = 2 ^ 113
  · simp only [htop, ↓reduceIte]; exact div_B17_pack_nat_carry hwe_hi hq_hi hrb hQ htop
  · simp only [htop, ↓reduceIte]; exact div_B17_pack_nat_normal hwe_hi hq_lo hq_hi hrb hQ htop

private theorem div_B17_pack_ok {a b : BitVec 128}
    (inv : DivPostCoreInv a b) (hexp_lo : (-16382 : Int) ≤ inv.expS) (hexp_hi : inv.expS ≤ 16383)
    (sigBLo remLo remHi sigBHi qLo qHi : BitVec 64)
    (hSigB : sigBHi.toNat * 2 ^ 64 + sigBLo.toNat = inv.sigB * 2 ^ inv.sb)
    (hRem : remHi.toNat * 2 ^ 64 + remLo.toNat = inv.rem)
    (hQ : qHi.toNat * 2 ^ 64 + qLo.toNat = inv.q) :
    F128DivNoUnderflow a b →
      F128ResultEq (f128Div a b)
        (evalAdc .w64 (((BitVec.ofInt 32 inv.expS + 0x3fff#32).zeroExtend 64) <<< 48)
          ((qHi &&& 0x0000ffffffffffff#64) ||| inv.signHi)
          (evalOvfPred .addU .w64 qLo
            ((if evalSbbBorrow .w64 ((remLo >>> 63) ||| (remHi <<< 1)) sigBHi
                (BitVec.ult (remLo <<< 1) sigBLo) = true then 0#32 else 1#32).zeroExtend 64)) ++
          (qLo +
            ((if evalSbbBorrow .w64 ((remLo >>> 63) ||| (remHi <<< 1)) sigBHi
                (BitVec.ult (remLo <<< 1) sigBLo) = true then 0#32 else 1#32).zeroExtend 64))) := by
  have h2rem_lt : 2 * inv.rem < 2 ^ 128 := by
    have := inv.hrem_hi; have := inv.hB_hi; omega
  have htwoRem := twoRem_pair_eq hRem h2rem_lt
  have hsbb : evalSbbBorrow .w64 ((remLo >>> 63) ||| (remHi <<< 1)) sigBHi
      (BitVec.ult (remLo <<< 1) sigBLo) = decide (2 * inv.rem < inv.sigB * 2 ^ inv.sb) := by
    rw [sbbBorrow_pair_iff, htwoRem, hSigB]
  have hwExp : ((BitVec.ofInt 32 inv.expS + 0x3fff#32).zeroExtend 64) =
      BitVec.ofNat 64 (inv.expS + 16383).toNat := by
    apply BitVec.eq_of_toNat_eq
    have hadd : BitVec.ofInt 32 inv.expS + 0x3fff#32 = BitVec.ofNat 32 (inv.expS + 16383).toNat := by
      have : (0x3fff#32 : BitVec 32) = BitVec.ofInt 32 16383 := by decide
      rw [this, ← BitVec.ofInt_add, show inv.expS + 16383 = Int.ofNat (inv.expS + 16383).toNat by
        simp only [Int.ofNat_eq_natCast]; omega]
      rfl
    have hlt32 : (inv.expS + 16383).toNat < 2 ^ 32 := by omega
    have hlt64 : (inv.expS + 16383).toNat < 2 ^ 64 := by omega
    rw [hadd, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hlt64]
  intro hNoUdf
  have hspec := (inv.f128Div_spec hNoUdf).2.2
  have hnot_ovf : ¬ (16384 ≤ inv.expS) := by omega
  have hnot_m : ¬ (inv.expS = -16383) := by omega
  simp only [hnot_ovf, hnot_m, ↓reduceIte] at hspec
  apply f128ResultEq_of_eq
  rw [hspec, hsbb, hwExp]
  have hrb_bv : ((if decide (2 * inv.rem < inv.sigB * 2 ^ inv.sb) = true then 0#32 else 1#32).zeroExtend 64) =
      BitVec.ofNat 64 inv.roundBit := by
    dsimp only [DivPostCoreInv.roundBit]
    by_cases hlt : 2 * inv.rem < inv.sigB * 2 ^ inv.sb
    · have hnot : ¬ (inv.sigB * 2 ^ inv.sb ≤ 2 * inv.rem) := by omega
      simp only [hlt, hnot, ↓reduceIte, decide_true]; rfl
    · have hle : inv.sigB * 2 ^ inv.sb ≤ 2 * inv.rem := by omega
      have hdec : decide (2 * inv.rem < inv.sigB * 2 ^ inv.sb) = false := decide_eq_false hlt
      simp only [hdec, hle, ↓reduceIte, Bool.false_eq_true]; rfl
  rw [hrb_bv]
  have hrb_le : inv.roundBit ≤ 1 := by dsimp only [DivPostCoreInv.roundBit]; split <;> omega
  dsimp only [DivPostCoreInv.signHi]
  rw [div_B17_pack_nat (signOut := inv.signOut) (we := (inv.expS + 16383).toNat)
    (q := inv.q) (rb := inv.roundBit) (by omega) (by omega) inv.hq_lo inv.hq_hi hrb_le hQ]
  congr 1
  by_cases htop : inv.q + inv.roundBit = 2 ^ 113
  · simp only [htop, ↓reduceIte]
    by_cases h16383 : inv.expS = 16383
    · have hwe : (inv.expS + 16383).toNat = 32766 := by omega
      rw [hwe]
      simp only [h16383, ↓reduceIte]
    · have hwe : (inv.expS + 16383).toNat ≠ 32766 := by omega
      have hstep : (inv.expS + 16383).toNat + 1 = (inv.expS + 16384).toNat := by omega
      simp only [h16383, hwe, hstep, ↓reduceIte]
  · simp only [htop, ↓reduceIte]

/-- `B17`: normal RNE rounding and IEEE-754 `binary128` packing (`-16382 ≤ expS ≤ 16383`). -/
private theorem div_B17_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (inv : DivPostCoreInv a b) (hexp_lo : (-16382 : Int) ≤ inv.expS) (hexp_hi : inv.expS ≤ 16383)
    (sigBLo remLo remHi sigBHi qLo qHi : BitVec 64)
    (hSigB : sigBHi.toNat * 2 ^ 64 + sigBLo.toNat = inv.sigB * 2 ^ inv.sb)
    (hRem : remHi.toNat * 2 ^ 64 + remLo.toNat = inv.rem)
    (hQ : qHi.toNat * 2 ^ 64 + qLo.toNat = inv.q) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 17
      [.int .w64 inv.signHi, .int .w64 sigBLo, .int .w64 remLo, .int .w64 remHi,
       .int .w64 sigBHi, .int .w64 ((BitVec.ofInt 32 inv.expS + 0x3fff#32).zeroExtend 64),
       .int .w64 qLo, .int .w64 (ab 0 + 256#64), .int .w64 qHi] := by
  have hPack := div_B17_pack_ok inv hexp_lo hexp_hi sigBLo remLo remHi sigBHi qLo qHi hSigB hRem hQ
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [176, 8, 8, 64]
  prog_steps_block
  rw [ptsTo_pair64_merge_enc (ab 0 + 176#64) (ab 0 + 184#64) (by bv_omega)]
  prog_steps_block
  dsimp only [divMidCtx, divV4Spec]
  prog_reclaim
  ipm enter
  ipm frame!

/-- `B7`: dispatch normal (`expS > -16383`, `B17`) vs underflow (`expS ≤ -16383`, `B8`). -/
private theorem div_B7_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (inv : DivPostCoreInv a b) (hexp_hi : inv.expS ≤ 16383)
    (sigBLo remLo remHi sigBHi qLo qHi : BitVec 64)
    (hSigB : sigBHi.toNat * 2 ^ 64 + sigBLo.toNat = inv.sigB * 2 ^ inv.sb)
    (hRem : remHi.toNat * 2 ^ 64 + remLo.toNat = inv.rem)
    (hQ : qHi.toNat * 2 ^ 64 + qLo.toNat = inv.q) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 7
      [.int .w64 inv.signHi, .int .w64 sigBLo, .int .w64 remLo, .int .w64 remHi,
       .int .w64 sigBHi, .int .w64 ((BitVec.ofInt 32 inv.expS).zeroExtend 64),
       .int .w64 qLo, .int .w64 (ab 0 + 256#64), .int .w64 qHi] := by
  have ⟨hlo, hhi⟩ := inv.expS_bounds
  have hsgt : BitVec.slt 0xffffc001#32 (BitVec.ofInt 32 inv.expS) = decide ((-16383 : Int) < inv.expS) := by
    rw [BitVec.slt, BitVec.toInt_ofInt, show BitVec.toInt 0xffffc001#32 = -16383 by decide]
    have hb : inv.expS.bmod (2 ^ 32) = inv.expS := Int.bmod_eq_of_le (by omega) (by omega)
    rw [hb]
  prog_steps_block
  split
  · rename_i hgt
    have hexp_lo : (-16382 : Int) ≤ inv.expS := by
      have h1 : BitVec.slt 0xffffc001#32 (BitVec.ofInt 32 inv.expS) = true := by simpa using hgt
      rw [hsgt] at h1; have := of_decide_eq_true h1; omega
    exact div_B17_ok onExit pl ab a b inv hexp_lo hexp_hi sigBLo remLo remHi sigBHi qLo qHi hSigB hRem hQ
  · rename_i hle
    have hexp_le : inv.expS ≤ -16383 := by
      have h1 : BitVec.slt 0xffffc001#32 (BitVec.ofInt 32 inv.expS) = false := by
        cases h : BitVec.slt 0xffffc001#32 (BitVec.ofInt 32 inv.expS)
        · rfl
        · exfalso; exact hle (by simpa using h)
      rw [hsgt] at h1; have := of_decide_eq_false h1; omega
    exact div_B8_ok onExit pl ab a b inv hexp_le sigBLo remLo remHi sigBHi qLo qHi hSigB hRem hQ

/-! ### Stage 2: 32-bit Limb Arithmetic Helpers & `B6` / `B13` / `B5` -/

private def DivFinInv.signOut {a b : BitVec 128} (_fin : DivFinInv a b) : Bool :=
  a.msb != b.msb

private def DivFinInv.signHi {a b : BitVec 128} (fin : DivFinInv a b) : BitVec 64 :=
  if fin.signOut then 0x8000000000000000#64 else 0#64

private def DivFinInv.expDiff {a b : BitVec 128} (fin : DivFinInv a b) : Int :=
  (fin.expA - Int.ofNat fin.sa) - (fin.expB - Int.ofNat fin.sb)

private theorem DivFinInv.expDiff_bounds {a b : BitVec 128} (fin : DivFinInv a b) :
    (-32880 : Int) ≤ fin.expDiff ∧ fin.expDiff ≤ 32880 := by
  have := fin.hsa; have := fin.hsb; have := fin.heA_lo; have := fin.heA_hi
  have := fin.heB_lo; have := fin.heB_hi
  dsimp only [DivFinInv.expDiff]; simp only [Int.ofNat_eq_natCast]; omega

private theorem bv64_umull_toNat (a b : BitVec 32) :
    ((a.zeroExtend 64) * (b.zeroExtend 64) : BitVec 64).toNat = a.toNat * b.toNat := by
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 := by
    have hle : a.toNat * b.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hlt : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by decide
    omega
  rw [BitVec.toNat_mul]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt hprod]

private theorem bv64_add_ovf_toNat (x y : BitVec 64) :
    (x + y).toNat + (if evalOvfPred .addU .w64 x y then 1 else 0) * 2 ^ 64 = x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  unfold evalOvfPred
  simp only [W.bits, BitVec.toNat_add]
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat
  · simp only [h, decide_true, ↓reduceIte, Nat.one_mul]
    rw [show x.toNat + y.toNat = (x.toNat + y.toNat - 2 ^ 64) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)

private theorem bv64_adc_carry_toNat (x y : BitVec 64) (c : Bool) :
    (evalAdc .w64 x y c).toNat + (if evalAdcCarry .w64 x y c then 1 else 0) * 2 ^ 64 =
      x.toNat + y.toNat + (if c then 1 else 0) := by
  have hx := x.isLt; have hy := y.isLt
  unfold evalAdc evalAdcCarry
  simp only [W.bits, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hc_lt : (if c then 1 else 0) < 2 ^ 64 := by cases c <;> decide
  rw [Nat.mod_eq_of_lt hc_lt, Nat.mod_add_mod]
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat + (if c then 1 else 0)
  · simp only [h, decide_true, ↓reduceIte, Nat.one_mul]
    rw [show x.toNat + y.toNat + (if c then 1 else 0) =
        (x.toNat + y.toNat + (if c then 1 else 0) - 2 ^ 64) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by cases c <;> simp <;> omega)]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)

private theorem bv64_extr32_toNat (c s : BitVec 64) (hc : c.toNat < 2 ^ 32) :
    ((s >>> 32) ||| (c <<< 32)).toNat * 2 ^ 64 + (s <<< 32).toNat =
      (c.toNat * 2 ^ 64 + s.toNat) * 2 ^ 32 := by
  have hs := s.isLt
  have hsr : (s >>> 32).toNat = s.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hcl : (c <<< 32).toNat = c.toNat * 2 ^ 32 := by
    have hlt : c.toNat * 2 ^ 32 < 2 ^ 64 := by
      have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
      rw [h64]; exact Nat.mul_lt_mul_of_pos_right hc (by decide)
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  have hsl : (s <<< 32).toNat = (s.toNat % 2 ^ 32) * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    rw [h64, Nat.mul_mod_mul_right]
  have hor : ((s >>> 32) ||| (c <<< 32)).toNat = c.toNat * 2 ^ 32 + s.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_or, hsr, hcl, Nat.or_comm]
    have hdiv_lt : s.toNat / 2 ^ 32 < 2 ^ 32 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)).mpr (by omega)
    have h := Nat.shiftLeft_add_eq_or_of_lt (a := c.toNat) hdiv_lt
    rw [Nat.shiftLeft_eq] at h; exact h.symm
  rw [hor, hsl]
  have hdm := Nat.div_add_mod s.toNat (2 ^ 32)
  have h96 : (2 ^ 32 * 2 ^ 64 : Nat) = 2 ^ 64 * 2 ^ 32 := by decide
  have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [Nat.add_mul, Nat.mul_assoc, h96, Nat.add_mul]
  calc
    c.toNat * (2 ^ 64 * 2 ^ 32) + s.toNat / 2 ^ 32 * 2 ^ 64 + s.toNat % 2 ^ 32 * 2 ^ 32
      = c.toNat * 2 ^ 64 * 2 ^ 32 + (2 ^ 32 * (s.toNat / 2 ^ 32) + s.toNat % 2 ^ 32) * 2 ^ 32 := by
          rw [h64, Nat.mul_assoc c.toNat, Nat.add_mul, Nat.mul_comm (2 ^ 32) (s.toNat / 2 ^ 32),
            Nat.mul_assoc (s.toNat / 2 ^ 32)]; omega
    _ = c.toNat * 2 ^ 64 * 2 ^ 32 + s.toNat * 2 ^ 32 := by rw [hdm]

private theorem bv64_cset_hs_toNat (c : Bool) :
    ((if (!c) = true then 0#32 else 1#32).zeroExtend 64).toNat = if c then 1 else 0 := by
  cases c <;> decide

private theorem bv64_cinc_hs_toNat (x : BitVec 64) (c : Bool) (hx : x.toNat + 1 < 2 ^ 64) :
    (if (!c) = true then x else x + 1#64).toNat = x.toNat + (if c then 1 else 0) := by
  cases c
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add,
      show (1#64 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt hx]

private theorem bv128_negs_sbc_eq {aHi pLo pHi : BitVec 64} {P rem : Nat}
    (hP : (pHi.toNat * 2 ^ 64 + pLo.toNat) % 2 ^ 128 = P % 2 ^ 128)
    (hrem_lt : rem < 2 ^ 128)
    (hsum : (aHi.toNat * 2 ^ 64) % 2 ^ 128 = (P + rem) % 2 ^ 128) :
    (evalSbb .w64 aHi pHi ((0#64).ult pLo)).toNat * 2 ^ 64 +
      (0#64 - pLo).toNat = rem := by
  have haHi := aHi.isLt; have hpLo := pLo.isLt; have hpHi := pHi.isLt
  have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
  let rLo := (0#64 - pLo).toNat
  let borrow : Nat := if (0#64).ult pLo then 1 else 0
  let rHi := (evalSbb .w64 aHi pHi ((0#64).ult pLo)).toNat
  have hlo_add : rLo + pLo.toNat = borrow * 2 ^ 64 := by
    dsimp only [rLo, borrow]
    simp only [BitVec.ult, BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 by decide]
    by_cases hp0 : pLo.toNat = 0
    · simp [hp0]
    · have hlt : 0 < pLo.toNat := by omega
      simp only [hlt, decide_true, ↓reduceIte, Nat.one_mul, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hhi_mod : (rHi + pHi.toNat + borrow) % 2 ^ 64 = aHi.toNat := by
    have hhi_def : rHi = (aHi.toNat + (2 ^ 64 - pHi.toNat) + (2 ^ 64 - borrow)) % 2 ^ 64 := by
      dsimp only [rHi, borrow, evalSbb]
      simp only [W.bits, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hb_lt : (if (0#64).ult pLo = true then 1 else 0) < 2 ^ 64 := by
        cases (0#64).ult pLo <;> decide
      rw [Nat.mod_eq_of_lt hb_lt]
      have h1 : (2 ^ 64 - (if (0#64).ult pLo = true then 1 else 0) +
          (2 ^ 64 - pHi.toNat + aHi.toNat) % 2 ^ 64) % 2 ^ 64 =
          (2 ^ 64 - (if (0#64).ult pLo = true then 1 else 0) +
          (2 ^ 64 - pHi.toNat + aHi.toNat)) % 2 ^ 64 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]; congr 1; omega
    rw [Nat.add_assoc rHi, hhi_def, Nat.mod_add_mod]
    have hsum_hi : aHi.toNat + (2 ^ 64 - pHi.toNat) + (2 ^ 64 - borrow) + (pHi.toNat + borrow) =
        aHi.toNat + 2 * 2 ^ 64 := by
      have : borrow ≤ 1 := by dsimp only [borrow]; split <;> omega
      omega
    rw [hsum_hi, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt haHi]
  have hcomb : ((rHi * 2 ^ 64 + rLo) + (pHi.toNat * 2 ^ 64 + pLo.toNat)) % 2 ^ 128 =
      (aHi.toNat * 2 ^ 64) % 2 ^ 128 := by
    have hrew : (rHi * 2 ^ 64 + rLo) + (pHi.toNat * 2 ^ 64 + pLo.toNat) =
        (rHi + pHi.toNat + borrow) * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.add_mul, ← hlo_add]; omega
    rw [hrew, h128, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, hhi_mod, Nat.mod_eq_of_lt haHi]
  have htot_lt : rHi * 2 ^ 64 + rLo < 2 ^ 128 := by
    have hrHi_lt : rHi < 2 ^ 64 := (evalSbb .w64 aHi pHi _).isLt
    have hrLo_lt : rLo < 2 ^ 64 := (0#64 - pLo).isLt
    have h1 := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_sub_one_of_lt hrHi_lt)
    rw [Nat.sub_mul, Nat.one_mul, ← h128] at h1; omega
  have hmod_eq : ((rHi * 2 ^ 64 + rLo) + P) % 2 ^ 128 = (rem + P) % 2 ^ 128 := by
    calc
      ((rHi * 2 ^ 64 + rLo) + P) % 2 ^ 128
        = ((rHi * 2 ^ 64 + rLo) % 2 ^ 128 + P % 2 ^ 128) % 2 ^ 128 := Nat.add_mod _ _ _
      _ = ((rHi * 2 ^ 64 + rLo) % 2 ^ 128 + (pHi.toNat * 2 ^ 64 + pLo.toNat) % 2 ^ 128) % 2 ^ 128 := by
            rw [← hP]
      _ = ((rHi * 2 ^ 64 + rLo) + (pHi.toNat * 2 ^ 64 + pLo.toNat)) % 2 ^ 128 := (Nat.add_mod _ _ _).symm
      _ = (aHi.toNat * 2 ^ 64) % 2 ^ 128 := hcomb
      _ = (P + rem) % 2 ^ 128 := hsum
      _ = (rem + P) % 2 ^ 128 := by rw [Nat.add_comm]
  have hmod_sub : ∀ x y k m : Nat, x < m → y < m → (x + k) % m = (y + k) % m → x = y := by
    intro x y k m hx hy h
    have h1 : (x + k % m) % m = (y + k % m) % m := by
      rw [Nat.add_mod_mod, h, Nat.add_mod_mod]
    have hkm : k % m < m := Nat.mod_lt k (by omega)
    generalize k % m = r at h1 hkm
    have hsub : ∀ z : Nat, z < m → ¬ z + r < m → (z + r) % m = z + r - m := by
      intro z hz hge
      calc (z + r) % m = ((z + r - m) + m) % m := by congr 1; omega
        _ = (z + r - m) % m := Nat.add_mod_right _ _
        _ = z + r - m := Nat.mod_eq_of_lt (by omega)
    by_cases hx2 : x + r < m <;> by_cases hy2 : y + r < m
    · rw [Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hy2] at h1; omega
    · rw [Nat.mod_eq_of_lt hx2, hsub y hy hy2] at h1; omega
    · rw [hsub x hx hx2, Nat.mod_eq_of_lt hy2] at h1; omega
    · rw [hsub x hx hx2, hsub y hy hy2] at h1; omega
  exact hmod_sub (rHi * 2 ^ 64 + rLo) rem P (2 ^ 128) htot_lt hrem_lt hmod_eq

private theorem bv128_sigA_shl_mod {sigALo : BitVec 64} {A k : Nat}
    (hALo : sigALo.toNat = A % 2 ^ 64) :
    ((sigALo <<< k).toNat * 2 ^ 64) % 2 ^ 128 = (A * 2 ^ (k + 64)) % 2 ^ 128 := by
  have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hALo, h128, Nat.mul_mod_mul_right,
    Nat.pow_add, ← Nat.mul_assoc, Nat.mul_mod_mul_right, Nat.mod_mod, Nat.mod_mul_mod]

private theorem bv32_trunc_toNat (x : BitVec 64) :
    (BitVec.truncate 32 x).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.truncate, BitVec.toNat_setWidth]

private theorem bv32_hi_toNat (x : BitVec 64) :
    (BitVec.truncate 32 (x >>> 32)).toNat = x.toNat / 2 ^ 32 := by
  have hx := x.isLt
  rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)).mpr (by omega))

private theorem bv32_add_mod (x y : BitVec 32) :
    (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 32 := BitVec.toNat_add x y

private theorem bv32_mul_mod (x y : BitVec 32) :
    (x * y).toNat = (x.toNat * y.toNat) % 2 ^ 32 := BitVec.toNat_mul x y

private theorem mod32_add4_perm (a b c d : Nat) :
    ((((a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32 + c % 2 ^ 32) % 2 ^ 32 + d % 2 ^ 32) % 2 ^ 32) =
      (a + b + c + d) % 2 ^ 32 := by
  simp only [Nat.mod_add_mod, Nat.add_mod_mod]

private theorem bv64_adc_add_mod (xm xs2 m11 : BitVec 64) (clo : Bool) :
    (evalAdc .w64 xm xs2 clo + m11).toNat % 2 ^ 64 =
      (xm.toNat + xs2.toNat + m11.toNat + (if clo then 1 else 0)) % 2 ^ 64 := by
  rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
  unfold evalAdc
  simp only [W.bits, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1; omega

private theorem bv64_add_adc_mod (xm xs2 m11 : BitVec 64) (clo : Bool) :
    (evalAdc .w64 (xm + xs2) m11 clo).toNat % 2 ^ 64 =
      (xm.toNat + xs2.toNat + m11.toNat + (if clo then 1 else 0)) % 2 ^ 64 := by
  rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
  unfold evalAdc
  simp only [W.bits, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem bv64_mul128_core_mod (qLo qHi sigBLo sigBHi hiOut : BitVec 64)
    (hHiMod :
      hiOut.toNat % 2 ^ 64 =
        (((BitVec.zeroExtend 64 (BitVec.truncate 32 (qLo >>> 32)) *
              BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
            BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
              BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32))) >>> 32 |||
          BitVec.zeroExtend 64
            (if (!evalOvfPred OvfPred.addU W.w64
                (BitVec.zeroExtend 64 (BitVec.truncate 32 (qLo >>> 32)) *
                  BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo))
                (BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
                  BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32)))) = true
              then 0#32 else 1#32) <<< 32).toNat +
        ((qLo.toNat / 2 ^ 32) * (sigBLo.toNat / 2 ^ 32) +
          (qLo.toNat % 2 ^ 32) * (sigBHi.toNat % 2 ^ 32) +
          (qHi.toNat % 2 ^ 32) * (sigBLo.toNat % 2 ^ 32)) % 2 ^ 64 +
        (((qLo.toNat % 2 ^ 32) * (sigBHi.toNat / 2 ^ 32) +
          (qHi.toNat / 2 ^ 32) * (sigBLo.toNat % 2 ^ 32) +
          (qLo.toNat / 2 ^ 32) * (sigBHi.toNat % 2 ^ 32) +
          (qHi.toNat % 2 ^ 32) * (sigBLo.toNat / 2 ^ 32)) % 2 ^ 32) * 2 ^ 32 +
        (if evalOvfPred OvfPred.addU W.w64
            (BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
              BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo))
            ((BitVec.zeroExtend 64 (BitVec.truncate 32 (qLo >>> 32)) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
              BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32))) <<< 32)
          then 1 else 0)) % 2 ^ 64) :
    (hiOut.toNat * 2 ^ 64 +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
          BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (qLo >>> 32)) *
            BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
          BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
            BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32))) <<< 32).toNat) % 2 ^ 128 =
      ((qHi.toNat * 2 ^ 64 + qLo.toNat) * (sigBHi.toNat * 2 ^ 64 + sigBLo.toNat)) % 2 ^ 128 := by
  have hmul := DivPure.mul128_limbs_mod qHi.toNat qLo.toNat sigBHi.toNat sigBLo.toNat
  dsimp only at hmul
  rw [hmul]
  let p00 := BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) * BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo)
  let p10 := BitVec.zeroExtend 64 (BitVec.truncate 32 (qLo >>> 32)) * BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo)
  let p01 := BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) * BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32))
  let s18 := p10 + p01
  let c18 := evalOvfPred OvfPred.addU W.w64 p10 p01
  let c15 := BitVec.zeroExtend 64 (if (!c18) = true then 0#32 else 1#32)
  let xm := (s18 >>> 32) ||| (c15 <<< 32)
  let lo_sum := p00 + (s18 <<< 32)
  let clo := evalOvfPred OvfPred.addU W.w64 p00 (s18 <<< 32)
  have hp00 : p00.toNat = (qLo.toNat % 2 ^ 32) * (sigBLo.toNat % 2 ^ 32) := by
    rw [bv64_umull_toNat, bv32_trunc_toNat, bv32_trunc_toNat]
  have hp10 : p10.toNat = (qLo.toNat / 2 ^ 32) * (sigBLo.toNat % 2 ^ 32) := by
    rw [bv64_umull_toNat, bv32_hi_toNat, bv32_trunc_toNat]
  have hp01 : p01.toNat = (qLo.toNat % 2 ^ 32) * (sigBLo.toNat / 2 ^ 32) := by
    rw [bv64_umull_toNat, bv32_trunc_toNat, bv32_hi_toNat]
  have hs18 : s18.toNat + (if c18 then 1 else 0) * 2 ^ 64 =
      (qLo.toNat / 2 ^ 32) * (sigBLo.toNat % 2 ^ 32) +
      (qLo.toNat % 2 ^ 32) * (sigBLo.toNat / 2 ^ 32) := by
    rw [← hp10, ← hp01]; exact bv64_add_ovf_toNat p10 p01
  have hc15 : c15.toNat = if c18 then 1 else 0 := bv64_cset_hs_toNat c18
  have hex18 : xm.toNat * 2 ^ 64 + (s18 <<< 32).toNat = (c15.toNat * 2 ^ 64 + s18.toNat) * 2 ^ 32 :=
    bv64_extr32_toNat c15 s18 (by rw [hc15]; cases c18 <;> decide)
  have hlo : lo_sum.toNat + (if clo then 1 else 0) * 2 ^ 64 =
      (qLo.toNat % 2 ^ 32) * (sigBLo.toNat % 2 ^ 32) + (s18 <<< 32).toNat := by
    rw [← hp00]; exact bv64_add_ovf_toNat p00 (s18 <<< 32)
  let S2 := (qLo.toNat / 2 ^ 32) * (sigBLo.toNat / 2 ^ 32) +
    (qLo.toNat % 2 ^ 32) * (sigBHi.toNat % 2 ^ 32) +
    (qHi.toNat % 2 ^ 32) * (sigBLo.toNat % 2 ^ 32)
  let S3 := (qLo.toNat % 2 ^ 32) * (sigBHi.toNat / 2 ^ 32) +
    (qHi.toNat / 2 ^ 32) * (sigBLo.toNat % 2 ^ 32) +
    (qLo.toNat / 2 ^ 32) * (sigBHi.toNat % 2 ^ 32) +
    (qHi.toNat % 2 ^ 32) * (sigBLo.toNat / 2 ^ 32)
  exact DivPure.div_rem_mod128_algebra
    (S2 := S2) (S3 := S3) (xs2 := S2 % 2 ^ 64) (m11 := (S3 % 2 ^ 32) * 2 ^ 32)
    hs18 hc15 hex18 hlo (Nat.mod_mod S2 (2 ^ 64)) rfl hHiMod

private theorem div_B6_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (fin : DivFinInv a b)
    (sigBLo sigALo sigBFracHi sigBHi rawQLo rawQHi : BitVec 64)
    (hSigB : sigBHi.toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB * 2 ^ fin.sb)
    (hSigBFrac : BitVec.truncate 32 sigBFracHi = BitVec.truncate 32 sigBHi)
    (hSigALo : sigALo.toNat = (fin.sigA * 2 ^ fin.sa) % 2 ^ 64)
    (hRawQ : rawQHi.toNat * 2 ^ 64 + rawQLo.toNat = DivPure.divRawQ (fin.sigA * 2 ^ fin.sa) (fin.sigB * 2 ^ fin.sb))
    (hLow : rawQHi >>> 49 = 0#64) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 6
      [.int .w64 fin.signHi, .int .w64 sigBLo, .int .w64 sigALo, .int .w64 sigBFracHi,
       .int .w64 sigBHi, .int .w64 ((BitVec.ofInt 32 fin.expDiff).zeroExtend 64),
       .int .w64 rawQLo, .int .w64 (ab 0 + 256#64), .int .w64 rawQHi] := by
  have hRawQ_lt113 : DivPure.divRawQ (fin.sigA * 2 ^ fin.sa) (fin.sigB * 2 ^ fin.sb) < 2 ^ 113 := by
    have hhi_lt : rawQHi.toNat < 2 ^ 49 := by
      have h0 : (rawQHi >>> 49).toNat = 0 := by rw [hLow]; rfl
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h0
      exact (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 49)).mp h0
    have h113 : (2 ^ 113 : Nat) = 2 ^ 49 * 2 ^ 64 := by decide
    have hlo_lt := rawQLo.isLt
    have h1 := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_sub_one_of_lt hhi_lt)
    rw [Nat.sub_mul, Nat.one_mul, ← h113] at h1
    omega
  have hCore := DivPure.divCore_bounds fin.expDiff fin.hA_lo fin.hA_hi fin.hB_lo fin.hB_hi
  have hnot_ge : ¬ (2 ^ 113 ≤ DivPure.divRawQ (fin.sigA * 2 ^ fin.sa) (fin.sigB * 2 ^ fin.sb)) := by omega
  dsimp only [DivPure.divCore] at hCore
  simp only [hnot_ge, ↓reduceIte] at hCore
  obtain ⟨hq_lo, hq_hi, hrem_eq, _, hrem_hi, hrem_ne, _⟩ := hCore
  let inv : DivPostCoreInv a b := {
    toDivFinInv := fin
    q := DivPure.divRawQ (fin.sigA * 2 ^ fin.sa) (fin.sigB * 2 ^ fin.sb)
    rem := (fin.sigA * 2 ^ fin.sa) * 2 ^ 113 -
      DivPure.divRawQ (fin.sigA * 2 ^ fin.sa) (fin.sigB * 2 ^ fin.sb) * (fin.sigB * 2 ^ fin.sb)
    s := 113
    expS := fin.expDiff - 1
    hs := Or.inr rfl
    hq_lo := hq_lo
    hq_hi := hq_hi
    hrem_eq := hrem_eq
    hrem_hi := hrem_hi
    hrem_ne := hrem_ne
    hexpS := by dsimp only [DivFinInv.expDiff]; simp only [Int.ofNat_eq_natCast]; omega
  }
  have hexp_sub : BitVec.ofInt 32 fin.expDiff - 1#32 = BitVec.ofInt 32 inv.expS := by
    have ⟨hlo, hhi⟩ := fin.expDiff_bounds
    have hb1 : fin.expDiff.bmod (2 ^ 32) = fin.expDiff := Int.bmod_eq_of_le (by omega) (by omega)
    have hb2 : (fin.expDiff - 1).bmod (2 ^ 32) = fin.expDiff - 1 := Int.bmod_eq_of_le (by omega) (by omega)
    dsimp only [inv]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt,
      show (1#32 : BitVec 32).toInt = 1 by decide, hb1, hb2]
  have hsle : BitVec.sle 16384#32 (BitVec.ofInt 32 inv.expS) = decide ((16384 : Int) ≤ inv.expS) := by
    have ⟨hlo, hhi⟩ := inv.expS_bounds
    rw [BitVec.sle, BitVec.toInt_ofInt, show (16384#32 : BitVec 32).toInt = 16384 by decide,
      Int.bmod_eq_of_le (by omega) (by omega)]
  prog_steps_block
  rw [hexp_sub]
  split
  · rename_i hge
    have hexp_ge : (16384 : Int) ≤ inv.expS := by
      have h1 : BitVec.sle 16384#32 (BitVec.ofInt 32 inv.expS) = true := by simpa using hge
      rw [hsle] at h1; exact of_decide_eq_true h1
    have hinf : F128DivNoUnderflow a b →
        F128ResultEq (f128Div a b) ((inv.signHi ||| 0x7fff000000000000#64) ++ 0#64) := by
      intro hNoUdf
      have hspec := (inv.f128Div_spec hNoUdf).2.2
      simp only [hexp_ge, ↓reduceIte] at hspec
      apply f128ResultEq_of_eq
      rw [hspec, f128_packInf_eq_append]; rfl
    exact div_B14_ok onExit pl ab a b inv.signHi hinf
  · rename_i hlt
    have hexp_hi : inv.expS ≤ 16383 := by
      have h1 : BitVec.sle 16384#32 (BitVec.ofInt 32 inv.expS) = false := by
        cases h : BitVec.sle 16384#32 (BitVec.ofInt 32 inv.expS)
        · rfl
        · exfalso; exact hlt (by simpa using h)
      rw [hsle] at h1; have := of_decide_eq_false h1; omega
    have hprod_mod :
        ((evalAdc W.w64
            ((BitVec.zeroExtend 64 (BitVec.truncate 32 (rawQLo >>> 32)) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
              BitVec.zeroExtend 64 (BitVec.truncate 32 rawQLo) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32))) >>> 32 |||
              BitVec.zeroExtend 64
                (if (!evalOvfPred OvfPred.addU W.w64
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 (rawQLo >>> 32)) *
                      BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo))
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 rawQLo) *
                      BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32)))) = true
                  then 0#32 else 1#32) <<< 32)
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (rawQLo >>> 32)) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32)) +
              BitVec.zeroExtend 64 (BitVec.truncate 32 rawQLo) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 sigBFracHi) +
              BitVec.zeroExtend 64 (BitVec.truncate 32 rawQHi) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo))
            (evalOvfPred OvfPred.addU W.w64
              (BitVec.zeroExtend 64 (BitVec.truncate 32 rawQLo) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo))
              ((BitVec.zeroExtend 64 (BitVec.truncate 32 (rawQLo >>> 32)) *
                  BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
                BitVec.zeroExtend 64 (BitVec.truncate 32 rawQLo) *
                  BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32))) <<< 32)) +
          BitVec.zeroExtend 64
            (BitVec.truncate 32 rawQLo * BitVec.truncate 32 (sigBHi >>> 32) +
              BitVec.truncate 32 sigBLo * BitVec.truncate 32 (rawQHi >>> 32) +
              BitVec.truncate 32 (rawQLo >>> 32) * BitVec.truncate 32 sigBFracHi +
              BitVec.truncate 32 (sigBLo >>> 32) * BitVec.truncate 32 rawQHi) <<< 32).toNat * 2 ^ 64 +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 rawQLo) *
            BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (rawQLo >>> 32)) *
              BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
            BitVec.zeroExtend 64 (BitVec.truncate 32 rawQLo) *
              BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32))) <<< 32).toNat) % 2 ^ 128 =
        (inv.q * (fin.sigB * 2 ^ fin.sb)) % 2 ^ 128 := by
      dsimp only [inv]
      rw [← hRawQ, ← hSigB, hSigBFrac]
      apply bv64_mul128_core_mod rawQLo rawQHi sigBLo sigBHi
      let xs2 := BitVec.zeroExtend 64 (BitVec.truncate 32 (rawQLo >>> 32)) *
            BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32)) +
          BitVec.zeroExtend 64 (BitVec.truncate 32 rawQLo) *
            BitVec.zeroExtend 64 (BitVec.truncate 32 sigBHi) +
          BitVec.zeroExtend 64 (BitVec.truncate 32 rawQHi) *
            BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo)
      let m11_32 := BitVec.truncate 32 rawQLo * BitVec.truncate 32 (sigBHi >>> 32) +
        BitVec.truncate 32 sigBLo * BitVec.truncate 32 (rawQHi >>> 32) +
        BitVec.truncate 32 (rawQLo >>> 32) * BitVec.truncate 32 sigBHi +
        BitVec.truncate 32 (sigBLo >>> 32) * BitVec.truncate 32 rawQHi
      have hxs2 : xs2.toNat =
          ((rawQLo.toNat / 2 ^ 32) * (sigBLo.toNat / 2 ^ 32) +
           (rawQLo.toNat % 2 ^ 32) * (sigBHi.toNat % 2 ^ 32) +
           (rawQHi.toNat % 2 ^ 32) * (sigBLo.toNat % 2 ^ 32)) % 2 ^ 64 := by
        dsimp only [xs2]
        rw [BitVec.toNat_add, BitVec.toNat_add, bv64_umull_toNat, bv64_umull_toNat, bv64_umull_toNat,
          bv32_hi_toNat, bv32_hi_toNat, bv32_trunc_toNat, bv32_trunc_toNat,
          bv32_trunc_toNat, bv32_trunc_toNat, Nat.mod_add_mod]
      have hm11 : (BitVec.zeroExtend 64 m11_32 <<< 32).toNat =
          (((rawQLo.toNat % 2 ^ 32) * (sigBHi.toNat / 2 ^ 32) +
            (rawQHi.toNat / 2 ^ 32) * (sigBLo.toNat % 2 ^ 32) +
            (rawQLo.toNat / 2 ^ 32) * (sigBHi.toNat % 2 ^ 32) +
            (rawQHi.toNat % 2 ^ 32) * (sigBLo.toNat / 2 ^ 32)) % 2 ^ 32) * 2 ^ 32 := by
        have h32_lt : m11_32.toNat < 2 ^ 32 := m11_32.isLt
        have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
        have h32_lt64 : m11_32.toNat < 2 ^ 64 := Nat.lt_trans h32_lt (by decide)
        have hlt : m11_32.toNat * 2 ^ 32 < 2 ^ 64 := by
          rw [h64]; exact Nat.mul_lt_mul_of_pos_right h32_lt (by decide)
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.zeroExtend, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt h32_lt64, Nat.mod_eq_of_lt hlt]
        congr 1
        dsimp only [m11_32]
        simp only [bv32_add_mod, bv32_mul_mod]
        simp only [bv32_hi_toNat]
        simp only [bv32_trunc_toNat]
        rw [mod32_add4_perm, Nat.mul_comm (sigBLo.toNat % 2 ^ 32), Nat.mul_comm (sigBLo.toNat / 2 ^ 32)]
      rw [bv64_adc_add_mod]
      change (_ + xs2.toNat + (BitVec.zeroExtend 64 m11_32 <<< 32).toNat + _) % 2 ^ 64 = _
      rw [hxs2, hm11]
    have hrem_lt128 : inv.rem < 2 ^ 128 := by
      have h1 := inv.hrem_hi; have h2 := fin.hB_hi
      have h3 : inv.rem < 2 ^ 114 := by dsimp only [inv] at h1 ⊢; omega
      exact Nat.lt_trans h3 (by decide)
    have hRem := bv128_negs_sbc_eq hprod_mod hrem_lt128
      (by rw [bv128_sigA_shl_mod hSigALo, ← inv.hrem_eq])
    exact div_B7_ok onExit pl ab a b inv hexp_hi sigBLo _ _ sigBHi rawQLo rawQHi hSigB hRem hRawQ

private theorem div_B13_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (fin : DivFinInv a b)
    (sigBLo sigALo sigBFracHi sigBHi rawQLo rawQHi : BitVec 64)
    (hSigB : sigBHi.toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB * 2 ^ fin.sb)
    (hSigBFrac : BitVec.truncate 32 sigBFracHi = BitVec.truncate 32 sigBHi)
    (hSigALo : sigALo.toNat = (fin.sigA * 2 ^ fin.sa) % 2 ^ 64)
    (hRawQ : rawQHi.toNat * 2 ^ 64 + rawQLo.toNat = DivPure.divRawQ (fin.sigA * 2 ^ fin.sa) (fin.sigB * 2 ^ fin.sb))
    (hHigh : rawQHi >>> 49 ≠ 0#64) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 13
      [.int .w64 fin.signHi, .int .w64 sigBLo, .int .w64 sigALo, .int .w64 sigBFracHi,
       .int .w64 sigBHi, .int .w64 ((BitVec.ofInt 32 fin.expDiff).zeroExtend 64),
       .int .w64 rawQLo, .int .w64 (ab 0 + 256#64), .int .w64 rawQHi] := by
  have hRawQ_ge113 : 2 ^ 113 ≤ DivPure.divRawQ (fin.sigA * 2 ^ fin.sa) (fin.sigB * 2 ^ fin.sb) := by
    have hhi_ge : 2 ^ 49 ≤ rawQHi.toNat := by
      apply Classical.byContradiction; intro hlt
      apply hHigh; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
    have h113 : (2 ^ 113 : Nat) = 2 ^ 49 * 2 ^ 64 := by decide
    have h1 := Nat.mul_le_mul_right (2 ^ 64) hhi_ge
    rw [← h113] at h1; omega
  have hCore := DivPure.divCore_bounds fin.expDiff fin.hA_lo fin.hA_hi fin.hB_lo fin.hB_hi
  dsimp only [DivPure.divCore] at hCore
  simp only [hRawQ_ge113, ↓reduceIte] at hCore
  obtain ⟨hq_lo, hq_hi, hrem_eq, _, hrem_hi, hrem_ne, _⟩ := hCore
  let inv : DivPostCoreInv a b := {
    toDivFinInv := fin
    q := DivPure.divRawQ (fin.sigA * 2 ^ fin.sa) (fin.sigB * 2 ^ fin.sb) / 2
    rem := (fin.sigA * 2 ^ fin.sa) * 2 ^ 112 -
      (DivPure.divRawQ (fin.sigA * 2 ^ fin.sa) (fin.sigB * 2 ^ fin.sb) / 2) * (fin.sigB * 2 ^ fin.sb)
    s := 112
    expS := fin.expDiff
    hs := Or.inl rfl
    hq_lo := hq_lo
    hq_hi := hq_hi
    hrem_eq := hrem_eq
    hrem_hi := hrem_hi
    hrem_ne := hrem_ne
    hexpS := by dsimp only [DivFinInv.expDiff]; simp only [Int.ofNat_eq_natCast]; omega
  }
  let qLo : BitVec 64 := rawQLo >>> 1 ||| rawQHi <<< 63
  let qHi : BitVec 64 := rawQHi >>> 1
  have hQ_eq : qHi.toNat * 2 ^ 64 + qLo.toNat = inv.q := by
    dsimp only [qLo, qHi, inv]
    rw [← hRawQ]
    have hqLo_lt := rawQLo.isLt; have hqHi_lt := rawQHi.isLt
    have hlo_or : (rawQLo >>> 1 ||| rawQHi <<< 63).toNat = (rawQHi.toNat % 2) * 2 ^ 63 + rawQLo.toNat / 2 := by
      have hsr : (rawQLo >>> 1).toNat = rawQLo.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hsl : (rawQHi <<< 63).toNat = (rawQHi.toNat % 2) * 2 ^ 63 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        have h64 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
        rw [h64, Nat.mul_mod_mul_right]
      rw [BitVec.toNat_or, hsr, hsl, Nat.or_comm]
      have hdiv_lt : rawQLo.toNat / 2 < 2 ^ 63 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)
      have h := Nat.shiftLeft_add_eq_or_of_lt (a := rawQHi.toNat % 2) hdiv_lt
      rw [Nat.shiftLeft_eq] at h; exact h.symm
    have hhi_sr : (rawQHi >>> 1).toNat = rawQHi.toNat / 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hhi_sr, hlo_or]
    have h64 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
    have hdm := Nat.div_add_mod rawQHi.toNat 2
    have hdiv_sum : (rawQHi.toNat * 2 ^ 64 + rawQLo.toNat) / 2 =
        rawQHi.toNat * 2 ^ 63 + rawQLo.toNat / 2 := by
      rw [h64, ← Nat.mul_assoc, Nat.mul_comm rawQHi.toNat 2, Nat.mul_assoc,
        Nat.mul_add_div (by decide : 0 < 2)]
    rw [hdiv_sum]
    have hhi_split : rawQHi.toNat * 2 ^ 63 = (rawQHi.toNat / 2) * 2 ^ 64 + (rawQHi.toNat % 2) * 2 ^ 63 := by
      calc rawQHi.toNat * 2 ^ 63 = (2 * (rawQHi.toNat / 2) + rawQHi.toNat % 2) * 2 ^ 63 := by rw [hdm]
        _ = (rawQHi.toNat / 2) * 2 ^ 64 + (rawQHi.toNat % 2) * 2 ^ 63 := by
            rw [Nat.add_mul, Nat.mul_comm 2 (rawQHi.toNat / 2), Nat.mul_assoc, ← h64]
    rw [hhi_split, Nat.add_assoc]
  have htrunc_qHi : BitVec.truncate 32 (rawQHi >>> 1 &&& 4294967295#64) = BitVec.truncate 32 qHi := by
    apply BitVec.eq_of_toNat_eq
    rw [bv32_trunc_toNat, bv32_trunc_toNat, BitVec.toNat_and,
      show (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have htrunc_qHi33 : BitVec.truncate 32 (rawQHi >>> 33) = BitVec.truncate 32 (qHi >>> 32) := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [qHi]
    rw [bv32_trunc_toNat, bv32_trunc_toNat, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have htrunc_qLo : BitVec.truncate 32 (rawQLo >>> 1) = BitVec.truncate 32 qLo := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [qLo]
    rw [bv32_trunc_toNat, bv32_trunc_toNat, BitVec.toNat_or]
    have hsl : (rawQHi <<< 63).toNat = (rawQHi.toNat % 2) * 2 ^ 63 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have h64 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
      rw [h64, Nat.mul_mod_mul_right]
    have hdiv_lt : (rawQLo >>> 1).toNat < 2 ^ 63 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by have := rawQLo.isLt; omega)
    rw [hsl, Nat.or_comm]
    have h := Nat.shiftLeft_add_eq_or_of_lt (a := rawQHi.toNat % 2) hdiv_lt
    rw [Nat.shiftLeft_eq] at h
    rw [← h, show (2 ^ 63 : Nat) = 2 ^ 31 * 2 ^ 32 by decide, ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
  have hslt : (BitVec.ofInt 32 inv.expS).slt 16384#32 = decide (inv.expS < 16384) := by
    have ⟨hlo, hhi⟩ := inv.expS_bounds
    rw [BitVec.slt, BitVec.toInt_ofInt, show (16384#32 : BitVec 32).toInt = 16384 by decide,
      Int.bmod_eq_of_le (by omega) (by omega)]
  prog_steps_block
  split
  · rename_i hlt
    have hexp_hi : inv.expS ≤ 16383 := by
      have h1 : (BitVec.ofInt 32 inv.expS).slt 16384#32 = true := by simpa using hlt
      rw [hslt] at h1; have := of_decide_eq_true h1; omega
    have hprod_mod :
        ((evalAdc W.w64
            (((BitVec.zeroExtend 64 (BitVec.truncate 32 (qLo >>> 32)) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
              BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32))) >>> 32 |||
              BitVec.zeroExtend 64
                (if (!evalOvfPred OvfPred.addU W.w64
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 (qLo >>> 32)) *
                      BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo))
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
                      BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32)))) = true
                  then 0#32 else 1#32) <<< 32) +
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (qLo >>> 32)) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32)) +
              BitVec.zeroExtend 64 (BitVec.truncate 32 (rawQHi >>> 1 &&& 4294967295#64)) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
              BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 sigBFracHi)))
            (BitVec.zeroExtend 64
              (BitVec.truncate 32 sigBLo * BitVec.truncate 32 (rawQHi >>> 33) +
                BitVec.truncate 32 (rawQLo >>> 1) * BitVec.truncate 32 (sigBHi >>> 32) +
                BitVec.truncate 32 (sigBLo >>> 32) * BitVec.truncate 32 qHi +
                BitVec.truncate 32 (qLo >>> 32) * BitVec.truncate 32 sigBFracHi) <<< 32)
            (evalOvfPred OvfPred.addU W.w64
              (BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
                BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo))
              ((BitVec.zeroExtend 64 (BitVec.truncate 32 (qLo >>> 32)) *
                  BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
                BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
                  BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32))) <<< 32))).toNat * 2 ^ 64 +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
            BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (qLo >>> 32)) *
              BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
            BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
              BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32))) <<< 32).toNat) % 2 ^ 128 =
        (inv.q * (fin.sigB * 2 ^ fin.sb)) % 2 ^ 128 := by
      rw [← hQ_eq, ← hSigB, hSigBFrac, htrunc_qHi, htrunc_qHi33, htrunc_qLo]
      apply bv64_mul128_core_mod qLo qHi sigBLo sigBHi
      let xs2 := BitVec.zeroExtend 64 (BitVec.truncate 32 (qLo >>> 32)) *
            BitVec.zeroExtend 64 (BitVec.truncate 32 (sigBLo >>> 32)) +
          BitVec.zeroExtend 64 (BitVec.truncate 32 qHi) *
            BitVec.zeroExtend 64 (BitVec.truncate 32 sigBLo) +
          BitVec.zeroExtend 64 (BitVec.truncate 32 qLo) *
            BitVec.zeroExtend 64 (BitVec.truncate 32 sigBHi)
      let m11_32 := BitVec.truncate 32 sigBLo * BitVec.truncate 32 (qHi >>> 32) +
        BitVec.truncate 32 qLo * BitVec.truncate 32 (sigBHi >>> 32) +
        BitVec.truncate 32 (sigBLo >>> 32) * BitVec.truncate 32 qHi +
        BitVec.truncate 32 (qLo >>> 32) * BitVec.truncate 32 sigBHi
      have hxs2 : xs2.toNat =
          ((qLo.toNat / 2 ^ 32) * (sigBLo.toNat / 2 ^ 32) +
           (qLo.toNat % 2 ^ 32) * (sigBHi.toNat % 2 ^ 32) +
           (qHi.toNat % 2 ^ 32) * (sigBLo.toNat % 2 ^ 32)) % 2 ^ 64 := by
        dsimp only [xs2]
        rw [BitVec.toNat_add, BitVec.toNat_add, bv64_umull_toNat, bv64_umull_toNat, bv64_umull_toNat,
          bv32_hi_toNat, bv32_hi_toNat, bv32_trunc_toNat, bv32_trunc_toNat,
          bv32_trunc_toNat, bv32_trunc_toNat, Nat.mod_add_mod]
        congr 1; omega
      have hm11 : (BitVec.zeroExtend 64 m11_32 <<< 32).toNat =
          (((qLo.toNat % 2 ^ 32) * (sigBHi.toNat / 2 ^ 32) +
            (qHi.toNat / 2 ^ 32) * (sigBLo.toNat % 2 ^ 32) +
            (qLo.toNat / 2 ^ 32) * (sigBHi.toNat % 2 ^ 32) +
            (qHi.toNat % 2 ^ 32) * (sigBLo.toNat / 2 ^ 32)) % 2 ^ 32) * 2 ^ 32 := by
        have h32_lt : m11_32.toNat < 2 ^ 32 := m11_32.isLt
        have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
        have h32_lt64 : m11_32.toNat < 2 ^ 64 := Nat.lt_trans h32_lt (by decide)
        have hlt : m11_32.toNat * 2 ^ 32 < 2 ^ 64 := by
          rw [h64]; exact Nat.mul_lt_mul_of_pos_right h32_lt (by decide)
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.zeroExtend, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt h32_lt64, Nat.mod_eq_of_lt hlt]
        congr 1
        dsimp only [m11_32]
        simp only [bv32_add_mod, bv32_mul_mod]
        simp only [bv32_hi_toNat]
        simp only [bv32_trunc_toNat]
        rw [mod32_add4_perm, Nat.mul_comm (sigBLo.toNat % 2 ^ 32), Nat.mul_comm (sigBLo.toNat / 2 ^ 32)]
        congr 1; omega
      rw [bv64_add_adc_mod]
      change (_ + xs2.toNat + (BitVec.zeroExtend 64 m11_32 <<< 32).toNat + _) % 2 ^ 64 = _
      rw [hxs2, hm11]
    have hrem_lt128 : inv.rem < 2 ^ 128 := by
      have h1 := inv.hrem_hi; have h2 := fin.hB_hi
      have h3 : inv.rem < 2 ^ 114 := by dsimp only [inv] at h1 ⊢; omega
      exact Nat.lt_trans h3 (by decide)
    have hRem := bv128_negs_sbc_eq hprod_mod hrem_lt128
      (by rw [bv128_sigA_shl_mod hSigALo, ← inv.hrem_eq])
    exact div_B7_ok onExit pl ab a b inv hexp_hi sigBLo _ _ sigBHi qLo qHi hSigB hRem hQ_eq
  · rename_i hge
    have hexp_ge : (16384 : Int) ≤ inv.expS := by
      have h1 : (BitVec.ofInt 32 inv.expS).slt 16384#32 = false := by
        cases h : (BitVec.ofInt 32 inv.expS).slt 16384#32
        · rfl
        · exfalso; exact hge (by simpa using h)
      rw [hslt] at h1; have := of_decide_eq_false h1; omega
    have hinf : F128DivNoUnderflow a b →
        F128ResultEq (f128Div a b) ((inv.signHi ||| 0x7fff000000000000#64) ++ 0#64) := by
      intro hNoUdf
      have hspec := (inv.f128Div_spec hNoUdf).2.2
      simp only [hexp_ge, ↓reduceIte] at hspec
      apply f128ResultEq_of_eq
      rw [hspec, f128_packInf_eq_append]; rfl
    exact div_B14_ok onExit pl ab a b inv.signHi hinf

/-! ### Stage 3: `B3` → `B4` → `B5` (Reciprocal Approximation & Quotient) -/

private theorem bv64_extr63_nr (hi lo : BitVec 64) :
    (lo >>> 63 ||| hi <<< 1).toNat = ((hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ 63) % 2 ^ 64 := by
  have hlo := lo.isLt; have hhi := hi.isLt
  have hsr : (lo >>> 63).toNat = lo.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hsl : (hi <<< 1).toNat = (hi.toNat * 2) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hor : (lo >>> 63 ||| hi <<< 1).toNat = ((hi.toNat * 2) % 2 ^ 64) + lo.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_or, hsr, hsl, Nat.or_comm]
    have hdiv_lt : lo.toNat / 2 ^ 63 < 2 ^ 1 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 63)).mpr (by omega)
    have h64 : (2 ^ 64 : Nat) = 2 ^ 63 * 2 := by decide
    have hmod_mul : (hi.toNat * 2) % 2 ^ 64 = (hi.toNat % 2 ^ 63) * 2 := by
      rw [h64, Nat.mul_mod_mul_right]
    rw [hmod_mul]
    have h := Nat.shiftLeft_add_eq_or_of_lt (a := hi.toNat % 2 ^ 63) hdiv_lt
    rw [Nat.shiftLeft_eq] at h; exact h.symm
  rw [hor]
  have h64 : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
  have hdiv : (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ 63 = hi.toNat * 2 + lo.toNat / 2 ^ 63 := by
    rw [h64, ← Nat.mul_assoc, Nat.mul_comm (hi.toNat * 2) (2 ^ 63),
      Nat.mul_add_div (by decide : 0 < 2 ^ 63)]
  rw [hdiv]
  have hdiv_lt : lo.toNat / 2 ^ 63 < 2 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 63)).mpr (by omega)
  have h64b : (2 ^ 64 : Nat) = 2 ^ 63 * 2 := by decide
  have heven : (hi.toNat * 2) % 2 ^ 64 + lo.toNat / 2 ^ 63 < 2 ^ 64 := by
    rw [h64b, Nat.mul_mod_mul_right]
    have : hi.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
    omega
  rw [← Nat.mod_eq_of_lt heven, Nat.mod_add_mod]

private theorem evalBinOp_mulhU_toNat (a b : BitVec 64) :
    (evalBinOp .mulhU .w64 a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  have hlt : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := by
    have h128 : (2 ^ 64 * 2 ^ 64 : Nat) = 2 ^ 64 * 2 ^ 64 := rfl
    have hle : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hlt2 : (2 ^ 64 - 1) * (2 ^ 64 - 1) < 2 ^ 64 * 2 ^ 64 := by decide
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr (by omega)
  unfold evalBinOp
  simp only [W.bits, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

private theorem bv64_nr_step_toNat (x0 r : BitVec 64) :
    ((0#64 - evalBinOp .mulhU .w64 r x0 * r) >>> 63 |||
      evalBinOp .mulhU .w64 r (0#64 - evalBinOp .mulhU .w64 r x0) <<< 1).toNat =
      DivPure.divNr64Step x0.toNat r.toNat := by
  rw [bv64_extr63_nr, evalBinOp_mulhU_toNat]
  let p := evalBinOp .mulhU .w64 r x0
  let negP := 0#64 - p
  have hp : p.toNat = (r.toNat * x0.toNat) / 2 ^ 64 := evalBinOp_mulhU_toNat r x0
  have hnegP : negP.toNat = (2 ^ 64 - p.toNat) % 2 ^ 64 := by
    dsimp only [negP]; rw [BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
  have hm_eq : 0#64 - p * r = r * negP := by
    dsimp only [negP]; rw [BitVec.zero_sub, BitVec.zero_sub, ← BitVec.neg_mul, BitVec.mul_comm]
  have hm : (0#64 - p * r).toNat = (r.toNat * negP.toNat) % 2 ^ 64 := by
    rw [hm_eq, BitVec.toNat_mul]
  change ((r.toNat * negP.toNat / 2 ^ 64 * 2 ^ 64 + (0#64 - p * r).toNat) / 2 ^ 63) % 2 ^ 64 = _
  rw [hm]
  have hcomb : (r.toNat * negP.toNat / 2 ^ 64) * 2 ^ 64 + (r.toNat * negP.toNat) % 2 ^ 64 =
      r.toNat * negP.toNat := by
    rw [Nat.mul_comm _ (2 ^ 64)]; exact Nat.div_add_mod _ _
  dsimp only [DivPure.divNr64Step]
  rw [hcomb, hnegP, hp]

private theorem bv64_nr_step_comm_toNat (x0 r : BitVec 64) :
    ((0#64 - evalBinOp .mulhU .w64 x0 r * r) >>> 63 |||
      evalBinOp .mulhU .w64 (0#64 - evalBinOp .mulhU .w64 x0 r) r <<< 1).toNat =
      DivPure.divNr64Step x0.toNat r.toNat := by
  have hm1 : evalBinOp .mulhU .w64 x0 r = evalBinOp .mulhU .w64 r x0 := by
    apply BitVec.eq_of_toNat_eq
    rw [evalBinOp_mulhU_toNat, evalBinOp_mulhU_toNat, Nat.mul_comm]
  have hm2 : ∀ y : BitVec 64, evalBinOp .mulhU .w64 y r = evalBinOp .mulhU .w64 r y := by
    intro y; apply BitVec.eq_of_toNat_eq
    rw [evalBinOp_mulhU_toNat, evalBinOp_mulhU_toNat, Nat.mul_comm]
  rw [hm1, hm2]
  exact bv64_nr_step_toNat x0 r

private theorem bv4x2_hi_eq (p31 p21 p30 p11 p20 p01 p10 p00 : BitVec 64) {P : Nat}
    (hp31_hi : p31.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1))
    (hp21_hi : p21.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1))
    (hp30_hi : p30.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1))
    (hP : P = p31.toNat * 2 ^ 128 + (p21.toNat + p30.toNat) * 2 ^ 96 +
      (p11.toNat + p20.toNat) * 2 ^ 64 + (p01.toNat + p10.toNat) * 2 ^ 32 + p00.toNat)
    (hP_lt : P / 2 ^ 64 < 2 ^ 128) :
    let s5 := p21 + p30
    let c5 := evalOvfPred .addU .w64 p21 p30
    let c6n := BitVec.zeroExtend 64 (if (!c5) = true then 0#32 else 1#32)
    let x5m := (s5 >>> 32) ||| (c6n <<< 32)
    let s1 := p01 + p10
    let c1 := evalOvfPred .addU .w64 p01 p10
    let c19n := BitVec.zeroExtend 64 (if (!c1) = true then 0#32 else 1#32)
    let x1m := (s1 >>> 32) ||| (c19n <<< 32)
    let s0a := p11 + p20
    let c0a := evalOvfPred .addU .w64 p11 p20
    let c6bn := BitVec.zeroExtend 64 (if (!c0a) = true then 0#32 else 1#32)
    let u31 := x5m + p31
    let s0b := s0a + x1m
    let cs0b := evalOvfPred .addU .w64 s0a x1m
    let c3b := if (!cs0b) = true then c6bn else c6bn + 1#64
    let s0c := s0b + (s5 <<< 32)
    let cs0c := evalOvfPred .addU .w64 s0b (s5 <<< 32)
    let c3c := if (!cs0c) = true then c3b else c3b + 1#64
    let ccmn := evalOvfPred .addU .w64 p00 (s1 <<< 32)
    let lo := evalAdc .w64 s0c 0#64 ccmn
    let clo := evalAdcCarry .w64 s0c 0#64 ccmn
    let hi := evalAdc .w64 u31 c3c clo
    hi.toNat * 2 ^ 64 + lo.toNat = P / 2 ^ 64 := by
  intro s5 c5 c6n x5m s1 c1 c19n x1m s0a c0a c6bn u31 s0b cs0b c3b s0c cs0c c3c ccmn lo clo hi
  have hs5 := bv64_add_ovf_toNat p21 p30
  have hc6 : c6n.toNat = if c5 then 1 else 0 := bv64_cset_hs_toNat c5
  have hex5 : x5m.toNat * 2 ^ 64 + (s5 <<< 32).toNat = (c6n.toNat * 2 ^ 64 + s5.toNat) * 2 ^ 32 :=
    bv64_extr32_toNat c6n s5 (by rw [hc6]; cases c5 <;> decide)
  have hs1 := bv64_add_ovf_toNat p01 p10
  have hc19 : c19n.toNat = if c1 then 1 else 0 := bv64_cset_hs_toNat c1
  have hex1 : x1m.toNat * 2 ^ 64 + (s1 <<< 32).toNat = (c19n.toNat * 2 ^ 64 + s1.toNat) * 2 ^ 32 :=
    bv64_extr32_toNat c19n s1 (by rw [hc19]; cases c1 <;> decide)
  have hs0a := bv64_add_ovf_toNat p11 p20
  have hc6b : c6bn.toNat = if c0a then 1 else 0 := bv64_cset_hs_toNat c0a
  have hx5m_le : x5m.toNat ≤ 2 * 2 ^ 32 - 2 := by
    have h1 : c6n.toNat * 2 ^ 64 + s5.toNat = p21.toNat + p30.toNat := by
      rw [hc6, Nat.add_comm]; exact hs5
    have h2 : (p21.toNat + p30.toNat) * 2 ^ 32 ≤ 2 * ((2 ^ 32 - 1) * (2 ^ 32 - 1)) * 2 ^ 32 := by
      exact Nat.mul_le_mul_right (2 ^ 32) (by omega)
    have h3 : 2 * ((2 ^ 32 - 1) * (2 ^ 32 - 1)) * 2 ^ 32 < (2 * 2 ^ 32 - 1) * 2 ^ 64 := by decide
    have h4 : x5m.toNat * 2 ^ 64 < (2 * 2 ^ 32 - 1) * 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (by rw [hex5, h1]; exact h2)) h3
    have h5 : x5m.toNat < 2 * 2 ^ 32 - 1 := Nat.lt_of_mul_lt_mul_right h4
    omega
  have hu31_lt : x5m.toNat + p31.toNat < 2 ^ 64 := by
    have h1 : (2 * 2 ^ 32 - 2) + (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by decide
    omega
  have hu31 : u31.toNat = p31.toNat + x5m.toNat := by
    dsimp only [u31]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt hu31_lt, Nat.add_comm]
  have hs0b := bv64_add_ovf_toNat s0a x1m
  have hc3b : c3b.toNat = c6bn.toNat + (if cs0b then 1 else 0) :=
    bv64_cinc_hs_toNat c6bn cs0b (by rw [hc6b]; cases c0a <;> decide)
  have hs0c := bv64_add_ovf_toNat s0b (s5 <<< 32)
  have hc3c : c3c.toNat = c3b.toNat + (if cs0c then 1 else 0) :=
    bv64_cinc_hs_toNat c3b cs0c (by rw [hc3b, hc6b]; cases c0a <;> cases cs0b <;> decide)
  have hcmn := bv64_add_ovf_toNat p00 (s1 <<< 32)
  have hhi0 : lo.toNat + (if clo then 1 else 0) * 2 ^ 64 = s0c.toNat + 0 + (if ccmn then 1 else 0) :=
    bv64_adc_carry_toNat s0c 0#64 ccmn
  have hhi1_c := bv64_adc_carry_toNat u31 c3c clo
  exact DivPure.div_4x2_hi_algebra hP hP_lt (p00 + (s1 <<< 32)).isLt
    hs5 hc6 hex5 hs1 hc19 hex1 hs0a hc6b hu31 hs0b hc3b hs0c hc3c hcmn hhi0 hhi1_c

private theorem evalAdc_comm (w : W) (a b : BitVec w.bits) (c : Bool) :
    evalAdc w a b c = evalAdc w b a c := by
  unfold evalAdc; rw [BitVec.add_comm a b]

private theorem bv128_sub2_eq (hi lo : BitVec 64) :
    (evalAdc .w64 hi 0xffffffffffffffff#64 ((2#64).ule lo)).toNat * 2 ^ 64 + (lo - 2#64).toNat =
      (hi.toNat * 2 ^ 64 + lo.toNat + 2 ^ 128 - 2) % 2 ^ 128 := by
  have hlo := lo.isLt; have hhi := hi.isLt
  have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
  have hff : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  have h2 : (2#64 : BitVec 64).toNat = 2 := by decide
  have huge : ((2#64).ule lo) = decide (2 ≤ lo.toNat) := by
    rw [BitVec.ule, h2]
  have hhi_t : evalAdc .w64 hi 0xffffffffffffffff#64 true = hi := by
    unfold evalAdc; simp only [W.bits, ↓reduceIte]
    rw [BitVec.add_assoc, show (0xffffffffffffffff#64 + BitVec.ofNat 64 1 : BitVec 64) = 0#64 by decide,
      BitVec.add_zero]
  have hhi_f : evalAdc .w64 hi 0xffffffffffffffff#64 false = hi + 0xffffffffffffffff#64 := by
    unfold evalAdc; simp only [W.bits, Bool.false_eq_true, ↓reduceIte]
    rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 by rfl, BitVec.add_zero]
  by_cases hge : 2 ≤ lo.toNat
  · have hgeT : ((2#64).ule lo) = true := by rw [huge, decide_eq_true hge]
    have hlo_sub : (lo - 2#64).toNat = lo.toNat - 2 := by
      rw [BitVec.toNat_sub, h2, show 2 ^ 64 - 2 + lo.toNat = (lo.toNat - 2) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hgeT, hhi_t, hlo_sub]
    have hlt128 : hi.toNat * 2 ^ 64 + (lo.toNat - 2) < 2 ^ 128 := by
      have h1 := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_sub_one_of_lt hhi)
      rw [Nat.sub_mul, Nat.one_mul, ← h128] at h1; omega
    rw [show hi.toNat * 2 ^ 64 + lo.toNat + 2 ^ 128 - 2 = (hi.toNat * 2 ^ 64 + (lo.toNat - 2)) + 2 ^ 128 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlt128]
  · have hgeF : ((2#64).ule lo) = false := by rw [huge, decide_eq_false hge]
    have hlo_sub : (lo - 2#64).toNat = 2 ^ 64 - 2 + lo.toNat := by
      rw [BitVec.toNat_sub, h2, Nat.mod_eq_of_lt (by omega)]
    rw [hgeF, hhi_f, hlo_sub, BitVec.toNat_add, hff]
    by_cases h0 : hi.toNat = 0
    · rw [h0, Nat.zero_add, Nat.zero_mul, Nat.zero_add,
        Nat.mod_eq_of_lt (by decide : 2 ^ 64 - 1 < 2 ^ 64), Nat.sub_mul, Nat.one_mul, ← h128]
      have hlt : lo.toNat + 2 ^ 128 - 2 < 2 ^ 128 := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    · have hhi_sub : (hi.toNat + (2 ^ 64 - 1)) % 2 ^ 64 = hi.toNat - 1 := by
        rw [show hi.toNat + (2 ^ 64 - 1) = (hi.toNat - 1) + 2 ^ 64 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hhi_sub]
      have hge64 : 2 ^ 64 ≤ hi.toNat * 2 ^ 64 := Nat.le_mul_of_pos_left _ (by omega)
      have hsub_mul : (hi.toNat - 1) * 2 ^ 64 + (2 ^ 64 - 2 + lo.toNat) =
          hi.toNat * 2 ^ 64 + lo.toNat - 2 := by
        rw [Nat.sub_mul, Nat.one_mul]; omega
      rw [hsub_mul]
      have hlt128 : hi.toNat * 2 ^ 64 + lo.toNat - 2 < 2 ^ 128 := by
        have h1 := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_sub_one_of_lt hhi)
        rw [Nat.sub_mul, Nat.one_mul, ← h128] at h1; omega
      rw [show hi.toNat * 2 ^ 64 + lo.toNat + 2 ^ 128 - 2 = (hi.toNat * 2 ^ 64 + lo.toNat - 2) + 2 ^ 128 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt128]

private theorem bv4x4_rawQ_eq
    (p33 p23 p32 p13 p31 p22 p03 p12 p03' p21 p02 p11 p20 p01 p10 : BitVec 64) {P : Nat}
    (hp33_hi : p33.toNat < 2 ^ 52)
    (hp23_hi : p23.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1))
    (hp32_hi : p32.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1))
    (hP : P = p33.toNat * 2 ^ 192 + (p23.toNat + p32.toNat) * 2 ^ 160 +
      (p13.toNat + p31.toNat + p22.toNat) * 2 ^ 128 +
      (p03.toNat + p12.toNat + p03'.toNat + p21.toNat) * 2 ^ 96 +
      (p02.toNat + p11.toNat + p20.toNat) * 2 ^ 64 + (p01.toNat + p10.toNat) * 2 ^ 32) :
    let s2 := p01 + p10
    let c21 := evalOvfPred .addU .w64 p01 p10
    let c21n := BitVec.zeroExtend 64 (if (!c21) = true then 0#32 else 1#32)
    let x1m := (s2 >>> 32) ||| (c21n <<< 32)
    let s4 := p02 + p11
    let c24 := evalOvfPred .addU .w64 p02 p11
    let c24n := BitVec.zeroExtend 64 (if (!c24) = true then 0#32 else 1#32)
    let s0a := p03 + p12
    let c3a := evalOvfPred .addU .w64 p03 p12
    let c3an := BitVec.zeroExtend 64 (if (!c3a) = true then 0#32 else 1#32)
    let s0b := s0a + p03'
    let cs0b := evalOvfPred .addU .w64 s0a p03'
    let c3b := if (!cs0b) = true then c3an else c3an + 1#64
    let s0c := s0b + p21
    let cs0c := evalOvfPred .addU .w64 s0b p21
    let c3c := if (!cs0c) = true then c3b else c3b + 1#64
    let x2m := (s0c >>> 32) ||| (c3c <<< 32)
    let s5 := p23 + p32
    let c6 := evalOvfPred .addU .w64 p23 p32
    let c6n := BitVec.zeroExtend 64 (if (!c6) = true then 0#32 else 1#32)
    let x3m := (s5 >>> 32) ||| (c6n <<< 32)
    let s1 := p13 + p31
    let c7 := evalOvfPred .addU .w64 p13 p31
    let c7n := BitVec.zeroExtend 64 (if (!c7) = true then 0#32 else 1#32)
    let s16a := s1 + p22
    let cs16a := evalOvfPred .addU .w64 s1 p22
    let c2 := if (!cs16a) = true then c7n else c7n + 1#64
    let s18a := s4 + p20
    let cs18a := evalOvfPred .addU .w64 s4 p20
    let awc16b := evalAdc .w64 s16a c24n cs18a
    let c16b := evalAdcCarry .w64 s16a c24n cs18a
    let awc17a := evalAdc .w64 c2 p33 c16b
    let s18b := s18a + x1m
    let c1 := evalOvfPred .addU .w64 s18a x1m
    let c1n := BitVec.zeroExtend 64 (if (!c1) = true then 0#32 else 1#32)
    let s16c := awc16b + (s5 <<< 32)
    let cs16c := evalOvfPred .addU .w64 awc16b (s5 <<< 32)
    let awc17b := evalAdc .w64 awc17a x3m cs16c
    let s16d := s16c + x2m
    let cs16d := evalOvfPred .addU .w64 s16c x2m
    let s17c := if (!cs16d) = true then awc17b else awc17b + 1#64
    let ccmn := evalOvfPred .addU .w64 s18b (s0c <<< 32)
    let qlo := evalAdc .w64 s16d c1n ccmn
    let cqlo := evalAdcCarry .w64 s16d c1n ccmn
    let qhi := if (!cqlo) = true then s17c else s17c + 1#64
    qhi.toNat * 2 ^ 64 + qlo.toNat = P / 2 ^ 128 := by
  intro s2 c21 c21n x1m s4 c24 c24n s0a c3a c3an s0b cs0b c3b s0c cs0c c3c x2m
    s5 c6 c6n x3m s1 c7 c7n s16a cs16a c2 s18a cs18a awc16b c16b awc17a
    s18b c1 c1n s16c cs16c awc17b s16d cs16d s17c ccmn qlo cqlo qhi
  have hs2 := bv64_add_ovf_toNat p01 p10
  have hc21 : c21n.toNat = if c21 then 1 else 0 := bv64_cset_hs_toNat c21
  have hex2 : x1m.toNat * 2 ^ 64 + (s2 <<< 32).toNat = (c21n.toNat * 2 ^ 64 + s2.toNat) * 2 ^ 32 :=
    bv64_extr32_toNat c21n s2 (by rw [hc21]; cases c21 <;> decide)
  have hs4 := bv64_add_ovf_toNat p02 p11
  have hc24 : c24n.toNat = if c24 then 1 else 0 := bv64_cset_hs_toNat c24
  have hs0a := bv64_add_ovf_toNat p03 p12
  have hc3a : c3an.toNat = if c3a then 1 else 0 := bv64_cset_hs_toNat c3a
  have hs0b := bv64_add_ovf_toNat s0a p03'
  have hc3b : c3b.toNat = c3an.toNat + (if cs0b then 1 else 0) :=
    bv64_cinc_hs_toNat c3an cs0b (by rw [hc3a]; cases c3a <;> decide)
  have hs0c := bv64_add_ovf_toNat s0b p21
  have hc3c : c3c.toNat = c3b.toNat + (if cs0c then 1 else 0) :=
    bv64_cinc_hs_toNat c3b cs0c (by rw [hc3b, hc3a]; cases c3a <;> cases cs0b <;> decide)
  have hex0 : x2m.toNat * 2 ^ 64 + (s0c <<< 32).toNat = (c3c.toNat * 2 ^ 64 + s0c.toNat) * 2 ^ 32 :=
    bv64_extr32_toNat c3c s0c (by rw [hc3c, hc3b, hc3a]; cases c3a <;> cases cs0b <;> cases cs0c <;> decide)
  have hs5 := bv64_add_ovf_toNat p23 p32
  have hc6 : c6n.toNat = if c6 then 1 else 0 := bv64_cset_hs_toNat c6
  have hex5 : x3m.toNat * 2 ^ 64 + (s5 <<< 32).toNat = (c6n.toNat * 2 ^ 64 + s5.toNat) * 2 ^ 32 :=
    bv64_extr32_toNat c6n s5 (by rw [hc6]; cases c6 <;> decide)
  have hx3m_lt : x3m.toNat < 2 ^ 33 := by
    have h1 : c6n.toNat * 2 ^ 64 + s5.toNat = p23.toNat + p32.toNat := by
      rw [hc6, Nat.add_comm]; exact hs5
    have h2 : (p23.toNat + p32.toNat) * 2 ^ 32 ≤ 2 * ((2 ^ 32 - 1) * (2 ^ 32 - 1)) * 2 ^ 32 :=
      Nat.mul_le_mul_right (2 ^ 32) (by omega)
    have h3 : 2 * ((2 ^ 32 - 1) * (2 ^ 32 - 1)) * 2 ^ 32 < 2 ^ 33 * 2 ^ 64 := by decide
    have h4 : x3m.toNat * 2 ^ 64 < 2 ^ 33 * 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (by rw [hex5, h1]; exact h2)) h3
    exact Nat.lt_of_mul_lt_mul_right h4
  have hs1 := bv64_add_ovf_toNat p13 p31
  have hc7 : c7n.toNat = if c7 then 1 else 0 := bv64_cset_hs_toNat c7
  have hs16a := bv64_add_ovf_toNat s1 p22
  have hc2 : c2.toNat = c7n.toNat + (if cs16a then 1 else 0) :=
    bv64_cinc_hs_toNat c7n cs16a (by rw [hc7]; cases c7 <;> decide)
  have hs18a := bv64_add_ovf_toNat s4 p20
  have hawc16b := bv64_adc_carry_toNat s16a c24n cs18a
  have hc2_le : c2.toNat ≤ 2 := by rw [hc2, hc7]; cases c7 <;> cases cs16a <;> decide
  have hawc17a_lt : c2.toNat + p33.toNat + (if c16b then 1 else 0) < 2 ^ 53 := by
    have : (if c16b then 1 else 0) ≤ 1 := by cases c16b <;> decide
    have h52 : 2 + 2 ^ 52 + 1 < 2 ^ 53 := by decide
    omega
  have hawc17a : awc17a.toNat = c2.toNat + p33.toNat + (if c16b then 1 else 0) := by
    have h := bv64_adc_carry_toNat c2 p33 c16b
    have hc0 : (if evalAdcCarry .w64 c2 p33 c16b then 1 else 0) = 0 := by
      unfold evalAdcCarry; simp only [W.bits]
      have hlt64 : c2.toNat + p33.toNat + (if c16b then 1 else 0) < 2 ^ 64 :=
        Nat.lt_trans hawc17a_lt (by decide)
      have hnot : ¬ (2 ^ 64 ≤ c2.toNat + p33.toNat + (if c16b then 1 else 0)) := by omega
      simp [hnot]
    rw [hc0, Nat.zero_mul, Nat.add_zero] at h; exact h
  have hs18b := bv64_add_ovf_toNat s18a x1m
  have hc1 : c1n.toNat = if c1 then 1 else 0 := bv64_cset_hs_toNat c1
  have hs16c := bv64_add_ovf_toNat awc16b (s5 <<< 32)
  have hawc17b_lt : awc17a.toNat + x3m.toNat + (if cs16c then 1 else 0) < 2 ^ 54 := by
    have : (if cs16c then 1 else 0) ≤ 1 := by cases cs16c <;> decide
    have h53 : 2 ^ 53 + 2 ^ 33 + 1 < 2 ^ 54 := by decide
    omega
  have hawc17b : awc17b.toNat = awc17a.toNat + x3m.toNat + (if cs16c then 1 else 0) := by
    have h := bv64_adc_carry_toNat awc17a x3m cs16c
    have hc0 : (if evalAdcCarry .w64 awc17a x3m cs16c then 1 else 0) = 0 := by
      unfold evalAdcCarry; simp only [W.bits]
      have hlt64 : awc17a.toNat + x3m.toNat + (if cs16c then 1 else 0) < 2 ^ 64 :=
        Nat.lt_trans hawc17b_lt (by decide)
      have hnot : ¬ (2 ^ 64 ≤ awc17a.toNat + x3m.toNat + (if cs16c then 1 else 0)) := by omega
      simp [hnot]
    rw [hc0, Nat.zero_mul, Nat.add_zero] at h; exact h
  have hs16d := bv64_add_ovf_toNat s16c x2m
  have hs17c : s17c.toNat = awc17b.toNat + (if cs16d then 1 else 0) :=
    bv64_cinc_hs_toNat awc17b cs16d (by
      have h54 : 2 ^ 54 + 1 < 2 ^ 64 := by decide
      omega)
  have hcmn := bv64_add_ovf_toNat s18b (s0c <<< 32)
  have hqlo := bv64_adc_carry_toNat s16d c1n ccmn
  have hqhi : qhi.toNat = s17c.toNat + (if cqlo then 1 else 0) :=
    bv64_cinc_hs_toNat s17c cqlo (by
      have : (if cs16d then 1 else 0) ≤ 1 := by cases cs16d <;> decide
      have h54 : 2 ^ 54 + 2 < 2 ^ 64 := by decide
      omega)
  exact DivPure.div_rawQ_4x4_algebra hP (s18b + (s0c <<< 32)).isLt (s2 <<< 32).isLt
    hs2 hc21 hex2 hs4 hc24 hs0a hc3a hs0b hc3b hs0c hc3c hex0
    hs5 hc6 hex5 hs1 hc7 hs16a hc2 hs18a hawc16b hawc17a
    hs18b hc1 hs16c hawc17b hs16d hs17c hcmn hqlo hqhi

private theorem div_B4_rawQ_eq {sigA sigB : Nat}
    (sigALo sigAFracHi r2SubLo r2SubHi : BitVec 64)
    (hSigAFrac_lt : sigAFracHi.toNat < 2 ^ 49)
    (hSigA : (sigAFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + sigALo.toNat = sigA)
    (hr2Sub : r2SubHi.toNat * 2 ^ 64 + r2SubLo.toNat =
      ((((2 ^ 128 - (((sigB <<< 15) * DivPure.divNr64 ((sigB <<< 15) / 2 ^ 64)) / 2 ^ 64) % 2 ^ 128) % 2 ^ 128) *
        DivPure.divNr64 ((sigB <<< 15) / 2 ^ 64)) / 2 ^ 64 + 2 ^ 128 - 2) % 2 ^ 128) :
    let a0 := BitVec.truncate 32 (sigALo <<< 2)
    let a1 := BitVec.truncate 32 (sigALo >>> 30 &&& 4294967295#64)
    let a2 := BitVec.truncate 32 (sigALo >>> 62 ||| sigAFracHi <<< 2)
    let a3 := BitVec.truncate 32 (sigAFracHi >>> 30 &&& 4294967295#64 ||| 262144#64)
    let v0 := BitVec.truncate 32 r2SubLo
    let v1 := BitVec.truncate 32 (r2SubLo >>> 32)
    let v2 := BitVec.truncate 32 r2SubHi
    let v3 := BitVec.truncate 32 (r2SubHi >>> 32)
    let p33 := BitVec.zeroExtend 64 a3 * BitVec.zeroExtend 64 v3
    let p23 := BitVec.zeroExtend 64 v2 * BitVec.zeroExtend 64 a3
    let p32 := BitVec.zeroExtend 64 a2 * BitVec.zeroExtend 64 v3
    let p13 := BitVec.zeroExtend 64 a1 * BitVec.zeroExtend 64 v3
    let p31 := BitVec.zeroExtend 64 v1 * BitVec.zeroExtend 64 a3
    let p22 := BitVec.zeroExtend 64 v2 * BitVec.zeroExtend 64 a2
    let p03 := BitVec.zeroExtend 64 v0 * BitVec.zeroExtend 64 a3
    let p12 := BitVec.zeroExtend 64 v1 * BitVec.zeroExtend 64 a2
    let p03' := BitVec.zeroExtend 64 a0 * BitVec.zeroExtend 64 v3
    let p21 := BitVec.zeroExtend 64 v2 * BitVec.zeroExtend 64 a1
    let p02 := BitVec.zeroExtend 64 v0 * BitVec.zeroExtend 64 a2
    let p11 := BitVec.zeroExtend 64 v1 * BitVec.zeroExtend 64 a1
    let p20 := BitVec.zeroExtend 64 v2 * BitVec.zeroExtend 64 a0
    let p01 := BitVec.zeroExtend 64 v0 * BitVec.zeroExtend 64 a1
    let p10 := BitVec.zeroExtend 64 v1 * BitVec.zeroExtend 64 a0
    let s2 := p01 + p10
    let c21 := evalOvfPred .addU .w64 p01 p10
    let c21n := BitVec.zeroExtend 64 (if (!c21) = true then 0#32 else 1#32)
    let x1m := (s2 >>> 32) ||| (c21n <<< 32)
    let s4 := p02 + p11
    let c24 := evalOvfPred .addU .w64 p02 p11
    let c24n := BitVec.zeroExtend 64 (if (!c24) = true then 0#32 else 1#32)
    let s0a := p03 + p12
    let c3a := evalOvfPred .addU .w64 p03 p12
    let c3an := BitVec.zeroExtend 64 (if (!c3a) = true then 0#32 else 1#32)
    let s0b := s0a + p03'
    let cs0b := evalOvfPred .addU .w64 s0a p03'
    let c3b := if (!cs0b) = true then c3an else c3an + 1#64
    let s0c := s0b + p21
    let cs0c := evalOvfPred .addU .w64 s0b p21
    let c3c := if (!cs0c) = true then c3b else c3b + 1#64
    let x2m := (s0c >>> 32) ||| (c3c <<< 32)
    let s5 := p23 + p32
    let c6 := evalOvfPred .addU .w64 p23 p32
    let c6n := BitVec.zeroExtend 64 (if (!c6) = true then 0#32 else 1#32)
    let x3m := (s5 >>> 32) ||| (c6n <<< 32)
    let s1 := p13 + p31
    let c7 := evalOvfPred .addU .w64 p13 p31
    let c7n := BitVec.zeroExtend 64 (if (!c7) = true then 0#32 else 1#32)
    let s16a := s1 + p22
    let cs16a := evalOvfPred .addU .w64 s1 p22
    let c2 := if (!cs16a) = true then c7n else c7n + 1#64
    let s18a := s4 + p20
    let cs18a := evalOvfPred .addU .w64 s4 p20
    let awc16b := evalAdc .w64 s16a c24n cs18a
    let c16b := evalAdcCarry .w64 s16a c24n cs18a
    let awc17a := evalAdc .w64 c2 p33 c16b
    let s18b := s18a + x1m
    let c1 := evalOvfPred .addU .w64 s18a x1m
    let c1n := BitVec.zeroExtend 64 (if (!c1) = true then 0#32 else 1#32)
    let s16c := awc16b + (s5 <<< 32)
    let cs16c := evalOvfPred .addU .w64 awc16b (s5 <<< 32)
    let awc17b := evalAdc .w64 awc17a x3m cs16c
    let s16d := s16c + x2m
    let cs16d := evalOvfPred .addU .w64 s16c x2m
    let s17c := if (!cs16d) = true then awc17b else awc17b + 1#64
    let ccmn := evalOvfPred .addU .w64 s18b (s0c <<< 32)
    let qlo := evalAdc .w64 s16d c1n ccmn
    let cqlo := evalAdcCarry .w64 s16d c1n ccmn
    let qhi := if (!cqlo) = true then s17c else s17c + 1#64
    qhi.toNat * 2 ^ 64 + qlo.toNat = DivPure.divRawQ sigA sigB := by
  intro a0 a1 a2 a3 v0 v1 v2 v3
  let sigAF : Nat := sigAFracHi.toNat % 2 ^ 48
  have hSigAF_lt : sigAF < 2 ^ 48 := Nat.mod_lt _ (by decide)
  have hSigAHi_eq : (sigAFracHi ||| 0x0001000000000000#64).toNat = 2 ^ 48 + sigAF := by
    have hbit : sigAFracHi ||| 0x0001000000000000#64 =
        (sigAFracHi &&& 0x0000ffffffffffff#64) ||| 0x0001000000000000#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
      by_cases h48 : i < 48
      · have hmask : (0x0000ffffffffffff#64 : BitVec 64).getLsbD i = true := by
          rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
            show (0x0000ffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 by decide,
            Nat.testBit_two_pow_sub_one]; exact decide_eq_true h48
        rw [hmask, Bool.and_true]
      · by_cases heq : i = 48
        · subst heq; simp
        · have hzero : sigAFracHi.getLsbD i = false := by
            rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hSigAFrac_lt
              (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [hzero, Bool.false_and]
    rw [hbit, BitVec.toNat_or, BitVec.toNat_and,
      show (0x0000ffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod,
      show (0x0001000000000000#64 : BitVec 64).toNat = 2 ^ 48 by decide, Nat.or_comm]
    have h := Nat.shiftLeft_add_eq_or_of_lt (a := 1) hSigAF_lt
    rw [Nat.shiftLeft_eq, Nat.one_mul] at h; exact h.symm
  have ha3 : a3.toNat = 2 ^ 18 + sigAF / 2 ^ 30 := by
    dsimp only [a3]
    have hdiv_lt : sigAF / 2 ^ 30 < 2 ^ 18 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 30)).mpr (by omega)
    have ha3_eq : (sigAFracHi >>> 30 &&& 4294967295#64 ||| 262144#64).toNat = 2 ^ 18 + sigAF / 2 ^ 30 := by
      have hbit : (sigAFracHi >>> 30 &&& 4294967295#64) ||| 262144#64 =
          ((sigAFracHi &&& 0x0000ffffffffffff#64) >>> 30 &&& 4294967295#64) ||| 262144#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
        by_cases h18 : i < 18
        · have hmask : (0x0000ffffffffffff#64 : BitVec 64).getLsbD (30 + i) = true := by
            rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
              show (0x0000ffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 by decide,
              Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
          rw [hmask, Bool.and_true]
        · by_cases heq : i = 18
          · subst heq; simp
          · have hzero : sigAFracHi.getLsbD (30 + i) = false := by
              rw [BitVec.getLsbD]
              exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hSigAFrac_lt
                (Nat.pow_le_pow_right (by decide) (by omega)))
            simp [hzero]
      rw [hbit, BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_and, show (0x0000ffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod,
        show (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
        show (262144#64 : BitVec 64).toNat = 2 ^ 18 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_trans hdiv_lt (by decide)), Nat.or_comm]
      have h := Nat.shiftLeft_add_eq_or_of_lt (a := 1) hdiv_lt
      rw [Nat.shiftLeft_eq, Nat.one_mul] at h; exact h.symm
    rw [bv32_trunc_toNat, ha3_eq, Nat.mod_eq_of_lt (by omega : 2 ^ 18 + sigAF / 2 ^ 30 < 2 ^ 32)]
  have hA_sc : ((a3.toNat * 2 ^ 32 + a2.toNat) * (2 ^ 32 * 2 ^ 32) + (a1.toNat * 2 ^ 32 + a0.toNat)) =
      sigA <<< 2 := by
    have ha2 : a2.toNat = ((sigAF * 4 + sigALo.toNat / 2 ^ 62) % 2 ^ 32) := by
      dsimp only [a2]
      have hsr : (sigALo >>> 62).toNat = sigALo.toNat / 2 ^ 62 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hdiv_lt : sigALo.toNat / 2 ^ 62 < 2 ^ 2 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 62)).mpr (by have := sigALo.isLt; omega)
      have hsl : (sigAFracHi <<< 2).toNat = sigAFracHi.toNat * 4 := by
        have hlt64 : sigAFracHi.toNat * 4 < 2 ^ 64 := by omega
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64]
      rw [bv32_trunc_toNat, BitVec.toNat_or, hsr, hsl, Nat.or_comm]
      have h := Nat.shiftLeft_add_eq_or_of_lt (a := sigAFracHi.toNat) hdiv_lt
      rw [Nat.shiftLeft_eq] at h; rw [← h]
      have h48 : (2 ^ 48 : Nat) = 2 ^ 16 * 2 ^ 32 := by decide
      have hmod48 : (sigAFracHi.toNat % 2 ^ 48) % 2 ^ 32 = sigAFracHi.toNat % 2 ^ 32 := by
        rw [h48, Nat.mod_mul_left_mod]
      rw [Nat.add_mod, Nat.mul_mod, ← hmod48, ← Nat.mul_mod, ← Nat.add_mod]
    have hhi_pair : a3.toNat * 2 ^ 32 + a2.toNat = (sigA <<< 2) / 2 ^ 64 := by
      rw [ha3, ha2, Nat.shiftLeft_eq, ← hSigA, hSigAHi_eq]
      have h64 : (2 ^ 64 : Nat) = 2 ^ 2 * 2 ^ 62 := by decide
      have hdiv_lo : (sigALo.toNat * 2 ^ 2) / 2 ^ 64 = sigALo.toNat / 2 ^ 62 := by
        rw [h64, Nat.mul_comm (2 ^ 2) (2 ^ 62), Nat.mul_div_mul_right _ _ (by decide : 0 < 2 ^ 2)]
      have hdiv_tot : ((2 ^ 48 + sigAF) * 2 ^ 64 + sigALo.toNat) * 2 ^ 2 / 2 ^ 64 =
          (2 ^ 48 + sigAF) * 4 + sigALo.toNat / 2 ^ 62 := by
        rw [Nat.add_mul, Nat.mul_assoc (2 ^ 48 + sigAF), Nat.mul_comm (2 ^ 64) (2 ^ 2),
          ← Nat.mul_assoc, Nat.mul_comm ((2 ^ 48 + sigAF) * 2 ^ 2) (2 ^ 64),
          Nat.mul_add_div (by decide : 0 < 2 ^ 64), hdiv_lo]
      rw [hdiv_tot, Nat.add_mul (2 ^ 48) sigAF 4, show (2 ^ 48 : Nat) * 4 = 2 ^ 18 * 2 ^ 32 by decide]
      have hdiv_sm : sigALo.toNat / 2 ^ 62 < 4 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 62)).mpr (by have := sigALo.isLt; omega)
      have hdiv_eq : (sigAF * 4 + sigALo.toNat / 2 ^ 62) / 2 ^ 32 = sigAF / 2 ^ 30 := by
        have h32 : (2 ^ 32 : Nat) = 2 ^ 30 * 4 := by decide
        have h1 : (sigAF * 4 + sigALo.toNat / 2 ^ 62) / 4 = sigAF := by
          rw [Nat.mul_comm sigAF 4, Nat.mul_add_div (by decide : 0 < 4),
            Nat.div_eq_of_lt hdiv_sm, Nat.add_zero]
        rw [h32, Nat.mul_comm (2 ^ 30) 4, ← Nat.div_div_eq_div_mul, h1]
      rw [Nat.add_mul, Nat.add_assoc, ← hdiv_eq, Nat.mul_comm ((sigAF * 4 + sigALo.toNat / 2 ^ 62) / 2 ^ 32),
        Nat.div_add_mod, Nat.add_assoc]
    have hlo_pair : a1.toNat * 2 ^ 32 + a0.toNat = (sigA <<< 2) % 2 ^ 64 := by
      have ha0 : a0.toNat = (sigALo.toNat * 4) % 2 ^ 32 := by
        dsimp only [a0]; rw [bv32_trunc_toNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_left_mod]
      have ha1 : a1.toNat = ((sigALo.toNat * 4) % 2 ^ 64) / 2 ^ 32 := by
        dsimp only [a1]
        rw [bv32_trunc_toNat, BitVec.toNat_and,
          show (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow]
        have h1 : (sigALo.toNat * 4) % 2 ^ 64 = (sigALo.toNat % 2 ^ 62) * 4 := by
          rw [show (2 ^ 64 : Nat) = 2 ^ 62 * 4 by decide, Nat.mul_mod_mul_right]
        rw [h1, show (2 ^ 32 : Nat) = 2 ^ 30 * 4 by decide,
          Nat.mul_div_mul_right _ _ (by decide : 0 < 4),
          show (2 ^ 62 : Nat) = 2 ^ 30 * 2 ^ 32 by decide, Nat.mod_mul_right_div_self]
      have hmod_eq : (sigALo.toNat * 4) % 2 ^ 64 = (sigA <<< 2) % 2 ^ 64 := by
        rw [Nat.shiftLeft_eq, ← hSigA, Nat.add_mul,
          Nat.mul_assoc (sigAFracHi ||| 0x0001000000000000#64).toNat,
          Nat.mul_comm (2 ^ 64) (2 ^ 2), ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
      rw [ha1, ha0, ← hmod_eq,
        show (sigALo.toNat * 4) % 2 ^ 32 = ((sigALo.toNat * 4) % 2 ^ 64) % 2 ^ 32 by
          rw [show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_left_mod],
        Nat.mul_comm]
      exact Nat.div_add_mod ((sigALo.toNat * 4) % 2 ^ 64) (2 ^ 32)
    rw [hhi_pair, hlo_pair, show (2 ^ 32 * 2 ^ 32 : Nat) = 2 ^ 64 by decide, Nat.mul_comm _ (2 ^ 64)]
    exact Nat.div_add_mod (sigA <<< 2) (2 ^ 64)
  have hV : ((v3.toNat * 2 ^ 32 + v2.toNat) * (2 ^ 32 * 2 ^ 32) + (v1.toNat * 2 ^ 32 + v0.toNat)) =
      r2SubHi.toNat * 2 ^ 64 + r2SubLo.toNat := by
    dsimp only [v3, v2, v1, v0]
    rw [bv32_hi_toNat, bv32_trunc_toNat, bv32_hi_toNat, bv32_trunc_toNat,
      Nat.mul_comm (r2SubHi.toNat / 2 ^ 32), Nat.div_add_mod r2SubHi.toNat (2 ^ 32),
      Nat.mul_comm (r2SubLo.toNat / 2 ^ 32), Nat.div_add_mod r2SubLo.toNat (2 ^ 32),
      show (2 ^ 32 * 2 ^ 32 : Nat) = 2 ^ 64 by decide]
  have ha0_eq : a0.toNat = (sigA <<< 2) % 2 ^ 32 := by
    rw [← hA_sc, show (2 ^ 32 * 2 ^ 32 : Nat) = 2 ^ 32 * 2 ^ 32 from rfl]
    rw [← Nat.mul_assoc, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt a0.isLt]
  have hv0_eq : v0.toNat = (r2SubHi.toNat * 2 ^ 64 + r2SubLo.toNat) % 2 ^ 32 := by
    dsimp only [v0]; rw [bv32_trunc_toNat, show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide,
      ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
  have hP_eq : (sigA <<< 2) * (r2SubHi.toNat * 2 ^ 64 + r2SubLo.toNat) -
      ((sigA <<< 2) % 2 ^ 32) * ((r2SubHi.toNat * 2 ^ 64 + r2SubLo.toNat) % 2 ^ 32) =
      (BitVec.zeroExtend 64 a3 * BitVec.zeroExtend 64 v3).toNat * 2 ^ 192 +
      ((BitVec.zeroExtend 64 v2 * BitVec.zeroExtend 64 a3).toNat +
        (BitVec.zeroExtend 64 a2 * BitVec.zeroExtend 64 v3).toNat) * 2 ^ 160 +
      ((BitVec.zeroExtend 64 a1 * BitVec.zeroExtend 64 v3).toNat +
        (BitVec.zeroExtend 64 v1 * BitVec.zeroExtend 64 a3).toNat +
        (BitVec.zeroExtend 64 v2 * BitVec.zeroExtend 64 a2).toNat) * 2 ^ 128 +
      ((BitVec.zeroExtend 64 v0 * BitVec.zeroExtend 64 a3).toNat +
        (BitVec.zeroExtend 64 v1 * BitVec.zeroExtend 64 a2).toNat +
        (BitVec.zeroExtend 64 a0 * BitVec.zeroExtend 64 v3).toNat +
        (BitVec.zeroExtend 64 v2 * BitVec.zeroExtend 64 a1).toNat) * 2 ^ 96 +
      ((BitVec.zeroExtend 64 v0 * BitVec.zeroExtend 64 a2).toNat +
        (BitVec.zeroExtend 64 v1 * BitVec.zeroExtend 64 a1).toNat +
        (BitVec.zeroExtend 64 v2 * BitVec.zeroExtend 64 a0).toNat) * 2 ^ 64 +
      ((BitVec.zeroExtend 64 v0 * BitVec.zeroExtend 64 a1).toNat +
        (BitVec.zeroExtend 64 v1 * BitVec.zeroExtend 64 a0).toNat) * 2 ^ 32 := by
    rw [← ha0_eq, ← hv0_eq, ← hA_sc, ← hV, DivPure.poly_4x4_split]
    simp only [bv64_umull_toNat,
      show (2 ^ 32 * 2 ^ 32 * (2 ^ 32 * 2 ^ 32) : Nat) = 2 ^ 128 by decide,
      show (2 ^ 32 * (2 ^ 32 * 2 ^ 32) : Nat) = 2 ^ 96 by decide,
      show (2 ^ 32 * 2 ^ 32 : Nat) = 2 ^ 64 by decide]
    have h192 : (2 ^ 64 * 2 ^ 128 : Nat) = 2 ^ 192 := by decide
    have h160 : (2 ^ 32 * 2 ^ 128 : Nat) = 2 ^ 160 := by decide
    simp only [Nat.add_mul, Nat.mul_assoc, h192, h160]
    have hsub : ∀ X Y : Nat, (X + (a0.toNat * v0.toNat + Y)) - a0.toNat * v0.toNat = X + Y := by
      intro X Y; omega
    rw [Nat.add_assoc (a0.toNat * v0.toNat), Nat.add_assoc (a0.toNat * v0.toNat), hsub]
    simp only [Nat.mul_comm v0.toNat, Nat.mul_comm v1.toNat, Nat.mul_comm v2.toNat]
    ac_rfl
  have ha3_lt : a3.toNat < 2 ^ 19 := by
    have hdiv_lt : sigAF / 2 ^ 30 < 2 ^ 18 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 30)).mpr (by omega)
    omega
  have hp33_lt : (BitVec.zeroExtend 64 a3 * BitVec.zeroExtend 64 v3).toNat < 2 ^ 52 := by
    rw [bv64_umull_toNat]
    have hle : a3.toNat * v3.toNat ≤ (2 ^ 19 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by have := v3.isLt; omega)
    have h52 : (2 ^ 19 - 1) * (2 ^ 32 - 1) < 2 ^ 52 := by decide
    omega
  have hmul_le : ∀ x y : BitVec 32, (BitVec.zeroExtend 64 x * BitVec.zeroExtend 64 y).toNat ≤
      (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    intro x y; rw [bv64_umull_toNat]; exact Nat.mul_le_mul (by have := x.isLt; omega) (by have := y.isLt; omega)
  have hraw := bv4x4_rawQ_eq
    (BitVec.zeroExtend 64 a3 * BitVec.zeroExtend 64 v3)
    (BitVec.zeroExtend 64 v2 * BitVec.zeroExtend 64 a3)
    (BitVec.zeroExtend 64 a2 * BitVec.zeroExtend 64 v3)
    (BitVec.zeroExtend 64 a1 * BitVec.zeroExtend 64 v3)
    (BitVec.zeroExtend 64 v1 * BitVec.zeroExtend 64 a3)
    (BitVec.zeroExtend 64 v2 * BitVec.zeroExtend 64 a2)
    (BitVec.zeroExtend 64 v0 * BitVec.zeroExtend 64 a3)
    (BitVec.zeroExtend 64 v1 * BitVec.zeroExtend 64 a2)
    (BitVec.zeroExtend 64 a0 * BitVec.zeroExtend 64 v3)
    (BitVec.zeroExtend 64 v2 * BitVec.zeroExtend 64 a1)
    (BitVec.zeroExtend 64 v0 * BitVec.zeroExtend 64 a2)
    (BitVec.zeroExtend 64 v1 * BitVec.zeroExtend 64 a1)
    (BitVec.zeroExtend 64 v2 * BitVec.zeroExtend 64 a0)
    (BitVec.zeroExtend 64 v0 * BitVec.zeroExtend 64 a1)
    (BitVec.zeroExtend 64 v1 * BitVec.zeroExtend 64 a0)
    hp33_lt (hmul_le _ _) (hmul_le _ _) hP_eq
  have hdivRawQ_eq : ((sigA <<< 2) * (r2SubHi.toNat * 2 ^ 64 + r2SubLo.toNat) -
      ((sigA <<< 2) % 2 ^ 32) * ((r2SubHi.toNat * 2 ^ 64 + r2SubLo.toNat) % 2 ^ 32)) / 2 ^ 128 =
      DivPure.divRawQ sigA sigB := by
    dsimp only [DivPure.divRawQ]
    rw [hr2Sub]
  rw [hdivRawQ_eq] at hraw
  exact hraw

private theorem div_B5_dispatch (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (fin : DivFinInv a b)
    (sigBLo sigALo sigBFracHi sigBHi rawQLo rawQHi : BitVec 64)
    (hSigB : sigBHi.toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB * 2 ^ fin.sb)
    (hSigBFrac : BitVec.truncate 32 sigBFracHi = BitVec.truncate 32 sigBHi)
    (hSigALo : sigALo.toNat = (fin.sigA * 2 ^ fin.sa) % 2 ^ 64)
    (hRawQ : rawQHi.toNat * 2 ^ 64 + rawQLo.toNat =
      DivPure.divRawQ (fin.sigA * 2 ^ fin.sa) (fin.sigB * 2 ^ fin.sb)) :
    divAlloca ab ⊢
      (if ((rawQHi >>> 49 != 0#64) = true) then
        (divMidCtx onExit pl ab a b).wpBlk 13
          [.int .w64 fin.signHi, .int .w64 sigBLo, .int .w64 sigALo, .int .w64 sigBFracHi,
           .int .w64 sigBHi, .int .w64 ((BitVec.ofInt 32 fin.expDiff).zeroExtend 64),
           .int .w64 rawQLo, .int .w64 (ab 0 + 256#64), .int .w64 rawQHi]
      else
        (divMidCtx onExit pl ab a b).wpBlk 6
          [.int .w64 fin.signHi, .int .w64 sigBLo, .int .w64 sigALo, .int .w64 sigBFracHi,
           .int .w64 sigBHi, .int .w64 ((BitVec.ofInt 32 fin.expDiff).zeroExtend 64),
           .int .w64 rawQLo, .int .w64 (ab 0 + 256#64), .int .w64 rawQHi]) := by
  split
  · rename_i hne
    have hHigh : rawQHi >>> 49 ≠ 0#64 := by
      intro h0; rw [h0] at hne; exact absurd hne (by decide)
    exact div_B13_ok onExit pl ab a b fin sigBLo sigALo sigBFracHi sigBHi rawQLo rawQHi
      hSigB hSigBFrac hSigALo hRawQ hHigh
  · rename_i heq
    have hLow : rawQHi >>> 49 = 0#64 := by
      apply Classical.byContradiction; intro hne
      apply heq; simp [hne]
    exact div_B6_ok onExit pl ab a b fin sigBLo sigALo sigBFracHi sigBHi rawQLo rawQHi
      hSigB hSigBFrac hSigALo hRawQ hLow

private theorem div_B4_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (fin : DivFinInv a b)
    (sigBLo sigALo sigBFracHi sigBHi sigAFracHi r1 lo1 u31_1 c3c_1 : BitVec 64) (clo1 : Bool)
    (hSigB : sigBHi.toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB * 2 ^ fin.sb)
    (hSigBFrac : BitVec.truncate 32 sigBFracHi = BitVec.truncate 32 sigBHi)
    (hSigAFrac_lt : sigAFracHi.toNat < 2 ^ 49)
    (hSigA : (sigAFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + sigALo.toNat = fin.sigA * 2 ^ fin.sa)
    (hr1 : r1.toNat = DivPure.divNr64 (((fin.sigB * 2 ^ fin.sb) <<< 15) / 2 ^ 64))
    (hp1 : (evalAdc .w64 u31_1 c3c_1 clo1).toNat * 2 ^ 64 + lo1.toNat =
      (((fin.sigB * 2 ^ fin.sb) <<< 15) * r1.toNat) / 2 ^ 64) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 4
      [.int .w64 fin.signHi, .int .w64 sigBLo, .int .w64 sigALo, .int .w64 sigBFracHi,
       .int .w64 sigBHi, .int .w64 ((BitVec.ofInt 32 fin.expDiff).zeroExtend 64),
       .int .w64 sigAFracHi, .int .w64 (ab 0 + 256#64), .int .w64 r1,
       .int .w64 (r1 >>> 32), .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 r1)),
       .int .w64 lo1, .int .w64 u31_1, .int .w64 c3c_1, .bool clo1] := by
  prog_enter
  prog_pure_n 7
  generalize hcorrLo : (0#64 - lo1) = corrLo
  generalize hcorrHi : (evalSbb .w64 0#64 (evalAdc .w64 u31_1 c3c_1 clo1) ((0#64).ult lo1) : BitVec 64) = corrHi
  have hcorr_eq : corrHi.toNat * 2 ^ 64 + corrLo.toNat =
      (2 ^ 128 - ((((fin.sigB * 2 ^ fin.sb) <<< 15) * r1.toNat) / 2 ^ 64) % 2 ^ 128) % 2 ^ 128 := by
    rw [← hcorrHi, ← hcorrLo]
    let br1Hi := (((fin.sigB * 2 ^ fin.sb) <<< 15) * r1.toNat) / 2 ^ 64
    let corr := (2 ^ 128 - br1Hi % 2 ^ 128) % 2 ^ 128
    have hP_mod : ((evalAdc .w64 u31_1 c3c_1 clo1).toNat * 2 ^ 64 + lo1.toNat) % 2 ^ 128 = br1Hi % 2 ^ 128 := by
      rw [hp1]
    have hsum : ((0#64 : BitVec 64).toNat * 2 ^ 64) % 2 ^ 128 = (br1Hi + corr) % 2 ^ 128 := by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_mod]
      dsimp only [corr]
      rw [Nat.add_mod, Nat.mod_mod]
      have hlt : br1Hi % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
      by_cases h0 : br1Hi % 2 ^ 128 = 0
      · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
      · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 128 - br1Hi % 2 ^ 128 < 2 ^ 128),
          Nat.add_sub_of_le (Nat.le_of_lt hlt), Nat.mod_self]
    exact bv128_negs_sbc_eq hP_mod (Nat.mod_lt _ (by decide)) hsum
  prog_pure_n 112
  let cp31 := BitVec.zeroExtend 64 (BitVec.truncate 32 (corrHi >>> 32)) * BitVec.zeroExtend 64 (BitVec.truncate 32 (r1 >>> 32))
  let cp21 := BitVec.zeroExtend 64 (BitVec.truncate 32 corrHi) * BitVec.zeroExtend 64 (BitVec.truncate 32 (r1 >>> 32))
  let cp30 := BitVec.zeroExtend 64 (BitVec.truncate 32 (corrHi >>> 32)) * BitVec.zeroExtend 64 (BitVec.truncate 32 r1)
  let cp11 := BitVec.zeroExtend 64 (BitVec.truncate 32 (corrLo >>> 32)) * BitVec.zeroExtend 64 (BitVec.truncate 32 (r1 >>> 32))
  let cp20 := BitVec.zeroExtend 64 (BitVec.truncate 32 corrHi) * BitVec.zeroExtend 64 (BitVec.truncate 32 r1)
  let cp01 := BitVec.zeroExtend 64 (BitVec.truncate 32 corrLo) * BitVec.zeroExtend 64 (BitVec.truncate 32 (r1 >>> 32))
  let cp10 := BitVec.zeroExtend 64 (BitVec.truncate 32 (corrLo >>> 32)) * BitVec.zeroExtend 64 (BitVec.truncate 32 r1)
  let cp00 := BitVec.zeroExtend 64 (BitVec.truncate 32 corrLo) * BitVec.zeroExtend 64 (BitVec.truncate 32 r1)
  let cs5 := cp21 + cp30
  let cc5 := evalOvfPred .addU .w64 cp21 cp30
  let cc6n := BitVec.zeroExtend 64 (if (!cc5) = true then 0#32 else 1#32)
  let cx5m := (cs5 >>> 32) ||| (cc6n <<< 32)
  let cs1 := cp01 + cp10
  let cc1 := evalOvfPred .addU .w64 cp01 cp10
  let cc19n := BitVec.zeroExtend 64 (if (!cc1) = true then 0#32 else 1#32)
  let cx1m := (cs1 >>> 32) ||| (cc19n <<< 32)
  let cs0a := cp11 + cp20
  let cc0a := evalOvfPred .addU .w64 cp11 cp20
  let cc6bn := BitVec.zeroExtend 64 (if (!cc0a) = true then 0#32 else 1#32)
  let cu31 := cx5m + cp31
  let cs0b := cs0a + cx1m
  let ccs0b := evalOvfPred .addU .w64 cs0a cx1m
  let cc3b := if (!ccs0b) = true then cc6bn else cc6bn + 1#64
  let cs0c := cs0b + (cs5 <<< 32)
  let ccs0c := evalOvfPred .addU .w64 cs0b (cs5 <<< 32)
  let cc3c := if (!ccs0c) = true then cc3b else cc3b + 1#64
  let cccmn := evalOvfPred .addU .w64 cp00 (cs1 <<< 32)
  let cr2Lo_expr : BitVec 64 := evalAdc .w64 cs0c 0#64 cccmn
  let cclo := evalAdcCarry .w64 cs0c 0#64 cccmn
  let cr2Hi_expr : BitVec 64 := evalAdc .w64 cc3c cu31 cclo
  generalize hr2Lo : cr2Lo_expr = r2Lo
  generalize hr2Hi : cr2Hi_expr = r2Hi
  have hr2Lo_rw : evalAdc .w64 cs0c 0#64 cccmn = r2Lo := hr2Lo
  have hr2Hi_rw : evalAdc .w64 cc3c cu31 cclo = r2Hi := hr2Hi
  dsimp only [cp31, cp21, cp30, cp11, cp20, cp01, cp10, cp00,
    cs5, cc5, cc6n, cx5m, cs1, cc1, cc19n, cx1m, cs0a, cc0a, cc6bn, cu31,
    cs0b, ccs0b, cc3b, cs0c, ccs0c, cc3c, cccmn, cclo] at hr2Lo_rw hr2Hi_rw
  rw [hr2Hi_rw, hr2Lo_rw]
  clear hr2Lo_rw hr2Hi_rw
  have hr2_eq : r2Hi.toNat * 2 ^ 64 + r2Lo.toNat =
      ((corrHi.toNat * 2 ^ 64 + corrLo.toNat) * r1.toNat) / 2 ^ 64 := by
    rw [← hr2Hi, ← hr2Lo]
    dsimp only [cr2Hi_expr, cr2Lo_expr]
    rw [evalAdc_comm .w64 cc3c cu31 cclo]
    have hU : (((BitVec.truncate 32 (corrHi >>> 32)).toNat * 2 ^ 32 + (BitVec.truncate 32 corrHi).toNat) *
        (2 ^ 32 * 2 ^ 32) + (BitVec.truncate 32 (corrLo >>> 32)).toNat * 2 ^ 32 +
        (BitVec.truncate 32 corrLo).toNat) = corrHi.toNat * 2 ^ 64 + corrLo.toNat := by
      rw [bv32_hi_toNat, bv32_trunc_toNat, bv32_hi_toNat, bv32_trunc_toNat,
        Nat.mul_comm (corrHi.toNat / 2 ^ 32), Nat.div_add_mod corrHi.toNat (2 ^ 32),
        Nat.add_assoc _ (corrLo.toNat / 2 ^ 32 * 2 ^ 32),
        Nat.mul_comm (corrLo.toNat / 2 ^ 32), Nat.div_add_mod corrLo.toNat (2 ^ 32),
        show (2 ^ 32 * 2 ^ 32 : Nat) = 2 ^ 64 by decide]
    have hR : (BitVec.truncate 32 (r1 >>> 32)).toNat * 2 ^ 32 + (BitVec.truncate 32 r1).toNat = r1.toNat := by
      rw [bv32_hi_toNat, bv32_trunc_toNat, Nat.mul_comm]; exact Nat.div_add_mod r1.toNat (2 ^ 32)
    have hP_eq : (corrHi.toNat * 2 ^ 64 + corrLo.toNat) * r1.toNat =
        cp31.toNat * 2 ^ 128 + (cp21.toNat + cp30.toNat) * 2 ^ 96 +
        (cp11.toNat + cp20.toNat) * 2 ^ 64 + (cp01.toNat + cp10.toNat) * 2 ^ 32 + cp00.toNat := by
      rw [← hU, ← hR, DivPure.poly_4x2_split]
      dsimp only [cp31, cp21, cp30, cp11, cp20, cp01, cp10, cp00]
      simp only [bv64_umull_toNat,
        show (2 ^ 32 * 2 ^ 32 * (2 ^ 32 * 2 ^ 32) : Nat) = 2 ^ 128 by decide,
        show (2 ^ 32 * (2 ^ 32 * 2 ^ 32) : Nat) = 2 ^ 96 by decide,
        show (2 ^ 32 * 2 ^ 32 : Nat) = 2 ^ 64 by decide]
      simp only [Nat.mul_comm (BitVec.truncate 32 (r1 >>> 32)).toNat,
        Nat.mul_comm (BitVec.truncate 32 r1).toNat]
    have hP_lt : ((corrHi.toNat * 2 ^ 64 + corrLo.toNat) * r1.toNat) / 2 ^ 64 < 2 ^ 128 := by
      have h128 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
      have hcorr_lt : corrHi.toNat * 2 ^ 64 + corrLo.toNat < 2 ^ 128 := by
        have h1 := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_sub_one_of_lt corrHi.isLt)
        rw [Nat.sub_mul, Nat.one_mul, ← h128] at h1; have := corrLo.isLt; omega
      have h2 : (corrHi.toNat * 2 ^ 64 + corrLo.toNat) * r1.toNat < 2 ^ 128 * 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt r1.isLt))
          (Nat.mul_lt_mul_of_pos_right hcorr_lt (by decide))
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr h2
    have hmul_le : ∀ x y : BitVec 32, (BitVec.zeroExtend 64 x * BitVec.zeroExtend 64 y).toNat ≤
        (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
      intro x y; rw [bv64_umull_toNat]; exact Nat.mul_le_mul (by have := x.isLt; omega) (by have := y.isLt; omega)
    exact bv4x2_hi_eq cp31 cp21 cp30 cp11 cp20 cp01 cp10 cp00
      (hmul_le _ _) (hmul_le _ _) (hmul_le _ _) hP_eq hP_lt
  prog_pure_n 15
  generalize hr2SubLo : (r2Lo - 2#64) = r2SubLo
  generalize hr2SubHi : (evalAdc .w64 r2Hi 0xffffffffffffffff#64 ((2#64).ule r2Lo) : BitVec 64) = r2SubHi
  have hr2Sub_eq : r2SubHi.toNat * 2 ^ 64 + r2SubLo.toNat =
      (((corrHi.toNat * 2 ^ 64 + corrLo.toNat) * r1.toNat) / 2 ^ 64 + 2 ^ 128 - 2) % 2 ^ 128 := by
    rw [← hr2SubHi, ← hr2SubLo, ← hr2_eq]
    exact bv128_sub2_eq r2Hi r2Lo
  prog_pure_n 78
  prog_steps 2
  prog_steps_block
  have hrawQ_eq := div_B4_rawQ_eq (sigA := fin.sigA * 2 ^ fin.sa) (sigB := fin.sigB * 2 ^ fin.sb)
    sigALo sigAFracHi r2SubLo r2SubHi hSigAFrac_lt hSigA
    (by rw [hr2Sub_eq, hcorr_eq, hr1])
  have hSigALo : sigALo.toNat = (fin.sigA * 2 ^ fin.sa) % 2 ^ 64 := by
    rw [← hSigA, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt sigALo.isLt]
  exact div_B5_dispatch onExit pl ab a b fin sigBLo sigALo sigBFracHi sigBHi _ _
    hSigB hSigBFrac hSigALo hrawQ_eq

private theorem div_B3_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (fin : DivFinInv a b)
    (sigBLo sigALo sigBFracHi eA eB eAdj sigAFracHi : BitVec 64)
    (hSigB : (sigBFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB * 2 ^ fin.sb)
    (hSigAFrac_lt : sigAFracHi.toNat < 2 ^ 49)
    (hSigA : (sigAFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + sigALo.toNat = fin.sigA * 2 ^ fin.sa)
    (hExpDiff : BitVec.truncate 32 eAdj + (BitVec.truncate 32 eA - BitVec.truncate 32 eB) =
      BitVec.ofInt 32 fin.expDiff) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 3
      [.int .w64 fin.signHi, .int .w64 sigBLo, .int .w64 sigALo, .int .w64 sigBFracHi,
       .int .w64 eA, .int .w64 eB, .int .w64 eAdj, .int .w64 sigAFracHi,
       .int .w64 (ab 0 + 256#64)] := by
  prog_enter
  prog_pure_n 33
  rw [hExpDiff]
  generalize hsigBHi : (sigBFracHi ||| 0x0001000000000000#64) = sigBHi
  generalize hx0 : (sigBLo >>> 49 ||| sigBHi <<< 15) = x0
  generalize hr0 : (8432131806905394308#64 - x0) = r0
  prog_pure_n 12
  generalize hnr1 : ((0#64 - evalBinOp .mulhU .w64 x0 r0 * r0) >>> 63 |||
    evalBinOp .mulhU .w64 (0#64 - evalBinOp .mulhU .w64 x0 r0) r0 <<< 1) = nr1
  prog_pure_n 12
  generalize hnr2 : ((0#64 - evalBinOp .mulhU .w64 nr1 x0 * nr1) >>> 63 |||
    evalBinOp .mulhU .w64 nr1 (0#64 - evalBinOp .mulhU .w64 nr1 x0) <<< 1) = nr2
  prog_pure_n 12
  generalize hnr3 : ((0#64 - evalBinOp .mulhU .w64 nr2 x0 * nr2) >>> 63 |||
    evalBinOp .mulhU .w64 nr2 (0#64 - evalBinOp .mulhU .w64 nr2 x0) <<< 1) = nr3
  prog_pure_n 12
  generalize hnr4 : ((0#64 - evalBinOp .mulhU .w64 nr3 x0 * nr3) >>> 63 |||
    evalBinOp .mulhU .w64 nr3 (0#64 - evalBinOp .mulhU .w64 nr3 x0) <<< 1) = nr4
  prog_pure_n 12
  generalize hnr5 : ((0#64 - evalBinOp .mulhU .w64 nr4 x0 * nr4) >>> 63 |||
    evalBinOp .mulhU .w64 nr4 (0#64 - evalBinOp .mulhU .w64 nr4 x0) <<< 1) = nr5
  prog_pure_n 2
  generalize hr1 : (nr5 - 1#64) = r1
  prog_pure_n 92
  prog_steps 2
  have hSigB_eq : sigBHi.toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB * 2 ^ fin.sb := by
    rw [← hsigBHi]; exact hSigB
  have hSigBFrac : BitVec.truncate 32 sigBFracHi = BitVec.truncate 32 sigBHi := by
    rw [← hsigBHi]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_or]
    have hbit : (0x0001000000000000#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
        show (0x0001000000000000#64 : BitVec 64).toNat = 2 ^ 48 by decide,
        Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    rw [hbit, Bool.or_false]
  have hSigBHi_bounds : 2 ^ 48 ≤ sigBHi.toNat ∧ sigBHi.toNat < 2 ^ 49 := by
    have := fin.hB_lo; have := fin.hB_hi; have := sigBLo.isLt
    have h112 : (2 ^ 112 : Nat) = 2 ^ 48 * 2 ^ 64 := by decide
    have h113 : (2 ^ 113 : Nat) = 2 ^ 49 * 2 ^ 64 := by decide
    have hlo : 2 ^ 48 ≤ sigBHi.toNat := by
      apply Classical.byContradiction; intro hlt
      have h1 := Nat.mul_le_mul_right (2 ^ 64) (show sigBHi.toNat ≤ 2 ^ 48 - 1 by omega)
      rw [Nat.sub_mul, Nat.one_mul, ← h112] at h1; omega
    have hhi : sigBHi.toNat < 2 ^ 49 := by
      have : sigBHi.toNat * 2 ^ 64 < 2 ^ 49 * 2 ^ 64 := by rw [← h113]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    exact ⟨hlo, hhi⟩
  have hx0_eq : x0.toNat = ((fin.sigB * 2 ^ fin.sb) <<< 15) / 2 ^ 64 := by
    rw [Nat.shiftLeft_eq, ← hx0, ← hSigB_eq]
    have hsr : (sigBLo >>> 49).toNat = sigBLo.toNat / 2 ^ 49 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hsl : (sigBHi <<< 15).toNat = sigBHi.toNat * 2 ^ 15 := by
      have h64 : (2 ^ 64 : Nat) = 2 ^ 49 * 2 ^ 15 := by decide
      have hlt : sigBHi.toNat * 2 ^ 15 < 2 ^ 64 := by
        rw [h64]; exact Nat.mul_lt_mul_of_pos_right hSigBHi_bounds.2 (by decide)
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
    have hor : (sigBLo >>> 49 ||| sigBHi <<< 15).toNat = sigBHi.toNat * 2 ^ 15 + sigBLo.toNat / 2 ^ 49 := by
      rw [BitVec.toNat_or, hsr, hsl, Nat.or_comm]
      have hdiv_lt : sigBLo.toNat / 2 ^ 49 < 2 ^ 15 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 49)).mpr (by have := sigBLo.isLt; omega)
      have h := Nat.shiftLeft_add_eq_or_of_lt (a := sigBHi.toNat) hdiv_lt
      rw [Nat.shiftLeft_eq] at h; exact h.symm
    rw [hor]
    have h64 : (2 ^ 64 : Nat) = 2 ^ 15 * 2 ^ 49 := by decide
    have hdiv_lo : (sigBLo.toNat * 2 ^ 15) / 2 ^ 64 = sigBLo.toNat / 2 ^ 49 := by
      rw [h64, Nat.mul_comm (2 ^ 15) (2 ^ 49), Nat.mul_div_mul_right _ _ (by decide : 0 < 2 ^ 15)]
    rw [Nat.add_mul, Nat.mul_assoc sigBHi.toNat, Nat.mul_comm (2 ^ 64) (2 ^ 15), ← Nat.mul_assoc,
      Nat.mul_comm (sigBHi.toNat * 2 ^ 15) (2 ^ 64), Nat.mul_add_div (by decide : 0 < 2 ^ 64), hdiv_lo]
  have hr1_eq : r1.toNat = DivPure.divNr64 (((fin.sigB * 2 ^ fin.sb) <<< 15) / 2 ^ 64) := by
    rw [← hx0_eq]
    have hr0_nat : r0.toNat = (0x7504f333f9de6484 + 2 ^ 64 - x0.toNat) % 2 ^ 64 := by
      rw [← hr0, BitVec.toNat_sub, show (8432131806905394308#64 : BitVec 64).toNat = 0x7504f333f9de6484 by decide]
      have := x0.isLt; congr 1; omega
    have h1 : nr1.toNat = DivPure.divNr64Step x0.toNat r0.toNat := by
      rw [← hnr1]; exact bv64_nr_step_comm_toNat x0 r0
    have h2 : nr2.toNat = DivPure.divNr64Step x0.toNat nr1.toNat := by
      rw [← hnr2]; exact bv64_nr_step_toNat x0 nr1
    have h3 : nr3.toNat = DivPure.divNr64Step x0.toNat nr2.toNat := by
      rw [← hnr3]; exact bv64_nr_step_toNat x0 nr2
    have h4 : nr4.toNat = DivPure.divNr64Step x0.toNat nr3.toNat := by
      rw [← hnr4]; exact bv64_nr_step_toNat x0 nr3
    have h5 : nr5.toNat = DivPure.divNr64Step x0.toNat nr4.toNat := by
      rw [← hnr5]; exact bv64_nr_step_toNat x0 nr4
    rw [← hr1, BitVec.toNat_sub, show (1#64 : BitVec 64).toNat = 1 by decide]
    dsimp only [DivPure.divNr64]
    rw [← hr0_nat, ← h1, ← h2, ← h3, ← h4, ← h5]
    congr 1; omega
  refine div_B4_ok onExit pl ab a b fin sigBLo sigALo sigBFracHi sigBHi sigAFracHi r1 _ _ _ _
    hSigB_eq hSigBFrac hSigAFrac_lt hSigA hr1_eq ?_
  let b3 := BitVec.truncate 32 (sigBHi >>> 17 &&& 4294967295#64)
  let b2 := BitVec.truncate 32 x0
  let b1 := BitVec.truncate 32 (sigBLo >>> 17 &&& 4294967295#64)
  let b0 := BitVec.truncate 32 (sigBLo <<< 15)
  let r1h := BitVec.truncate 32 (r1 >>> 32)
  let r1l := BitVec.truncate 32 r1
  have hU : ((b3.toNat * 2 ^ 32 + b2.toNat) * (2 ^ 32 * 2 ^ 32) + b1.toNat * 2 ^ 32 + b0.toNat) =
      (fin.sigB * 2 ^ fin.sb) <<< 15 := by
    have hb3 : b3.toNat = x0.toNat / 2 ^ 32 := by
      dsimp only [b3]
      rw [bv32_trunc_toNat, BitVec.toNat_and,
        show (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
      have hlt32 : sigBHi.toNat / 2 ^ 17 < 2 ^ 32 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 17)).mpr (by have := hSigBHi_bounds.2; omega)
      rw [Nat.mod_eq_of_lt hlt32, ← hx0]
      have hsr : (sigBLo >>> 49).toNat = sigBLo.toNat / 2 ^ 49 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hsl : (sigBHi <<< 15).toNat = sigBHi.toNat * 2 ^ 15 := by
        have h64 : (2 ^ 64 : Nat) = 2 ^ 49 * 2 ^ 15 := by decide
        have hlt : sigBHi.toNat * 2 ^ 15 < 2 ^ 64 := by
          rw [h64]; exact Nat.mul_lt_mul_of_pos_right hSigBHi_bounds.2 (by decide)
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
      have hor : (sigBLo >>> 49 ||| sigBHi <<< 15).toNat = sigBHi.toNat * 2 ^ 15 + sigBLo.toNat / 2 ^ 49 := by
        rw [BitVec.toNat_or, hsr, hsl, Nat.or_comm]
        have hdiv_lt : sigBLo.toNat / 2 ^ 49 < 2 ^ 15 :=
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 49)).mpr (by have := sigBLo.isLt; omega)
        have h := Nat.shiftLeft_add_eq_or_of_lt (a := sigBHi.toNat) hdiv_lt
        rw [Nat.shiftLeft_eq] at h; exact h.symm
      rw [hor]
      have h32 : (2 ^ 32 : Nat) = 2 ^ 15 * 2 ^ 17 := by decide
      have hdiv_sm : sigBLo.toNat / 2 ^ 49 < 2 ^ 15 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 49)).mpr (by have := sigBLo.isLt; omega)
      have h1 : (sigBHi.toNat * 2 ^ 15 + sigBLo.toNat / 2 ^ 49) / 2 ^ 15 = sigBHi.toNat := by
        rw [Nat.mul_comm sigBHi.toNat, Nat.mul_add_div (by decide : 0 < 2 ^ 15),
          Nat.div_eq_of_lt hdiv_sm, Nat.add_zero]
      rw [h32, ← Nat.div_div_eq_div_mul, h1]
    have hb2 : b2.toNat = x0.toNat % 2 ^ 32 := bv32_trunc_toNat x0
    have hhi_pair : b3.toNat * 2 ^ 32 + b2.toNat = x0.toNat := by
      rw [hb3, hb2, Nat.mul_comm]; exact Nat.div_add_mod x0.toNat (2 ^ 32)
    have hlo_pair : b1.toNat * 2 ^ 32 + b0.toNat = (sigBLo.toNat * 2 ^ 15) % 2 ^ 64 := by
      have hb0 : b0.toNat = (sigBLo.toNat * 2 ^ 15) % 2 ^ 32 := by
        dsimp only [b0]; rw [bv32_trunc_toNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_left_mod]
      have hb1 : b1.toNat = ((sigBLo.toNat * 2 ^ 15) % 2 ^ 64) / 2 ^ 32 := by
        dsimp only [b1]
        rw [bv32_trunc_toNat, BitVec.toNat_and,
          show (4294967295#64 : BitVec 64).toNat = 2 ^ 32 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow]
        have h32 : (2 ^ 32 : Nat) = 2 ^ 17 * 2 ^ 15 := by decide
        have h49 : (2 ^ 49 : Nat) = 2 ^ 17 * 2 ^ 32 := by decide
        have h1 : (sigBLo.toNat * 2 ^ 15) % 2 ^ 64 = (sigBLo.toNat % 2 ^ 49) * 2 ^ 15 := by
          rw [show (2 ^ 64 : Nat) = 2 ^ 49 * 2 ^ 15 by decide, Nat.mul_mod_mul_right]
        rw [h1, h32, Nat.mul_div_mul_right _ _ (by decide : 0 < 2 ^ 15)]
        rw [h49, Nat.mod_mul_right_div_self]
      rw [hb1, hb0]
      have hmod32 : (sigBLo.toNat * 2 ^ 15) % 2 ^ 32 = ((sigBLo.toNat * 2 ^ 15) % 2 ^ 64) % 2 ^ 32 := by
        rw [show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide, Nat.mod_mul_left_mod]
      rw [hmod32, Nat.mul_comm]
      exact Nat.div_add_mod ((sigBLo.toNat * 2 ^ 15) % 2 ^ 64) (2 ^ 32)
    rw [Nat.add_assoc _ (b1.toNat * 2 ^ 32), hhi_pair, hlo_pair, show (2 ^ 32 * 2 ^ 32 : Nat) = 2 ^ 64 by decide, hx0_eq]
    have hmod_eq : (sigBLo.toNat * 2 ^ 15) % 2 ^ 64 = ((fin.sigB * 2 ^ fin.sb) <<< 15) % 2 ^ 64 := by
      rw [Nat.shiftLeft_eq, ← hSigB_eq, Nat.add_mul, Nat.mul_assoc sigBHi.toNat,
        Nat.mul_comm (2 ^ 64) (2 ^ 15), ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
    rw [hmod_eq, Nat.mul_comm _ (2 ^ 64)]
    exact Nat.div_add_mod ((fin.sigB * 2 ^ fin.sb) <<< 15) (2 ^ 64)
  have hR : r1h.toNat * 2 ^ 32 + r1l.toNat = r1.toNat := by
    dsimp only [r1h, r1l]; rw [bv32_hi_toNat, bv32_trunc_toNat, Nat.mul_comm]
    exact Nat.div_add_mod r1.toNat (2 ^ 32)
  have hP_eq : ((fin.sigB * 2 ^ fin.sb) <<< 15) * r1.toNat =
      (BitVec.zeroExtend 64 r1h * BitVec.zeroExtend 64 b3).toNat * 2 ^ 128 +
      ((BitVec.zeroExtend 64 r1h * BitVec.zeroExtend 64 b2).toNat +
        (BitVec.zeroExtend 64 r1l * BitVec.zeroExtend 64 b3).toNat) * 2 ^ 96 +
      ((BitVec.zeroExtend 64 r1h * BitVec.zeroExtend 64 b1).toNat +
        (BitVec.zeroExtend 64 r1l * BitVec.zeroExtend 64 b2).toNat) * 2 ^ 64 +
      ((BitVec.zeroExtend 64 r1h * BitVec.zeroExtend 64 b0).toNat +
        (BitVec.zeroExtend 64 r1l * BitVec.zeroExtend 64 b1).toNat) * 2 ^ 32 +
      (BitVec.zeroExtend 64 r1l * BitVec.zeroExtend 64 b0).toNat := by
    rw [← hU, ← hR, DivPure.poly_4x2_split]
    simp only [bv64_umull_toNat,
      show (2 ^ 32 * 2 ^ 32 * (2 ^ 32 * 2 ^ 32) : Nat) = 2 ^ 128 by decide,
      show (2 ^ 32 * (2 ^ 32 * 2 ^ 32) : Nat) = 2 ^ 96 by decide,
      show (2 ^ 32 * 2 ^ 32 : Nat) = 2 ^ 64 by decide]
  have hP_lt : (((fin.sigB * 2 ^ fin.sb) <<< 15) * r1.toNat) / 2 ^ 64 < 2 ^ 128 := by
    have h1 : ((fin.sigB * 2 ^ fin.sb) <<< 15) < 2 ^ 128 := by
      rw [Nat.shiftLeft_eq]
      have h128 : (2 ^ 128 : Nat) = 2 ^ 113 * 2 ^ 15 := by decide
      rw [h128]; exact Nat.mul_lt_mul_of_pos_right fin.hB_hi (by decide)
    have h2 : ((fin.sigB * 2 ^ fin.sb) <<< 15) * r1.toNat < 2 ^ 128 * 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt r1.isLt))
        (Nat.mul_lt_mul_of_pos_right h1 (by decide))
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr h2
  have hmul_le : ∀ x y : BitVec 32, (BitVec.zeroExtend 64 x * BitVec.zeroExtend 64 y).toNat ≤
      (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    intro x y; rw [bv64_umull_toNat]; exact Nat.mul_le_mul (by have := x.isLt; omega) (by have := y.isLt; omega)
  exact bv4x2_hi_eq
    (BitVec.zeroExtend 64 r1h * BitVec.zeroExtend 64 b3)
    (BitVec.zeroExtend 64 r1h * BitVec.zeroExtend 64 b2)
    (BitVec.zeroExtend 64 r1l * BitVec.zeroExtend 64 b3)
    (BitVec.zeroExtend 64 r1h * BitVec.zeroExtend 64 b1)
    (BitVec.zeroExtend 64 r1l * BitVec.zeroExtend 64 b2)
    (BitVec.zeroExtend 64 r1h * BitVec.zeroExtend 64 b0)
    (BitVec.zeroExtend 64 r1l * BitVec.zeroExtend 64 b1)
    (BitVec.zeroExtend 64 r1l * BitVec.zeroExtend 64 b0)
    (hmul_le _ _) (hmul_le _ _) (hmul_le _ _) hP_eq hP_lt

-- Stage 4: Subnormal normalization (B37, B36, B35, B30, B29)

private theorem nat_log2_hi_lo {hi lo : Nat} (hhi : 0 < hi) (hlo : lo < 2 ^ 64) :
    Nat.log2 (hi * 2 ^ 64 + lo) = 64 + Nat.log2 hi := by
  have h1 : 2 ^ Nat.log2 hi ≤ hi := Nat.log2_self_le (by omega)
  have h2 : hi < 2 ^ (Nat.log2 hi + 1) := @Nat.lt_log2_self hi
  have hlo_b : 2 ^ (64 + Nat.log2 hi) ≤ hi * 2 ^ 64 + lo := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ 64)]
    exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ 64) h1) (Nat.le_add_right _ _)
  have hhi_b : hi * 2 ^ 64 + lo < 2 ^ (64 + Nat.log2 hi + 1) := by
    rw [show 64 + Nat.log2 hi + 1 = (Nat.log2 hi + 1) + 64 by omega, Nat.pow_add]
    have hle := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_sub_one_of_lt h2)
    rw [Nat.sub_mul, Nat.one_mul] at hle
    have hpos : 2 ^ 64 ≤ 2 ^ (Nat.log2 hi + 1) * 2 ^ 64 := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have hstep : hi * 2 ^ 64 + lo < hi * 2 ^ 64 + 2 ^ 64 := Nat.add_lt_add_left hlo _
    have hstep2 : hi * 2 ^ 64 + 2 ^ 64 ≤ 2 ^ (Nat.log2 hi + 1) * 2 ^ 64 := by
      have := Nat.add_le_add_right hle (2 ^ 64)
      rwa [Nat.sub_add_cancel hpos] at this
    exact Nat.lt_of_lt_of_le hstep hstep2
  have hne : hi * 2 ^ 64 + lo ≠ 0 := by
    have : 1 * 2 ^ 64 ≤ hi * 2 ^ 64 := Nat.mul_le_mul_right _ hhi
    omega
  have hge : 64 + Nat.log2 hi ≤ Nat.log2 (hi * 2 ^ 64 + lo) :=
    (Nat.le_log2 hne).mpr hlo_b
  have hlt : Nat.log2 (hi * 2 ^ 64 + lo) < 64 + Nat.log2 hi + 1 :=
    (Nat.log2_lt hne).mpr hhi_b
  omega

private theorem bv128_subnorm_s32 (hi lo : BitVec 64)
    (hhi_lt : hi.toNat < 2 ^ 48) (hpos : 0 < hi.toNat * 2 ^ 64 + lo.toNat) :
    ((if (hi != 0#64) = true then BitVec.truncate 32 (BitVec.ofNat 64 (bvClz hi))
      else BitVec.truncate 32 (BitVec.ofNat 64 (bvClz lo)) + 64#32) - 15#32) =
      BitVec.ofNat 32 (112 - Nat.log2 (hi.toNat * 2 ^ 64 + lo.toNat)) := by
  by_cases hhi0 : hi = 0#64
  · subst hhi0
    have hlo_ne : lo ≠ 0#64 := by
      intro h; subst h; simp at hpos
    have hlo_pos : 0 < lo.toNat := by
      have : lo.toNat ≠ 0 := fun h => hlo_ne (BitVec.eq_of_toNat_eq h)
      omega
    have hclz : bvClz lo = 63 - Nat.log2 lo.toNat := bvClz64_eq_sub_log2 hlo_ne
    have hlog_lt : Nat.log2 lo.toNat < 64 := (Nat.log2_lt (by omega : lo.toNat ≠ 0)).mpr lo.isLt
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hclz,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_add, bv32_trunc_toNat]
    simp only [BitVec.toNat_ofNat]
    omega
  · have hhi_pos : 0 < hi.toNat := by
      have : hi.toNat ≠ 0 := fun h => hhi0 (BitVec.eq_of_toNat_eq h)
      omega
    have hclz : bvClz hi = 63 - Nat.log2 hi.toNat := bvClz64_eq_sub_log2 hhi0
    have hlog_lt : Nat.log2 hi.toNat < 48 := (Nat.log2_lt (by omega : hi.toNat ≠ 0)).mpr hhi_lt
    have hlog_eq : Nat.log2 (hi.toNat * 2 ^ 64 + lo.toNat) = 64 + Nat.log2 hi.toNat :=
      nat_log2_hi_lo hhi_pos lo.isLt
    have hbne : (hi != 0#64) = true := by simp [hhi0]
    simp only [hbne, ↓reduceIte, hclz, hlog_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv32_trunc_toNat]
    simp only [BitVec.toNat_ofNat]
    omega

private theorem bv128_subnorm_shift_eq (hi lo : BitVec 64) (s : Nat)
    (hs_lo : 1 ≤ s) (hs_hi : s ≤ 112)
    (hlo_b : 2 ^ 112 ≤ (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ s)
    (hhi_b : (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ s < 2 ^ 113) :
    let s32 := BitVec.ofNat 32 s
    let s64 := BitVec.zeroExtend 64 s32
    let ge64 := (s64 &&& 255#64 &&& 64#64 != 0#64)
    let newLo := if ge64 = true then 0#64 else lo <<< (s64.toNat % 64)
    let newHi := if ge64 = true then lo <<< (s64.toNat % 64)
      else hi <<< (s64.toNat % 64) ||| lo >>> 1 >>> ((BitVec.zeroExtend 64 (~~~s32)).toNat % 64)
    newHi.toNat < 2 ^ 49 ∧
      (newHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + newLo.toNat =
        (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ s := by
  intro s32 s64 ge64 newLo newHi
  have hs64_toNat : s64.toNat = s := by
    dsimp only [s64, s32]
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : s < 2 ^ 32), Nat.mod_eq_of_lt (by omega : s < 2 ^ 64)]
  have h112 : (2 ^ 112 : Nat) = 2 ^ 48 * 2 ^ 64 := by decide
  have h113 : (2 ^ 113 : Nat) = 2 ^ 49 * 2 ^ 64 := by decide
  have hpair : newHi.toNat * 2 ^ 64 + newLo.toNat = (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ s := by
    by_cases hge : 64 ≤ s
    · have hge_t : ge64 = true := by
        dsimp only [ge64]
        have hne : s64 &&& 255#64 &&& 64#64 ≠ 0#64 := by
          intro h0
          have hbit : (s64 &&& 255#64 &&& 64#64).getLsbD 6 = (0#64 : BitVec 64).getLsbD 6 := by rw [h0]
          rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD, hs64_toNat] at hbit
          have htb : s.testBit 6 = true := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show s / 2 ^ 6 = 1 by omega]; rfl
          rw [htb] at hbit; revert hbit; decide
        simp [hne]
      have hhi0 : hi.toNat = 0 := by
        apply Classical.byContradiction; intro hne
        have h1 : 2 ^ 64 * 2 ^ 64 ≤ (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ s := by
          have h64s : 2 ^ 64 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hge
          have hmul : 2 ^ 64 ≤ hi.toNat * 2 ^ 64 := Nat.le_mul_of_pos_left _ (by omega)
          exact Nat.mul_le_mul (Nat.le_trans hmul (Nat.le_add_right _ _)) h64s
        have hlt : (2 ^ 113 : Nat) < 2 ^ 64 * 2 ^ 64 := by decide
        exact Nat.not_lt.mpr h1 (Nat.lt_trans hhi_b hlt)
      have hsmod : s64.toNat % 64 = s - 64 := by rw [hs64_toNat]; omega
      have hnewLo : newLo = 0#64 := by dsimp only [newLo]; rw [hge_t]; rfl
      have hnewHi : newHi = lo <<< (s - 64) := by dsimp only [newHi]; rw [hge_t, hsmod]; rfl
      have hpow : 2 ^ s = 2 ^ (s - 64) * 2 ^ 64 := by
        rw [← Nat.pow_add, show s - 64 + 64 = s by omega]
      have hlo_lt49 : lo.toNat * 2 ^ (s - 64) < 2 ^ 49 := by
        rw [hhi0, Nat.zero_mul, Nat.zero_add, hpow, ← Nat.mul_assoc, h113] at hhi_b
        exact Nat.lt_of_mul_lt_mul_right hhi_b
      rw [hnewLo, hnewHi, hhi0, Nat.zero_mul, Nat.zero_add,
        show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (Nat.lt_trans hlo_lt49 (by decide : 2 ^ 49 < 2 ^ 64)),
        Nat.mul_assoc, ← hpow]
    · have hge_f : ge64 = false := by
        dsimp only [ge64]
        have h0 : s64 &&& 255#64 &&& 64#64 = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi64
          rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD, hs64_toNat]
          by_cases hi6 : i = 6
          · subst hi6
            have htb : s.testBit 6 = false := Nat.testBit_lt_two_pow (by omega)
            rw [htb]; rfl
          · have htb64 : (64#64 : BitVec 64).getLsbD i = false := by
              rw [BitVec.getLsbD, show (64#64 : BitVec 64).toNat = 2 ^ 6 by decide, Nat.testBit_two_pow]
              exact decide_eq_false (by omega)
            rw [htb64]; simp
        rw [h0]; rfl
      have hsmod : s64.toNat % 64 = s := by rw [hs64_toNat]; omega
      have hnot_mod : (BitVec.zeroExtend 64 (~~~s32)).toNat % 64 = 63 - s := by
        dsimp only [s32]
        rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : s < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 - s < 2 ^ 64),
          show 2 ^ 32 - 1 - s = (63 - s) + 67108863 * 64 by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hnewLo : newLo = lo <<< s := by dsimp only [newLo]; rw [hge_f, hsmod]; rfl
      have hnewHi : newHi = (hi <<< s) ||| (lo >>> 1 >>> (63 - s)) := by
        dsimp only [newHi]; rw [hge_f, hsmod, hnot_mod]; rfl
      have hhi_lt49 : hi.toNat * 2 ^ s < 2 ^ 49 := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ 64) (2 ^ s), ← Nat.mul_assoc, h113] at hhi_b
        exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hhi_b)
      have hpow64 : (2 ^ 64 : Nat) = 2 ^ s * 2 ^ (64 - s) := by
        rw [← Nat.pow_add, show s + (64 - s) = 64 by omega]
      have hlo_div_lt : lo.toNat / 2 ^ (64 - s) < 2 ^ s :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [← hpow64]; exact lo.isLt)
      have hsr_eq : (lo >>> 1 >>> (63 - s)).toNat = lo.toNat / 2 ^ (64 - s) := by
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
          show 1 + (63 - s) = 64 - s by omega]
      have hsl_hi : (hi <<< s).toNat = hi.toNat * 2 ^ s := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (Nat.lt_trans hhi_lt49 (by decide : 2 ^ 49 < 2 ^ 64))]
      have hnewHi_nat : newHi.toNat = hi.toNat * 2 ^ s + lo.toNat / 2 ^ (64 - s) := by
        rw [hnewHi, BitVec.toNat_or, hsl_hi, hsr_eq]
        have h := Nat.shiftLeft_add_eq_or_of_lt (a := hi.toNat) hlo_div_lt
        rw [Nat.shiftLeft_eq] at h; exact h.symm
      have hnewLo_nat : newLo.toNat = (lo.toNat % 2 ^ (64 - s)) * 2 ^ s := by
        rw [hnewLo, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hpow64,
          Nat.mul_comm (2 ^ s) (2 ^ (64 - s)), Nat.mul_mod_mul_right]
      rw [hnewHi_nat, hnewLo_nat, Nat.add_mul, Nat.add_mul,
        Nat.mul_assoc hi.toNat (2 ^ s) (2 ^ 64), Nat.mul_comm (2 ^ s) (2 ^ 64),
        ← Nat.mul_assoc hi.toNat (2 ^ 64) (2 ^ s), Nat.add_assoc]
      congr 1
      rw [hpow64, Nat.mul_comm (2 ^ s) (2 ^ (64 - s)), ← Nat.mul_assoc (lo.toNat / 2 ^ (64 - s)),
        ← Nat.add_mul, Nat.mul_comm (lo.toNat / 2 ^ (64 - s)), Nat.div_add_mod]
  have hnewHi_lo : 2 ^ 48 ≤ newHi.toNat := by
    apply Classical.byContradiction; intro hlt
    have h1 := Nat.mul_le_mul_right (2 ^ 64) (show newHi.toNat ≤ 2 ^ 48 - 1 by omega)
    rw [Nat.sub_mul, Nat.one_mul, ← h112] at h1; have := newLo.isLt; omega
  have hnewHi_lt : newHi.toNat < 2 ^ 49 := by
    have : newHi.toNat * 2 ^ 64 < 2 ^ 49 * 2 ^ 64 := by rw [← h113]; omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hor_eq : newHi ||| 0x0001000000000000#64 = newHi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    simp only [BitVec.getLsbD_or]
    by_cases h48 : i = 48
    · subst h48
      have htb : newHi.getLsbD 48 = true := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
          show newHi.toNat / 2 ^ 48 = 1 by omega]; rfl
      rw [htb]; rfl
    · have h0 : (0x0001000000000000#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD, show (0x0001000000000000#64 : BitVec 64).toNat = 2 ^ 48 by decide,
          Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      rw [h0, Bool.or_false]
  exact ⟨hnewHi_lt, by rw [hor_eq]; exact hpair⟩

private theorem div_B37_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (fin : DivFinInv a b)
    (sigBLo sigALo sigBFracHi eA eB eAdj sigAFracHi : BitVec 64)
    (hSigBFrac_lt : sigBFracHi.toNat < 2 ^ 48)
    (hSigB_raw : sigBFracHi.toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB)
    (hSigB_pos : 0 < fin.sigB)
    (hsb_lo : 1 ≤ fin.sb)
    (hsb_eq : fin.sb = 112 - Nat.log2 fin.sigB)
    (hSigAFrac_lt : sigAFracHi.toNat < 2 ^ 49)
    (hSigA : (sigAFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + sigALo.toNat = fin.sigA * 2 ^ fin.sa)
    (hExpDiff : BitVec.truncate 32 eAdj + BitVec.ofNat 32 fin.sb - 1#32 +
        (BitVec.truncate 32 eA - BitVec.truncate 32 eB) = BitVec.ofInt 32 fin.expDiff) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 37
      [.int .w64 fin.signHi, .int .w64 sigBLo, .int .w64 sigALo, .int .w64 sigBFracHi,
       .int .w64 eA, .int .w64 eB, .int .w64 eAdj, .int .w64 sigAFracHi,
       .int .w64 (ab 0 + 256#64)] := by
  prog_enter
  prog_pure_n 37
  prog_steps 2
  have hs32 := bv128_subnorm_s32 sigBFracHi sigBLo hSigBFrac_lt (by rw [hSigB_raw]; exact hSigB_pos)
  rw [hSigB_raw, ← hsb_eq] at hs32
  rw [hs32]
  have hshift := bv128_subnorm_shift_eq sigBFracHi sigBLo fin.sb hsb_lo fin.hsb
    (by rw [hSigB_raw]; exact fin.hB_lo) (by rw [hSigB_raw]; exact fin.hB_hi)
  have huxtb : BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 32 fin.sb)) = BitVec.ofNat 32 fin.sb := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    have := fin.hsb; omega
  have htrunc64 : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := fun x => by
    simp [BitVec.truncate, BitVec.zeroExtend]
  have hExpDiff' : BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.truncate 32 eAdj + BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 32 fin.sb)) - 1#32)) +
      (BitVec.truncate 32 eA - BitVec.truncate 32 eB) = BitVec.ofInt 32 fin.expDiff := by
    rw [huxtb, htrunc64]
    exact hExpDiff
  exact div_B3_ok onExit pl ab a b fin _ sigALo _ eA eB _ sigAFracHi
    (by rw [hSigB_raw] at hshift; exact hshift.2) hSigAFrac_lt hSigA hExpDiff'

private theorem div_B36_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (fin : DivFinInv a b)
    (sigBLo sigALo sigBFracHi bAbsHi eA eB eAdj sigAFracHi : BitVec 64)
    (hbAbs : bAbsHi >>> 48 = eB)
    (hB_norm : eB ≠ 0#64 → fin.sb = 0 ∧
      (sigBFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB)
    (hB_sub : eB = 0#64 → sigBFracHi.toNat < 2 ^ 48 ∧
      sigBFracHi.toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB ∧
      0 < fin.sigB ∧ 1 ≤ fin.sb ∧ fin.sb = 112 - Nat.log2 fin.sigB)
    (hSigAFrac_lt : sigAFracHi.toNat < 2 ^ 49)
    (hSigA : (sigAFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + sigALo.toNat = fin.sigA * 2 ^ fin.sa)
    (hExpDiff : BitVec.truncate 32 eAdj + (if eB = 0#64 then BitVec.ofNat 32 fin.sb - 1#32 else 0#32) +
        (BitVec.truncate 32 eA - BitVec.truncate 32 eB) = BitVec.ofInt 32 fin.expDiff) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 36
      [.int .w64 fin.signHi, .int .w64 sigBLo, .int .w64 sigALo, .int .w64 sigBFracHi,
       .int .w64 bAbsHi, .int .w64 eA, .int .w64 eB, .int .w64 eAdj, .int .w64 sigAFracHi,
       .int .w64 (ab 0 + 256#64)] := by
  prog_enter
  prog_pure_n 4
  prog_steps 2
  rw [hbAbs]
  split
  · rename_i hne
    have heB : eB ≠ 0#64 := by intro h; rw [h] at hne; exact absurd hne (by decide)
    have ⟨hsb0, hSigB⟩ := hB_norm heB
    have hExp : BitVec.truncate 32 eAdj + (BitVec.truncate 32 eA - BitVec.truncate 32 eB) =
        BitVec.ofInt 32 fin.expDiff := by
      simpa [heB] using hExpDiff
    exact div_B3_ok onExit pl ab a b fin sigBLo sigALo sigBFracHi eA eB eAdj sigAFracHi
      (by rw [hsb0, Nat.pow_zero, Nat.mul_one]; exact hSigB) hSigAFrac_lt hSigA hExp
  · rename_i heq
    have heB : eB = 0#64 := by
      apply Classical.byContradiction; intro hne; apply heq; simp [hne]
    have ⟨hFrac, hRaw, hPos, hsb_lo, hsb_eq⟩ := hB_sub heB
    have hExp : BitVec.truncate 32 eAdj + BitVec.ofNat 32 fin.sb - 1#32 +
        (BitVec.truncate 32 eA - BitVec.truncate 32 eB) = BitVec.ofInt 32 fin.expDiff := by
      have h1 := hExpDiff
      simp only [heB, ↓reduceIte] at h1
      rw [heB, ← h1]
      bv_omega
    exact div_B37_ok onExit pl ab a b fin sigBLo sigALo sigBFracHi eA eB eAdj sigAFracHi
      hFrac hRaw hPos hsb_lo hsb_eq hSigAFrac_lt hSigA hExp

private theorem div_B35_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (fin : DivFinInv a b)
    (sigBLo sigALo sigBFracHi bAbsHi eA eB sigAFracHi : BitVec 64)
    (hbAbs : bAbsHi >>> 48 = eB)
    (hB_norm : eB ≠ 0#64 → fin.sb = 0 ∧
      (sigBFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB)
    (hB_sub : eB = 0#64 → sigBFracHi.toNat < 2 ^ 48 ∧
      sigBFracHi.toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB ∧
      0 < fin.sigB ∧ 1 ≤ fin.sb ∧ fin.sb = 112 - Nat.log2 fin.sigB)
    (hSigAFrac_lt : sigAFracHi.toNat < 2 ^ 49)
    (hSigA : (sigAFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + sigALo.toNat = fin.sigA * 2 ^ fin.sa)
    (hExpDiff : (if eB = 0#64 then BitVec.ofNat 32 fin.sb - 1#32 else 0#32) +
        (BitVec.truncate 32 eA - BitVec.truncate 32 eB) = BitVec.ofInt 32 fin.expDiff) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 35
      [.int .w64 fin.signHi, .int .w64 sigBLo, .int .w64 sigALo, .int .w64 sigBFracHi,
       .int .w64 bAbsHi, .int .w64 eA, .int .w64 eB, .int .w64 sigAFracHi,
       .int .w64 (ab 0 + 256#64)] := by
  prog_enter
  prog_pure_n 1
  prog_steps 2
  exact div_B36_ok onExit pl ab a b fin sigBLo sigALo sigBFracHi bAbsHi eA eB 0#64 sigAFracHi
    hbAbs hB_norm hB_sub hSigAFrac_lt hSigA
    (by simpa [show BitVec.truncate 32 (0#64 : BitVec 64) = 0#32 from rfl] using hExpDiff)

private theorem div_B30_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (fin : DivFinInv a b)
    (sigBLo sigALo sigBFracHi bAbsHi eA eB sigAFracHi : BitVec 64)
    (hbAbs : bAbsHi >>> 48 = eB)
    (hB_norm : eB ≠ 0#64 → fin.sb = 0 ∧
      (sigBFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB)
    (hB_sub : eB = 0#64 → sigBFracHi.toNat < 2 ^ 48 ∧
      sigBFracHi.toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB ∧
      0 < fin.sigB ∧ 1 ≤ fin.sb ∧ fin.sb = 112 - Nat.log2 fin.sigB)
    (hSigAFrac_lt : sigAFracHi.toNat < 2 ^ 48)
    (hSigA_raw : sigAFracHi.toNat * 2 ^ 64 + sigALo.toNat = fin.sigA)
    (hSigA_pos : 0 < fin.sigA)
    (hsa_lo : 1 ≤ fin.sa)
    (hsa_eq : fin.sa = 112 - Nat.log2 fin.sigA)
    (hExpDiff : (1#32 - BitVec.ofNat 32 fin.sa) +
        (if eB = 0#64 then BitVec.ofNat 32 fin.sb - 1#32 else 0#32) +
        (BitVec.truncate 32 eA - BitVec.truncate 32 eB) = BitVec.ofInt 32 fin.expDiff) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 30
      [.int .w64 fin.signHi, .int .w64 sigBLo, .int .w64 sigALo, .int .w64 sigBFracHi,
       .int .w64 bAbsHi, .int .w64 eA, .int .w64 eB, .int .w64 sigAFracHi,
       .int .w64 (ab 0 + 256#64)] := by
  prog_enter
  prog_pure_n 35
  prog_steps 2
  have hs32 := bv128_subnorm_s32 sigAFracHi sigALo hSigAFrac_lt (by rw [hSigA_raw]; exact hSigA_pos)
  rw [hSigA_raw, ← hsa_eq] at hs32
  rw [hs32]
  have hshift := bv128_subnorm_shift_eq sigAFracHi sigALo fin.sa hsa_lo fin.hsa
    (by rw [hSigA_raw]; exact fin.hA_lo) (by rw [hSigA_raw]; exact fin.hA_hi)
  have huxtb : BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 32 fin.sa)) = BitVec.ofNat 32 fin.sa := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    have := fin.hsa; omega
  have htrunc64 : ∀ x : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := fun x => by
    simp [BitVec.truncate, BitVec.zeroExtend]
  exact div_B36_ok onExit pl ab a b fin sigBLo _ sigBFracHi bAbsHi eA eB _ _
    hbAbs hB_norm hB_sub hshift.1 (by rw [hSigA_raw] at hshift; exact hshift.2)
    (by rw [huxtb, htrunc64]; exact hExpDiff)

private theorem div_B29_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (fin : DivFinInv a b)
    (sigBLo sigALo sigBFracHi bAbsHi eA eB sigAFracHi aAbsHi : BitVec 64)
    (haAbs : aAbsHi >>> 48 = eA)
    (hbAbs : bAbsHi >>> 48 = eB)
    (hA_norm : eA ≠ 0#64 → fin.sa = 0 ∧ sigAFracHi.toNat < 2 ^ 48 ∧
      (sigAFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + sigALo.toNat = fin.sigA)
    (hA_sub : eA = 0#64 → sigAFracHi.toNat < 2 ^ 48 ∧
      sigAFracHi.toNat * 2 ^ 64 + sigALo.toNat = fin.sigA ∧
      0 < fin.sigA ∧ 1 ≤ fin.sa ∧ fin.sa = 112 - Nat.log2 fin.sigA)
    (hB_norm : eB ≠ 0#64 → fin.sb = 0 ∧
      (sigBFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB)
    (hB_sub : eB = 0#64 → sigBFracHi.toNat < 2 ^ 48 ∧
      sigBFracHi.toNat * 2 ^ 64 + sigBLo.toNat = fin.sigB ∧
      0 < fin.sigB ∧ 1 ≤ fin.sb ∧ fin.sb = 112 - Nat.log2 fin.sigB)
    (hExpDiff : (if eA = 0#64 then 1#32 - BitVec.ofNat 32 fin.sa else 0#32) +
        (if eB = 0#64 then BitVec.ofNat 32 fin.sb - 1#32 else 0#32) +
        (BitVec.truncate 32 eA - BitVec.truncate 32 eB) = BitVec.ofInt 32 fin.expDiff) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 29
      [.int .w64 fin.signHi, .int .w64 sigBLo, .int .w64 sigALo, .int .w64 sigBFracHi,
       .int .w64 bAbsHi, .int .w64 eA, .int .w64 eB, .int .w64 sigAFracHi,
       .int .w64 (ab 0 + 256#64), .int .w64 aAbsHi] := by
  prog_enter
  prog_pure_n 4
  prog_steps 2
  rw [haAbs]
  split
  · rename_i hne
    have heA : eA ≠ 0#64 := by intro h; rw [h] at hne; exact absurd hne (by decide)
    have ⟨hsa0, hFrac, hSigA⟩ := hA_norm heA
    exact div_B35_ok onExit pl ab a b fin sigBLo sigALo sigBFracHi bAbsHi eA eB sigAFracHi
      hbAbs hB_norm hB_sub (by omega)
      (by rw [hsa0, Nat.pow_zero, Nat.mul_one]; exact hSigA)
      (by simpa [heA] using hExpDiff)
  · rename_i heq
    have heA : eA = 0#64 := by
      apply Classical.byContradiction; intro hne; apply heq; simp [hne]
    have ⟨hFrac, hRaw, hPos, hsa_lo, hsa_eq⟩ := hA_sub heA
    exact div_B30_ok onExit pl ab a b fin sigBLo sigALo sigBFracHi bAbsHi eA eB sigAFracHi
      hbAbs hB_norm hB_sub hFrac hRaw hPos hsa_lo hsa_eq
      (by simpa [heA] using hExpDiff)

-- Stage 5: Special-value dispatch (B32/B33, B28, B27, B21, B19, B18, B15, B11)

private abbrev divQnanPtsTo (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr cst16QnanCanonId) .discarded cst16QnanCanonAtom.bytes

private theorem div_drop_qnan (pl : LinkPlacement) {P Q : SepProp} (h : P ⊢ Q) :
    (divQnanPtsTo pl ∗ P) ⊢ Q :=
  Entails.trans (by ipm enter; ipm frame!) h

private def opsElimBupd : List ProofLib.V4.Op → Bool → Bool
  | [], k => k
  | .pure pop _ :: rest, k => (!pop.isDiv) && opsElimBupd rest k
  | .store _ _ _ :: _, _ => true
  | _, _ => false

private def divBupdBlocks : List ProofLib.V4.BlockId :=
  [10, 12, 14, 16, 17, 22, 24, 25, 26, 31, 32, 34, 11, 23, 9, 8, 7, 13, 6, 5, 4, 3, 2, 1, 37, 36, 35, 30, 29, 28]

private def checkBupdList (fn : ProofLib.V4.V4Fn) (seen : List ProofLib.V4.BlockId) :
    List ProofLib.V4.BlockId → Bool
  | [] => true
  | blkId :: rest =>
    match fn.blocks[blkId]? with
    | none => false
    | some blk =>
      let termOk := match blk.term with
        | .br tgt _ => tgt ∈ seen
        | .condBr _ tb _ eb _ => (tb ∈ seen) && (eb ∈ seen)
        | .ret _ => true
        | _ => false
      opsElimBupd blk.ops termOk && checkBupdList fn (blkId :: seen) rest

private theorem divBupdBlocks_check : checkBupdList divtf3_l2 [] divBupdBlocks = true := by
  decide +kernel

private theorem wpOps_elim_bupd_of_opsElimBupd (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (ops : List ProofLib.V4.Op) (termOk : Bool)
    (hOps : opsElimBupd ops termOk = true)
    (k : List ProofLib.V4.Val → SepProp)
    (hk : termOk = true → ∀ env, (|==> k env) ⊢ k env)
    (env : List ProofLib.V4.Val) :
    (|==> ProofLib.V4.wpOps (progArch arm64V4Arch .erased (divMidCtx onExit pl ab a b).prog
        (divMidCtx onExit pl ab a b).ext (divMidCtx onExit pl ab a b).cfg
        (divMidCtx onExit pl ab a b).onExit)
        .erased (divMidCtx onExit pl ab a b).ext (divMidCtx onExit pl ab a b).cfg ab
        (divMidCtx onExit pl ab a b).onExit ops env k) ⊢
      ProofLib.V4.wpOps (progArch arm64V4Arch .erased (divMidCtx onExit pl ab a b).prog
        (divMidCtx onExit pl ab a b).ext (divMidCtx onExit pl ab a b).cfg
        (divMidCtx onExit pl ab a b).onExit)
        .erased (divMidCtx onExit pl ab a b).ext (divMidCtx onExit pl ab a b).cfg ab
        (divMidCtx onExit pl ab a b).onExit ops env k := by
  induction ops generalizing env with
  | nil =>
    dsimp only [opsElimBupd] at hOps
    exact hk hOps env
  | cons op rest ih =>
    cases op with
    | pure pop args =>
      dsimp only [opsElimBupd] at hOps
      have ⟨hnd, hrest⟩ := Bool.and_eq_true _ _ |>.mp hOps
      have hnd' : pop.isDiv = false := by cases h : pop.isDiv <;> simp_all
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp]
      cases pop with
      | bin bop w =>
        have hb : bop.isDiv = false := hnd'
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih hrest _
      | _ => exact ih hrest _
    | store w addr val =>
      exact (ProofLib.Core.V5.instElimBupdWpOpsStore
        (progArch arm64V4Arch .erased (divMidCtx onExit pl ab a b).prog
          (divMidCtx onExit pl ab a b).ext (divMidCtx onExit pl ab a b).cfg
          (divMidCtx onExit pl ab a b).onExit)
        (divMidCtx onExit pl ab a b).ext (divMidCtx onExit pl ab a b).cfg ab
        (divMidCtx onExit pl ab a b).onExit w addr val rest env k).elim_bupd
    | _ => simp [opsElimBupd] at hOps

private theorem div_wpBlk_elim_bupd_aux (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (seen todo : List ProofLib.V4.BlockId)
    (hSeen : ∀ blk ∈ seen, ∀ args,
      (|==> (divMidCtx onExit pl ab a b).wpBlk blk args) ⊢ (divMidCtx onExit pl ab a b).wpBlk blk args)
    (hTodo : checkBupdList divtf3_l2 seen todo = true) :
    ∀ blk ∈ todo, ∀ args,
      (|==> (divMidCtx onExit pl ab a b).wpBlk blk args) ⊢ (divMidCtx onExit pl ab a b).wpBlk blk args := by
  induction todo generalizing seen with
  | nil => intro blk hmem; cases hmem
  | cons bId rest ih =>
    dsimp only [checkBupdList] at hTodo
    cases hBlk : divtf3_l2.blocks[bId]? with
    | none => rw [hBlk] at hTodo; exact Bool.noConfusion hTodo
    | some bSpec =>
      rw [hBlk] at hTodo
      have ⟨hOps, hRest⟩ := Bool.and_eq_true _ _ |>.mp hTodo
      have hbId : ∀ args, (|==> (divMidCtx onExit pl ab a b).wpBlk bId args) ⊢
          (divMidCtx onExit pl ab a b).wpBlk bId args := by
        intro args
        dsimp only [MidBlockCtx.wpBlk]
        have hUnf := ProofLib.V4.wpBlockTerm_eq_step
          (progArch arm64V4Arch .erased (divMidCtx onExit pl ab a b).prog
            (divMidCtx onExit pl ab a b).ext (divMidCtx onExit pl ab a b).cfg
            (divMidCtx onExit pl ab a b).onExit)
          .erased (divMidCtx onExit pl ab a b).ext (divMidCtx onExit pl ab a b).cfg
          (divMidCtx onExit pl ab a b).fn ab (divMidCtx onExit pl ab a b).post
          (divMidCtx onExit pl ab a b).tailPost (divMidCtx onExit pl ab a b).onExit bId args
        rw [hUnf]
        dsimp only [ProofLib.V4.wpBlockStep, divMidCtx]
        rw [hBlk]
        change (|==> (emp ∗ _)) ⊢ (emp ∗ _)
        rw [AtomSep.emp_sepConj]
        refine wpOps_elim_bupd_of_opsElimBupd onExit pl ab a b bSpec.ops _ hOps _ ?_ args.reverse
        intro hTerm env'
        cases hT : bSpec.term with
        | br tgt tArgs =>
          rw [hT] at hTerm
          dsimp only [ProofLib.V4.wpTerm]
          exact hSeen tgt (of_decide_eq_true hTerm) _
        | condBr c tb tArgs eb eArgs =>
          rw [hT] at hTerm
          have ⟨ht, he⟩ := Bool.and_eq_true _ _ |>.mp hTerm
          dsimp only [ProofLib.V4.wpTerm]
          change (|==> (emp ∗ _)) ⊢ (emp ∗ _)
          rw [AtomSep.emp_sepConj]
          split
          · exact hSeen tb (of_decide_eq_true ht) _
          · exact hSeen eb (of_decide_eq_true he) _
        | ret rVars =>
          dsimp only [ProofLib.V4.wpTerm, divMidCtx]
          change (|==> |==> _) ⊢ (|==> _)
          rw [AtomSep.bupd_trans]
          exact Entails.refl _
        | _ => rw [hT] at hTerm; exact Bool.noConfusion hTerm
      intro blk hmem args
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact hbId args
      · refine ih (bId :: seen) (fun x hx => ?_) hRest blk hrest args
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hbId
        · exact hSeen x hx'

private theorem div_wpBlk_elim_bupd (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (blk : ProofLib.V4.BlockId) (args : List ProofLib.V4.Val)
    (hMem : blk ∈ divBupdBlocks) :
    (|==> (divMidCtx onExit pl ab a b).wpBlk blk args) ⊢
      (divMidCtx onExit pl ab a b).wpBlk blk args :=
  div_wpBlk_elim_bupd_aux onExit pl ab a b [] divBupdBlocks (fun _ h => nomatch h) divBupdBlocks_check blk hMem args

private theorem div_wpBlk_bupd_intro (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    {P Q : SepProp} {blk : ProofLib.V4.BlockId} {args : List ProofLib.V4.Val}
    (hMem : blk ∈ divBupdBlocks)
    (hUpd : P ⊢ |==> Q)
    (hWp : Q ⊢ (divMidCtx onExit pl ab a b).wpBlk blk args) :
    P ⊢ (divMidCtx onExit pl ab a b).wpBlk blk args :=
  Entails.trans hUpd (Entails.trans (AtomSep.bupd_mono hWp)
    (div_wpBlk_elim_bupd onExit pl ab a b blk args hMem))

private theorem div_B20_bupd_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (hRes : F128DivNoUnderflow a b → f128IsNaN (f128Div a b) = true) :
    (divQnanPtsTo pl ∗ |==> divAlloca ab) ⊢ (divMidCtx onExit pl ab a b).wpBlk 20 [] := by
  have hQnan : F128DivNoUnderflow a b → F128ResultEq (f128Div a b) f128DefaultQNaN := by
    intro hNoUdf
    unfold F128ResultEq
    simp [hRes hNoUdf, show f128IsNaN f128DefaultQNaN = true by decide]
  dsimp only [divQnanPtsTo]
  prog_steps_block
  have hsym : (progArch arm64V4Arch .erased (divMidCtx onExit pl ab a b).prog
      (divMidCtx onExit pl ab a b).ext (divMidCtx onExit pl ab a b).cfg
      (divMidCtx onExit pl ab a b).onExit).symAddr (divMidCtx onExit pl ab a b).ext 0 =
      pl.atomAddr cst16QnanCanonId := rfl
  rw [hsym]
  prog_steps_block
  rw [decodeLE_qnan_bytes]
  dsimp only [divMidCtx, divV4Spec, divAlloca]
  exact Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono (by ipm enter; ipm frame!))

private theorem f128_msb_append (hi lo : BitVec 64) : (hi ++ lo).msb = hi.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
  simp

private theorem f128_signHi_of_append (aHi aLo bHi bLo : BitVec 64) :
    ((bHi ^^^ aHi) &&& 0x8000000000000000#64) =
      if ((aHi ++ aLo).msb != (bHi ++ bLo).msb) then 0x8000000000000000#64 else 0#64 := by
  rw [f128_msb_append, f128_msb_append]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h63 : i = 63
  · subst h63
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor,
      show (0x8000000000000000#64 : BitVec 64).getLsbD 63 = true by decide, Bool.and_true]
    rw [← BitVec.msb_eq_getLsbD_last, ← BitVec.msb_eq_getLsbD_last]
    cases aHi.msb <;> cases bHi.msb <;> decide
  · have hmask : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 by decide,
        Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    rw [BitVec.getLsbD_and, hmask, Bool.and_false]
    split
    · exact hmask.symm
    · simp

private theorem f128_exp_append (hi lo : BitVec 64) :
    f128Exp (hi ++ lo) = hi.extractLsb' 48 15 := by
  unfold f128Exp
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  simp only [BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and, BitVec.getLsbD_append,
    show ¬ (112 + i < 64) by omega, ↓reduceIte, show 112 + i - 64 = 48 + i by omega]

private theorem f128_exp_toNat_append (hi lo : BitVec 64) :
    (f128Exp (hi ++ lo)).toNat = ((hi >>> 48) &&& 0x7fff#64).toNat := by
  rw [f128_exp_append, BitVec.extractLsb'_toNat, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show (0x7fff#64 : BitVec 64).toNat = 2 ^ 15 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem f128_absHi_sr48 (hi : BitVec 64) :
    (hi &&& 0x7fffffffffffffff#64) >>> 48 = (hi >>> 48) &&& 0x7fff#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  by_cases h15 : i < 15
  · have h1 : (0x7fffffffffffffff#64 : BitVec 64).getLsbD (48 + i) = true := by
      rw [BitVec.getLsbD, show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide,
        Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
    have h2 : (0x7fff#64 : BitVec 64).getLsbD i = true := by
      rw [BitVec.getLsbD, show (0x7fff#64 : BitVec 64).toNat = 2 ^ 15 - 1 by decide,
        Nat.testBit_two_pow_sub_one]; exact decide_eq_true h15
    rw [h1, h2]
  · have h1 : (0x7fffffffffffffff#64 : BitVec 64).getLsbD (48 + i) = false := by
      rw [BitVec.getLsbD, show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide,
        Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
    have h2 : (0x7fff#64 : BitVec 64).getLsbD i = false := by
      rw [BitVec.getLsbD, show (0x7fff#64 : BitVec 64).toNat = 2 ^ 15 - 1 by decide,
        Nat.testBit_two_pow_sub_one]; exact decide_eq_false h15
    simp [h1, h2]

private theorem f128_mant_toNat_append (hi lo : BitVec 64) :
    (f128Mant (hi ++ lo)).toNat = (hi &&& 0x0000ffffffffffff#64).toNat * 2 ^ 64 + lo.toNat := by
  unfold f128Mant
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_append, BitVec.toNat_and,
    show (0x0000ffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 112 : Nat) = 2 ^ 48 * 2 ^ 64 by decide,
    Nat.shiftLeft_eq]
  have h1 : hi.toNat = hi.toNat / 2 ^ 48 * 2 ^ 48 + hi.toNat % 2 ^ 48 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod hi.toNat (2 ^ 48)).symm
  have hlt : hi.toNat % 2 ^ 48 * 2 ^ 64 + lo.toNat < 2 ^ 48 * 2 ^ 64 := by
    have hmod := Nat.mod_lt hi.toNat (by decide : 0 < 2 ^ 48)
    have h2 := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_sub_one_of_lt hmod)
    rw [Nat.sub_mul, Nat.one_mul] at h2; have := lo.isLt; omega
  have hor := Nat.shiftLeft_add_eq_or_of_lt (a := hi.toNat) lo.isLt
  rw [Nat.shiftLeft_eq] at hor
  have hstep : hi.toNat * 2 ^ 64 + lo.toNat =
      (hi.toNat / 2 ^ 48) * (2 ^ 48 * 2 ^ 64) + (hi.toNat % 2 ^ 48 * 2 ^ 64 + lo.toNat) := by
    rw [← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul, ← h1]
  rw [← hor, hstep, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

private theorem f128_absHi_toNat (hi : BitVec 64) :
    (hi &&& 0x7fffffffffffffff#64).toNat =
      ((hi >>> 48) &&& 0x7fff#64).toNat * 2 ^ 48 + (hi &&& 0x0000ffffffffffff#64).toNat := by
  have h1 : (hi &&& 0x7fffffffffffffff#64).toNat = hi.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have h2 : ((hi >>> 48) &&& 0x7fff#64).toNat = (hi.toNat % 2 ^ 63) / 2 ^ 48 := by
    rw [← f128_absHi_sr48, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h1]
  have h3 : (hi &&& 0x0000ffffffffffff#64).toNat = (hi.toNat % 2 ^ 63) % 2 ^ 48 := by
    rw [BitVec.toNat_and, show (0x0000ffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 63 : Nat) = 2 ^ 15 * 2 ^ 48 by decide,
      Nat.mod_mul_left_mod]
  rw [h1, h2, h3, Nat.mul_comm]
  exact (Nat.div_add_mod _ _).symm

private theorem f128_isInf_iff_eor_orr (hi lo : BitVec 64) :
    (lo ||| ((hi &&& 0x7fffffffffffffff#64) ^^^ 0x7fff000000000000#64) = 0#64) ↔
      (f128Exp (hi ++ lo)).toNat = 32767 ∧ (f128Mant (hi ++ lo)).toNat = 0 := by
  have habs := f128_absHi_toNat hi
  have hexp := f128_exp_toNat_append hi lo
  have hmant := f128_mant_toNat_append hi lo
  have hfrac_lt : (hi &&& 0x0000ffffffffffff#64).toNat < 2 ^ 48 := by
    rw [BitVec.toNat_and, show (0x0000ffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hor0 : ∀ u v : BitVec 64, (u ||| v = 0#64) ↔ (u = 0#64 ∧ v = 0#64) := by
    intro u v; constructor
    · intro h
      have hNat : u.toNat ||| v.toNat = 0 := by
        have := congrArg BitVec.toNat h; rw [BitVec.toNat_or] at this; exact this
      have ⟨hu, hv⟩ := Nat.or_eq_zero_iff.mp hNat
      exact ⟨BitVec.eq_of_toNat_eq hu, BitVec.eq_of_toNat_eq hv⟩
    · rintro ⟨rfl, rfl⟩; rfl
  rw [hor0]
  have hxor0 : ∀ u v : BitVec 64, (u ^^^ v = 0#64) ↔ u = v := by
    intro u v; constructor
    · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi64
      have := congrArg (fun x : BitVec 64 => x.getLsbD i) h
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at this
      cases hu : u.getLsbD i <;> cases hv : v.getLsbD i <;> simp_all
    · intro h; subst h; simp
  rw [hxor0, hexp, hmant]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo0 : lo.toNat = 0 := by rw [hlo]; rfl
    have hhiNat : (hi &&& 0x7fffffffffffffff#64).toNat = 32767 * 2 ^ 48 := by
      rw [hhi]; decide
    rw [hhiNat] at habs
    have hf0 : (hi &&& 0x0000ffffffffffff#64).toNat = 0 := by omega
    have he : ((hi >>> 48) &&& 0x7fff#64).toNat = 32767 := by omega
    exact ⟨he, by rw [hf0, hlo0]⟩
  · rintro ⟨he, hm⟩
    have hf0 : (hi &&& 0x0000ffffffffffff#64).toNat = 0 :=
      (Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hm)).resolve_right (by decide)
    have hlo0 : lo.toNat = 0 := by rw [hf0] at hm; omega
    refine ⟨BitVec.eq_of_toNat_eq hlo0, BitVec.eq_of_toNat_eq ?_⟩
    rw [habs, he, hf0]; decide

private theorem f128_isZero_iff_orr (hi lo : BitVec 64) :
    (lo ||| (hi &&& 0x7fffffffffffffff#64) = 0#64) ↔
      (f128Exp (hi ++ lo)).toNat = 0 ∧ (f128Mant (hi ++ lo)).toNat = 0 := by
  have habs := f128_absHi_toNat hi
  have hexp := f128_exp_toNat_append hi lo
  have hmant := f128_mant_toNat_append hi lo
  have hor0 : ∀ u v : BitVec 64, (u ||| v = 0#64) ↔ (u = 0#64 ∧ v = 0#64) := by
    intro u v; constructor
    · intro h
      have hNat : u.toNat ||| v.toNat = 0 := by
        have := congrArg BitVec.toNat h; rw [BitVec.toNat_or] at this; exact this
      have ⟨hu, hv⟩ := Nat.or_eq_zero_iff.mp hNat
      exact ⟨BitVec.eq_of_toNat_eq hu, BitVec.eq_of_toNat_eq hv⟩
    · rintro ⟨rfl, rfl⟩; rfl
  rw [hor0, hexp, hmant]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo0 : lo.toNat = 0 := by rw [hlo]; rfl
    have hhi0 : (hi &&& 0x7fffffffffffffff#64).toNat = 0 := by rw [hhi]; rfl
    rw [hhi0] at habs
    have hf0 : (hi &&& 0x0000ffffffffffff#64).toNat = 0 := by omega
    have he0 : ((hi >>> 48) &&& 0x7fff#64).toNat = 0 := by omega
    exact ⟨he0, by rw [hf0, hlo0]⟩
  · rintro ⟨he, hm⟩
    have hf0 : (hi &&& 0x0000ffffffffffff#64).toNat = 0 :=
      (Nat.mul_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hm)).resolve_right (by decide)
    have hlo0 : lo.toNat = 0 := by rw [hf0] at hm; omega
    refine ⟨BitVec.eq_of_toNat_eq hlo0, BitVec.eq_of_toNat_eq ?_⟩
    rw [habs, he, hf0]; rfl

private theorem f128_isNaN_of_unpackFp_nan {x : BitVec 128} {q : Bool}
    (hq : fpFormat128.unpackFp x = .nan q) : f128IsNaN x = true := by
  rw [unpackFp_f128_eq] at hq
  unfold f128IsNaN
  split at hq
  · split at hq
    · cases hq
    · rename_i he hm
      simp only [beq_iff_eq] at he hm
      have he' : f128Exp x = 0x7fff#15 := BitVec.eq_of_toNat_eq (by rw [he]; decide)
      have hm' : f128Mant x ≠ 0#112 := fun h => hm (by rw [h]; rfl)
      simp [he', hm']
  · split at hq
    · cases hq
    · split at hq <;> cases hq

private theorem f128_isNaN_quiet_or {x : BitVec 128} (hx : f128IsNaN x = true) :
    f128IsNaN (x ||| BitVec.ofNat 128 (1 <<< 111)) = true := by
  unfold f128IsNaN f128Exp f128Mant at hx ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hx ⊢
  constructor
  · rw [← hx.1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_or]
    have h0 : (BitVec.ofNat 128 (1 <<< 111)).getLsbD (112 + i) = false := by
      rw [BitVec.getLsbD, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : (1 <<< 111) < 2 ^ 128), Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    rw [h0, Bool.or_false]
  · intro h0
    have hb111 := congrArg (fun v : BitVec 112 => v.getLsbD 111) h0
    simp only [BitVec.getLsbD_extractLsb', show 111 < 112 by decide, decide_true, Bool.true_and,
      Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hb111
    have h1 : (BitVec.ofNat 128 (1 <<< 111)).getLsbD 111 = true := by decide
    rw [h1, Bool.or_true] at hb111; exact Bool.noConfusion hb111

private theorem f128_div_nan_of_nan_left (a b : BitVec 128) (ha : f128IsNaN a = true) :
    f128IsNaN (f128Div a b) = true := by
  have hunp : ∃ q, fpFormat128.unpackFp a = .nan q := by
    rw [unpackFp_f128_eq]
    unfold f128IsNaN at ha
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ha
    have he : (f128Exp a).toNat = 32767 := by rw [ha.1]; decide
    have hm : (f128Mant a).toNat ≠ 0 := fun h => ha.2 (BitVec.eq_of_toNat_eq h)
    simp [he, hm]
  rcases hunp with ⟨qa, hqa⟩
  unfold f128Div fpDivRN fpProcessNaNs2
  rw [hqa]
  cases qa
  · cases hqb : fpFormat128.unpackFp b with
    | nan qb =>
      cases qb
      · exact ha
      · exact f128_isNaN_quiet_or (f128_isNaN_of_unpackFp_nan hqb)
    | _ => exact ha
  · exact f128_isNaN_quiet_or ha

private theorem f128_div_nan_of_nan_right (a b : BitVec 128) (hb : f128IsNaN b = true) :
    f128IsNaN (f128Div a b) = true := by
  by_cases ha : f128IsNaN a = true
  · exact f128_div_nan_of_nan_left a b ha
  · have hunpA : ∀ q, fpFormat128.unpackFp a ≠ .nan q :=
      fun _ hq => ha (f128_isNaN_of_unpackFp_nan hq)
    have hunpB : ∃ q, fpFormat128.unpackFp b = .nan q := by
      rw [unpackFp_f128_eq]; unfold f128IsNaN at hb
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb
      have he : (f128Exp b).toNat = 32767 := by rw [hb.1]; decide
      have hm : (f128Mant b).toNat ≠ 0 := fun h => hb.2 (BitVec.eq_of_toNat_eq h)
      simp [he, hm]
    rcases hunpB with ⟨qb, hqb⟩
    unfold f128Div fpDivRN fpProcessNaNs2
    rw [hqb]
    cases hqa : fpFormat128.unpackFp a with
    | nan qa => exact absurd hqa (hunpA qa)
    | _ =>
      cases qb
      · exact hb
      · exact f128_isNaN_quiet_or hb

private theorem f128_unpackFp_not_nan {x : BitVec 128} (h : f128IsNaN x = false) :
    ∀ q, fpFormat128.unpackFp x ≠ .nan q := by
  intro q hq
  have := f128_isNaN_of_unpackFp_nan hq
  rw [h] at this; exact Bool.noConfusion this

private theorem f128_div_inf_inf (a b : BitVec 128)
    (ha : (f128Exp a).toNat = 32767 ∧ (f128Mant a).toNat = 0)
    (hb : (f128Exp b).toNat = 32767 ∧ (f128Mant b).toNat = 0) :
    f128IsNaN (f128Div a b) = true := by
  have hua : fpFormat128.unpackFp a = .inf a.msb := by rw [unpackFp_f128_eq]; simp [ha.1, ha.2]
  have hub : fpFormat128.unpackFp b = .inf b.msb := by rw [unpackFp_f128_eq]; simp [hb.1, hb.2]
  unfold f128Div fpDivRN fpProcessNaNs2
  rw [hua, hub]
  dsimp only []
  decide

private theorem f128_div_inf_nonInf (a b : BitVec 128)
    (ha : (f128Exp a).toNat = 32767 ∧ (f128Mant a).toNat = 0)
    (hb_nn : f128IsNaN b = false)
    (hb_ni : ¬ ((f128Exp b).toNat = 32767 ∧ (f128Mant b).toNat = 0)) :
    f128Div a b = ((if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64) ||| 0x7fff000000000000#64) ++ 0#64 := by
  have hua : fpFormat128.unpackFp a = .inf a.msb := by rw [unpackFp_f128_eq]; simp [ha.1, ha.2]
  have hub_n : ∀ q, fpFormat128.unpackFp b ≠ .nan q := f128_unpackFp_not_nan hb_nn
  have hub_i : ∀ s, fpFormat128.unpackFp b ≠ .inf s := by
    intro s hs; rw [unpackFp_f128_eq] at hs
    split at hs
    · split at hs
      · rename_i he hm; simp only [beq_iff_eq] at he hm; exact hb_ni ⟨he, hm⟩
      · cases hs
    · split at hs
      · cases hs
      · split at hs <;> cases hs
  unfold f128Div fpDivRN fpProcessNaNs2
  rw [hua]
  cases hub : fpFormat128.unpackFp b with
  | nan q => exact absurd hub (hub_n q)
  | inf s => exact absurd hub (hub_i s)
  | zero s => exact f128_packInf_eq_append (a.msb != b.msb)
  | finite s m e => exact f128_packInf_eq_append (a.msb != b.msb)

private theorem f128_div_nonInf_inf (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false)
    (ha_ni : ¬ ((f128Exp a).toNat = 32767 ∧ (f128Mant a).toNat = 0))
    (hb : (f128Exp b).toNat = 32767 ∧ (f128Mant b).toNat = 0) :
    f128Div a b = (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64) ++ 0#64 := by
  have hub : fpFormat128.unpackFp b = .inf b.msb := by rw [unpackFp_f128_eq]; simp [hb.1, hb.2]
  have hua_n : ∀ q, fpFormat128.unpackFp a ≠ .nan q := f128_unpackFp_not_nan ha_nn
  have hua_i : ∀ s, fpFormat128.unpackFp a ≠ .inf s := by
    intro s hs; rw [unpackFp_f128_eq] at hs
    split at hs
    · split at hs
      · rename_i he hm; simp only [beq_iff_eq] at he hm; exact ha_ni ⟨he, hm⟩
      · cases hs
    · split at hs
      · cases hs
      · split at hs <;> cases hs
  unfold f128Div fpDivRN fpProcessNaNs2
  rw [hub]
  cases hua : fpFormat128.unpackFp a with
  | nan q => exact absurd hua (hua_n q)
  | inf s => exact absurd hua (hua_i s)
  | zero s => exact f128_packZero_eq_append (a.msb != b.msb)
  | finite s m e => exact f128_packZero_eq_append (a.msb != b.msb)

private theorem f128_div_zero_zero (a b : BitVec 128)
    (ha : (f128Exp a).toNat = 0 ∧ (f128Mant a).toNat = 0)
    (hb : (f128Exp b).toNat = 0 ∧ (f128Mant b).toNat = 0) :
    f128IsNaN (f128Div a b) = true := by
  have hua : fpFormat128.unpackFp a = .zero a.msb := by rw [unpackFp_f128_eq]; simp [ha.1, ha.2]
  have hub : fpFormat128.unpackFp b = .zero b.msb := by rw [unpackFp_f128_eq]; simp [hb.1, hb.2]
  unfold f128Div fpDivRN fpProcessNaNs2
  rw [hua, hub]
  dsimp only []
  decide

private theorem f128_div_zero_fin (a b : BitVec 128)
    (ha : (f128Exp a).toNat = 0 ∧ (f128Mant a).toNat = 0)
    (hb_nn : f128IsNaN b = false)
    (hb_ni : ¬ ((f128Exp b).toNat = 32767 ∧ (f128Mant b).toNat = 0))
    (hb_nz : ¬ ((f128Exp b).toNat = 0 ∧ (f128Mant b).toNat = 0)) :
    f128Div a b = (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64) ++ 0#64 := by
  have hua : fpFormat128.unpackFp a = .zero a.msb := by rw [unpackFp_f128_eq]; simp [ha.1, ha.2]
  have hub_n : ∀ q, fpFormat128.unpackFp b ≠ .nan q := f128_unpackFp_not_nan hb_nn
  have hub_i : ∀ s, fpFormat128.unpackFp b ≠ .inf s := by
    intro s hs; rw [unpackFp_f128_eq] at hs
    split at hs
    · split at hs
      · rename_i he hm; simp only [beq_iff_eq] at he hm; exact hb_ni ⟨he, hm⟩
      · cases hs
    · split at hs
      · cases hs
      · split at hs <;> cases hs
  have hub_z : ∀ s, fpFormat128.unpackFp b ≠ .zero s := by
    intro s hs; rw [unpackFp_f128_eq] at hs
    split at hs
    · split at hs <;> cases hs
    · split at hs
      · rename_i hzm; simp only [Bool.and_eq_true, beq_iff_eq] at hzm; exact hb_nz hzm
      · split at hs <;> cases hs
  unfold f128Div fpDivRN fpProcessNaNs2
  rw [hua]
  cases hub : fpFormat128.unpackFp b with
  | nan q => exact absurd hub (hub_n q)
  | inf s => exact absurd hub (hub_i s)
  | zero s => exact absurd hub (hub_z s)
  | finite s m e => exact f128_packZero_eq_append (a.msb != b.msb)

private theorem f128_div_fin_zero (a b : BitVec 128)
    (ha_nn : f128IsNaN a = false)
    (ha_ni : ¬ ((f128Exp a).toNat = 32767 ∧ (f128Mant a).toNat = 0))
    (ha_nz : ¬ ((f128Exp a).toNat = 0 ∧ (f128Mant a).toNat = 0))
    (hb : (f128Exp b).toNat = 0 ∧ (f128Mant b).toNat = 0) :
    f128Div a b = ((if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64) ||| 0x7fff000000000000#64) ++ 0#64 := by
  have hub : fpFormat128.unpackFp b = .zero b.msb := by rw [unpackFp_f128_eq]; simp [hb.1, hb.2]
  have hua_n : ∀ q, fpFormat128.unpackFp a ≠ .nan q := f128_unpackFp_not_nan ha_nn
  have hua_i : ∀ s, fpFormat128.unpackFp a ≠ .inf s := by
    intro s hs; rw [unpackFp_f128_eq] at hs
    split at hs
    · split at hs
      · rename_i he hm; simp only [beq_iff_eq] at he hm; exact ha_ni ⟨he, hm⟩
      · cases hs
    · split at hs
      · cases hs
      · split at hs <;> cases hs
  have hua_z : ∀ s, fpFormat128.unpackFp a ≠ .zero s := by
    intro s hs; rw [unpackFp_f128_eq] at hs
    split at hs
    · split at hs <;> cases hs
    · split at hs
      · rename_i hzm; simp only [Bool.and_eq_true, beq_iff_eq] at hzm; exact ha_nz hzm
      · split at hs <;> cases hs
  unfold f128Div fpDivRN fpProcessNaNs2
  rw [hub]
  cases hua : fpFormat128.unpackFp a with
  | nan q => exact absurd hua (hua_n q)
  | inf s => exact absurd hua (hua_i s)
  | zero s => exact absurd hua (hua_z s)
  | finite s m e => exact f128_packInf_eq_append (a.msb != b.msb)

private theorem f128_resultEq_refl (x : BitVec 128) : F128ResultEq x x := by
  unfold F128ResultEq; by_cases h : f128IsNaN x = true <;> simp [h]

private theorem div_B32_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (bHi bLo : BitVec 64) (hb_eq : b = bHi ++ bLo)
    (ha_zero : (f128Exp a).toNat = 0 ∧ (f128Mant a).toNat = 0)
    (hb_nn : f128IsNaN b = false)
    (hb_ni : ¬ ((f128Exp b).toNat = 32767 ∧ (f128Mant b).toNat = 0)) :
    (divQnanPtsTo pl ∗ divAlloca ab) ⊢ (divMidCtx onExit pl ab a b).wpBlk 32
      [.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
       .int .w64 (bHi &&& 0x7fffffffffffffff#64), .int .w64 bLo] := by
  generalize hSign : (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64) = signHi
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [64, 8, 8, 176]
  prog_enter
  prog_steps 12
  split
  · rename_i heq
    have h0 : bLo ||| (bHi &&& 0x7fffffffffffffff#64) = 0#64 := by simpa using heq
    have hb_z : (f128Exp b).toNat = 0 ∧ (f128Mant b).toNat = 0 := by
      rw [hb_eq]; exact (f128_isZero_iff_orr bHi bLo).mp h0
    have hQnan : F128DivNoUnderflow a b → F128ResultEq (f128Div a b) f128DefaultQNaN := by
      intro _; unfold F128ResultEq
      simp [f128_div_zero_zero a b ha_zero hb_z, show f128IsNaN f128DefaultQNaN = true by decide]
    prog_steps_block
    have hsym : (progArch arm64V4Arch .erased (divMidCtx onExit pl ab a b).prog
        (divMidCtx onExit pl ab a b).ext (divMidCtx onExit pl ab a b).cfg
        (divMidCtx onExit pl ab a b).onExit).symAddr (divMidCtx onExit pl ab a b).ext 0 =
        pl.atomAddr cst16QnanCanonId := rfl
    rw [hsym]
    dsimp only [divQnanPtsTo]
    prog_steps_block
    rw [decodeLE_qnan_bytes]
    dsimp only [divMidCtx, divV4Spec]
    prog_reclaim
    ipm enter
    ipm frame!
  · rename_i hne
    have hnz : bLo ||| (bHi &&& 0x7fffffffffffffff#64) ≠ 0#64 := by
      intro h; apply hne; simp [h]
    have hb_nz : ¬ ((f128Exp b).toNat = 0 ∧ (f128Mant b).toNat = 0) := by
      rw [hb_eq]; exact fun h => hnz ((f128_isZero_iff_orr bHi bLo).mpr h)
    have hEq : F128DivNoUnderflow a b → F128ResultEq (f128Div a b) (signHi ++ 0#64) := by
      intro _; rw [← hSign, f128_div_zero_fin a b ha_zero hb_nn hb_ni hb_nz]; exact f128_resultEq_refl _
    prog_steps_block
    rw [ptsTo_pair64_merge_enc (ab 0 + 64#64) (ab 0 + 72#64) (by bv_omega)]
    prog_steps_block
    dsimp only [divMidCtx, divV4Spec]
    prog_reclaim
    ipm enter
    ipm frame!

private theorem mkDivFinInv_of_halves {a b : BitVec 128}
    (aHi aLo bHi bLo : BitVec 64)
    (ha_eq : a = aHi ++ aLo) (hb_eq : b = bHi ++ bLo)
    (ha_nn : f128IsNaN a = false) (hb_nn : f128IsNaN b = false)
    (ha_ni : ¬ ((f128Exp a).toNat = 32767 ∧ (f128Mant a).toNat = 0))
    (hb_ni : ¬ ((f128Exp b).toNat = 32767 ∧ (f128Mant b).toNat = 0))
    (ha_nz : ¬ ((f128Exp a).toNat = 0 ∧ (f128Mant a).toNat = 0))
    (hb_nz : ¬ ((f128Exp b).toNat = 0 ∧ (f128Mant b).toNat = 0)) :
    ∃ fin : DivFinInv a b,
      let eA := (aHi >>> 48) &&& 0x7fff#64
      let eB := (bHi >>> 48) &&& 0x7fff#64
      let sigAFracHi := aHi &&& 0x0000ffffffffffff#64
      let sigBFracHi := bHi &&& 0x0000ffffffffffff#64
      (eA ≠ 0#64 → fin.sa = 0 ∧ sigAFracHi.toNat < 2 ^ 48 ∧
        (sigAFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + aLo.toNat = fin.sigA) ∧
      (eA = 0#64 → sigAFracHi.toNat < 2 ^ 48 ∧
        sigAFracHi.toNat * 2 ^ 64 + aLo.toNat = fin.sigA ∧
        0 < fin.sigA ∧ 1 ≤ fin.sa ∧ fin.sa = 112 - Nat.log2 fin.sigA) ∧
      (eB ≠ 0#64 → fin.sb = 0 ∧
        (sigBFracHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + bLo.toNat = fin.sigB) ∧
      (eB = 0#64 → sigBFracHi.toNat < 2 ^ 48 ∧
        sigBFracHi.toNat * 2 ^ 64 + bLo.toNat = fin.sigB ∧
        0 < fin.sigB ∧ 1 ≤ fin.sb ∧ fin.sb = 112 - Nat.log2 fin.sigB) ∧
      ((if eA = 0#64 then 1#32 - BitVec.ofNat 32 fin.sa else 0#32) +
        (if eB = 0#64 then BitVec.ofNat 32 fin.sb - 1#32 else 0#32) +
        (BitVec.truncate 32 eA - BitVec.truncate 32 eB) = BitVec.ofInt 32 fin.expDiff) := by
  have hlt32767 : ∀ (x : BitVec 128), f128IsNaN x = false →
      ¬ ((f128Exp x).toNat = 32767 ∧ (f128Mant x).toNat = 0) → (f128Exp x).toNat < 32767 := by
    intro x hnn hni
    have hlt := (f128Exp x).isLt
    by_cases hmax : (f128Exp x).toNat = 32767
    · exfalso
      by_cases hm0 : (f128Mant x).toNat = 0
      · exact hni ⟨hmax, hm0⟩
      · have hnan : f128IsNaN x = true := by
          unfold f128IsNaN
          have he : f128Exp x = 0x7fff#15 := BitVec.eq_of_toNat_eq hmax
          have hm : f128Mant x ≠ 0#112 := fun h => hm0 (by rw [h]; rfl)
          simp [he, hm]
        rw [hnn] at hnan; exact Bool.noConfusion hnan
    · omega
  have heA_lt : (f128Exp a).toNat < 32767 := hlt32767 a ha_nn ha_ni
  have heB_lt : (f128Exp b).toNat < 32767 := hlt32767 b hb_nn hb_ni
  have hpart : ∀ (x : BitVec 128) (xHi xLo : BitVec 64), x = xHi ++ xLo →
      (f128Exp x).toNat < 32767 → ¬ ((f128Exp x).toNat = 0 ∧ (f128Mant x).toNat = 0) →
      ∃ sig : Nat, ∃ exp : Int, ∃ s : Nat,
        fpFormat128.unpackFp x = .finite x.msb sig exp ∧
        s ≤ 112 ∧ 2 ^ 112 ≤ sig * 2 ^ s ∧ sig * 2 ^ s < 2 ^ 113 ∧
        (-16494 : Int) ≤ exp ∧ exp ≤ 16271 ∧
        let eX := (xHi >>> 48) &&& 0x7fff#64
        let fHi := xHi &&& 0x0000ffffffffffff#64
        (eX ≠ 0#64 → s = 0 ∧ fHi.toNat < 2 ^ 48 ∧
          (fHi ||| 0x0001000000000000#64).toNat * 2 ^ 64 + xLo.toNat = sig) ∧
        (eX = 0#64 → fHi.toNat < 2 ^ 48 ∧ fHi.toNat * 2 ^ 64 + xLo.toNat = sig ∧
          0 < sig ∧ 1 ≤ s ∧ s = 112 - Nat.log2 sig) ∧
        (exp - Int.ofNat s = (if eX = 0#64 then (1 : Int) - Int.ofNat s else 0) + Int.ofNat eX.toNat - 16495) := by
    intro x xHi xLo hx_eq he_lt hnz
    subst hx_eq
    have hexp := f128_exp_toNat_append xHi xLo
    have hmant := f128_mant_toNat_append xHi xLo
    have hf_lt : (xHi &&& 0x0000ffffffffffff#64).toNat < 2 ^ 48 := by
      rw [BitVec.toNat_and, show (0x0000ffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    by_cases he0 : ((xHi >>> 48) &&& 0x7fff#64) = 0#64
    · have heNat0 : (f128Exp (xHi ++ xLo)).toNat = 0 := by rw [hexp, he0]; rfl
      have hm_pos : 0 < (f128Mant (xHi ++ xLo)).toNat := by
        have : (f128Mant (xHi ++ xLo)).toNat ≠ 0 := fun h => hnz ⟨heNat0, h⟩
        omega
      have hm_lt : (f128Mant (xHi ++ xLo)).toNat < 2 ^ 112 := (f128Mant (xHi ++ xLo)).isLt
      have hlog_lt : (f128Mant (xHi ++ xLo)).toNat.log2 < 112 :=
        (Nat.log2_lt (by omega)).mpr hm_lt
      have hs_lo : 1 ≤ 112 - (f128Mant (xHi ++ xLo)).toNat.log2 := by omega
      have hs_hi : 112 - (f128Mant (xHi ++ xLo)).toNat.log2 ≤ 112 := by omega
      have hpow_lo : 2 ^ 112 ≤ (f128Mant (xHi ++ xLo)).toNat * 2 ^ (112 - (f128Mant (xHi ++ xLo)).toNat.log2) := by
        have h1 := Nat.mul_le_mul_right (2 ^ (112 - (f128Mant (xHi ++ xLo)).toNat.log2))
          (Nat.log2_self_le (by omega : (f128Mant (xHi ++ xLo)).toNat ≠ 0))
        rw [← Nat.pow_add, show (f128Mant (xHi ++ xLo)).toNat.log2 + (112 - (f128Mant (xHi ++ xLo)).toNat.log2) = 112 by omega] at h1
        exact h1
      have hpow_hi : (f128Mant (xHi ++ xLo)).toNat * 2 ^ (112 - (f128Mant (xHi ++ xLo)).toNat.log2) < 2 ^ 113 := by
        have h1 := Nat.mul_lt_mul_of_pos_right
          (@Nat.lt_log2_self (f128Mant (xHi ++ xLo)).toNat)
          (Nat.two_pow_pos (112 - (f128Mant (xHi ++ xLo)).toNat.log2))
        rw [← Nat.pow_add, show (f128Mant (xHi ++ xLo)).toNat.log2 + 1 + (112 - (f128Mant (xHi ++ xLo)).toNat.log2) = 113 by omega] at h1
        exact h1
      refine ⟨(f128Mant (xHi ++ xLo)).toNat, -16494, 112 - Nat.log2 (f128Mant (xHi ++ xLo)).toNat,
        ?_, hs_hi, hpow_lo, hpow_hi, by omega, by omega, ?_, ?_, ?_⟩
      · rw [unpackFp_f128_eq]
        simp [heNat0, show (f128Mant (xHi ++ xLo)).toNat ≠ 0 by omega]
      · intro hne; exact absurd he0 hne
      · intro _; exact ⟨hf_lt, hmant.symm, hm_pos, hs_lo, rfl⟩
      · simp only [he0, ↓reduceIte, show (0#64 : BitVec 64).toNat = 0 from rfl, Int.ofNat_eq_natCast]; omega
    · have heNat_ne : (f128Exp (xHi ++ xLo)).toNat ≠ 0 := by
        rw [hexp]; exact fun h => he0 (BitVec.eq_of_toNat_eq h)
      have h112 : (2 ^ 112 : Nat) = 2 ^ 48 * 2 ^ 64 := by decide
      have hm_lt : (f128Mant (xHi ++ xLo)).toNat < 2 ^ 112 := (f128Mant (xHi ++ xLo)).isLt
      refine ⟨2 ^ 112 + (f128Mant (xHi ++ xLo)).toNat, ((f128Exp (xHi ++ xLo)).toNat : Int) - 16495, 0,
        ?_, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · rw [unpackFp_f128_eq]
        simp [show (f128Exp (xHi ++ xLo)).toNat ≠ 32767 by omega, heNat_ne]
      · intro _
        refine ⟨rfl, hf_lt, ?_⟩
        rw [hmant, BitVec.toNat_or, show (0x0001000000000000#64 : BitVec 64).toNat = 2 ^ 48 by decide,
          Nat.or_comm]
        have h := Nat.shiftLeft_add_eq_or_of_lt (a := 1) hf_lt
        rw [Nat.shiftLeft_eq, Nat.one_mul] at h
        rw [← h, Nat.add_mul, ← h112, Nat.add_assoc]
      · intro h0; exact absurd h0 he0
      · simp only [he0, ↓reduceIte, hexp, Int.ofNat_eq_natCast]; omega
  rcases hpart a aHi aLo ha_eq heA_lt ha_nz with
    ⟨sigA, expA, sa, ha_u, hsa, hA_lo, hA_hi, heA_l, heA_h, hAn, hAs, hAexp⟩
  rcases hpart b bHi bLo hb_eq heB_lt hb_nz with
    ⟨sigB, expB, sb, hb_u, hsb, hB_lo, hB_hi, heB_l, heB_h, hBn, hBs, hBexp⟩
  let fin : DivFinInv a b :=
    { sA := a.msb, sigA, expA, sB := b.msb, sigB, expB, sa, sb,
      ha := ha_u, hb := hb_u, hsa, hsb, hA_lo, hA_hi, hB_lo, hB_hi,
      heA_lo := heA_l, heA_hi := heA_h, heB_lo := heB_l, heB_hi := heB_h }
  refine ⟨fin, hAn, hAs, fun h => ⟨(hBn h).1, (hBn h).2.2⟩, hBs, ?_⟩
  have hDiff : fin.expDiff =
      (if ((aHi >>> 48) &&& 0x7fff#64) = 0#64 then (1 : Int) - Int.ofNat sa else 0) +
      (if ((bHi >>> 48) &&& 0x7fff#64) = 0#64 then Int.ofNat sb - 1 else 0) +
      (Int.ofNat ((aHi >>> 48) &&& 0x7fff#64).toNat - Int.ofNat ((bHi >>> 48) &&& 0x7fff#64).toNat) := by
    dsimp only [fin, DivFinInv.expDiff]
    rw [hAexp, hBexp]
    split <;> split <;> omega
  rw [hDiff]
  have hofIntAdd : ∀ z₁ z₂ : Int, BitVec.ofInt 32 (z₁ + z₂) = BitVec.ofInt 32 z₁ + BitVec.ofInt 32 z₂ := by
    intro z₁ z₂; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_add]
    have : ((z₁ % (2 ^ 32 : Int)).toNat + (z₂ % (2 ^ 32 : Int)).toNat) % 2 ^ 32 =
        ((z₁ + z₂) % (2 ^ 32 : Int)).toNat := by omega
    exact this.symm
  have hofIntSub : ∀ z₁ z₂ : Int, BitVec.ofInt 32 (z₁ - z₂) = BitVec.ofInt 32 z₁ - BitVec.ofInt 32 z₂ := by
    intro z₁ z₂; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_sub]
    have : (2 ^ 32 - (z₂ % (2 ^ 32 : Int)).toNat + (z₁ % (2 ^ 32 : Int)).toNat) % 2 ^ 32 =
        ((z₁ - z₂) % (2 ^ 32 : Int)).toNat := by omega
    exact this.symm
  have hofNat : ∀ n : Nat, BitVec.ofInt 32 (Int.ofNat n) = BitVec.ofNat 32 n := fun n => rfl
  have htr : ∀ x : BitVec 64, BitVec.truncate 32 x = BitVec.ofNat 32 x.toNat := by
    intro x; apply BitVec.eq_of_toNat_eq
    rw [bv32_trunc_toNat, BitVec.toNat_ofNat]
  rw [hofIntAdd, hofIntAdd, hofIntSub, hofNat, hofNat, htr, htr]
  congr 1
  congr 1
  · split
    · rw [hofIntSub, hofNat]; rfl
    · rfl
  · split
    · rw [hofIntSub, hofNat]; rfl
    · rfl

private theorem div_B28_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (aHi aLo bHi bLo : BitVec 64)
    (ha_eq : a = aHi ++ aLo) (hb_eq : b = bHi ++ bLo)
    (ha_nn : f128IsNaN a = false) (hb_nn : f128IsNaN b = false)
    (ha_ni : ¬ ((f128Exp a).toNat = 32767 ∧ (f128Mant a).toNat = 0))
    (hb_ni : ¬ ((f128Exp b).toNat = 32767 ∧ (f128Mant b).toNat = 0))
    (ha_nz : ¬ ((f128Exp a).toNat = 0 ∧ (f128Mant a).toNat = 0)) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 28
      [.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
       .int .w64 bLo, .int .w64 aLo, .int .w64 (bHi &&& 0x0000ffffffffffff#64),
       .int .w64 (bHi &&& 0x7fffffffffffffff#64),
       .int .w64 ((aHi >>> 48) &&& 0x7fff#64), .int .w64 ((bHi >>> 48) &&& 0x7fff#64),
       .int .w64 (aHi &&& 0x0000ffffffffffff#64), .int .w64 (ab 0 + 256#64),
       .int .w64 (aHi &&& 0x7fffffffffffffff#64), .int .w64 bLo] := by
  prog_enter
  prog_pure_n 3
  prog_steps 2
  split
  · rename_i heq
    have h0 : bLo ||| (bHi &&& 0x7fffffffffffffff#64) = 0#64 := by simpa using heq
    have hb_z : (f128Exp b).toNat = 0 ∧ (f128Mant b).toNat = 0 := by
      rw [hb_eq]; exact (f128_isZero_iff_orr bHi bLo).mp h0
    exact div_B34_ok onExit pl ab a b _ (fun _ => by
      rw [f128_div_fin_zero a b ha_nn ha_ni ha_nz hb_z]; exact f128_resultEq_refl _)
  · rename_i hne
    have hnz : bLo ||| (bHi &&& 0x7fffffffffffffff#64) ≠ 0#64 := fun h => hne (by simp [h])
    have hb_nz : ¬ ((f128Exp b).toNat = 0 ∧ (f128Mant b).toNat = 0) := by
      rw [hb_eq]; exact fun h => hnz ((f128_isZero_iff_orr bHi bLo).mpr h)
    rcases mkDivFinInv_of_halves aHi aLo bHi bLo ha_eq hb_eq ha_nn hb_nn ha_ni hb_ni ha_nz hb_nz with
      ⟨fin, hAn, hAs, hBn, hBs, hExp⟩
    exact div_B29_ok onExit pl ab a b fin bLo aLo (bHi &&& 0x0000ffffffffffff#64)
      (bHi &&& 0x7fffffffffffffff#64) ((aHi >>> 48) &&& 0x7fff#64) ((bHi >>> 48) &&& 0x7fff#64)
      (aHi &&& 0x0000ffffffffffff#64) (aHi &&& 0x7fffffffffffffff#64)
      (f128_absHi_sr48 aHi) (f128_absHi_sr48 bHi) hAn hAs hBn hBs hExp

private theorem div_B27_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (aHi aLo bHi bLo : BitVec 64)
    (ha_eq : a = aHi ++ aLo) (hb_eq : b = bHi ++ bLo)
    (ha_nn : f128IsNaN a = false) (hb_nn : f128IsNaN b = false)
    (ha_ni : ¬ ((f128Exp a).toNat = 32767 ∧ (f128Mant a).toNat = 0))
    (hb_ni : ¬ ((f128Exp b).toNat = 32767 ∧ (f128Mant b).toNat = 0)) :
    (divQnanPtsTo pl ∗ |==> divAlloca ab) ⊢ (divMidCtx onExit pl ab a b).wpBlk 27
      [.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
       .int .w64 bLo, .int .w64 aLo, .int .w64 (bHi &&& 0x0000ffffffffffff#64),
       .int .w64 (bHi &&& 0x7fffffffffffffff#64),
       .int .w64 ((aHi >>> 48) &&& 0x7fff#64), .int .w64 ((bHi >>> 48) &&& 0x7fff#64),
       .int .w64 (aHi &&& 0x0000ffffffffffff#64), .int .w64 (ab 0 + 256#64),
       .int .w64 (aHi &&& 0x7fffffffffffffff#64), .int .w64 aLo, .int .w64 bLo] := by
  prog_enter
  prog_pure_n 3
  prog_steps 2
  split
  · rename_i heq
    have h0 : aLo ||| (aHi &&& 0x7fffffffffffffff#64) = 0#64 := by simpa using heq
    have ha_z : (f128Exp a).toNat = 0 ∧ (f128Mant a).toNat = 0 := by
      rw [ha_eq]; exact (f128_isZero_iff_orr aHi aLo).mp h0
    exact div_wpBlk_bupd_intro onExit pl ab a b (by decide) (AtomSep.bupd_frame_l _ _)
      (div_B32_ok onExit pl ab a b bHi bLo hb_eq ha_z hb_nn hb_ni)
  · rename_i hne
    have hnz : aLo ||| (aHi &&& 0x7fffffffffffffff#64) ≠ 0#64 := fun h => hne (by simp [h])
    have ha_nz : ¬ ((f128Exp a).toNat = 0 ∧ (f128Mant a).toNat = 0) := by
      rw [ha_eq]; exact fun h => hnz ((f128_isZero_iff_orr aHi aLo).mpr h)
    exact div_drop_qnan pl (div_wpBlk_bupd_intro onExit pl ab a b (by decide) (Entails.refl _)
      (div_B28_ok onExit pl ab a b aHi aLo bHi bLo ha_eq hb_eq ha_nn hb_nn ha_ni hb_ni ha_nz))

private theorem div_B21_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (aHi aLo bHi bLo : BitVec 64)
    (ha_eq : a = aHi ++ aLo) (hb_eq : b = bHi ++ bLo)
    (ha_nn : f128IsNaN a = false) (hb_nn : f128IsNaN b = false)
    (ha_ni : ¬ ((f128Exp a).toNat = 32767 ∧ (f128Mant a).toNat = 0)) :
    (divQnanPtsTo pl ∗ |==> divAlloca ab) ⊢ (divMidCtx onExit pl ab a b).wpBlk 21
      [.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
       .int .w64 bLo, .int .w64 aLo, .int .w64 (bHi &&& 0x0000ffffffffffff#64),
       .int .w64 (bHi &&& 0x7fffffffffffffff#64),
       .int .w64 ((aHi >>> 48) &&& 0x7fff#64), .int .w64 ((bHi >>> 48) &&& 0x7fff#64),
       .int .w64 (aHi &&& 0x0000ffffffffffff#64), .int .w64 (ab 0 + 256#64),
       .int .w64 (aHi &&& 0x7fffffffffffffff#64), .int .w64 aLo, .int .w64 bLo] := by
  prog_enter
  prog_pure_n 5
  prog_steps 2
  split
  · rename_i hne
    have hnz : bLo ||| ((bHi &&& 0x7fffffffffffffff#64) ^^^ 0x7fff000000000000#64) ≠ 0#64 := by
      intro h; rw [h] at hne; exact absurd hne (by decide)
    have hb_ni : ¬ ((f128Exp b).toNat = 32767 ∧ (f128Mant b).toNat = 0) := by
      rw [hb_eq]; exact fun h => hnz ((f128_isInf_iff_eor_orr bHi bLo).mpr h)
    exact div_B27_ok onExit pl ab a b aHi aLo bHi bLo ha_eq hb_eq ha_nn hb_nn ha_ni hb_ni
  · rename_i heq
    have h0 : bLo ||| ((bHi &&& 0x7fffffffffffffff#64) ^^^ 0x7fff000000000000#64) = 0#64 := by
      apply Classical.byContradiction; intro hne; apply heq; simp [hne]
    have hb_inf : (f128Exp b).toNat = 32767 ∧ (f128Mant b).toNat = 0 := by
      rw [hb_eq]; exact (f128_isInf_iff_eor_orr bHi bLo).mp h0
    exact div_drop_qnan pl (div_wpBlk_bupd_intro onExit pl ab a b (by decide) (Entails.refl _)
      (div_B22_ok onExit pl ab a b _ (fun _ => by
        rw [f128_div_nonInf_inf a b ha_nn ha_ni hb_inf]; exact f128_resultEq_refl _)))

private theorem div_B19_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (bHi bLo : BitVec 64) (hb_eq : b = bHi ++ bLo)
    (ha_inf : (f128Exp a).toNat = 32767 ∧ (f128Mant a).toNat = 0)
    (hb_nn : f128IsNaN b = false) :
    (divQnanPtsTo pl ∗ |==> divAlloca ab) ⊢ (divMidCtx onExit pl ab a b).wpBlk 19
      [.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
       .int .w64 (bHi &&& 0x7fffffffffffffff#64), .int .w64 bLo] := by
  prog_enter
  prog_pure_n 5
  prog_steps 2
  split
  · rename_i hne
    have hnz : bLo ||| ((bHi &&& 0x7fffffffffffffff#64) ^^^ 0x7fff000000000000#64) ≠ 0#64 := by
      intro h; rw [h] at hne; exact absurd hne (by decide)
    have hb_ni : ¬ ((f128Exp b).toNat = 32767 ∧ (f128Mant b).toNat = 0) := by
      rw [hb_eq]; exact fun h => hnz ((f128_isInf_iff_eor_orr bHi bLo).mpr h)
    exact div_drop_qnan pl (div_wpBlk_bupd_intro onExit pl ab a b (by decide) (Entails.refl _)
      (div_B26_ok onExit pl ab a b _ (fun _ => by
        rw [f128_div_inf_nonInf a b ha_inf hb_nn hb_ni]; exact f128_resultEq_refl _)))
  · rename_i heq
    have h0 : bLo ||| ((bHi &&& 0x7fffffffffffffff#64) ^^^ 0x7fff000000000000#64) = 0#64 := by
      apply Classical.byContradiction; intro hne; apply heq; simp [hne]
    have hb_inf : (f128Exp b).toNat = 32767 ∧ (f128Mant b).toNat = 0 := by
      rw [hb_eq]; exact (f128_isInf_iff_eor_orr bHi bLo).mp h0
    exact div_B20_bupd_ok onExit pl ab a b (fun _ => f128_div_inf_inf a b ha_inf hb_inf)

private theorem div_B18_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (aHi aLo bHi bLo : BitVec 64)
    (ha_eq : a = aHi ++ aLo) (hb_eq : b = bHi ++ bLo)
    (ha_nn : f128IsNaN a = false) (hb_nn : f128IsNaN b = false) :
    (divQnanPtsTo pl ∗ |==> divAlloca ab) ⊢ (divMidCtx onExit pl ab a b).wpBlk 18
      [.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
       .int .w64 bLo, .int .w64 aLo, .int .w64 (bHi &&& 0x0000ffffffffffff#64),
       .int .w64 (bHi &&& 0x7fffffffffffffff#64),
       .int .w64 ((aHi >>> 48) &&& 0x7fff#64), .int .w64 ((bHi >>> 48) &&& 0x7fff#64),
       .int .w64 (aHi &&& 0x0000ffffffffffff#64), .int .w64 (ab 0 + 256#64),
       .int .w64 (aHi &&& 0x7fffffffffffffff#64), .int .w64 aLo, .int .w64 bLo] := by
  prog_enter
  prog_pure_n 5
  prog_steps 2
  split
  · rename_i hne
    have hnz : aLo ||| ((aHi &&& 0x7fffffffffffffff#64) ^^^ 0x7fff000000000000#64) ≠ 0#64 := by
      intro h; rw [h] at hne; exact absurd hne (by decide)
    have ha_ni : ¬ ((f128Exp a).toNat = 32767 ∧ (f128Mant a).toNat = 0) := by
      rw [ha_eq]; exact fun h => hnz ((f128_isInf_iff_eor_orr aHi aLo).mpr h)
    exact div_B21_ok onExit pl ab a b aHi aLo bHi bLo ha_eq hb_eq ha_nn hb_nn ha_ni
  · rename_i heq
    have h0 : aLo ||| ((aHi &&& 0x7fffffffffffffff#64) ^^^ 0x7fff000000000000#64) = 0#64 := by
      apply Classical.byContradiction; intro hne; apply heq; simp [hne]
    have ha_inf : (f128Exp a).toNat = 32767 ∧ (f128Mant a).toNat = 0 := by
      rw [ha_eq]; exact (f128_isInf_iff_eor_orr aHi aLo).mp h0
    exact div_B19_ok onExit pl ab a b bHi bLo hb_eq ha_inf hb_nn

private theorem f128_sbbBorrow_nan_iff (hi lo : BitVec 64) :
    (evalSbbBorrow .w64 (hi &&& 0x7fffffffffffffff#64) 0x7fff000000000000#64 (lo.ult 1#64) = true) ↔
      f128IsNaN (hi ++ lo) = false := by
  have habs := f128_absHi_toNat hi
  have hexp := f128_exp_toNat_append hi lo
  have hmant := f128_mant_toNat_append hi lo
  have hfrac_lt : (hi &&& 0x0000ffffffffffff#64).toNat < 2 ^ 48 := by
    rw [BitVec.toNat_and, show (0x0000ffffffffffff#64 : BitVec 64).toNat = 2 ^ 48 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have he_lt : ((hi >>> 48) &&& 0x7fff#64).toNat < 2 ^ 15 := by
    rw [BitVec.toNat_and, show (0x7fff#64 : BitVec 64).toNat = 2 ^ 15 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hsbb : evalSbbBorrow .w64 (hi &&& 0x7fffffffffffffff#64) 0x7fff000000000000#64 (lo.ult 1#64) = true ↔
      (hi &&& 0x7fffffffffffffff#64).toNat < 0x7fff000000000000 + (if lo.toNat < 1 then 1 else 0) := by
    unfold evalSbbBorrow
    simp only [W.bits, BitVec.ult, decide_eq_true_eq,
      show (0x7fff000000000000#64 : BitVec 64).toNat = 0x7fff000000000000 by decide,
      show (1#64 : BitVec 64).toNat = 1 by decide]
  rw [hsbb, habs]
  have hnan : f128IsNaN (hi ++ lo) = false ↔
      ¬ ((f128Exp (hi ++ lo)).toNat = 32767 ∧ (f128Mant (hi ++ lo)).toNat ≠ 0) := by
    unfold f128IsNaN
    constructor
    · intro hf ⟨he, hm⟩
      have h1 : f128Exp (hi ++ lo) = 0x7fff#15 := BitVec.eq_of_toNat_eq (by rw [he]; decide)
      have h2 : f128Mant (hi ++ lo) ≠ 0#112 := fun h => hm (by rw [h]; rfl)
      simp [h1, h2] at hf
    · intro h
      cases hf : (f128Exp (hi ++ lo) == 0x7fff#15 && (f128Mant (hi ++ lo) != 0#112))
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hf
        exact h ⟨by rw [hf.1]; decide, fun h0 => hf.2 (BitVec.eq_of_toNat_eq h0)⟩
  rw [hnan, hexp, hmant]
  have hlo_lt := lo.isLt
  have hconst : (0x7fff000000000000 : Nat) = 32767 * 2 ^ 48 := by decide
  rw [hconst]
  by_cases hlo0 : lo.toNat < 1
  · simp only [hlo0, ↓reduceIte]
    have hlo_eq : lo.toNat = 0 := by omega
    rw [hlo_eq, Nat.add_zero]
    constructor
    · intro hlt ⟨he, hne⟩
      rw [he] at hlt
      have : (hi &&& 0x0000ffffffffffff#64).toNat = 0 := by omega
      exact hne (by rw [this])
    · intro hnot
      rw [Nat.add_zero] at hnot
      by_cases he : ((hi >>> 48) &&& 0x7fff#64).toNat = 32767
      · have hf0 : (hi &&& 0x0000ffffffffffff#64).toNat = 0 := by
          apply Classical.byContradiction; intro hne
          exact hnot ⟨he, Nat.mul_ne_zero hne (Nat.ne_of_gt (Nat.two_pow_pos 64))⟩
        rw [he, hf0, Nat.add_zero]; exact Nat.lt_succ_self _
      · have hle : ((hi >>> 48) &&& 0x7fff#64).toNat ≤ 32766 := by omega
        have h1 := Nat.mul_le_mul_right (2 ^ 48) hle
        omega
  · simp only [hlo0, ↓reduceIte, Nat.add_zero]
    constructor
    · intro hlt ⟨he, _⟩
      rw [he] at hlt; omega
    · intro hnot
      have he_ne : ((hi >>> 48) &&& 0x7fff#64).toNat ≠ 32767 := fun he =>
        hnot ⟨he, by omega⟩
      have hle : ((hi >>> 48) &&& 0x7fff#64).toNat ≤ 32766 := by omega
      have h1 := Nat.mul_le_mul_right (2 ^ 48) hle
      omega

private theorem f128_exp_eq_max_of_isNaN {hi lo : BitVec 64} (h : f128IsNaN (hi ++ lo) = true) :
    hi.extractLsb' 48 15 = 0x7fff#15 := by
  unfold f128IsNaN at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rw [← f128_exp_append hi lo]; exact h.1

private theorem f128_exp_normal_of_not_ult {hi lo : BitVec 64}
    (h : ¬ ((BitVec.truncate 32 ((hi >>> 48) &&& 0x7fff#64) + 4294934529#32).ult 4294934530#32 = true)) :
    1 ≤ (f128Exp (hi ++ lo)).toNat ∧ (f128Exp (hi ++ lo)).toNat ≤ 32766 := by
  rw [f128_exp_toNat_append]
  have he_lt : ((hi >>> 48) &&& 0x7fff#64).toNat < 32768 := by
    rw [BitVec.toNat_and, show (0x7fff#64 : BitVec 64).toNat = 2 ^ 15 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h1 : ((hi >>> 48) &&& 0x7fff#64).toNat ≠ 0 := by
    intro h0
    have htr : BitVec.truncate 32 ((hi >>> 48) &&& 0x7fff#64) = 0#32 :=
      BitVec.eq_of_toNat_eq (by rw [bv32_trunc_toNat, h0]; rfl)
    rw [htr] at h
    exact h (by decide)
  have h2 : ((hi >>> 48) &&& 0x7fff#64).toNat ≠ 32767 := by
    intro hmax
    have htr : BitVec.truncate 32 ((hi >>> 48) &&& 0x7fff#64) = 32767#32 :=
      BitVec.eq_of_toNat_eq (by rw [bv32_trunc_toNat, hmax]; decide)
    rw [htr] at h
    exact h (by decide)
  omega

private theorem f128_append_halves (x : BitVec 128) :
    x = x.extractLsb' 64 64 ++ x.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h64 : i < 64
  · simp [h64]
  · simp [h64, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

private theorem f128_extractLo_append (hi lo : BitVec 64) :
    (hi ++ lo).extractLsb' 0 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  simp only [BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_append, ↓reduceIte]

private theorem f128_extractHi_append (hi lo : BitVec 64) :
    (hi ++ lo).extractLsb' 64 64 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  simp only [BitVec.getLsbD_extractLsb', hlt, decide_true, Bool.true_and,
    BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, ↓reduceIte,
    show 64 + i - 64 = i by omega]

private theorem div_B15_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (aHi aLo bHi bLo : BitVec 64)
    (ha_eq : a = aHi ++ aLo) (hb_eq : b = bHi ++ bLo)
    (ha_nn : f128IsNaN a = false) :
    ((ptsTo (ab 0 + 208#64) .full (leBytes64 aLo) ∗ ptsTo (ab 0 + 216#64) .full (leBytes64 aHi)) ∗
      ptsTo (ab 0 + 192#64) .full (leBytes128 b) ∗
      divQnanPtsTo pl ∗
      ⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 0 + 224#64) 32) ∗ emp) ⊢
    (divMidCtx onExit pl ab a b).wpBlk 15
      [.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
       .int .w64 bLo, .int .w64 aLo, .int .w64 (bHi &&& 0x0000ffffffffffff#64),
       .int .w64 ((aHi >>> 48) &&& 0x7fff#64), .int .w64 ((bHi >>> 48) &&& 0x7fff#64),
       .int .w64 bHi, .int .w64 (aHi &&& 0x0000ffffffffffff#64),
       .int .w64 (ab 0 + 256#64), .int .w64 (aHi &&& 0x7fffffffffffffff#64),
       .int .w64 aLo, .int .w64 0x7fff000000000000#64] := by
  have hbLo_eq : b.extractLsb' 0 64 = bLo := by rw [hb_eq]; exact f128_extractLo_append bHi bLo
  have hbHi_eq : b.extractLsb' 64 64 = bHi := by rw [hb_eq]; exact f128_extractHi_append bHi bLo
  rw [ptsTo_w128_split (ab 0 + 192#64) b, hbLo_eq, hbHi_eq]
  have h200 : ab 0 + 192#64 + 8#64 = ab 0 + 200#64 := by bv_omega
  rw [h200]
  generalize hSign : (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64) = signHi
  prog_enter
  prog_steps 15
  have hReclaim : ((ptsTo (ab 0 + 208#64) .full (leBytes64 aLo) ∗ ptsTo (ab 0 + 216#64) .full (leBytes64 aHi)) ∗
      (ptsTo (ab 0 + 192#64) .full (leBytes64 bLo) ∗ ptsTo (ab 0 + 200#64) .full (leBytes64 bHi)) ∗
      divQnanPtsTo pl ∗
      ⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 0 + 224#64) 32) ∗ emp) ⊢
      (divQnanPtsTo pl ∗ |==> divAlloca ab) := by
    have hperm : ((ptsTo (ab 0 + 208#64) .full (leBytes64 aLo) ∗ ptsTo (ab 0 + 216#64) .full (leBytes64 aHi)) ∗
        (ptsTo (ab 0 + 192#64) .full (leBytes64 bLo) ∗ ptsTo (ab 0 + 200#64) .full (leBytes64 bHi)) ∗
        divQnanPtsTo pl ∗
        ⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗
        (ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 0 + 224#64) 32) ∗ emp) ⊢
        (divQnanPtsTo pl ∗
          (ptsTo (ab 0 + 208#64) .full (leBytes64 aLo) ∗ ptsTo (ab 0 + 216#64) .full (leBytes64 aHi) ∗
           ptsTo (ab 0 + 192#64) .full (leBytes64 bLo) ∗ ptsTo (ab 0 + 200#64) .full (leBytes64 bHi) ∗
           ⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 0 + 224#64) 32)) := by
      ipm enter; ipm frame!
    refine Entails.trans hperm (AtomSep.sepConj_mono (Entails.refl _) ?_)
    dsimp only [divAlloca]
    prog_reclaim
  split
  · rename_i hlt
    have hb_nn : f128IsNaN b = false := by
      rw [hb_eq]; exact (f128_sbbBorrow_nan_iff bHi bLo).mp hlt
    rw [← hSign]
    exact Entails.trans hReclaim (div_B18_ok onExit pl ab a b aHi aLo bHi bLo ha_eq hb_eq ha_nn hb_nn)
  · rename_i hge
    have hb_nan : f128IsNaN b = true := by
      cases h : f128IsNaN b
      · exfalso; apply hge; rw [hb_eq] at h; exact (f128_sbbBorrow_nan_iff bHi bLo).mpr h
      · rfl
    have hexp : bHi.extractLsb' 48 15 = 0x7fff#15 := f128_exp_eq_max_of_isNaN (by rw [← hb_eq]; exact hb_nan)
    exact Entails.trans hReclaim (div_drop_qnan pl (div_wpBlk_bupd_intro onExit pl ab a b (by decide) (Entails.refl _)
      (div_B16_ok onExit pl ab a b bLo bHi hexp (fun _ => f128_div_nan_of_nan_right a b hb_nan))))

private theorem div_B11_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (aHi aLo bHi bLo : BitVec 64)
    (ha_eq : a = aHi ++ aLo) (hb_eq : b = bHi ++ bLo) :
    (divQnanPtsTo pl ∗ divAlloca ab) ⊢ (divMidCtx onExit pl ab a b).wpBlk 11
      [.v128 a, .v128 b,
       .int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
       .int .w64 bLo, .int .w64 aLo, .int .w64 (bHi &&& 0x0000ffffffffffff#64),
       .int .w64 aHi, .int .w64 ((aHi >>> 48) &&& 0x7fff#64),
       .int .w64 ((bHi >>> 48) &&& 0x7fff#64), .int .w64 bHi,
       .int .w64 (aHi &&& 0x0000ffffffffffff#64), .int .w64 (ab 0 + 256#64)] := by
  have haLo_eq : a.extractLsb' 0 64 = aLo := by rw [ha_eq]; exact f128_extractLo_append aHi aLo
  have haHi_eq : a.extractLsb' 64 64 = aHi := by rw [ha_eq]; exact f128_extractHi_append aHi aLo
  generalize hSign : (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64) = signHi
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [192, 16, 16, 32]
  prog_enter
  prog_steps 12
  rw [ptsTo_w128_split_enc (ab 0 + 208#64) (ab 0 + 216#64) (by bv_omega) a, haLo_eq, haHi_eq]
  prog_steps 12
  split
  · rename_i hlt
    have ha_nn : f128IsNaN a = false := by
      rw [ha_eq]; exact (f128_sbbBorrow_nan_iff aHi aLo).mp hlt
    rw [← hSign]
    exact div_B15_ok onExit pl ab a b aHi aLo bHi bLo ha_eq hb_eq ha_nn
  · rename_i hge
    have ha_nan : f128IsNaN a = true := by
      cases h : f128IsNaN a
      · exfalso; apply hge; rw [ha_eq] at h; exact (f128_sbbBorrow_nan_iff aHi aLo).mpr h
      · rfl
    have hexp : aHi.extractLsb' 48 15 = 0x7fff#15 := f128_exp_eq_max_of_isNaN (by rw [← ha_eq]; exact ha_nan)
    have hReclaim : ((ptsTo (ab 0 + 208#64) .full (leBytes64 aLo) ∗ ptsTo (ab 0 + 216#64) .full (leBytes64 aHi)) ∗
        ptsTo (ab 0 + 192#64) .full (leBytes128 b) ∗
        divQnanPtsTo pl ∗
        ⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗
        (ptsToUninit (ab 0) 192 ∗ ptsToUninit (ab 0 + 224#64) 32) ∗ emp) ⊢
        |==> divAlloca ab := by
      dsimp only [divAlloca]
      prog_reclaim
    exact div_wpBlk_bupd_intro onExit pl ab a b (by decide) hReclaim
      (div_B12_ok onExit pl ab a b aLo aHi hexp (fun _ => f128_div_nan_of_nan_left a b ha_nan))

-- Stage 6: Normal fast-path entry (B2, B1, B0) + ABI bridge

private theorem div_B2_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (aHi aLo bHi bLo : BitVec 64)
    (ha_eq : a = aHi ++ aLo) (hb_eq : b = bHi ++ bLo)
    (heA_norm : 1 ≤ (f128Exp a).toNat ∧ (f128Exp a).toNat ≤ 32766)
    (heB_norm : 1 ≤ (f128Exp b).toNat ∧ (f128Exp b).toNat ≤ 32766) :
    divAlloca ab ⊢ (divMidCtx onExit pl ab a b).wpBlk 2
      [.int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
       .int .w64 bLo, .int .w64 aLo, .int .w64 (bHi &&& 0x0000ffffffffffff#64),
       .int .w64 ((aHi >>> 48) &&& 0x7fff#64), .int .w64 ((bHi >>> 48) &&& 0x7fff#64),
       .int .w64 (aHi &&& 0x0000ffffffffffff#64), .int .w64 (ab 0 + 256#64)] := by
  have ha_nn : f128IsNaN a = false := by
    unfold f128IsNaN
    have hne : f128Exp a ≠ 0x7fff#15 := by
      intro h; rw [h, show (0x7fff#15 : BitVec 15).toNat = 32767 by decide] at heA_norm; omega
    simp [hne]
  have hb_nn : f128IsNaN b = false := by
    unfold f128IsNaN
    have hne : f128Exp b ≠ 0x7fff#15 := by
      intro h; rw [h, show (0x7fff#15 : BitVec 15).toNat = 32767 by decide] at heB_norm; omega
    simp [hne]
  rcases mkDivFinInv_of_halves aHi aLo bHi bLo ha_eq hb_eq ha_nn hb_nn
      (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega) with
    ⟨fin, hAn, _, hBn, _, hExp⟩
  have heA_ne : ((aHi >>> 48) &&& 0x7fff#64) ≠ 0#64 := by
    intro h0; have := f128_exp_toNat_append aHi aLo
    rw [← ha_eq, h0, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  have heB_ne : ((bHi >>> 48) &&& 0x7fff#64) ≠ 0#64 := by
    intro h0; have := f128_exp_toNat_append bHi bLo
    rw [← hb_eq, h0, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  have ⟨hsa0, hAFrac, hSigA⟩ := hAn heA_ne
  have ⟨hsb0, hSigB⟩ := hBn heB_ne
  prog_enter
  prog_pure_n 1
  prog_steps 2
  exact div_B3_ok onExit pl ab a b fin bLo aLo (bHi &&& 0x0000ffffffffffff#64)
    ((aHi >>> 48) &&& 0x7fff#64) ((bHi >>> 48) &&& 0x7fff#64) 0#64 (aHi &&& 0x0000ffffffffffff#64)
    (by rw [hsb0, Nat.pow_zero, Nat.mul_one]; exact hSigB)
    (by omega)
    (by rw [hsa0, Nat.pow_zero, Nat.mul_one]; exact hSigA)
    (by simpa [heA_ne, heB_ne, show BitVec.truncate 32 (0#64 : BitVec 64) = 0#32 from rfl] using hExp)

private theorem div_B1_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128)
    (aHi aLo bHi bLo : BitVec 64)
    (ha_eq : a = aHi ++ aLo) (hb_eq : b = bHi ++ bLo)
    (heA_norm : 1 ≤ (f128Exp a).toNat ∧ (f128Exp a).toNat ≤ 32766) :
    (divQnanPtsTo pl ∗ divAlloca ab) ⊢ (divMidCtx onExit pl ab a b).wpBlk 1
      [.v128 a, .v128 b,
       .int .w64 (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64),
       .int .w64 bLo, .int .w64 aLo, .int .w64 (bHi &&& 0x0000ffffffffffff#64),
       .int .w64 aHi, .int .w64 ((aHi >>> 48) &&& 0x7fff#64),
       .int .w64 ((bHi >>> 48) &&& 0x7fff#64), .int .w64 bHi,
       .int .w64 (aHi &&& 0x0000ffffffffffff#64), .int .w64 (ab 0 + 256#64),
       .int .w64 4294934529#64, .int .w64 4294934530#64] := by
  generalize hSign : (if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64) = signHi
  prog_enter
  prog_pure_n 5
  prog_steps 2
  split
  · rename_i hlt
    rw [← hSign]
    exact div_B11_ok onExit pl ab a b aHi aLo bHi bLo ha_eq hb_eq
  · rename_i hge
    have heB_norm : 1 ≤ (f128Exp b).toNat ∧ (f128Exp b).toNat ≤ 32766 := by
      rw [hb_eq]; exact f128_exp_normal_of_not_ult hge
    rw [← hSign]
    exact div_drop_qnan pl (div_B2_ok onExit pl ab a b aHi aLo bHi bLo ha_eq hb_eq heA_norm heB_norm)

private theorem div_B0_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64) (a b : BitVec 128) :
    (divQnanPtsTo pl ∗ divAlloca ab) ⊢ (divMidCtx onExit pl ab a b).wpBlk 0 [.v128 a, .v128 b] := by
  have ha_eq : a = a.extractLsb' 64 64 ++ a.extractLsb' 0 64 := f128_append_halves a
  have hb_eq : b = b.extractLsb' 64 64 ++ b.extractLsb' 0 64 := f128_append_halves b
  have hSignEq : ((b.extractLsb' 64 64 ^^^ a.extractLsb' 64 64) &&& 0x8000000000000000#64) =
      if (a.msb != b.msb) then 0x8000000000000000#64 else 0#64 := by
    have h := f128_signHi_of_append (a.extractLsb' 64 64) (a.extractLsb' 0 64)
      (b.extractLsb' 64 64) (b.extractLsb' 0 64)
    rw [← ha_eq, ← hb_eq] at h; exact h
  dsimp only [divAlloca]
  prog_alloca_split (ab 0) into [224, 16, 16]
  prog_enter
  prog_steps 15
  rw [ptsTo_w128_split_enc (ab 0 + 224#64) (ab 0 + 232#64) (by bv_omega) b,
      ptsTo_w128_split_enc (ab 0 + 240#64) (ab 0 + 248#64) (by bv_omega) a]
  prog_steps 35
  have hReclaim : ((ptsTo (ab 0 + 240#64) .full (leBytes64 (a.extractLsb' 0 64)) ∗
        ptsTo (ab 0 + 248#64) .full (leBytes64 (a.extractLsb' 64 64))) ∗
      (ptsTo (ab 0 + 224#64) .full (leBytes64 (b.extractLsb' 0 64)) ∗
        ptsTo (ab 0 + 232#64) .full (leBytes64 (b.extractLsb' 64 64))) ∗
      divQnanPtsTo pl ∗ ⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 224 ∗ emp) ⊢
      |==> (divQnanPtsTo pl ∗ divAlloca ab) := by
    have hperm : ((ptsTo (ab 0 + 240#64) .full (leBytes64 (a.extractLsb' 0 64)) ∗
          ptsTo (ab 0 + 248#64) .full (leBytes64 (a.extractLsb' 64 64))) ∗
        (ptsTo (ab 0 + 224#64) .full (leBytes64 (b.extractLsb' 0 64)) ∗
          ptsTo (ab 0 + 232#64) .full (leBytes64 (b.extractLsb' 64 64))) ∗
        divQnanPtsTo pl ∗ ⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 224 ∗ emp) ⊢
        (divQnanPtsTo pl ∗
          (ptsTo (ab 0 + 240#64) .full (leBytes64 (a.extractLsb' 0 64)) ∗
           ptsTo (ab 0 + 248#64) .full (leBytes64 (a.extractLsb' 64 64)) ∗
           ptsTo (ab 0 + 224#64) .full (leBytes64 (b.extractLsb' 0 64)) ∗
           ptsTo (ab 0 + 232#64) .full (leBytes64 (b.extractLsb' 64 64)) ∗
           ⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 224)) := by
      ipm enter; ipm frame!
    refine Entails.trans hperm (Entails.trans (AtomSep.sepConj_mono (Entails.refl _) ?_) (AtomSep.bupd_frame_l _ _))
    dsimp only [divAlloca]
    prog_reclaim
  split
  · rename_i hlt
    rw [hSignEq]
    exact div_wpBlk_bupd_intro onExit pl ab a b (by decide) hReclaim
      (div_B11_ok onExit pl ab a b (a.extractLsb' 64 64) (a.extractLsb' 0 64)
        (b.extractLsb' 64 64) (b.extractLsb' 0 64) ha_eq hb_eq)
  · rename_i hge
    have heA_norm : 1 ≤ (f128Exp a).toNat ∧ (f128Exp a).toNat ≤ 32766 := by
      rw [ha_eq]; exact f128_exp_normal_of_not_ult hge
    rw [hSignEq]
    exact div_wpBlk_bupd_intro onExit pl ab a b (by decide) hReclaim
      (div_B1_ok onExit pl ab a b (a.extractLsb' 64 64) (a.extractLsb' 0 64)
        (b.extractLsb' 64 64) (b.extractLsb' 0 64) ha_eq hb_eq heA_norm)

private theorem div_wpProgCall (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (args : List ProofLib.V4.Val) :
    ((CodeAtomLoaded divtf3CanonAtom pl ∗ RODataAtomLoaded cst16QnanCanonAtom pl) ∗ divV4Spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased divMidProg (divEnvCtx pl) { tlsBase := 0#64 }
        (fun o _ => onExit o) 1 0 args (divV4Spec.post args) := by
  have hFalse : ∀ {P Q : SepProp}, (P ∗ ⌜False⌝) ⊢ Q := fun {P Q} =>
    ProofLib.Core.V5.entails_unpack_pure_right (L := AtomSep.IPM.instIpmLogicAtomSep) False.elim
  cases args with
  | nil => exact hFalse
  | cons x rest =>
    cases x with
    | v128 a =>
      cases rest with
      | nil => exact hFalse
      | cons y rest2 =>
        cases y with
        | v128 b =>
          cases rest2 with
          | nil =>
            dsimp only [divV4Spec, divMidProg]
            prog_inline
            intro ab _
            have hPre : (((CodeAtomLoaded divtf3CanonAtom pl ∗ RODataAtomLoaded cst16QnanCanonAtom pl) ∗ emp) ∗
                allocaRes divtf3_l2.allocas ab) ⊢
                (divQnanPtsTo pl ∗ divAlloca ab) := by
              have hq := rodata_qnan_ptsTo pl
              dsimp only [divQnanPtsTo, divAlloca]
              have h1 : (((CodeAtomLoaded divtf3CanonAtom pl ∗ RODataAtomLoaded cst16QnanCanonAtom pl) ∗ emp) ∗
                  allocaRes divtf3_l2.allocas ab) ⊢
                  (RODataAtomLoaded cst16QnanCanonAtom pl ∗ allocaRes divtf3_l2.allocas ab) := by
                ipm enter; ipm frame!
              exact Entails.trans h1 (AtomSep.sepConj_mono hq (Entails.refl _))
            exact Entails.trans hPre (div_B0_ok onExit pl ab a b)
          | cons _ _ => exact hFalse
        | _ => exact hFalse
    | _ => exact hFalse

private theorem divtf3_canon_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr divtf3CanonId)
      (CodeAtomLoaded divtf3CanonAtom pl ∗ RODataAtomLoaded cst16QnanCanonAtom pl) divtf3Spec := by
  have hNoCall : divtf3CanonAtom.relocs.all (fun r => decide (r.kind ≠ .call26 ∧ r.kind ≠ .jump26)) = true := by
    decide
  have hStackEq : divtf3_hints.frameSize + divtf3_hints.maxCalleeStack = 320 := by decide
  have hSig : callConvToCallSig? divtf3_cc 320 .sysv =
      some { argLocs := [.v 0, .v 1], retLocs := [.v 0], stackNeed := 320, flavor := .sysv } := rfl
  have hLookup : (divEnvCtx pl).callConvs.lookup 0 = some divtf3_cc := by
    dsimp only [divEnvCtx]; decide
  have hDataRefs : divtf3_hints.dataRefs =
      [{ sym := 0, target := .atom cst16QnanCanonId 0, addend := 0, symAddend := 0 }] := by decide
  have hAbi := abiCallOk_of_singleMidFn_noTpidr_ctx
    (onExit := onExit)
    (ctx := CodeAtomLoaded divtf3CanonAtom pl ∗ RODataAtomLoaded cst16QnanCanonAtom pl)
    (flavor := .sysv)
    (ext := divEnvCtx pl)
    (stackOf := fun _ => 320)
    (sym := 1)
    (ccId := 0)
    (cc := divtf3_cc)
    (fn := divtf3_l2)
    (spec := divV4Spec)
    (hExt := fun _ _ _ _ _ h => False.elim h)
    (hLookup := hLookup)
    (hSig := hSig)
    (hLower := fun envCtx hSym _ _ _ => by
      have hCode : (CodeAtomLoaded divtf3CanonAtom pl ∗ RODataAtomLoaded cst16QnanCanonAtom pl) ⊢
          CodeAtomLoaded divtf3CanonAtom pl := by ipm enter; ipm frame!
      have hVen : (CodeAtomLoaded divtf3CanonAtom pl ∗ RODataAtomLoaded cst16QnanCanonAtom pl) ⊢
          AtomSep.ABI.V2.AtomVeneersLoaded divtf3CanonAtom pl :=
        Entails.trans (by ipm enter; ipm frame!) (AtomSep.ABI.V2.atomVeneersLoaded_of_noCallRelocs hNoCall)
      have hData : ∀ desc : ProofLib.Arm64.V4.Arm64DataRefDesc, desc ∈ divtf3_hints.dataRefs →
          envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.resolveTarget desc.target desc.addend := by
        intro desc hmem
        rw [hDataRefs, List.mem_singleton] at hmem
        subst hmem
        rw [hSym]
        simp [divEnvCtx, LinkPlacement.resolveTarget]
      have hS := divtf3_lowerSound onExit pl
        (CodeAtomLoaded divtf3CanonAtom pl ∗ RODataAtomLoaded cst16QnanCanonAtom pl)
        envCtx hCode hVen hData
      rw [hStackEq] at hS
      exact hS)
    (hWp := div_wpProgCall onExit pl)
  have hEntry : (divEnvCtx pl).symAddr 1 = pl.atomAddr divtf3CanonId := rfl
  rw [hEntry] at hAbi
  refine AbiCallOk.conseq (by decide) ?_ ?_ hAbi
  · intro rb
    dsimp only [divtf3Spec, V4CallSpec.toAbiSpec, divV4Spec, divtf3_cc, readCallConvArgs]
    exact Entails.refl _
  · intro rb rb'
    dsimp only [divtf3Spec, V4CallSpec.toAbiSpec, divV4Spec, divtf3_cc, readCallConvArgs, readCallConvRets]
    exact Entails.refl _

private theorem divtf3_noUnderflow_of_divtf3 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    (hok : AbiCallOk onExit entry ctx divtf3Spec) :
    AbiCallOk onExit entry ctx divtf3NoUnderflowSpec := by
  rw [AbiCallOk.def_iff] at hok ⊢
  intro rb cap hsp hcap
  have h1 := hok rb cap hsp hcap
  dsimp only [divtf3Spec, divtf3NoUnderflowSpec] at h1 ⊢
  have h2 := Reaches.frame ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1⌝ h1
  have hPre : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1⌝) ⊢
      ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ emp) ∗ ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1⌝) := by
    rw [AtomSep.sepConj_emp]; sep_perm
  refine Reaches.mono_pre hPre (Reaches.mono_post (fun pc' => ?_) h2)
  have hPost : ∀ (rb' : MachineRegs),
      ((⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1 → F128ResultEq (f128Div rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝) ∗
        ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1⌝) ⊢
      (⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        ⌜F128ResultEq (f128Div rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝) := by
    intro rb'
    refine ProofLib.Core.V5.entails_unpack_pure_right (L := AtomSep.IPM.instIpmLogicAtomSep) fun hNoUdf => ?_
    have hSwap : (⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1 → F128ResultEq (f128Div rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝) ⊢
        ((⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap) ∗
        ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1 → F128ResultEq (f128Div rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝) := by
      sep_perm
    refine Entails.trans hSwap
      (ProofLib.Core.V5.entails_unpack_pure_right (L := AtomSep.IPM.instIpmLogicAtomSep) fun hImp => ?_)
    have hEq := hImp hNoUdf
    ipm enter; ipm frame!
  have hPerm : ((⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1 → F128ResultEq (f128Div rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝) ∗
        ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1⌝) ⊢
      (⌜pc' = rb.x30⌝ ∗
        ((∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1 → F128ResultEq (f128Div rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝) ∗
        ⌜F128DivNoUnderflow rb.simd.v0 rb.simd.v1⌝)) := by
    sep_perm
  refine Entails.trans hPerm (AtomSep.sepConj_mono (Entails.refl _) ?_)
  refine ProofLib.Core.V5.entails_unpack_exists_left (L := AtomSep.IPM.instIpmLogicAtomSep) fun rb' => ?_
  exact Entails.trans (hPost rb') (AtomSep.sepExists_intro
    (fun rb' => ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
      ⌜F128ResultEq (f128Div rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝) rb')

section
public section

/-- Whole-atom ABI soundness for any `CodeAtom` and `.rodata` QNaN `ObjDataAtom` matching the
    canonical Zig 0.17.1 `__divtf3` templates under `divtf3IdMap`. -/
theorem divtf3_codeAtom_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (codeAtom : CodeAtom) (qnanAtom : ObjDataAtom) (pl : LinkPlacement)
    (hMatchCode : matchesCodeAtomTemplate (divtf3IdMap codeAtom.id qnanAtom.id)
      divtf3CanonAtom codeAtom = true)
    (hMatchQnan : matchesRODataAtomTemplate (divtf3IdMap codeAtom.id qnanAtom.id)
      cst16QnanCanonAtom qnanAtom = true) :
    AbiCallOk onExit (pl.atomAddr codeAtom.id)
      (CodeAtomLoaded codeAtom pl ∗ RODataAtomLoaded qnanAtom pl) divtf3Spec := by
  let idMap := divtf3IdMap codeAtom.id qnanAtom.id
  let pl' := remapAtomPlacement idMap pl
  have hCanon := divtf3_canon_ok onExit pl'
  have hAddr : pl'.atomAddr divtf3CanonId = pl.atomAddr codeAtom.id := by
    simp [pl', remapAtomPlacement, idMap, divtf3IdMap]
  rw [hAddr] at hCanon
  have hCode : CodeAtomLoaded codeAtom pl ⊢ CodeAtomLoaded divtf3CanonAtom pl' :=
    codeAtomLoaded_of_matchesCodeAtomTemplate hMatchCode
  have hQnan : RODataAtomLoaded qnanAtom pl ⊢ RODataAtomLoaded cst16QnanCanonAtom pl' :=
    roDataAtomLoaded_of_matchesRODataAtomTemplate hMatchQnan
  exact AbiCallOk.mono_ctx (AtomSep.sepConj_mono hCode hQnan) hCanon

/-- Symbol-addressed ABI soundness for `__divtf3` under any persistent context `ctx`. -/
theorem divtf3_codeAtom_sym_ok {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {codeAtom : CodeAtom} {qnanAtom : ObjDataAtom}
    (hsym : pl.symAddr "__divtf3" = pl.atomAddr codeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded codeAtom pl)
    (hqnan : ctx ⊢ RODataAtomLoaded qnanAtom pl)
    (hMatchCode : matchesCodeAtomTemplate (divtf3IdMap codeAtom.id qnanAtom.id)
      divtf3CanonAtom codeAtom = true)
    (hMatchQnan : matchesRODataAtomTemplate (divtf3IdMap codeAtom.id qnanAtom.id)
      cst16QnanCanonAtom qnanAtom = true) :
    AbiCallOk onExit (pl.symAddr "__divtf3") ctx divtf3Spec := by
  rw [hsym]
  have hDup : ctx ⊢ (ctx ∗ ctx) := by rw [← AtomSep.pers_dup ctx]; exact Entails.refl _
  exact AbiCallOk.mono_ctx
    (Entails.trans hDup (AtomSep.sepConj_mono hcode hqnan))
    (divtf3_codeAtom_ok onExit codeAtom qnanAtom pl hMatchCode hMatchQnan)

/-- Convenience precondition-guarded whole-atom ABI soundness for `__divtf3` on
    `F128DivNoUnderflow` inputs. -/
theorem divtf3_noUnderflow_codeAtom_ok (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (codeAtom : CodeAtom) (qnanAtom : ObjDataAtom) (pl : LinkPlacement)
    (hMatchCode : matchesCodeAtomTemplate (divtf3IdMap codeAtom.id qnanAtom.id)
      divtf3CanonAtom codeAtom = true)
    (hMatchQnan : matchesRODataAtomTemplate (divtf3IdMap codeAtom.id qnanAtom.id)
      cst16QnanCanonAtom qnanAtom = true) :
    AbiCallOk onExit (pl.atomAddr codeAtom.id)
      (CodeAtomLoaded codeAtom pl ∗ RODataAtomLoaded qnanAtom pl) divtf3NoUnderflowSpec :=
  divtf3_noUnderflow_of_divtf3 (divtf3_codeAtom_ok onExit codeAtom qnanAtom pl hMatchCode hMatchQnan)

/-- Convenience precondition-guarded symbol-addressed ABI soundness for `__divtf3` on
    `F128DivNoUnderflow` inputs. -/
theorem divtf3_noUnderflow_codeAtom_sym_ok {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {codeAtom : CodeAtom} {qnanAtom : ObjDataAtom}
    (hsym : pl.symAddr "__divtf3" = pl.atomAddr codeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded codeAtom pl)
    (hqnan : ctx ⊢ RODataAtomLoaded qnanAtom pl)
    (hMatchCode : matchesCodeAtomTemplate (divtf3IdMap codeAtom.id qnanAtom.id)
      divtf3CanonAtom codeAtom = true)
    (hMatchQnan : matchesRODataAtomTemplate (divtf3IdMap codeAtom.id qnanAtom.id)
      cst16QnanCanonAtom qnanAtom = true) :
    AbiCallOk onExit (pl.symAddr "__divtf3") ctx divtf3NoUnderflowSpec :=
  divtf3_noUnderflow_of_divtf3
    (divtf3_codeAtom_sym_ok hsym hcode hqnan hMatchCode hMatchQnan)

end
end

end VerifiedLibraries.Musl.F128
