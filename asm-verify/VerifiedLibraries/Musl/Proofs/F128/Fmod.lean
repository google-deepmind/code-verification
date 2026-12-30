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
import VerifiedLibraries.Musl.Generated.F128Fmodf128ImplV4
import VerifiedLibraries.Musl.Generated.F128Fmodf128V4

/-!
# Verified IEEE-754 `binary128` Remainder (`VerifiedLibraries.Musl.Proofs.F128.Fmod`)

ProofLib V5 (`MidProg`) machine-code verification of Zig 0.17.1 `compiler_rt`
`compiler_rt.fmod.fmod_f128` (`166` AArch64 instructions, `3` `.rodata` 16-byte constants) and
its wrapper `fmodf128` (`4` instructions, tail-calling `fmod_f128`), parameterized over
caller-provided `AbiCallOk` contracts for `__eqtf2`, `__letf2`, `__unordtf2`, `__multf3`, and
`__divtf3`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.F128

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure

public section

/-- Bundle of the 3 `.rodata` 16-byte constants referenced by `compiler_rt.fmod.fmod_f128`. -/
structure F128FmodRodataBundle where
  cst16Zero : ObjDataAtom
  cst16Pow2_120 : ObjDataAtom
  cst16Pow2_neg120 : ObjDataAtom

/-- Canonical `.rodata` bundle for `fmod_f128`. -/
@[expose] def F128FmodRodataBundle.canon : F128FmodRodataBundle where
  cst16Zero := cst16ZeroCanonAtom
  cst16Pow2_120 := cst16Pow2_120CanonAtom
  cst16Pow2_neg120 := cst16Pow2_neg120CanonAtom

/-- Map canonical `fmod_f128` code and `.rodata` `AtomId`s onto caller atoms. -/
@[expose] def F128FmodRodataBundle.idMap (b : F128FmodRodataBundle) (implId : AtomId)
    (id : AtomId) : AtomId :=
  if id == fmodf128ImplCanonId then implId
  else if id == cst16ZeroCanonId then b.cst16Zero.id
  else if id == cst16Pow2_120CanonId then b.cst16Pow2_120.id
  else if id == cst16Pow2_neg120CanonId then b.cst16Pow2_neg120.id
  else id

/-- Map canonical `fmodf128` wrapper + `fmod_f128` impl + `.rodata` `AtomId`s onto caller atoms. -/
@[expose] def F128FmodRodataBundle.idMapPair (b : F128FmodRodataBundle)
    (wrapId implId : AtomId) (id : AtomId) : AtomId :=
  if id == fmodf128CanonId then wrapId
  else b.idMap implId id

/-- Decidable check that all 3 `.rodata` atoms match the canonical `fmod_f128` constants. -/
@[expose] def F128FmodRodataBundle.matchesRodata (b : F128FmodRodataBundle)
    (idMap : AtomId → AtomId) : Bool :=
  matchesRODataAtomTemplate idMap cst16ZeroCanonAtom b.cst16Zero &&
  matchesRODataAtomTemplate idMap cst16Pow2_120CanonAtom b.cst16Pow2_120 &&
  matchesRODataAtomTemplate idMap cst16Pow2_neg120CanonAtom b.cst16Pow2_neg120

/-- Decidable check that `implAtom` and `b` match canonical `fmod_f128` + `.rodata`. -/
@[expose] def F128FmodRodataBundle.matchesFmodf128Impl (b : F128FmodRodataBundle)
    (implAtom : CodeAtom) : Bool :=
  let idMap := b.idMap implAtom.id
  matchesCodeAtomTemplate idMap fmodf128ImplCanonAtom implAtom &&
  b.matchesRodata idMap

/-- Decidable check that `wrapAtom` matches canonical `fmodf128` tail-calling `implId`. -/
@[expose] def matchesFmodf128Wrapper (wrapAtom : CodeAtom) (implId : AtomId) : Bool :=
  let idMap : AtomId → AtomId := fun id =>
    if id == fmodf128CanonId then wrapAtom.id
    else if id == fmodf128ImplCanonId then implId
    else id
  matchesCodeAtomTemplate idMap fmodf128CanonAtom wrapAtom

/-- Decidable check that `wrapAtom`, `implAtom`, and `b` match the full `fmodf128` bundle. -/
@[expose] def F128FmodRodataBundle.matchesFmodf128Bundle (b : F128FmodRodataBundle)
    (wrapAtom implAtom : CodeAtom) : Bool :=
  matchesFmodf128Wrapper wrapAtom implAtom.id &&
  b.matchesFmodf128Impl implAtom

/-- Loaded `.rodata` separation-logic predicate for `fmod_f128`'s three 16-byte constants. -/
@[expose] def F128FmodRodataBundle.loaded (b : F128FmodRodataBundle) (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded b.cst16Zero pl ∗
  RODataAtomLoaded b.cst16Pow2_120 pl ∗
  RODataAtomLoaded b.cst16Pow2_neg120 pl

instance instSepPersistentF128FmodRodataBundleLoaded (b : F128FmodRodataBundle)
    (pl : LinkPlacement) : SepPersistent (b.loaded pl) := by
  unfold F128FmodRodataBundle.loaded
  infer_instance

/-- Callee contract for `__eqtf2` / `__letf2` (`w0 = f128CmpLe v0 v1`). -/
@[expose] def fmodCmpLeSpec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜BitVec.truncate 32 rb'.x0 = f128CmpLe rb.simd.v0 rb.simd.v1⌝

/-- Callee contract for `__unordtf2` (`x0 = f128Unord v0 v1`). -/
@[expose] def fmodUnordSpec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = f128Unord rb.simd.v0 rb.simd.v1⌝

/-- Domain on which `fmod_f128` invokes `__multf3`: either one operand has zero low 64 bits
    (power-of-two scaling by `2^120` / `2^-120` or `0.0`) or at least one operand is special
    (`NaN`, `±∞`, or `±0`). -/
@[expose] def FmodMulDomain (a b : BitVec 128) : Prop :=
  a.extractLsb' 0 64 = 0#64 ∨ b.extractLsb' 0 64 = 0#64 ∨
  f128IsNaN a = true ∨ f128IsNaN b = true ∨
  f128IsInf a = true ∨ f128IsInf b = true ∨
  f128IsZero a = true ∨ f128IsZero b = true

/-- Domain on which `fmod_f128` invokes `__divtf3`: at least one operand is special
    (`NaN`, `±∞`, or `±0`), arising from `(x * y) / (x * y)` on the NaN edge path. -/
@[expose] def FmodDivDomain (a b : BitVec 128) : Prop :=
  f128IsNaN a = true ∨ f128IsNaN b = true ∨
  f128IsInf a = true ∨ f128IsInf b = true ∨
  f128IsZero a = true ∨ f128IsZero b = true

/-- Callee contract for `__multf3` (`FmodMulDomain v0 v1 → F128ResultEq (f128Mul v0 v1) v0'`). -/
@[expose] def fmodMulSpec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' :=
    ⌜FmodMulDomain rb.simd.v0 rb.simd.v1 → F128ResultEq (f128Mul rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-- Callee contract for `__divtf3` (`FmodDivDomain v0 v1 → F128ResultEq (f128Div v0 v1) v0'`). -/
@[expose] def fmodDivSpec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' :=
    ⌜FmodDivDomain rb.simd.v0 rb.simd.v1 → F128ResultEq (f128Div rb.simd.v0 rb.simd.v1) rb'.simd.v0⌝

/-- Total stack requirement for `fmod_f128` given its 5 callee stack bounds. -/
@[expose] def fmodf128ImplStackNeed (eqStack leStack unordStack mulStack divStack : Nat) : Nat :=
  288 + Nat.max eqStack (Nat.max leStack (Nat.max unordStack (Nat.max mulStack divStack)))

/-- Total stack requirement for the 4-instruction `fmodf128` wrapper. -/
@[expose] def fmodf128StackNeed (implStack : Nat) : Nat :=
  16 + implStack

/-- IEEE-754 `binary128` remainder contract (`F128FmodRel v0 v1 v0'`). -/
@[expose] def fmodf128Spec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜F128FmodRel rb.simd.v0 rb.simd.v1 rb'.simd.v0⌝

#derive_abi_frames fmodf128Spec

end

section PureMath

private def f128Pow2_120 : BitVec 128 := 0x4077000000000000#64 ++ 0#64
private def f128Pow2_neg120 : BitVec 128 := 0x3f87000000000000#64 ++ 0#64

private theorem f128Exp_eq_unpackRaw (x : BitVec 128) :
    (fpFormat128.unpackRaw x.toNat).2.1 = (f128Exp x).toNat := by
  unfold AsmCore.FpFormat.unpackRaw f128Exp fpFormat128
  dsimp only
  have h1 : (1 <<< 15) - 1 = 2 ^ 15 - 1 := by decide
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]
  simp [BitVec.extractLsb'_toNat]

private theorem f128Mant_eq_unpackRaw (x : BitVec 128) :
    (fpFormat128.unpackRaw x.toNat).2.2 = (f128Mant x).toNat := by
  unfold AsmCore.FpFormat.unpackRaw f128Mant fpFormat128
  dsimp only
  have h1 : (1 <<< 112) - 1 = 2 ^ 112 - 1 := by decide
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]
  simp [BitVec.extractLsb'_toNat]

private theorem f128Sign_eq_unpackRaw (x : BitVec 128) :
    (fpFormat128.unpackRaw x.toNat).1 = f128Sign x := by
  unfold AsmCore.FpFormat.unpackRaw f128Sign fpFormat128
  dsimp only
  have hlt : x.toNat < 2 ^ 128 := x.isLt
  have hsh : x.toNat >>> (15 + 112) = x.toNat / 2 ^ 127 := by
    rw [Nat.shiftRight_eq_div_pow]
  rw [hsh]
  have hq : x.toNat / 2 ^ 127 = 0 ∨ x.toNat / 2 ^ 127 = 1 := by omega
  rcases hq with h0 | h1
  · have hlt2 : x.toNat < 2 ^ 127 := by omega
    simp [h0, Nat.not_le.mpr hlt2]
  · have hge2 : x.toNat ≥ 2 ^ 127 := by omega
    simp [h1, hge2]

private theorem unpackFp128_eq (x : BitVec 128) :
    fpFormat128.unpackFp x =
      if (f128Exp x).toNat == 32767 then
        if (f128Mant x).toNat == 0 then .inf (f128Sign x)
        else .nan (((f128Mant x).toNat >>> 111 &&& 1) == 0)
      else if (f128Exp x).toNat == 0 && (f128Mant x).toNat == 0 then
        .zero (f128Sign x)
      else
        if (f128Exp x).toNat == 0 then
          .finite (f128Sign x) (f128Mant x).toNat (-16494)
        else
          .finite (f128Sign x) (2 ^ 112 + (f128Mant x).toNat)
            (Int.ofNat (f128Exp x).toNat - 16495) := by
  have hE := f128Exp_eq_unpackRaw x
  have hM := f128Mant_eq_unpackRaw x
  have hS := f128Sign_eq_unpackRaw x
  have hRaw : fpFormat128.unpackRaw (BitVec.toNat (w := fpFormat128.width) x) =
      (f128Sign x, (f128Exp x).toNat, (f128Mant x).toNat) :=
    Prod.ext hS (Prod.ext hE hM)
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackFinite AsmCore.FpFormat.maxExp
    AsmCore.FpFormat.bias AsmCore.FpFormat.minExp2
  dsimp only
  rw [hRaw]
  dsimp only [fpFormat128]
  have hMax : 1 <<< 15 - 1 = 32767 := by decide
  have hMin : (1 : Int) - ({ expBits := 15, fracBits := 112 } : AsmCore.FpFormat).bias - Int.ofNat 112 = -16494 := by
    decide
  have hBias : (Int.ofNat ((1 <<< (15 - 1)) - 1) : Int) = 16383 := by decide
  have hOr : (1 <<< 112) ||| (f128Mant x).toNat = 2 ^ 112 + (f128Mant x).toNat := by
    have h1 : 1 <<< 112 = 2 ^ 112 := by decide
    rw [h1]
    have hm : (f128Mant x).toNat < 2 ^ 112 := (f128Mant x).isLt
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hi : i < 112
    · have hne : 112 ≠ i := by omega
      have hdiv : (2 ^ 112 + (f128Mant x).toNat) / 2 ^ i =
          2 ^ (112 - i) + (f128Mant x).toNat / 2 ^ i := by
        have hpow : 2 ^ 112 = 2 ^ i * 2 ^ (112 - i) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, Nat.mul_add_div (Nat.two_pow_pos i)]
      have hpow2 : 2 ^ (112 - i) % 2 = 0 := by
        have hpos : 112 - i ≥ 1 := by omega
        have : 2 ^ (112 - i) = 2 * 2 ^ (112 - i - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        omega
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
      simp only [hne, decide_false, Bool.false_or, Nat.and_comm 1, Nat.and_one_is_mod]
      have : (2 ^ (112 - i) + (f128Mant x).toNat / 2 ^ i) % 2 = ((f128Mant x).toNat / 2 ^ i) % 2 := by
        omega
      rw [this]
    · by_cases heq : i = 112
      · subst heq
        have hdiv : (2 ^ 112 + (f128Mant x).toNat) / 2 ^ 112 = 1 := by omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      · have hgt : 112 < i := by omega
        have hlt1 : (f128Mant x).toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega))
        have hlt2 : 2 ^ 112 + (f128Mant x).toNat < 2 ^ i := by
          have : 2 ^ 113 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          have : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by omega
          omega
        have hne : 112 ≠ i := by omega
        simp [hne, Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
  have hSub : Int.ofNat (f128Exp x).toNat - Int.ofNat (1 <<< (15 - 1) - 1) - Int.ofNat 112 =
      Int.ofNat (f128Exp x).toNat - 16495 := by
    rw [hBias]; simp only [Int.ofNat_eq_natCast]; omega
  by_cases hE1 : (f128Exp x).toNat = 32767
  · have hB1 : ((f128Exp x).toNat == 1 <<< 15 - 1) = true := by rw [hE1]; decide
    have hB1' : ((f128Exp x).toNat == 32767) = true := by rw [hE1]; decide
    simp only [hB1, hB1', ↓reduceIte]
  · have hB1 : ((f128Exp x).toNat == 1 <<< 15 - 1) = false :=
      beq_false_of_ne (by rw [hMax]; exact hE1)
    have hB1' : ((f128Exp x).toNat == 32767) = false := beq_false_of_ne hE1
    simp only [hB1, hB1', Bool.false_eq_true, ↓reduceIte]
    by_cases hE0 : (f128Exp x).toNat = 0
    · have hB0 : ((f128Exp x).toNat == 0) = true := by rw [hE0]; decide
      simp only [hB0, Bool.true_and, ↓reduceIte]
      cases ((f128Mant x).toNat == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, hMin]
      · simp only [↓reduceIte]
    · have hB0 : ((f128Exp x).toNat == 0) = false := beq_false_of_ne hE0
      simp only [hB0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOr, hSub]

private theorem unpackFp128_zero {x : BitVec 128}
    (hE : (f128Exp x).toNat = 0) (hM : (f128Mant x).toNat = 0) :
    fpFormat128.unpackFp x = .zero (f128Sign x) := by
  rw [unpackFp128_eq, hE, hM]; rfl

private theorem unpackFp128_subnormal {x : BitVec 128}
    (hE : (f128Exp x).toNat = 0) (hM : (f128Mant x).toNat ≠ 0) :
    fpFormat128.unpackFp x = .finite (f128Sign x) (f128Mant x).toNat (-16494) := by
  rw [unpackFp128_eq, hE]
  have hMb : ((f128Mant x).toNat == 0) = false := beq_false_of_ne hM
  simp only [show (0 == 32767) = false from rfl, beq_self_eq_true, hMb,
    Bool.true_and, Bool.false_eq_true, ↓reduceIte]

private theorem unpackFp128_normal {x : BitVec 128}
    (hE0 : (f128Exp x).toNat ≠ 0) (hE1 : (f128Exp x).toNat ≠ 32767) :
    fpFormat128.unpackFp x =
      .finite (f128Sign x) (2 ^ 112 + (f128Mant x).toNat) (Int.ofNat (f128Exp x).toNat - 16495) := by
  rw [unpackFp128_eq]
  have hB1 : ((f128Exp x).toNat == 32767) = false := beq_false_of_ne hE1
  have hB0 : ((f128Exp x).toNat == 0) = false := beq_false_of_ne hE0
  simp only [hB1, hB0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem unpackFp128_inf {x : BitVec 128}
    (hE : (f128Exp x).toNat = 32767) (hM : (f128Mant x).toNat = 0) :
    fpFormat128.unpackFp x = .inf (f128Sign x) := by
  rw [unpackFp128_eq, hE, hM]; rfl

private theorem f128IsZero_iff_exp_mant (x : BitVec 128) :
    f128IsZero x = true ↔ (f128Exp x).toNat = 0 ∧ (f128Mant x).toNat = 0 := by
  unfold f128IsZero f128Abs f128Exp f128Mant
  simp only [beq_iff_eq]
  have hMask : (0x7fffffffffffffffffffffffffffffff#128).toNat = 2 ^ 127 - 1 := by decide
  constructor
  · intro h
    have h0 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat] at h0
    have hdiv : x.toNat % 2 ^ 127 = 0 := by omega
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have h1 : x.toNat = 0 ∨ x.toNat = 2 ^ 127 := by
      have hlt : x.toNat < 2 ^ 128 := x.isLt
      omega
    rcases h1 with hx | hx <;> rw [hx] <;> decide
  · rintro ⟨hE, hM⟩
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at hE hM
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    have hlt : x.toNat < 2 ^ 128 := x.isLt
    omega

private theorem f128IsNaN_iff_exp_mant (x : BitVec 128) :
    f128IsNaN x = true ↔ (f128Exp x).toNat = 32767 ∧ (f128Mant x).toNat ≠ 0 := by
  unfold f128IsNaN
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  have hE : (0x7fff#15).toNat = 32767 := by decide
  have hM : (0#112).toNat = 0 := by decide
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, hE], fun hc => h2 (BitVec.eq_of_toNat_eq (by rw [hc, hM]))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨BitVec.eq_of_toNat_eq (by rw [h1, hE]), fun hc => h2 (by rw [hc, hM])⟩

private theorem f128IsInf_iff_exp_mant (x : BitVec 128) :
    f128IsInf x = true ↔ (f128Exp x).toNat = 32767 ∧ (f128Mant x).toNat = 0 := by
  unfold f128IsInf
  simp only [Bool.and_eq_true, beq_iff_eq]
  have hE : (0x7fff#15).toNat = 32767 := by decide
  have hM : (0#112).toNat = 0 := by decide
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, hE], by rw [h2, hM]⟩
  · rintro ⟨h1, h2⟩; exact ⟨BitVec.eq_of_toNat_eq (by rw [h1, hE]), BitVec.eq_of_toNat_eq (by rw [h2, hM])⟩

private theorem nat_log2_mul_two_pow (sig : Nat) (hSig : 0 < sig) (k : Nat) :
    Nat.log2 (sig * 2 ^ k) = Nat.log2 sig + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    have hPos' : 0 < sig * 2 ^ k := Nat.mul_pos hSig (Nat.two_pow_pos k)
    have hGe2 : 2 ≤ sig * 2 ^ k * 2 := by omega
    rw [Nat.log2_def]
    simp only [hGe2, ↓reduceIte]
    have hDiv : sig * 2 ^ k * 2 / 2 = sig * 2 ^ k := by omega
    rw [hDiv, ih]
    omega

/-- Key dyadic invariance lemma: multiplying `sig` by `2^k` and subtracting `k` from `exp2`
    preserves `fpRoundDyadicRN` when `stickyIn = false` and `sig > 0`. -/
private theorem fpRoundDyadicRN_scale_pow2 (fmt : AsmCore.FpFormat) (sign : Bool)
    (sig : Nat) (hSig : 0 < sig) (exp2 : Int) (k : Nat) :
    fpRoundDyadicRN fmt sign (sig * 2 ^ k) (exp2 - Int.ofNat k) false =
      fpRoundDyadicRN fmt sign sig exp2 false := by
  have hPos : 0 < sig * 2 ^ k := Nat.mul_pos hSig (Nat.two_pow_pos k)
  have hNe0 : (sig == 0) = false := beq_false_of_ne (by omega)
  have hNe0' : (sig * 2 ^ k == 0) = false := beq_false_of_ne (by omega)
  have hLog := nat_log2_mul_two_pow sig hSig k
  unfold fpRoundDyadicRN
  simp only [hNe0, hNe0', Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hLog]
  have hExpNorm : exp2 - Int.ofNat k + Int.ofNat (Nat.log2 sig + k + 1) - Int.ofNat (fmt.fracBits + 1) =
      exp2 + Int.ofNat (Nat.log2 sig + 1) - Int.ofNat (fmt.fracBits + 1) := by
    simp only [Int.ofNat_eq_natCast]; omega
  rw [hExpNorm]
  generalize hUlp :
    (if decide (exp2 + Int.ofNat (Nat.log2 sig + 1) - Int.ofNat (fmt.fracBits + 1) < fmt.minExp2) = true then
      fmt.minExp2
    else
      exp2 + Int.ofNat (Nat.log2 sig + 1) - Int.ofNat (fmt.fracBits + 1)) = ulpExp2
  have hTuple :
      (if exp2 - Int.ofNat k - ulpExp2 ≥ 0 then
        ((sig * 2 ^ k) <<< (exp2 - Int.ofNat k - ulpExp2).toNat, false, false)
      else
        fpRshiftWithRoundSticky (Nat.log2 sig + k + 1 + 1) (sig * 2 ^ k)
          (-(exp2 - Int.ofNat k - ulpExp2)).toNat false) =
      (if exp2 - ulpExp2 ≥ 0 then
        (sig <<< (exp2 - ulpExp2).toNat, false, false)
      else
        fpRshiftWithRoundSticky (Nat.log2 sig + 1 + 1) sig (-(exp2 - ulpExp2)).toNat false) := by
    by_cases h1 : exp2 - Int.ofNat k - ulpExp2 ≥ 0
    · have h2 : exp2 - ulpExp2 ≥ 0 := by simp only [Int.ofNat_eq_natCast] at h1 ⊢; omega
      simp only [h1, h2, ↓reduceIte]
      congr 1
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]
      congr 2
      simp only [Int.ofNat_eq_natCast] at h1 h2 ⊢; omega
    · by_cases h2 : exp2 - ulpExp2 ≥ 0
      · simp only [h1, h2, ↓reduceIte]
        unfold fpRshiftWithRoundSticky
        generalize hr : (-(exp2 - Int.ofNat k - ulpExp2)).toNat = r
        have hrPos : 1 ≤ r := by simp only [Int.ofNat_eq_natCast] at h1 h2 hr; omega
        have hrLeK : r ≤ k := by simp only [Int.ofNat_eq_natCast] at h1 h2 hr; omega
        have hNotGt : ¬ (r > Nat.log2 sig + k + 1 + 1) := by omega
        simp only [hNotGt, ↓reduceIte, Bool.or_false]
        have hQ : (sig * 2 ^ k) >>> r = sig <<< (exp2 - ulpExp2).toNat := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
          have hSplit : 2 ^ k = 2 ^ (k - r) * 2 ^ r := by
            rw [← Nat.pow_add, Nat.sub_add_cancel hrLeK]
          rw [hSplit, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos r)]
          congr 2; simp only [Int.ofNat_eq_natCast] at h1 h2 hr ⊢; omega
        have hRBit : ((sig * 2 ^ k) >>> (r - 1)) &&& 1 = 0 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
          have hSplit : 2 ^ k = 2 * 2 ^ (k - r) * 2 ^ (r - 1) := by
            rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm 2, ← Nat.pow_succ]
            congr 1; omega
          rw [hSplit, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos (r - 1))]
          have : sig * (2 * 2 ^ (k - r)) = 2 * (sig * 2 ^ (k - r)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm sig 2, Nat.mul_assoc]
          rw [this, Nat.mul_mod_right]
        have hSBit : (sig * 2 ^ k) &&& ((1 <<< (r - 1)) - 1) = 0 := by
          have h1s : 1 <<< (r - 1) = 2 ^ (r - 1) := by simp [Nat.shiftLeft_eq]
          rw [h1s, Nat.and_two_pow_sub_one_eq_mod]
          have hSplit : 2 ^ k = 2 ^ (k - (r - 1)) * 2 ^ (r - 1) := by
            rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          rw [hSplit, ← Nat.mul_assoc, Nat.mul_mod_left]
        simp [hQ, hRBit, hSBit]
      · simp only [h1, h2, ↓reduceIte]
        unfold fpRshiftWithRoundSticky
        generalize hr1 : (-(exp2 - Int.ofNat k - ulpExp2)).toNat = r1
        generalize hr2 : (-(exp2 - ulpExp2)).toNat = r2
        have hrEq : r1 = r2 + k := by simp only [Int.ofNat_eq_natCast] at h1 h2 hr1 hr2; omega
        have hr2Pos : 1 ≤ r2 := by omega
        have hGtIff : (r1 > Nat.log2 sig + k + 1 + 1) ↔ (r2 > Nat.log2 sig + 1 + 1) := by omega
        by_cases hgt : r2 > Nat.log2 sig + 1 + 1
        · have hgt1 : r1 > Nat.log2 sig + k + 1 + 1 := hGtIff.mpr hgt
          simp only [hgt, hgt1, ↓reduceIte, Bool.or_false]
          have hb1 : (sig * 2 ^ k != 0) = true := bne_iff_ne.mpr (by omega)
          have hb2 : (sig != 0) = true := bne_iff_ne.mpr (by omega)
          simp [hb1, hb2]
        · have hgt1 : ¬ (r1 > Nat.log2 sig + k + 1 + 1) := fun h => hgt (hGtIff.mp h)
          simp only [hgt, hgt1, ↓reduceIte, Bool.or_false]
          have hQ : (sig * 2 ^ k) >>> r1 = sig >>> r2 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hrEq, Nat.pow_add,
              Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k)]
          have hRBit : (sig * 2 ^ k) >>> (r1 - 1) = sig >>> (r2 - 1) := by
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            have hEq' : r1 - 1 = (r2 - 1) + k := by omega
            rw [hEq', Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k)]
          have hSBit : ((sig * 2 ^ k) &&& ((1 <<< (r1 - 1)) - 1) != 0) =
              (sig &&& ((1 <<< (r2 - 1)) - 1) != 0) := by
            have h1s : 1 <<< (r1 - 1) = 2 ^ (r1 - 1) := by simp [Nat.shiftLeft_eq]
            have h2s : 1 <<< (r2 - 1) = 2 ^ (r2 - 1) := by simp [Nat.shiftLeft_eq]
            rw [h1s, h2s, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
            have hEq' : r1 - 1 = (r2 - 1) + k := by omega
            rw [hEq', Nat.pow_add, Nat.mul_mod_mul_right]
            have hPos2 : 0 < 2 ^ k := Nat.two_pow_pos k
            cases hmod : (sig % 2 ^ (r2 - 1) == 0)
            · have hne : sig % 2 ^ (r2 - 1) ≠ 0 := beq_eq_false_iff_ne.mp hmod
              have hne' : sig % 2 ^ (r2 - 1) * 2 ^ k ≠ 0 := Nat.mul_ne_zero hne (by omega)
              rw [bne_iff_ne.mpr hne', bne_iff_ne.mpr hne]
            · have heq : sig % 2 ^ (r2 - 1) = 0 := beq_iff_eq.mp hmod
              rw [heq, Nat.zero_mul]
          rw [hQ, hRBit, hSBit]
  have hTup1 :
      (if exp2 - Int.ofNat k - ulpExp2 ≥ 0 then
        ((sig * 2 ^ k) <<< (exp2 - Int.ofNat k - ulpExp2).toNat, false, false)
      else
        fpRshiftWithRoundSticky (Nat.log2 sig + k + 1 + 1) (sig * 2 ^ k)
          (-(exp2 - Int.ofNat k - ulpExp2)).toNat false).1 =
      (if exp2 - ulpExp2 ≥ 0 then
        (sig <<< (exp2 - ulpExp2).toNat, false, false)
      else
        fpRshiftWithRoundSticky (Nat.log2 sig + 1 + 1) sig (-(exp2 - ulpExp2)).toNat false).1 :=
    congrArg Prod.fst hTuple
  have hTup21 :
      (if exp2 - Int.ofNat k - ulpExp2 ≥ 0 then
        ((sig * 2 ^ k) <<< (exp2 - Int.ofNat k - ulpExp2).toNat, false, false)
      else
        fpRshiftWithRoundSticky (Nat.log2 sig + k + 1 + 1) (sig * 2 ^ k)
          (-(exp2 - Int.ofNat k - ulpExp2)).toNat false).2.1 =
      (if exp2 - ulpExp2 ≥ 0 then
        (sig <<< (exp2 - ulpExp2).toNat, false, false)
      else
        fpRshiftWithRoundSticky (Nat.log2 sig + 1 + 1) sig (-(exp2 - ulpExp2)).toNat false).2.1 :=
    congrArg (fun p => p.2.1) hTuple
  have hTup22 :
      (if exp2 - Int.ofNat k - ulpExp2 ≥ 0 then
        ((sig * 2 ^ k) <<< (exp2 - Int.ofNat k - ulpExp2).toNat, false, false)
      else
        fpRshiftWithRoundSticky (Nat.log2 sig + k + 1 + 1) (sig * 2 ^ k)
          (-(exp2 - Int.ofNat k - ulpExp2)).toNat false).2.2 =
      (if exp2 - ulpExp2 ≥ 0 then
        (sig <<< (exp2 - ulpExp2).toNat, false, false)
      else
        fpRshiftWithRoundSticky (Nat.log2 sig + 1 + 1) sig (-(exp2 - ulpExp2)).toNat false).2.2 :=
    congrArg (fun p => p.2.2) hTuple
  rw [hTup1, hTup21, hTup22]

private theorem nat_log2_eq_112 {u : Nat} (hLo : 2 ^ 112 ≤ u) (hHi : u < 2 ^ 113) :
    Nat.log2 u = 112 := by
  have h1 : 112 ≤ Nat.log2 u := (Nat.le_log2 (by omega)).mpr hLo
  have h2 : Nat.log2 u < 113 := (Nat.log2_lt (by omega)).mpr hHi
  omega

private theorem fpFormat128_packNat_of_parts (x : BitVec 128) :
    BitVec.ofNat 128 (fpFormat128.packNat (f128Sign x) (f128Exp x).toNat (f128Mant x).toNat) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold AsmCore.FpFormat.packNat fpFormat128 f128Sign f128Exp f128Mant
  dsimp only
  have h15 : (1 : Nat) <<< 15 = 2 ^ 15 := by decide
  have h112 : (1 : Nat) <<< 112 = 2 ^ 112 := by decide
  have h127 : (1 : Nat) <<< (15 + 112) = 2 ^ 127 := by decide
  rw [h15, h112, h127]
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  have hlt : x.toNat < 2 ^ 128 := x.isLt
  by_cases h112i : i < 112
  · have hS0 : Nat.testBit (if decide (x.toNat ≥ 2 ^ 127) = true then 2 ^ 127 else 0) i = false := by
      split
      · rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
      · exact Nat.zero_testBit i
    have hE0 : ¬ (112 ≤ i) := by omega
    rw [hS0]
    simp only [hE0, decide_false, Bool.false_and, Bool.false_or, h112i, decide_true, Bool.true_and]
    have hm : (x.extractLsb' 0 112).toNat = x.toNat % 2 ^ 112 := by
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    rw [hm, Nat.testBit_mod_two_pow]
    simp only [h112i, decide_true, Bool.true_and, BitVec.getLsbD]
  · by_cases h127i : i < 127
    · have hS0 : Nat.testBit (if decide (x.toNat ≥ 2 ^ 127) = true then 2 ^ 127 else 0) i = false := by
        split
        · rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
        · exact Nat.zero_testBit i
      have h112' : 112 ≤ i := by omega
      have hsub : i - 112 < 15 := by omega
      have hNot112 : ¬ (i < 112) := h112i
      rw [hS0]
      simp only [h112', hsub, hNot112, decide_true, decide_false, Bool.true_and,
        Bool.false_and, Bool.false_or, Bool.or_false]
      have he : (x.extractLsb' 112 15).toNat = (x.toNat / 2 ^ 112) % 2 ^ 15 := by
        simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      rw [he, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      have hAdd : 112 + (i - 112) = i := by omega
      rw [Nat.add_comm (i - 112) 112, hAdd]
      simp only [hsub, decide_true, Bool.true_and, BitVec.getLsbD]
    · have hi127 : i = 127 := by omega
      subst hi127
      have hNotSub : ¬ (127 - 112 < 15) := by omega
      have hNot112 : ¬ (127 < 112) := by omega
      simp only [hNotSub, hNot112, decide_false, Bool.false_and, Bool.and_false, Bool.or_false]
      by_cases hs : x.toNat ≥ 2 ^ 127
      · have hbit : x.getLsbD 127 = true := by
          rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hq : x.toNat / 2 ^ 127 = 1 := by omega
          rw [hq]; decide
        simp only [hs, decide_true, ↓reduceIte, hbit, Nat.testBit_two_pow]
      · have hbit : x.getLsbD 127 = false := by
          rw [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow (by omega)
        simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, hbit]
        exact Nat.zero_testBit 127

private theorem fpRoundDyadicRN_exact_normal (sign : Bool) {u e : Nat}
    (hULo : 2 ^ 112 ≤ u) (hUHi : u < 2 ^ 113) (hELo : 1 ≤ e) (hEHi : e ≤ 32766) :
    fpRoundDyadicRN fpFormat128 sign u (Int.ofNat e - 16495) false =
      fpFormat128.packNat sign e (u - 2 ^ 112) := by
  have hNe0 : (u == 0) = false := beq_false_of_ne (by omega)
  have hLog : Nat.log2 u = 112 := nat_log2_eq_112 hULo hUHi
  unfold fpRoundDyadicRN
  simp only [hNe0, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hLog]
  have hMin : fpFormat128.minExp2 = -16494 := by decide
  have hMax : fpFormat128.maxExp2 = 16271 := by decide
  have hFrac : fpFormat128.fracBits = 112 := rfl
  have hNorm : Int.ofNat e - 16495 + Int.ofNat (112 + 1) - Int.ofNat (fpFormat128.fracBits + 1) =
      Int.ofNat e - 16495 := by
    rw [hFrac]; simp only [Int.ofNat_eq_natCast]; omega
  rw [hNorm, hMin]
  have hNotTiny : ¬ (Int.ofNat e - 16495 < -16494) := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hShift0 : Int.ofNat e - 16495 - (Int.ofNat e - 16495) = 0 := by omega
  have hShiftGe : (0 : Int) ≥ 0 := by omega
  have hNotGe : ¬ (u ≥ 1 <<< (fpFormat128.fracBits + 1)) := by
    have : 1 <<< (fpFormat128.fracBits + 1) = 2 ^ 113 := by decide
    omega
  have hNotGtMax : ¬ (Int.ofNat e - 16495 > fpFormat128.maxExp2) := by
    rw [hMax]; simp only [Int.ofNat_eq_natCast]; omega
  have hNotLt : ¬ (u < 2 ^ 112) := by omega
  have hBiased : (Int.ofNat e - 16495 - -16494 + 1).toNat = e := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hFracPow : 1 <<< fpFormat128.fracBits = 2 ^ 112 := by decide
  simp only [hNotTiny, decide_false, Bool.false_eq_true, ↓reduceIte, hShift0, hShiftGe,
    Int.toNat_zero, Nat.shiftLeft_zero, Bool.false_and, hNotGe, hNotGtMax, hBiased,
    hFracPow, hNotLt]

private theorem fpRoundDyadicRN_exact_subnormal (sign : Bool) {m : Nat}
    (hMLo : 1 ≤ m) (hMHi : m < 2 ^ 112) :
    fpRoundDyadicRN fpFormat128 sign m (-16494) false =
      fpFormat128.packNat sign 0 m := by
  have hNe0 : (m == 0) = false := beq_false_of_ne (by omega)
  have hLogLt : Nat.log2 m < 112 := (Nat.log2_lt (by omega)).mpr hMHi
  unfold fpRoundDyadicRN
  simp only [hNe0, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hMin : fpFormat128.minExp2 = -16494 := by decide
  have hMax : fpFormat128.maxExp2 = 16271 := by decide
  have hFrac : fpFormat128.fracBits = 112 := rfl
  have hTiny : (-16494 : Int) + Int.ofNat (Nat.log2 m + 1) - Int.ofNat (fpFormat128.fracBits + 1) <
      fpFormat128.minExp2 := by
    rw [hMin, hFrac]; simp only [Int.ofNat_eq_natCast]; omega
  have hNotGe : ¬ (m ≥ 1 <<< (fpFormat128.fracBits + 1)) := by
    have : 1 <<< (fpFormat128.fracBits + 1) = 2 ^ 113 := by decide
    omega
  have hNotGtMax : ¬ (fpFormat128.minExp2 > fpFormat128.maxExp2) := by
    rw [hMin, hMax]; omega
  have hLt : m < 1 <<< fpFormat128.fracBits := by
    have : 1 <<< fpFormat128.fracBits = 2 ^ 112 := by decide
    omega
  have hSub0 : (-16494 : Int) - fpFormat128.minExp2 = 0 := by rw [hMin]; omega
  simp only [hTiny, decide_true, ↓reduceIte, hSub0, Int.le_refl, Int.toNat_zero,
    Nat.shiftLeft_zero, Bool.false_and, Bool.false_eq_true, hNotGe, hNotGtMax, hLt]

private theorem f128IsNaN_or_quietBit (x : BitVec 128) (h : f128IsNaN x = true) :
    f128IsNaN (x ||| BitVec.ofNat 128 (1 <<< 111)) = true := by
  unfold f128IsNaN f128Exp f128Mant at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
  rcases h with ⟨hE, _⟩
  have hQ : (BitVec.ofNat 128 (1 <<< 111)).toNat = 2 ^ 111 := by decide
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [← hE]
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_or, hQ, Nat.shiftRight_eq_div_pow]
    apply Nat.eq_of_testBit_eq
    intro i
    have hne : 111 ≠ i + 112 := by omega
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_two_pow,
      hne, decide_false, Bool.or_false]
  · intro hc
    have hbit := congrArg (fun v : BitVec 112 => v.getLsbD 111) hc
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbit
    simp at hbit

private theorem f128IsNaN_of_unpack_nan {x : BitVec 128} {sig : Bool}
    (h : fpFormat128.unpackFp x = .nan sig) : f128IsNaN x = true := by
  rw [unpackFp128_eq] at h
  rw [f128IsNaN_iff_exp_mant]
  by_cases hE : (f128Exp x).toNat = 32767
  · by_cases hM : (f128Mant x).toNat = 0
    · simp [hE, hM] at h
    · exact ⟨hE, hM⟩
  · by_cases hZ : (f128Exp x).toNat = 0
    · by_cases hM : (f128Mant x).toNat = 0
      · simp [hZ, hM] at h
      · simp [hZ, hM] at h
    · simp [hE, hZ] at h

private theorem f128IsZero_of_packZero (s : Bool) :
    f128IsZero (BitVec.ofNat 128 (fpFormat128.packZero s)) = true := by
  cases s <;> decide

private theorem f128IsInf_of_packInf (s : Bool) :
    f128IsInf (BitVec.ofNat 128 (fpFormat128.packInf s)) = true := by
  cases s <;> decide

private theorem f128IsNaN_of_packZero (s : Bool) :
    f128IsNaN (BitVec.ofNat 128 (fpFormat128.packZero s)) = false := by
  cases s <;> decide

private theorem f128IsNaN_of_packInf (s : Bool) :
    f128IsNaN (BitVec.ofNat 128 (fpFormat128.packInf s)) = false := by
  cases s <;> decide

private theorem f128Mul_edge_is_nan_inf_zero {a b : BitVec 128}
    (hEdge : f128IsZero b = true ∨ f128IsNaN b = true ∨ (f128Exp a).toNat = 32767) :
    f128IsNaN (f128Mul a b) = true ∨ f128IsInf (f128Mul a b) = true ∨
      f128IsZero (f128Mul a b) = true := by
  have hQuiet : ∀ x : BitVec fpFormat128.width, f128IsNaN x = true →
      f128IsNaN (x ||| BitVec.ofNat fpFormat128.width (1 <<< (fpFormat128.fracBits - 1))) = true := by
    intro x hx
    exact f128IsNaN_or_quietBit x hx
  unfold f128Mul fpMulRN fpProcessNaNs2
  generalize hua : fpFormat128.unpackFp a = ua
  generalize hub : fpFormat128.unpackFp b = ub
  cases ua with
  | nan sigA =>
    left
    cases sigA
    · cases ub with
      | nan sigB =>
        cases sigB
        · exact f128IsNaN_of_unpack_nan hua
        · exact hQuiet _ (f128IsNaN_of_unpack_nan hub)
      | _ => exact f128IsNaN_of_unpack_nan hua
    · exact hQuiet _ (f128IsNaN_of_unpack_nan hua)
  | inf sA =>
    cases ub with
    | nan sigB =>
      left
      cases sigB
      · exact f128IsNaN_of_unpack_nan hub
      · exact hQuiet _ (f128IsNaN_of_unpack_nan hub)
    | zero _ => exact Or.inl (by dsimp only; decide)
    | inf _ => exact Or.inr (Or.inl (f128IsInf_of_packInf _))
    | finite _ _ _ => exact Or.inr (Or.inl (f128IsInf_of_packInf _))
  | zero sA =>
    cases ub with
    | nan sigB =>
      left
      cases sigB
      · exact f128IsNaN_of_unpack_nan hub
      · exact hQuiet _ (f128IsNaN_of_unpack_nan hub)
    | inf _ => exact Or.inl (by dsimp only; decide)
    | zero _ => exact Or.inr (Or.inr (f128IsZero_of_packZero _))
    | finite _ _ _ => exact Or.inr (Or.inr (f128IsZero_of_packZero _))
  | finite sA mA eA =>
    cases ub with
    | nan sigB =>
      left
      cases sigB
      · exact f128IsNaN_of_unpack_nan hub
      · exact hQuiet _ (f128IsNaN_of_unpack_nan hub)
    | inf _ => exact Or.inr (Or.inl (f128IsInf_of_packInf _))
    | zero _ => exact Or.inr (Or.inr (f128IsZero_of_packZero _))
    | finite sB mB eB =>
      exfalso
      rcases hEdge with hZb | hNb | hEa
      · rw [f128IsZero_iff_exp_mant] at hZb
        rw [unpackFp128_eq] at hub; simp [hZb.1, hZb.2] at hub
      · rw [f128IsNaN_iff_exp_mant] at hNb
        have hMb : ((f128Mant b).toNat == 0) = false := beq_false_of_ne hNb.2
        rw [unpackFp128_eq] at hub; simp [hNb.1, hMb] at hub
      · rw [unpackFp128_eq] at hua
        by_cases hMa : (f128Mant a).toNat = 0
        · simp [hEa, hMa] at hua
        · have hMb : ((f128Mant a).toNat == 0) = false := beq_false_of_ne hMa
          simp [hEa, hMb] at hua

private theorem fmodMulDomain_of_edge {a b : BitVec 128}
    (hEdge : f128IsZero b = true ∨ f128IsNaN b = true ∨ (f128Exp a).toNat = 32767) :
    FmodMulDomain a b := by
  rcases hEdge with hZb | hNb | hEa
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hZb))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hNb)))
  · by_cases hMa : (f128Mant a).toNat = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((f128IsInf_iff_exp_mant a).mpr ⟨hEa, hMa⟩)))))
    · exact Or.inr (Or.inr (Or.inl ((f128IsNaN_iff_exp_mant a).mpr ⟨hEa, hMa⟩)))

private theorem fmodDivDomain_self_of_edge_mul {a b r1 : BitVec 128}
    (hEdge : f128IsZero b = true ∨ f128IsNaN b = true ∨ (f128Exp a).toNat = 32767)
    (h1 : F128ResultEq (f128Mul a b) r1) :
    FmodDivDomain r1 r1 := by
  have hr1 : f128IsNaN r1 = true ∨ f128IsInf r1 = true ∨ f128IsZero r1 = true := by
    unfold F128ResultEq at h1
    by_cases hMulNan : f128IsNaN (f128Mul a b) = true
    · left; simp only [hMulNan, ↓reduceIte] at h1; exact h1
    · simp only [hMulNan, Bool.false_eq_true, ↓reduceIte] at h1
      subst h1
      exact f128Mul_edge_is_nan_inf_zero hEdge
  rcases hr1 with hN | hI | hZ
  · exact Or.inl hN
  · exact Or.inr (Or.inr (Or.inl hI))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hZ))))

private theorem f128Div_self_isNaN_of_edge {a b r1 r2 : BitVec 128}
    (hEdge : f128IsZero b = true ∨ f128IsNaN b = true ∨ (f128Exp a).toNat = 32767)
    (h1 : F128ResultEq (f128Mul a b) r1)
    (h2 : F128ResultEq (f128Div r1 r1) r2) :
    F128FmodRel a b r2 := by
  have hFmodNan : f128IsNaN (f128Fmod a b) = true := by
    unfold f128Fmod
    rcases hEdge with hZb | hNb | hEa
    · rw [f128IsZero_iff_exp_mant] at hZb
      have hub : fpFormat128.unpackFp b = .zero (f128Sign b) := by
        rw [unpackFp128_eq]; simp [hZb.1, hZb.2]
      rw [hub]
      cases fpFormat128.unpackFp a <;> exact f128IsNaN_defaultQNaN
    · rw [f128IsNaN_iff_exp_mant] at hNb
      have hMb : ((f128Mant b).toNat == 0) = false := beq_false_of_ne hNb.2
      have hub : fpFormat128.unpackFp b = .nan (((f128Mant b).toNat >>> 111 &&& 1) == 0) := by
        rw [unpackFp128_eq]; simp only [hNb.1, beq_self_eq_true, ↓reduceIte, hMb, Bool.false_eq_true]
      rw [hub]
      cases fpFormat128.unpackFp a <;> exact f128IsNaN_defaultQNaN
    · have hua : (∃ sig, fpFormat128.unpackFp a = .nan sig) ∨
          fpFormat128.unpackFp a = .inf (f128Sign a) := by
        rw [unpackFp128_eq]
        by_cases hMa : (f128Mant a).toNat = 0
        · right; simp [hEa, hMa]
        · left; have hMb : ((f128Mant a).toNat == 0) = false := beq_false_of_ne hMa
          exact ⟨((f128Mant a).toNat >>> 111 &&& 1) == 0,
            by simp only [hEa, beq_self_eq_true, ↓reduceIte, hMb, Bool.false_eq_true]⟩
      rcases hua with ⟨sig, hua⟩ | hua <;> rw [hua] <;>
        cases fpFormat128.unpackFp b <;> exact f128IsNaN_defaultQNaN
  refine f128ResultEq_of_nan hFmodNan ?_
  suffices hDivNan : f128IsNaN (f128Div r1 r1) = true by
    unfold F128ResultEq at h2; simp only [hDivNan, ↓reduceIte] at h2; exact h2
  have hr1 : f128IsNaN r1 = true ∨ f128IsInf r1 = true ∨ f128IsZero r1 = true := by
    unfold F128ResultEq at h1
    by_cases hMulNan : f128IsNaN (f128Mul a b) = true
    · left; simp only [hMulNan, ↓reduceIte] at h1; exact h1
    · simp only [hMulNan, Bool.false_eq_true, ↓reduceIte] at h1
      subst h1
      exact f128Mul_edge_is_nan_inf_zero hEdge
  unfold f128Div fpDivRN fpProcessNaNs2
  rcases hr1 with hN | hI | hZ
  · rw [f128IsNaN_iff_exp_mant] at hN
    have hM : ((f128Mant r1).toNat == 0) = false := beq_false_of_ne hN.2
    have hu : fpFormat128.unpackFp r1 = .nan (((f128Mant r1).toNat >>> 111 &&& 1) == 0) := by
      rw [unpackFp128_eq]; simp only [hN.1, beq_self_eq_true, ↓reduceIte, hM, Bool.false_eq_true]
    rw [hu]
    cases (((f128Mant r1).toNat >>> 111 &&& 1) == 0)
    · exact (f128IsNaN_iff_exp_mant r1).mpr hN
    · exact f128IsNaN_or_quietBit r1 ((f128IsNaN_iff_exp_mant r1).mpr hN)
  · rw [f128IsInf_iff_exp_mant] at hI
    have hu : fpFormat128.unpackFp r1 = .inf (f128Sign r1) := by
      rw [unpackFp128_eq]; simp [hI.1, hI.2]
    rw [hu]; dsimp only; decide
  · rw [f128IsZero_iff_exp_mant] at hZ
    have hu : fpFormat128.unpackFp r1 = .zero (f128Sign r1) := by
      rw [unpackFp128_eq]; simp [hZ.1, hZ.2]
    rw [hu]; dsimp only; decide

private theorem f128Mul_zero_of_finite {a r : BitVec 128}
    (hFin : (f128Exp a).toNat ≠ 32767)
    (hMul : F128ResultEq (f128Mul a 0#128) r) :
    r = BitVec.ofNat 128 (fpFormat128.packZero (f128Sign a)) := by
  have hu0 : fpFormat128.unpackFp (0#128 : BitVec fpFormat128.width) = .zero false := by decide
  have hS0 : (0#128 : BitVec 128).msb = false := by decide
  have hEq : f128Mul a 0#128 = BitVec.ofNat 128 (fpFormat128.packZero (f128Sign a)) := by
    unfold f128Mul fpMulRN fpProcessNaNs2
    have hNotNanInf : (∃ s, fpFormat128.unpackFp a = .zero s) ∨
        (∃ s m e, fpFormat128.unpackFp a = .finite s m e) := by
      by_cases hE0 : (f128Exp a).toNat = 0
      · by_cases hM0 : (f128Mant a).toNat = 0
        · left; exact ⟨f128Sign a, unpackFp128_zero hE0 hM0⟩
        · right; exact ⟨f128Sign a, (f128Mant a).toNat, -16494, unpackFp128_subnormal hE0 hM0⟩
      · right; exact ⟨f128Sign a, 2 ^ 112 + (f128Mant a).toNat, Int.ofNat (f128Exp a).toNat - 16495,
          unpackFp128_normal hE0 hFin⟩
    have hSignOut : ((a : BitVec 128).msb != (0#128 : BitVec 128).msb) = f128Sign a := by
      rw [hS0, ← f128Sign_eq_msb]; cases f128Sign a <;> rfl
    rcases hNotNanInf with ⟨s, ha⟩ | ⟨s, m, e, ha⟩ <;>
      (rw [ha, hu0]; dsimp only; exact congrArg (fun b => BitVec.ofNat 128 (fpFormat128.packZero b)) hSignOut)
  rw [hEq] at hMul
  unfold F128ResultEq at hMul
  rw [f128IsNaN_of_packZero] at hMul
  exact hMul

private theorem f128Abs_sign (x : BitVec 128) : f128Sign (f128Abs x) = false := by
  unfold f128Sign f128Abs
  have hLt : (x &&& 0x7fffffffffffffffffffffffffffffff#128).toNat < 2 ^ 127 := by
    have hMask : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 := by
      decide
    rw [BitVec.toNat_and, hMask]
    exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by omega)
  exact decide_eq_false (by omega)

private theorem f128Abs_exp (x : BitVec 128) : f128Exp (f128Abs x) = f128Exp x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold f128Exp f128Abs
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_and]
  have hBit : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).getLsbD (112 + i) = true := by
    rw [BitVec.getLsbD]
    have hM : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 := by decide
    rw [hM, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  simp [hBit]

private theorem f128Abs_mant (x : BitVec 128) : f128Mant (f128Abs x) = f128Mant x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold f128Mant f128Abs
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_and,
    Nat.zero_add]
  have hBit : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).getLsbD i = true := by
    rw [BitVec.getLsbD]
    have hM : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 := by decide
    rw [hM, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  simp [hBit]

private theorem f128Abs_toNat_eq (x : BitVec 128) :
    (f128Abs x).toNat = (f128Exp x).toNat * 2 ^ 112 + (f128Mant x).toNat := by
  have hLt127 : (f128Abs x).toNat < 2 ^ 127 := by
    unfold f128Abs
    have hM : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 := by decide
    rw [BitVec.toNat_and, hM]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have hDivLt : (f128Abs x).toNat / 2 ^ 112 < 2 ^ 15 := by
    have hPow : 2 ^ 15 * 2 ^ 112 = 2 ^ 127 := by decide
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 112)).mpr (by rw [hPow]; exact hLt127)
  have hExp : (f128Exp x).toNat = (f128Abs x).toNat / 2 ^ 112 := by
    rw [← f128Abs_exp x]
    unfold f128Exp
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hDivLt]
  have hMant : (f128Mant x).toNat = (f128Abs x).toNat % 2 ^ 112 := by
    rw [← f128Abs_mant x]
    unfold f128Mant
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [hExp, hMant, Nat.mul_comm, Nat.div_add_mod]

private theorem f128Abs_isNaN (x : BitVec 128) : f128IsNaN (f128Abs x) = f128IsNaN x := by
  unfold f128IsNaN; rw [f128Abs_exp, f128Abs_mant]

private theorem f128Abs_isZero (x : BitVec 128) : f128IsZero (f128Abs x) = f128IsZero x := by
  apply Bool.eq_iff_iff.mpr
  rw [f128IsZero_iff_exp_mant, f128IsZero_iff_exp_mant, f128Abs_exp, f128Abs_mant]

private theorem f128CmpLe_abs_cases {a b : BitVec 128}
    (hFinA : (f128Exp a).toNat ≠ 32767)
    (hNzB : f128IsZero b = false) (hNnB : f128IsNaN b = false) :
    (f128CmpLe (f128Abs a) (f128Abs b) = (-1#32) ↔ (f128Abs a).toNat < (f128Abs b).toNat) ∧
    (f128CmpLe (f128Abs a) (f128Abs b) = 0#32 ↔ (f128Abs a).toNat = (f128Abs b).toNat) ∧
    (f128CmpLe (f128Abs a) (f128Abs b) = 1#32 ↔ (f128Abs b).toNat < (f128Abs a).toNat) := by
  have hNnA : f128IsNaN a = false := by
    cases h1 : f128IsNaN a
    · rfl
    · exact absurd ((f128IsNaN_iff_exp_mant a).mp h1).1 hFinA
  have hUnfold : f128CmpLe (f128Abs a) (f128Abs b) =
      if f128Abs a == f128Abs b then 0#32
      else if f128Abs a < f128Abs b then (-1#32)
      else 1#32 := by
    unfold f128CmpLe f128Lt
    rw [f128Abs_isNaN, f128Abs_isNaN, hNnA, hNnB, f128Abs_isZero, f128Abs_isZero, hNzB,
      f128Abs_sign, f128Abs_sign]
    simp
  rw [hUnfold]
  have hEqIff : (f128Abs a == f128Abs b) = decide ((f128Abs a).toNat = (f128Abs b).toNat) := by
    by_cases h : (f128Abs a).toNat = (f128Abs b).toNat
    · have hv : f128Abs a = f128Abs b := BitVec.eq_of_toNat_eq h
      rw [hv, beq_self_eq_true, decide_eq_true rfl]
    · have hv : f128Abs a ≠ f128Abs b := fun heq => h (congrArg BitVec.toNat heq)
      rw [beq_false_of_ne hv, decide_eq_false h]
  have hLtDef : (f128Abs a < f128Abs b) ↔ (f128Abs a).toNat < (f128Abs b).toNat := BitVec.lt_def
  rw [hEqIff]
  refine ⟨?_, ?_, ?_⟩
  · by_cases heq : (f128Abs a).toNat = (f128Abs b).toNat
    · simp only [heq, decide_true, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
    · by_cases hlt : (f128Abs a).toNat < (f128Abs b).toNat
      · have hlt' : f128Abs a < f128Abs b := hLtDef.mpr hlt
        simp [heq, hlt, hlt']
      · have hlt' : ¬ (f128Abs a < f128Abs b) := fun hh => hlt (hLtDef.mp hh)
        simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, hlt']
        exact ⟨fun h => absurd h (by decide), fun h => absurd h hlt⟩
  · by_cases heq : (f128Abs a).toNat = (f128Abs b).toNat
    · simp [heq]
    · by_cases hlt : (f128Abs a).toNat < (f128Abs b).toNat
      · have hlt' : f128Abs a < f128Abs b := hLtDef.mpr hlt
        simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, hlt']
        exact ⟨fun h => absurd h (by decide), False.elim⟩
      · have hlt' : ¬ (f128Abs a < f128Abs b) := fun hh => hlt (hLtDef.mp hh)
        simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, hlt']
        exact ⟨fun h => absurd h (by decide), False.elim⟩
  · by_cases heq : (f128Abs a).toNat = (f128Abs b).toNat
    · simp only [heq, decide_true, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
    · by_cases hlt : (f128Abs a).toNat < (f128Abs b).toNat
      · have hlt' : f128Abs a < f128Abs b := hLtDef.mpr hlt
        simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, hlt']
        exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
      · have hlt' : ¬ (f128Abs a < f128Abs b) := fun hh => hlt (hLtDef.mp hh)
        simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, hlt']
        exact ⟨fun _ => by omega, fun _ => trivial⟩

private theorem f128Fmod_of_abs_lt {a b : BitVec 128}
    (hFinA : (f128Exp a).toNat ≠ 32767)
    (hNzB : f128IsZero b = false) (hNnB : f128IsNaN b = false)
    (hLt : (f128Abs a).toNat < (f128Abs b).toNat) :
    f128Fmod a b = a := by
  have hNotZeroB : ¬ ((f128Exp b).toNat = 0 ∧ (f128Mant b).toNat = 0) := by
    intro h; have := (f128IsZero_iff_exp_mant b).mpr h; simp [hNzB] at this
  have hNotNaNB : ¬ ((f128Exp b).toNat = 32767 ∧ (f128Mant b).toNat ≠ 0) := by
    intro h; have := (f128IsNaN_iff_exp_mant b).mpr h; simp [hNnB] at this
  rw [f128Abs_toNat_eq, f128Abs_toNat_eq] at hLt
  have hMaLt : (f128Mant a).toNat < 2 ^ 112 := (f128Mant a).isLt
  have hMbLt : (f128Mant b).toNat < 2 ^ 112 := (f128Mant b).isLt
  have hEaLt : (f128Exp a).toNat < 32767 := by have := (f128Exp a).isLt; omega
  have hExpLe : (f128Exp a).toNat ≤ (f128Exp b).toNat := by
    by_cases h : (f128Exp a).toNat ≤ (f128Exp b).toNat
    · exact h
    · exfalso
      have hGt : (f128Exp b).toNat + 1 ≤ (f128Exp a).toNat := by omega
      have : (f128Exp b).toNat * 2 ^ 112 + (f128Mant b).toNat <
          (f128Exp a).toNat * 2 ^ 112 := by
        calc (f128Exp b).toNat * 2 ^ 112 + (f128Mant b).toNat
            < (f128Exp b).toNat * 2 ^ 112 + 2 ^ 112 := Nat.add_lt_add_left hMbLt _
          _ = ((f128Exp b).toNat + 1) * 2 ^ 112 := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ (f128Exp a).toNat * 2 ^ 112 := Nat.mul_le_mul_right _ hGt
      omega
  unfold f128Fmod
  by_cases hZa : (f128Exp a).toNat = 0 ∧ (f128Mant a).toNat = 0
  · have hua : fpFormat128.unpackFp a = .zero (f128Sign a) := by
      rw [unpackFp128_eq]; simp [hZa.1, hZa.2]
    have hPackZero : BitVec.ofNat 128 (fpFormat128.packZero (f128Sign a)) = a := by
      have hp := fpFormat128_packNat_of_parts a
      rw [hZa.1, hZa.2] at hp
      exact hp
    rw [hua]
    by_cases hInfB : (f128Exp b).toNat = 32767
    · have hMb0 : (f128Mant b).toNat = 0 := by
        by_cases h0 : (f128Mant b).toNat = 0
        · exact h0
        · exact absurd ⟨hInfB, h0⟩ hNotNaNB
      have hub : fpFormat128.unpackFp b = .inf (f128Sign b) := unpackFp128_inf hInfB hMb0
      rw [hub]; exact hPackZero
    · have hNotZ : ∃ s m e, fpFormat128.unpackFp b = .finite s m e := by
        by_cases hE0 : (f128Exp b).toNat = 0
        · have hMbNe : (f128Mant b).toNat ≠ 0 := fun hm => hNotZeroB ⟨hE0, hm⟩
          exact ⟨f128Sign b, (f128Mant b).toNat, -16494, unpackFp128_subnormal hE0 hMbNe⟩
        · exact ⟨f128Sign b, 2 ^ 112 + (f128Mant b).toNat, Int.ofNat (f128Exp b).toNat - 16495,
            unpackFp128_normal hE0 hInfB⟩
      rcases hNotZ with ⟨sb, mb, eb, hub⟩
      rw [hub]; exact hPackZero
  · -- `a` is finite non-zero
    by_cases hInfB : (f128Exp b).toNat = 32767
    · have hMb0 : (f128Mant b).toNat = 0 := by
        by_cases h0 : (f128Mant b).toNat = 0
        · exact h0
        · exact absurd ⟨hInfB, h0⟩ hNotNaNB
      have hub : fpFormat128.unpackFp b = .inf (f128Sign b) := unpackFp128_inf hInfB hMb0
      have hua : ∃ s m e, fpFormat128.unpackFp a = .finite s m e := by
        by_cases hE0 : (f128Exp a).toNat = 0
        · have hMaNe : (f128Mant a).toNat ≠ 0 := fun hm => hZa ⟨hE0, hm⟩
          exact ⟨f128Sign a, (f128Mant a).toNat, -16494, unpackFp128_subnormal hE0 hMaNe⟩
        · exact ⟨f128Sign a, 2 ^ 112 + (f128Mant a).toNat, Int.ofNat (f128Exp a).toNat - 16495,
            unpackFp128_normal hE0 hFinA⟩
      rcases hua with ⟨sa, ma, ea, hua⟩
      rw [hua, hub]
    · -- Both `a` and `b` are finite non-zero!
      by_cases hEa0 : (f128Exp a).toNat = 0
      · have hMaNe : (f128Mant a).toNat ≠ 0 := fun hm => hZa ⟨hEa0, hm⟩
        have hMaB : ((f128Mant a).toNat == 0) = false := beq_false_of_ne hMaNe
        have hua : fpFormat128.unpackFp a = .finite (f128Sign a) (f128Mant a).toNat (-16494) :=
          unpackFp128_subnormal hEa0 hMaNe
        by_cases hEb0 : (f128Exp b).toNat = 0
        · have hMbNe : (f128Mant b).toNat ≠ 0 := fun hm => hNotZeroB ⟨hEb0, hm⟩
          have hub : fpFormat128.unpackFp b = .finite (f128Sign b) (f128Mant b).toNat (-16494) :=
            unpackFp128_subnormal hEb0 hMbNe
          rw [hua, hub]; dsimp only
          have hMantLt : (f128Mant a).toNat < (f128Mant b).toNat := by
            rw [hEa0, hEb0] at hLt; omega
          simp only [Int.min_self, Int.sub_self, Int.toNat_zero, Nat.shiftLeft_zero,
            Nat.mod_eq_of_lt hMantLt, hMaB, Bool.false_eq_true, ↓reduceIte]
          rw [fpRoundDyadicRN_exact_subnormal (f128Sign a) (by omega) hMaLt]
          have hp := fpFormat128_packNat_of_parts a
          rw [hEa0] at hp; exact hp
        · have hub : fpFormat128.unpackFp b =
              .finite (f128Sign b) (2 ^ 112 + (f128Mant b).toNat) (Int.ofNat (f128Exp b).toNat - 16495) :=
            unpackFp128_normal hEb0 hInfB
          rw [hua, hub]; dsimp only
          have hLeE : (-16494 : Int) ≤ Int.ofNat (f128Exp b).toNat - 16495 := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [Int.min_eq_left hLeE]
          have hAyGe : 2 ^ 112 ≤ (2 ^ 112 + (f128Mant b).toNat) <<<
              (Int.ofNat (f128Exp b).toNat - 16495 - -16494).toNat := by
            rw [Nat.shiftLeft_eq]
            have hPow : 1 ≤ 2 ^ (Int.ofNat (f128Exp b).toNat - 16495 - -16494).toNat :=
              Nat.one_le_two_pow
            calc 2 ^ 112 ≤ 2 ^ 112 + (f128Mant b).toNat := Nat.le_add_right _ _
              _ = (2 ^ 112 + (f128Mant b).toNat) * 1 := (Nat.mul_one _).symm
              _ ≤ (2 ^ 112 + (f128Mant b).toNat) *
                  2 ^ (Int.ofNat (f128Exp b).toNat - 16495 - -16494).toNat :=
                Nat.mul_le_mul_left _ hPow
          simp only [Int.sub_self, Int.toNat_zero, Nat.shiftLeft_zero,
            Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hMaLt hAyGe), hMaB, Bool.false_eq_true, ↓reduceIte]
          rw [fpRoundDyadicRN_exact_subnormal (f128Sign a) (by omega) hMaLt]
          have hp := fpFormat128_packNat_of_parts a
          rw [hEa0] at hp; exact hp
      · -- `a` is normal, so `b` is also normal (since `expA ≤ expB`)
        have hEb0 : (f128Exp b).toNat ≠ 0 := by omega
        have hua : fpFormat128.unpackFp a =
            .finite (f128Sign a) (2 ^ 112 + (f128Mant a).toNat) (Int.ofNat (f128Exp a).toNat - 16495) :=
          unpackFp128_normal hEa0 hFinA
        have hub : fpFormat128.unpackFp b =
            .finite (f128Sign b) (2 ^ 112 + (f128Mant b).toNat) (Int.ofNat (f128Exp b).toNat - 16495) :=
          unpackFp128_normal hEb0 hInfB
        rw [hua, hub]; dsimp only
        have hLeE : Int.ofNat (f128Exp a).toNat - 16495 ≤ Int.ofNat (f128Exp b).toNat - 16495 := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [Int.min_eq_left hLeE]
        have hAxLtAy : 2 ^ 112 + (f128Mant a).toNat <
            (2 ^ 112 + (f128Mant b).toNat) <<<
              (Int.ofNat (f128Exp b).toNat - 16495 - (Int.ofNat (f128Exp a).toNat - 16495)).toNat := by
          by_cases hEqE : (f128Exp a).toNat = (f128Exp b).toNat
          · have hMLt : (f128Mant a).toNat < (f128Mant b).toNat := by
              rw [hEqE] at hLt; omega
            rw [hEqE, Int.sub_self, Int.toNat_zero, Nat.shiftLeft_zero]; omega
          · have hD : 1 ≤ (Int.ofNat (f128Exp b).toNat - 16495 -
                (Int.ofNat (f128Exp a).toNat - 16495)).toNat := by
              simp only [Int.ofNat_eq_natCast]; omega
            rw [Nat.shiftLeft_eq]
            have hPow2 : 2 ≤ 2 ^ (Int.ofNat (f128Exp b).toNat - 16495 -
                (Int.ofNat (f128Exp a).toNat - 16495)).toNat := by
              calc 2 = 2 ^ 1 := rfl
                _ ≤ _ := Nat.pow_le_pow_right (by omega) hD
            calc 2 ^ 112 + (f128Mant a).toNat
                < 2 ^ 112 + 2 ^ 112 := by omega
              _ = 2 ^ 112 * 2 := by omega
              _ ≤ (2 ^ 112 + (f128Mant b).toNat) *
                  2 ^ (Int.ofNat (f128Exp b).toNat - 16495 - (Int.ofNat (f128Exp a).toNat - 16495)).toNat :=
                Nat.mul_le_mul (Nat.le_add_right _ _) hPow2
        have hNe0 : ((2 ^ 112 + (f128Mant a).toNat) == 0) = false :=
          beq_false_of_ne (by have : 0 < 2 ^ 112 := Nat.pos_of_ne_zero (by decide); omega)
        simp only [Int.sub_self, Int.toNat_zero, Nat.shiftLeft_zero, Nat.mod_eq_of_lt hAxLtAy,
          hNe0, Bool.false_eq_true, ↓reduceIte]
        have hUHiA : 2 ^ 112 + (f128Mant a).toNat < 2 ^ 113 := by
          have h213 : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by decide
          omega
        rw [fpRoundDyadicRN_exact_normal (f128Sign a) (by omega) hUHiA (by omega) (by omega)]
        rw [Nat.add_sub_cancel_left]
        exact fpFormat128_packNat_of_parts a

private theorem f128Fmod_of_abs_eq {a b : BitVec 128}
    (hFinA : (f128Exp a).toNat ≠ 32767)
    (hNzB : f128IsZero b = false)
    (hEq : (f128Abs a).toNat = (f128Abs b).toNat) :
    f128Fmod a b = BitVec.ofNat 128 (fpFormat128.packZero (f128Sign a)) := by
  have hAbsEq : f128Abs a = f128Abs b := BitVec.eq_of_toNat_eq hEq
  have hExpEq : f128Exp a = f128Exp b := by
    rw [← f128Abs_exp a, hAbsEq, f128Abs_exp]
  have hMantEq : f128Mant a = f128Mant b := by
    rw [← f128Abs_mant a, hAbsEq, f128Abs_mant]
  have hNzA : ¬ ((f128Exp a).toNat = 0 ∧ (f128Mant a).toNat = 0) := by
    intro h; rw [hExpEq, hMantEq] at h
    have := (f128IsZero_iff_exp_mant b).mpr h; simp [hNzB] at this
  unfold f128Fmod
  have hFinB : (f128Exp b).toNat ≠ 32767 := by rw [← hExpEq]; exact hFinA
  by_cases hEa0 : (f128Exp a).toNat = 0
  · have hEb0 : (f128Exp b).toNat = 0 := by rw [← hExpEq]; exact hEa0
    have hMaNe : (f128Mant a).toNat ≠ 0 := fun hm => hNzA ⟨hEa0, hm⟩
    have hMbNe : (f128Mant b).toNat ≠ 0 := by rw [← hMantEq]; exact hMaNe
    have hua : fpFormat128.unpackFp a = .finite (f128Sign a) (f128Mant a).toNat (-16494) :=
      unpackFp128_subnormal hEa0 hMaNe
    have hub : fpFormat128.unpackFp b = .finite (f128Sign b) (f128Mant a).toNat (-16494) := by
      rw [unpackFp128_subnormal hEb0 hMbNe, hMantEq]
    rw [hua, hub]; dsimp only
    simp [Nat.mod_self]
  · have hEb0 : (f128Exp b).toNat ≠ 0 := by rw [← hExpEq]; exact hEa0
    have hua : fpFormat128.unpackFp a =
        .finite (f128Sign a) (2 ^ 112 + (f128Mant a).toNat) (Int.ofNat (f128Exp a).toNat - 16495) :=
      unpackFp128_normal hEa0 hFinA
    have hub : fpFormat128.unpackFp b =
        .finite (f128Sign b) (2 ^ 112 + (f128Mant a).toNat) (Int.ofNat (f128Exp a).toNat - 16495) := by
      rw [unpackFp128_normal hEb0 hFinB, hExpEq, hMantEq]
    rw [hua, hub]; dsimp only
    simp [Nat.mod_self]

private theorem f128Pow2_120_unpack :
    fpFormat128.unpackFp f128Pow2_120 = .finite false (2 ^ 112) 8 := by
  have hS : f128Sign f128Pow2_120 = false := by decide
  have hE : (f128Exp f128Pow2_120).toNat = 16503 := by decide
  have hM : (f128Mant f128Pow2_120).toNat = 0 := by decide
  rw [unpackFp128_normal (by omega) (by omega), hS, hE, hM]
  simp only [Nat.add_zero]
  rfl

private theorem f128Pow2_neg120_unpack :
    fpFormat128.unpackFp f128Pow2_neg120 = .finite false (2 ^ 112) (-232) := by
  have hS : f128Sign f128Pow2_neg120 = false := by decide
  have hE : (f128Exp f128Pow2_neg120).toNat = 16263 := by decide
  have hM : (f128Mant f128Pow2_neg120).toNat = 0 := by decide
  rw [unpackFp128_normal (by omega) (by omega), hS, hE, hM]
  simp only [Nat.add_zero]
  rfl

private theorem f128Exp_of_packNat {s : Bool} {e m : Nat}
    (he : e < 2 ^ 15) (hm : m < 2 ^ 112) :
    (f128Exp (BitVec.ofNat 128 (fpFormat128.packNat s e m))).toNat = e := by
  have h15 : (1 : Nat) <<< 15 = 2 ^ 15 := by decide
  have h112 : (1 : Nat) <<< 112 = 2 ^ 112 := by decide
  have h127 : (1 : Nat) <<< (15 + 112) = 2 ^ 127 := by decide
  unfold f128Exp AsmCore.FpFormat.packNat fpFormat128
  dsimp only
  rw [h15, h112, h127, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hm]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < 15
  · have hLt128 : i + 112 < 128 := by omega
    have hGe112 : 112 ≤ i + 112 := by omega
    have hSub : i + 112 - 112 = i := by omega
    have hS0 : (if s = true then 2 ^ 127 else 0).testBit (i + 112) = false := by
      cases s
      · exact Nat.zero_testBit _
      · simp only [↓reduceIte, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    have hM0 : m.testBit (i + 112) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hLt128, hGe112, hSub, hS0, hM0, decide_true, Bool.true_and, Bool.false_or,
      Bool.or_false]
  · have hE0 : e.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le he (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hE0]

private theorem f128Mant_of_packNat {s : Bool} {e m : Nat}
    (he : e < 2 ^ 15) (hm : m < 2 ^ 112) :
    (f128Mant (BitVec.ofNat 128 (fpFormat128.packNat s e m))).toNat = m := by
  have h15 : (1 : Nat) <<< 15 = 2 ^ 15 := by decide
  have h112 : (1 : Nat) <<< 112 = 2 ^ 112 := by decide
  have h127 : (1 : Nat) <<< (15 + 112) = 2 ^ 127 := by decide
  unfold f128Mant AsmCore.FpFormat.packNat fpFormat128
  dsimp only
  rw [h15, h112, h127, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hm]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero,
    Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < 112
  · have hLt128 : i < 128 := by omega
    have hNot112 : ¬ (112 ≤ i) := by omega
    have hS0 : (if s = true then 2 ^ 127 else 0).testBit i = false := by
      cases s
      · exact Nat.zero_testBit _
      · simp only [↓reduceIte, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    simp only [hi, hLt128, hNot112, hS0, decide_true, decide_false, Bool.true_and,
      Bool.false_and, Bool.false_or]
  · have hM0 : m.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hM0]

private theorem f128IsNaN_of_packNat_normal {s : Bool} {e m : Nat}
    (he : e < 32767) (hm : m < 2 ^ 112) :
    f128IsNaN (BitVec.ofNat 128 (fpFormat128.packNat s e m)) = false := by
  cases h1 : f128IsNaN (BitVec.ofNat 128 (fpFormat128.packNat s e m))
  · rfl
  · exfalso
    have hE := ((f128IsNaN_iff_exp_mant _).mp h1).1
    rw [f128Exp_of_packNat (by omega) hm] at hE
    omega

private theorem f128Mul_subnormal_pow2_120 {x r : BitVec 128}
    (hSign : f128Sign x = false) (hE0 : (f128Exp x).toNat = 0)
    (hMNe : (f128Mant x).toNat ≠ 0)
    (hMul : F128ResultEq (f128Mul x f128Pow2_120) r) :
    let m := (f128Mant x).toNat
    let k := 112 - Nat.log2 m
    1 ≤ k ∧ k ≤ 112 ∧
    f128Sign r = false ∧
    (f128Exp r).toNat = 121 - k ∧
    2 ^ 112 + (f128Mant r).toNat = m * 2 ^ k ∧
    2 ^ 112 ≤ m * 2 ^ k ∧ m * 2 ^ k < 2 ^ 113 := by
  intro m k
  have hmLt : m < 2 ^ 112 := (f128Mant x).isLt
  have hLogLt : Nat.log2 m < 112 := (Nat.log2_lt hMNe).mpr hmLt
  have hkLo : 1 ≤ k := by omega
  have hkHi : k ≤ 112 := by omega
  have hPowLo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hMNe
  have hPowHi : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
  have hULo : 2 ^ 112 ≤ m * 2 ^ k := by
    have hExp : Nat.log2 m + k = 112 := by omega
    calc 2 ^ 112 = 2 ^ (Nat.log2 m + k) := by rw [hExp]
      _ = 2 ^ Nat.log2 m * 2 ^ k := Nat.pow_add 2 _ _
      _ ≤ m * 2 ^ k := Nat.mul_le_mul_right _ hPowLo
  have hUHi : m * 2 ^ k < 2 ^ 113 := by
    have hExp : Nat.log2 m + 1 + k = 113 := by omega
    calc m * 2 ^ k < 2 ^ (Nat.log2 m + 1) * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_right hPowHi (Nat.two_pow_pos k)
      _ = 2 ^ (Nat.log2 m + 1 + k) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ 113 := by rw [hExp]
  have hDiffLt : m * 2 ^ k - 2 ^ 112 < 2 ^ 112 := by
    have h213 : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by decide
    exact Nat.sub_lt_left_of_lt_add hULo (h213 ▸ hUHi)
  have hux : fpFormat128.unpackFp x = .finite false m (-16494) := by
    rw [unpackFp128_subnormal hE0 hMNe, hSign]
  have hSx : (x : BitVec 128).msb = false := by rw [← f128Sign_eq_msb]; exact hSign
  have hSp : f128Pow2_120.msb = false := by decide
  have hEqMul : f128Mul x f128Pow2_120 =
      BitVec.ofNat 128 (fpFormat128.packNat false (121 - k) (m * 2 ^ k - 2 ^ 112)) := by
    unfold f128Mul fpMulRN fpProcessNaNs2
    rw [hux, f128Pow2_120_unpack]
    dsimp only
    have hSignOut : ((x : BitVec 128).msb != f128Pow2_120.msb) = false := by rw [hSx, hSp]; rfl
    change BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 ((x : BitVec 128).msb != f128Pow2_120.msb)
      (m * 2 ^ 112) (-16494 + 8) false) = _
    rw [hSignOut]
    apply congrArg (BitVec.ofNat 128)
    have hMPos : 0 < m := Nat.pos_of_ne_zero hMNe
    have hScale1 := fpRoundDyadicRN_scale_pow2 fpFormat128 false m hMPos (-16374) 112
    have hScale2 := fpRoundDyadicRN_scale_pow2 fpFormat128 false m hMPos (-16374) k
    have hE1 : (-16374 : Int) - Int.ofNat 112 = -16494 + 8 := by decide
    have hE2 : (-16374 : Int) - Int.ofNat k = Int.ofNat (121 - k) - 16495 := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [← hE1, hScale1, ← hScale2, hE2]
    exact fpRoundDyadicRN_exact_normal false hULo hUHi (by omega) (by omega)
  have hR : r = BitVec.ofNat 128 (fpFormat128.packNat false (121 - k) (m * 2 ^ k - 2 ^ 112)) := by
    rw [hEqMul] at hMul
    unfold F128ResultEq at hMul
    rw [f128IsNaN_of_packNat_normal (by omega) hDiffLt] at hMul
    exact hMul
  refine ⟨hkLo, hkHi, ?_, ?_, ?_, hULo, hUHi⟩
  · rw [hR, f128Sign_eq_msb, BitVec.msb_eq_getLsbD_last]
    have h15 : (1 : Nat) <<< 15 = 2 ^ 15 := by decide
    have h112 : (1 : Nat) <<< 112 = 2 ^ 112 := by decide
    unfold AsmCore.FpFormat.packNat fpFormat128
    simp only [h15, h112, Nat.mod_eq_of_lt (show 121 - k < 2 ^ 15 by omega),
      Nat.mod_eq_of_lt hDiffLt, Bool.false_eq_true, ↓reduceIte, Nat.zero_or,
      BitVec.getLsbD_ofNat, show (128 - 1 : Nat) < 128 by decide, decide_true, Bool.true_and,
      Nat.testBit_or, Nat.shiftLeft_eq]
    have hE0 : ((121 - k) * 2 ^ 112).testBit 127 = false := by
      have hLt : (121 - k) * 2 ^ 112 < 2 ^ 127 := by
        have h1 : 121 - k < 2 ^ 15 := by omega
        have h2 : 2 ^ 15 * 2 ^ 112 = 2 ^ 127 := by decide
        rw [← h2]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos 112)
      exact Nat.testBit_lt_two_pow hLt
    have hM0 : (m * 2 ^ k - 2 ^ 112).testBit 127 = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hDiffLt (by decide))
    rw [show 128 - 1 = 127 from rfl, hE0, hM0]; rfl
  · rw [hR, f128Exp_of_packNat (by omega) hDiffLt]
  · rw [hR, f128Mant_of_packNat (by omega) hDiffLt]
    exact Nat.add_sub_of_le hULo

private theorem f128Mul_subnormal_unscale_neg120 {sx : Bool} {u : Nat} {e : Int} {r : BitVec 128}
    (hULo : 2 ^ 112 ≤ u) (hUHi : u < 2 ^ 113)
    (hELo : -111 ≤ e) (hEHi : e ≤ 0)
    (hMul : F128ResultEq (f128Mul (BitVec.ofNat 128 (fpFormat128.packNat sx (e + 120).toNat (u - 2 ^ 112)))
      f128Pow2_neg120) r) :
    r = BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sx u (e - 16495) false) := by
  let q0 : BitVec 128 := BitVec.ofNat 128 (fpFormat128.packNat sx (e + 120).toNat (u - 2 ^ 112))
  have hMLt : u - 2 ^ 112 < 2 ^ 112 := by
    have h213 : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by decide
    exact Nat.sub_lt_left_of_lt_add hULo (h213 ▸ hUHi)
  have hELt : (e + 120).toNat < 2 ^ 15 := by omega
  have hExpQ : (f128Exp q0).toNat = (e + 120).toNat := f128Exp_of_packNat hELt hMLt
  have hMantQ : (f128Mant q0).toNat = u - 2 ^ 112 := f128Mant_of_packNat hELt hMLt
  have hSignQ : f128Sign q0 = sx := by
    have h15 : (1 : Nat) <<< 15 = 2 ^ 15 := by decide
    have h112 : (1 : Nat) <<< 112 = 2 ^ 112 := by decide
    have h127 : (1 : Nat) <<< (15 + 112) = 2 ^ 127 := by decide
    rw [f128Sign_eq_msb]
    change (BitVec.ofNat 128 (fpFormat128.packNat sx (e + 120).toNat (u - 2 ^ 112))).getLsbD 127 = sx
    unfold AsmCore.FpFormat.packNat fpFormat128
    dsimp only
    rw [h15, h112, h127, Nat.mod_eq_of_lt hELt, Nat.mod_eq_of_lt hMLt]
    simp only [BitVec.getLsbD_ofNat, show (127 : Nat) < 128 from by omega, decide_true,
      Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hE0 : ((e + 120).toNat).testBit (127 - 112) = false :=
      Nat.testBit_lt_two_pow hELt
    have hM0 : (u - 2 ^ 112).testBit 127 = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hMLt (by decide))
    rw [hE0, hM0]
    cases sx
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.and_false, Bool.or_false]
    · simp only [↓reduceIte, Bool.and_false, Bool.or_false, Nat.testBit_two_pow]; decide
  have huq : fpFormat128.unpackFp q0 = .finite sx u (e + 120 - 16495) := by
    rw [unpackFp128_normal (by omega) (by omega), hSignQ, hExpQ, hMantQ]
    have hU : 2 ^ 112 + (u - 2 ^ 112) = u := by omega
    have hE : Int.ofNat (e + 120).toNat - 16495 = e + 120 - 16495 := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hU, hE]
  have hSq : (q0 : BitVec 128).msb = sx := by rw [← f128Sign_eq_msb]; exact hSignQ
  have hSp : f128Pow2_neg120.msb = false := by decide
  have hEqMul : f128Mul q0 f128Pow2_neg120 =
      BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sx u (e - 16495) false) := by
    unfold f128Mul fpMulRN fpProcessNaNs2
    rw [huq, f128Pow2_neg120_unpack]
    dsimp only
    have hSignOut : ((q0 : BitVec 128).msb != f128Pow2_neg120.msb) = sx := by
      rw [hSq, hSp]; cases sx <;> rfl
    change BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 ((q0 : BitVec 128).msb != f128Pow2_neg120.msb)
      (u * 2 ^ 112) (e + 120 - 16495 + -232) false) = _
    rw [hSignOut]
    apply congrArg (BitVec.ofNat 128)
    have hE : e + 120 - 16495 + -232 = (e - 16495) - Int.ofNat 112 := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hE]
    exact fpRoundDyadicRN_scale_pow2 fpFormat128 sx u (Nat.lt_of_lt_of_le (Nat.two_pow_pos 112) hULo) (e - 16495) 112
  have hNotNaN : f128IsNaN (BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sx u (e - 16495) false)) = false := by
    have hPackNotNaN : ∀ (s : Bool) (eb m : Nat), eb < 32767 →
        f128IsNaN (BitVec.ofNat 128 (fpFormat128.packNat s eb m)) = false := by
      intro s eb m heb
      have hMod : fpFormat128.packNat s eb m = fpFormat128.packNat s eb (m % 2 ^ 112) := by
        unfold AsmCore.FpFormat.packNat fpFormat128
        dsimp only
        have h112 : (1 : Nat) <<< 112 = 2 ^ 112 := by decide
        rw [h112, Nat.mod_mod]
      rw [hMod]
      exact f128IsNaN_of_packNat_normal heb (Nat.mod_lt _ (Nat.two_pow_pos 112))
    have hMin : fpFormat128.minExp2 = -16494 := by decide
    have hMax : fpFormat128.maxExp2 = 16271 := by decide
    have hFinal : ∀ (expOut : Int) (sigOut : Nat),
        f128IsNaN (BitVec.ofNat 128
          (if expOut > fpFormat128.maxExp2 then fpFormat128.packInf sx
           else if sigOut < 1 <<< fpFormat128.fracBits then fpFormat128.packNat sx 0 sigOut
           else fpFormat128.packNat sx (expOut - fpFormat128.minExp2 + 1).toNat
             (sigOut - (1 <<< fpFormat128.fracBits)))) = false := by
      intro expOut sigOut
      by_cases hGt : expOut > fpFormat128.maxExp2
      · simp only [hGt, ↓reduceIte]; exact f128IsNaN_of_packInf sx
      · simp only [hGt, ↓reduceIte]
        by_cases hLt : sigOut < 1 <<< fpFormat128.fracBits
        · simp only [hLt, ↓reduceIte]; exact hPackNotNaN sx 0 sigOut (by omega)
        · simp only [hLt, ↓reduceIte]
          rw [hMax] at hGt
          rw [hMin]
          exact hPackNotNaN sx _ _ (by omega)
    unfold fpRoundDyadicRN
    split
    · exact f128IsNaN_of_packZero sx
    · exact hFinal _ _
  change F128ResultEq (f128Mul q0 f128Pow2_neg120) r at hMul
  rw [hEqMul] at hMul
  unfold F128ResultEq at hMul
  rw [hNotNaN] at hMul
  exact hMul

private theorem f128Fmod_from_norm_rem {a b : BitVec 128}
    {mx my ux uy kx ky : Nat} {exA eyB ex ey : Int}
    (hua : fpFormat128.unpackFp a = .finite (f128Sign a) mx exA)
    (hub : fpFormat128.unpackFp b = .finite (f128Sign b) my eyB)
    (hExALo : -16494 ≤ exA) (hEyBLo : -16494 ≤ eyB)
    (hUxEq : ux = mx * 2 ^ kx) (hExEq : exA = ex - 16495 + Int.ofNat kx)
    (hUyEq : uy = my * 2 ^ ky) (hEyEq : eyB = ey - 16495 + Int.ofNat ky)
    (hExGe : ey ≤ ex) (hEyHi : ey ≤ 32766) :
    let rAlg := (ux * 2 ^ (ex - ey).toNat) % uy
    (rAlg = 0 → f128Fmod a b = BitVec.ofNat 128 (fpFormat128.packZero (f128Sign a))) ∧
    (∀ (s uFinal : Nat), rAlg ≠ 0 → uFinal = rAlg * 2 ^ s →
      2 ^ 112 ≤ uFinal → uFinal < 2 ^ 113 →
      -111 ≤ ey - Int.ofNat s ∧ ey - Int.ofNat s ≤ 32766 ∧
      f128Fmod a b = BitVec.ofNat 128
        (fpRoundDyadicRN fpFormat128 (f128Sign a) uFinal (ey - Int.ofNat s - 16495) false)) := by
  intro rAlg
  let emin := min exA eyB
  let ax := mx <<< (exA - emin).toNat
  let ay := my <<< (eyB - emin).toNat
  let eCommon := ey - 16495
  have hEminGe : eCommon ≤ emin := by
    have h1 : eCommon ≤ exA := by simp only [eCommon, Int.ofNat_eq_natCast] at *; omega
    have h2 : eCommon ≤ eyB := by simp only [eCommon, Int.ofNat_eq_natCast] at *; omega
    exact Int.le_min.mpr ⟨h1, h2⟩
  let d := (emin - eCommon).toNat
  have hAxScale : ux * 2 ^ (ex - ey).toNat = ax * 2 ^ d := by
    have hExpEq : kx + (ex - ey).toNat = (exA - emin).toNat + d := by
      simp only [d, eCommon, Int.ofNat_eq_natCast] at *; omega
    simp only [ax, Nat.shiftLeft_eq, hUxEq, Nat.mul_assoc, ← Nat.pow_add, hExpEq]
  have hAyScale : uy = ay * 2 ^ d := by
    have hExpEq : ky = (eyB - emin).toNat + d := by
      simp only [d, eCommon, Int.ofNat_eq_natCast] at *; omega
    simp only [ay, Nat.shiftLeft_eq, hUyEq, Nat.mul_assoc, ← Nat.pow_add, hExpEq]
  have hRAlgEq : rAlg = (ax % ay) * 2 ^ d := by
    simp only [rAlg, hAxScale, hAyScale]
    rw [Nat.mul_comm ax, Nat.mul_comm ay, Nat.mul_mod_mul_left, Nat.mul_comm]
  have hFmodEq : f128Fmod a b =
      if (ax % ay == 0) then BitVec.ofNat 128 (fpFormat128.packZero (f128Sign a))
      else BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 (f128Sign a) (ax % ay) emin false) := by
    unfold f128Fmod; rw [hua, hub]
  constructor
  · intro hZ
    have hPowPos : 0 < 2 ^ d := Nat.two_pow_pos d
    have hMod0 : ax % ay = 0 := by
      rw [hRAlgEq] at hZ
      rcases Nat.mul_eq_zero.mp hZ with h | h
      · exact h
      · omega
    rw [hFmodEq, hMod0]; rfl
  · intro s uFinal hNz hUEq hULo hUHi
    let eFinal := ey - Int.ofNat s
    have hModNe : ax % ay ≠ 0 := by
      intro h0; apply hNz; rw [hRAlgEq, h0, Nat.zero_mul]
    have hUFromR : uFinal = (ax % ay) * 2 ^ (d + s) := by
      rw [hUEq, hRAlgEq, Nat.mul_assoc, ← Nat.pow_add]
    have hDSLe : d + s ≤ 112 := by
      by_cases h : d + s ≤ 112
      · exact h
      · exfalso
        have hGe : 113 ≤ d + s := by omega
        have hPow : 2 ^ 113 ≤ 2 ^ (d + s) := Nat.pow_le_pow_right (by omega) hGe
        have h1 : 1 ≤ ax % ay := by omega
        have : 2 ^ 113 ≤ uFinal := by
          rw [hUFromR]
          calc 2 ^ 113 = 1 * 2 ^ 113 := (Nat.one_mul _).symm
            _ ≤ (ax % ay) * 2 ^ (d + s) := Nat.mul_le_mul h1 hPow
        omega
    have hEminLo : -16494 ≤ emin := Int.le_min.mpr ⟨hExALo, hEyBLo⟩
    have hEFinalEq : eFinal - 16495 = emin - Int.ofNat (d + s) := by
      simp only [eFinal, d, eCommon, Int.ofNat_eq_natCast] at *; omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [Int.ofNat_eq_natCast] at hEFinalEq ⊢; omega
    · simp only [Int.ofNat_eq_natCast]; omega
    · rw [hFmodEq]
      have hB : (ax % ay == 0) = false := beq_false_of_ne hModNe
      simp only [hB, Bool.false_eq_true, ↓reduceIte]
      apply congrArg (BitVec.ofNat 128)
      rw [hUFromR, hEFinalEq]
      exact (fpRoundDyadicRN_scale_pow2 fpFormat128 (f128Sign a) (ax % ay) (Nat.pos_of_ne_zero hModNe) emin (d + s)).symm

end PureMath

section BitHelpers

open AtomSep.Pure ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.F128Fmodf128ImplV4
open VerifiedLibraries.Musl.Generated.F128Fmodf128V4

private theorem ptsTo_merge_w64_to_w128 (a : BitVec 64) (lo hi : BitVec 64) :
    (ptsTo a .full (Val.encodeLE .w64 (.int .w64 lo)) ∗
     ptsTo (a + 8#64) .full (Val.encodeLE .w64 (.int .w64 hi))) ⊢
      ptsTo a .full (Val.encodeLE .w128 (.v128 (hi ++ lo))) := by
  have hLen1 : (Val.encodeLE .w64 (.int .w64 lo)).length = 8 := by simp [Val.encodeLE]
  have hLen2 : (Val.encodeLE .w64 (.int .w64 hi)).length = 8 := by simp [Val.encodeLE]
  have hEq := ptsTo_append (addr := a) (dq := .full)
    (bs1 := Val.encodeLE .w64 (.int .w64 lo))
    (bs2 := Val.encodeLE .w64 (.int .w64 hi)) (by omega)
  rw [hLen1] at hEq
  have hApp : Val.encodeLE .w64 (.int .w64 lo) ++ Val.encodeLE .w64 (.int .w64 hi) =
      Val.encodeLE .w128 (.v128 (hi ++ lo)) := by
    simp only [Val.encodeLE, Val.as64, Val.as128, AtomSep.Pure.leBytes128_append64]
  rw [hApp] at hEq
  exact Entails.of_eq hEq.symm

private theorem ptsTo_split_w128_to_w64 (a : BitVec 64) (v : BitVec 128) :
    ptsTo a .full (Val.encodeLE .w128 (.v128 v)) ⊢
      (ptsTo a .full (Val.encodeLE .w64 (.int .w64 (v.extractLsb' 0 64))) ∗
       ptsTo (a + 8#64) .full (Val.encodeLE .w64 (.int .w64 (v.extractLsb' 64 64)))) := by
  have hApp : Val.encodeLE .w128 (.v128 v) =
      Val.encodeLE .w64 (.int .w64 (v.extractLsb' 0 64)) ++
      Val.encodeLE .w64 (.int .w64 (v.extractLsb' 64 64)) := by
    simp only [Val.encodeLE, Val.as128, Val.as64, leBytes128_eq_append_leBytes64]
  rw [hApp]
  have hLen1 : (Val.encodeLE .w64 (.int .w64 (v.extractLsb' 0 64))).length = 8 := by
    simp [Val.encodeLE]
  have hLen2 : (Val.encodeLE .w64 (.int .w64 (v.extractLsb' 64 64))).length = 8 := by
    simp [Val.encodeLE]
  have hEq := ptsTo_append (addr := a) (dq := .full)
    (bs1 := Val.encodeLE .w64 (.int .w64 (v.extractLsb' 0 64)))
    (bs2 := Val.encodeLE .w64 (.int .w64 (v.extractLsb' 64 64))) (by omega)
  rw [hLen1] at hEq
  exact Entails.of_eq hEq

private theorem leBytes128_getElem (v : BitVec 128) (i : Nat) (hi : i < 16) :
    (leBytes128 v)[i]'(by rw [leBytes128_length]; exact hi) = v.extractLsb' (8 * i) 8 := by
  have hLt : i < (leBytes128 v).length := by rw [leBytes128_length]; exact hi
  have hD : (leBytes128 v).getD i 0#8 = (leBytes128 v)[i]'hLt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt]; rfl
  rw [← hD, getD_leBytes128 v i]
  unfold lane8
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hComm : i * 8 + j = 8 * i + j := by omega
  simp [BitVec.getLsbD_ushiftRight, hj, hComm]

private theorem leBytes128_split_top16 (v : BitVec 128) :
    leBytes128 v = (leBytes128 v).take 14 ++ leBytes16 (v.extractLsb' 112 16) := by
  have hLen1 : ((leBytes128 v).take 14).length = 14 := by simp [leBytes128_length]
  have hLen2 : (leBytes16 (v.extractLsb' 112 16)).length = 2 := by simp [leBytes16]
  apply List.ext_getElem (by simp [leBytes128_length, hLen1, hLen2])
  intro i hi1 hi2
  have hi : i < 16 := by rw [leBytes128_length] at hi1; exact hi1
  rw [leBytes128_getElem v i hi]
  by_cases h14 : i < 14
  · rw [List.getElem_append_left (by omega), List.getElem_take]
    exact (leBytes128_getElem v i hi).symm
  · rw [List.getElem_append_right (by omega)]
    have hSub : i - 14 = 0 ∨ i - 14 = 1 := by omega
    rcases hSub with h0 | h1
    · have hi14 : i = 14 := by omega
      subst hi14
      simp only [hLen1, Nat.sub_self, leBytes16, List.getElem_cons_zero]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp [hj, show j < 16 by omega]
    · have hi15 : i = 15 := by omega
      subst hi15
      simp only [hLen1, show 15 - 14 = 1 from rfl, leBytes16, List.getElem_cons_succ,
        List.getElem_cons_zero]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hAdd : 112 + (8 + j) = 120 + j := by omega
      simp [hj, show 8 + j < 16 by omega, hAdd]

private theorem ptsTo_split_w128_top16 (a : BitVec 64) (v : BitVec 128) :
    ptsTo a .full (Val.encodeLE .w128 (.v128 v)) ⊢
      (ptsTo a .full ((leBytes128 v).take 14) ∗
       ptsTo (a + 14#64) .full (Val.encodeLE .w16 (.int .w16 (v.extractLsb' 112 16)))) := by
  have hApp : Val.encodeLE .w128 (.v128 v) =
      (leBytes128 v).take 14 ++ Val.encodeLE .w16 (.int .w16 (v.extractLsb' 112 16)) := by
    simp only [Val.encodeLE, Val.as128, Val.asInt, ↓reduceDIte, ← leBytes128_split_top16]
  have hLen1 : ((leBytes128 v).take 14).length = 14 := by simp [leBytes128_length]
  have hLen2 : (Val.encodeLE .w16 (.int .w16 (v.extractLsb' 112 16))).length = 2 := by
    simp [Val.encodeLE]
  rw [hApp]
  have hEq := ptsTo_append (addr := a) (dq := .full)
    (bs1 := (leBytes128 v).take 14)
    (bs2 := Val.encodeLE .w16 (.int .w16 (v.extractLsb' 112 16))) (by omega)
  rw [hLen1] at hEq
  exact Entails.of_eq hEq

private theorem ptsTo_merge_w128_top16 (a : BitVec 64) (v : BitVec 128) :
    (ptsTo a .full ((leBytes128 v).take 14) ∗
     ptsTo (a + 14#64) .full (Val.encodeLE .w16 (.int .w16 (v.extractLsb' 112 16)))) ⊢
      ptsTo a .full (Val.encodeLE .w128 (.v128 v)) := by
  have hApp : (leBytes128 v).take 14 ++ Val.encodeLE .w16 (.int .w16 (v.extractLsb' 112 16)) =
      Val.encodeLE .w128 (.v128 v) := by
    simp only [Val.encodeLE, Val.as128, Val.asInt, ↓reduceDIte, ← leBytes128_split_top16]
  have hLen1 : ((leBytes128 v).take 14).length = 14 := by simp [leBytes128_length]
  have hLen2 : (Val.encodeLE .w16 (.int .w16 (v.extractLsb' 112 16))).length = 2 := by
    simp [Val.encodeLE]
  have hEq := ptsTo_append (addr := a) (dq := .full)
    (bs1 := (leBytes128 v).take 14)
    (bs2 := Val.encodeLE .w16 (.int .w16 (v.extractLsb' 112 16))) (by omega)
  rw [hLen1, hApp] at hEq
  exact Entails.of_eq hEq.symm

private theorem leBytes128_split_top8 (v : BitVec 128) :
    leBytes128 v = (leBytes128 v).take 15 ++ [v.extractLsb' 120 8] := by
  have hLen1 : ((leBytes128 v).take 15).length = 15 := by simp [leBytes128_length]
  apply List.ext_getElem (by simp [leBytes128_length, hLen1])
  intro i hi1 hi2
  have hi : i < 16 := by rw [leBytes128_length] at hi1; exact hi1
  rw [leBytes128_getElem v i hi]
  by_cases h15 : i < 15
  · rw [List.getElem_append_left (by omega), List.getElem_take]
    exact (leBytes128_getElem v i hi).symm
  · have hi15 : i = 15 := by omega
    subst hi15
    rw [List.getElem_append_right (by omega)]
    simp [hLen1]

private theorem leBytes128_clear_sign (v : BitVec 128) :
    (leBytes128 v).take 15 ++ [v.extractLsb' 120 8 &&& 0x7f#8] = leBytes128 (f128Abs v) := by
  have hLen1 : ((leBytes128 v).take 15).length = 15 := by simp [leBytes128_length]
  apply List.ext_getElem (by simp [leBytes128_length, hLen1])
  intro i hi1 hi2
  have hi : i < 16 := by rw [leBytes128_length] at hi2; exact hi2
  rw [leBytes128_getElem (f128Abs v) i hi]
  by_cases h15 : i < 15
  · rw [List.getElem_append_left (by omega), List.getElem_take, leBytes128_getElem v i hi]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    unfold f128Abs
    simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_and]
    have hMask : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).getLsbD (8 * i + j) = true := by
      rw [BitVec.getLsbD]
      have hM : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 := by decide
      rw [hM, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    simp [hMask]
  · have hi15 : i = 15 := by omega
    subst hi15
    rw [List.getElem_append_right (by omega)]
    simp only [hLen1, Nat.sub_self, List.getElem_cons_zero]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    unfold f128Abs
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
    have hM128 : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 := by decide
    have hM8 : (0x7f#8 : BitVec 8).toNat = 2 ^ 7 - 1 := by decide
    have hBitEq : (0x7f#8 : BitVec 8).getLsbD j =
        (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).getLsbD (120 + j) := by
      rw [BitVec.getLsbD, BitVec.getLsbD, hM8, hM128, Nat.testBit_two_pow_sub_one,
        Nat.testBit_two_pow_sub_one]
      by_cases h7 : j < 7
      · rw [decide_eq_true h7, decide_eq_true (by omega)]
      · rw [decide_eq_false h7, decide_eq_false (by omega)]
    rw [hBitEq]

private theorem ptsTo_split_w128_top8 (a : BitVec 64) (v : BitVec 128) :
    ptsTo a .full (Val.encodeLE .w128 (.v128 v)) ⊢
      (ptsTo a .full ((leBytes128 v).take 15) ∗
       ptsTo (a + 15#64) .full (Val.encodeLE .w8 (.int .w8 (v.extractLsb' 120 8)))) := by
  have hApp : Val.encodeLE .w128 (.v128 v) =
      (leBytes128 v).take 15 ++ Val.encodeLE .w8 (.int .w8 (v.extractLsb' 120 8)) := by
    simp only [Val.encodeLE, Val.as128, Val.asInt, ↓reduceDIte, ← leBytes128_split_top8]
  have hLen1 : ((leBytes128 v).take 15).length = 15 := by simp [leBytes128_length]
  have hLen2 : (Val.encodeLE .w8 (.int .w8 (v.extractLsb' 120 8))).length = 1 := by
    simp [Val.encodeLE]
  rw [hApp]
  have hEq := ptsTo_append (addr := a) (dq := .full)
    (bs1 := (leBytes128 v).take 15)
    (bs2 := Val.encodeLE .w8 (.int .w8 (v.extractLsb' 120 8))) (by omega)
  rw [hLen1] at hEq
  exact Entails.of_eq hEq

private theorem ptsTo_merge_w128_clear_sign (a : BitVec 64) (v : BitVec 128) :
    (ptsTo a .full ((leBytes128 v).take 15) ∗
     ptsTo (a + 15#64) .full (Val.encodeLE .w8 (.int .w8 (v.extractLsb' 120 8 &&& 0x7f#8)))) ⊢
      ptsTo a .full (Val.encodeLE .w128 (.v128 (f128Abs v))) := by
  have hApp : (leBytes128 v).take 15 ++ Val.encodeLE .w8 (.int .w8 (v.extractLsb' 120 8 &&& 0x7f#8)) =
      Val.encodeLE .w128 (.v128 (f128Abs v)) := by
    simp only [Val.encodeLE, Val.as128, Val.asInt, ↓reduceDIte, leBytes128_clear_sign]
  have hLen1 : ((leBytes128 v).take 15).length = 15 := by simp [leBytes128_length]
  have hLen2 : (Val.encodeLE .w8 (.int .w8 (v.extractLsb' 120 8 &&& 0x7f#8))).length = 1 := by
    simp [Val.encodeLE]
  have hEq := ptsTo_append (addr := a) (dq := .full)
    (bs1 := (leBytes128 v).take 15)
    (bs2 := Val.encodeLE .w8 (.int .w8 (v.extractLsb' 120 8 &&& 0x7f#8))) (by omega)
  rw [hLen1, hApp] at hEq
  exact Entails.of_eq hEq.symm

private theorem f128_top16_exp (x : BitVec 128) :
    (BitVec.zeroExtend 32 (x.extractLsb' 112 16) &&& 0x7fff#32).toNat = (f128Exp x).toNat := by
  have hMask : (0x7fff#32 : BitVec 32).toNat = 2 ^ 15 - 1 := by decide
  unfold f128Exp
  simp only [BitVec.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have h1 : (x.toNat / 2 ^ 112 % 2 ^ 16) % 2 ^ 32 = x.toNat / 2 ^ 112 % 2 ^ 16 :=
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  rw [h1]
  have hMod : x.toNat / 2 ^ 112 % 2 ^ 16 % 2 ^ 15 = x.toNat / 2 ^ 112 % 2 ^ 15 := by
    rw [show (2 ^ 16 : Nat) = 2 ^ 15 * 2 by decide, Nat.mod_mul_right_mod]
  exact hMod

private theorem nat_or_mul_two_pow_eq_add {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, show (a * 2 ^ k).testBit i = (a <<< k).testBit i by rw [Nat.shiftLeft_eq],
    Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hNotGe : ¬ (k ≤ i) := by omega
    simp only [hNotGe, decide_false, Bool.false_and, Bool.false_or]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hPow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hDiv : (a * 2 ^ k + b) / 2 ^ i = a * 2 ^ (k - i) + b / 2 ^ i := by
      rw [Nat.add_comm, hPow, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ i), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_comm]
    have hEven : 2 ∣ a * 2 ^ (k - i) := by
      have h1 : k - i = (k - i - 1) + 1 := by omega
      have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
        conv => lhs; rw [h1, Nat.pow_succ']
      rw [h2, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
      exact Nat.dvd_mul_right 2 _
    rw [hDiv]
    rcases hEven with ⟨q, hq⟩
    rw [hq, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.mul_add_mod]
  · have hb0 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    have hGe : k ≤ i := by omega
    simp only [hb0, Bool.or_false, hGe, decide_true, Bool.true_and]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hPow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    rw [hPow, ← Nat.div_div_eq_div_mul]
    have hDiv : (a * 2 ^ k + b) / 2 ^ k = a := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, Nat.add_zero]
    rw [hDiv]

private theorem f128_top16_sign (x : BitVec 128) :
    (BitVec.zeroExtend 32 (x.extractLsb' 112 16) &&& 0x8000#32) =
      if f128Sign x then 0x8000#32 else 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and]
  by_cases h15 : i = 15
  · subst h15
    have hBit : x.getLsbD 127 = f128Sign x := (f128Sign_eq_msb x).symm
    have hM1 : (0x8000#32 : BitVec 32).getLsbD 15 = true := by decide
    have hZ0 : (0#32 : BitVec 32).getLsbD 15 = false := by decide
    simp only [show (15 : Nat) < 16 by omega, decide_true, Bool.true_and,
      show 112 + 15 = 127 by omega, hBit, hM1, Bool.and_true]
    cases f128Sign x
    · exact hZ0.symm
    · exact hM1.symm
  · have hMask0 : (0x8000#32 : BitVec 32).getLsbD i = false := by
      rw [BitVec.getLsbD]
      have hV : (0x8000#32 : BitVec 32).toNat = 2 ^ 15 := by decide
      rw [hV, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    rw [hMask0, Bool.and_false]
    cases f128Sign x
    · simp
    · simp [hMask0]

private theorem f128_bfxil_sig (x : BitVec 128) :
    (bvInsertBits 0 48 0x1000000000000#64 (x.extractLsb' 64 64)).toNat * 2 ^ 64 +
      (x.extractLsb' 0 64).toNat = 2 ^ 112 + (f128Mant x).toNat := by
  have hHi : (bvInsertBits 0 48 0x1000000000000#64 (x.extractLsb' 64 64)).toNat =
      2 ^ 48 + (x.toNat / 2 ^ 64) % 2 ^ 48 := by
    unfold bvInsertBits
    dsimp only
    have h1 : (0x1000000000000#64 &&& ~~~(BitVec.ofNat 64 (2 ^ 48 - 1) <<< 0)) =
        0x1000000000000#64 := by decide
    rw [h1, BitVec.shiftLeft_zero]
    have hMask : (BitVec.ofNat 64 (2 ^ 48 - 1)).toNat = 2 ^ 48 - 1 := by decide
    have h248 : (0x1000000000000#64 : BitVec 64).toNat = 2 ^ 48 := by decide
    have hAnd : ((x.extractLsb' 64 64) &&& BitVec.ofNat 64 (2 ^ 48 - 1)).toNat =
        (x.toNat / 2 ^ 64) % 2 ^ 48 := by
      rw [BitVec.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod,
        BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      rw [show (2 ^ 64 : Nat) = 2 ^ 48 * 2 ^ 16 by decide, Nat.mod_mul_right_mod]
    rw [BitVec.toNat_or, h248, hAnd]
    have hModLt : (x.toNat / 2 ^ 64) % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
    have hOr := nat_or_mul_two_pow_eq_add (a := 1) hModLt
    simpa only [Nat.one_mul] using hOr
  rw [hHi]
  have hLo : (x.extractLsb' 0 64).toNat = x.toNat % 2 ^ 64 := by
    simp [BitVec.extractLsb'_toNat]
  have hMant : (f128Mant x).toNat = x.toNat % 2 ^ 112 := by
    unfold f128Mant; simp [BitVec.extractLsb'_toNat]
  rw [hLo, hMant, Nat.add_mul]
  have hPow : 2 ^ 48 * 2 ^ 64 = 2 ^ 112 := by decide
  rw [hPow, Nat.add_assoc]
  apply congrArg (2 ^ 112 + ·)
  have hDivMod : x.toNat % (2 ^ 64 * 2 ^ 48) =
      (x.toNat / 2 ^ 64 % 2 ^ 48) * 2 ^ 64 + x.toNat % 2 ^ 64 := by
    have h1 := Nat.div_add_mod (x.toNat % (2 ^ 64 * 2 ^ 48)) (2 ^ 64)
    have hModLo : x.toNat % (2 ^ 64 * 2 ^ 48) % 2 ^ 64 = x.toNat % 2 ^ 64 :=
      Nat.mod_mul_right_mod _ _ _
    have hDiv : x.toNat % (2 ^ 64 * 2 ^ 48) / 2 ^ 64 = x.toNat / 2 ^ 64 % 2 ^ 48 := by
      rw [Nat.mod_mul_right_div_self]
    rw [hModLo, hDiv, Nat.mul_comm] at h1
    exact h1.symm
  rw [show (2 ^ 112 : Nat) = 2 ^ 64 * 2 ^ 48 by decide, hDivMod]

private theorem u128_shl1_props {hi lo : BitVec 64}
    (hLt : hi.toNat * 2 ^ 64 + lo.toNat < 2 ^ 127) :
    let newHi : BitVec 64 := (hi <<< 1) ||| (lo >>> 63)
    let newLo : BitVec 64 := lo <<< 1
    newHi.toNat * 2 ^ 64 + newLo.toNat = 2 * (hi.toNat * 2 ^ 64 + lo.toNat) := by
  intro newHi newLo
  have hHiLt : hi.toNat < 2 ^ 63 := by
    have h2 : 2 ^ 127 = 2 ^ 63 * 2 ^ 64 := by decide
    by_cases h : hi.toNat < 2 ^ 63
    · exact h
    · exfalso
      have hGe : 2 ^ 63 * 2 ^ 64 ≤ hi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
      omega
  have hNewLo : newLo.toNat = (2 * lo.toNat) % 2 ^ 64 := by
    simp only [newLo, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rw [Nat.mul_comm lo.toNat 2]
  have hCarry : (lo >>> 63).toNat = lo.toNat / 2 ^ 63 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hHiShl : (hi <<< 1).toNat = hi.toNat * 2 := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h2 : 2 ^ 64 = 2 ^ 63 * 2 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hNewHi : newHi.toNat = hi.toNat * 2 + lo.toNat / 2 ^ 63 := by
    simp only [newHi, BitVec.toNat_or, hHiShl, hCarry]
    have hLoLt : lo.toNat < 2 ^ 64 := lo.isLt
    have h2 : 2 ^ 64 = 2 ^ 63 * 2 := by decide
    have hCarryLt : lo.toNat / 2 ^ 63 < 2 ^ 1 := by omega
    exact nat_or_mul_two_pow_eq_add (a := hi.toNat) (k := 1) hCarryLt
  rw [hNewHi, hNewLo]
  have hLoLt : lo.toNat < 2 ^ 64 := lo.isLt
  have h264 : 2 ^ 64 = 2 * 2 ^ 63 := by decide
  by_cases hBit : lo.toNat < 2 ^ 63
  · have hq : lo.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt hBit
    have hm : (2 * lo.toNat) % 2 ^ 64 = 2 * lo.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hq, hm, Nat.add_zero, Nat.mul_add, Nat.mul_comm hi.toNat 2, Nat.mul_assoc]
  · have hq : lo.toNat / 2 ^ 63 = 1 := by omega
    have hm : (2 * lo.toNat) % 2 ^ 64 = 2 * lo.toNat - 2 ^ 64 := by
      have hSubLt : 2 * lo.toNat - 2 ^ 64 < 2 ^ 64 := by omega
      conv => lhs; rw [show 2 * lo.toNat = 2 ^ 64 + (2 * lo.toNat - 2 ^ 64) by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hSubLt]
    rw [hq, hm, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_comm hi.toNat 2, Nat.mul_assoc]
    omega

private theorem u128_sub_props {uHi uLo vHi vLo : BitVec 64}
    (hULt : uHi.toNat * 2 ^ 64 + uLo.toNat < 2 ^ 127)
    (hVLt : vHi.toNat * 2 ^ 64 + vLo.toNat < 2 ^ 127) :
    let U := uHi.toNat * 2 ^ 64 + uLo.toNat
    let V := vHi.toNat * 2 ^ 64 + vLo.toNat
    let dLo : BitVec 64 := uLo - vLo
    let borrow : Bool := decide (uLo.toNat < vLo.toNat)
    let dHi : BitVec 64 := uHi - vHi - (if borrow then 1#64 else 0#64)
    (dHi.msb = decide (U < V)) ∧
    (V ≤ U → dHi.toNat * 2 ^ 64 + dLo.toNat = U - V ∧
      ((dHi ||| dLo == 0#64) = decide (U = V))) := by
  intro U V dLo borrow dHi
  have hUHiLt : uHi.toNat < 2 ^ 63 := by
    have h2 : 2 ^ 127 = 2 ^ 63 * 2 ^ 64 := by decide
    by_cases h : uHi.toNat < 2 ^ 63
    · exact h
    · exfalso; have := Nat.mul_le_mul_right (2 ^ 64) (show 2 ^ 63 ≤ uHi.toNat by omega); omega
  have hVHiLt : vHi.toNat < 2 ^ 63 := by
    have h2 : 2 ^ 127 = 2 ^ 63 * 2 ^ 64 := by decide
    by_cases h : vHi.toNat < 2 ^ 63
    · exact h
    · exfalso; have := Nat.mul_le_mul_right (2 ^ 64) (show 2 ^ 63 ≤ vHi.toNat by omega); omega
  have huLoLt : uLo.toNat < 2 ^ 64 := uLo.isLt
  have hvLoLt : vLo.toNat < 2 ^ 64 := vLo.isLt
  have h264 : (2 ^ 64 : Nat) = 2 ^ 63 + 2 ^ 63 := by decide
  have hSubLo : dLo.toNat = if uLo.toNat < vLo.toNat then 2 ^ 64 + uLo.toNat - vLo.toNat else uLo.toNat - vLo.toNat := by
    simp only [dLo, BitVec.toNat_sub]
    split <;> omega
  have hSubHi : dHi.toNat =
      if uHi.toNat < vHi.toNat + (if borrow then 1 else 0) then
        2 ^ 64 + uHi.toNat - (vHi.toNat + (if borrow then 1 else 0))
      else
        uHi.toNat - (vHi.toNat + (if borrow then 1 else 0)) := by
    simp only [dHi, BitVec.toNat_sub]
    cases borrow <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod];
       split <;> omega)
  have hBorrowCmp : (uHi.toNat < vHi.toNat + (if borrow then 1 else 0)) ↔ (U < V) := by
    simp only [U, V, borrow]
    by_cases hLo : uLo.toNat < vLo.toNat
    · simp only [hLo, decide_true, ↓reduceIte]
      constructor
      · intro h
        have hMul : uHi.toNat * 2 ^ 64 ≤ vHi.toNat * 2 ^ 64 :=
          Nat.mul_le_mul_right _ (by omega)
        exact Nat.add_lt_add_of_le_of_lt hMul hLo
      · intro h
        by_cases hGe : vHi.toNat + 1 ≤ uHi.toNat
        · exfalso
          have hMul : vHi.toNat * 2 ^ 64 + 2 ^ 64 ≤ uHi.toNat * 2 ^ 64 := by
            have := Nat.mul_le_mul_right (2 ^ 64) hGe
            rwa [Nat.add_mul, Nat.one_mul] at this
          have h1 : vHi.toNat * 2 ^ 64 + vLo.toNat < vHi.toNat * 2 ^ 64 + 2 ^ 64 :=
            Nat.add_lt_add_left hvLoLt _
          have h2 : uHi.toNat * 2 ^ 64 ≤ uHi.toNat * 2 ^ 64 + uLo.toNat := Nat.le_add_right _ _
          exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_lt h1) (Nat.le_trans hMul h2)) h
        · omega
    · simp only [hLo, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      constructor
      · intro h
        have hMul : uHi.toNat * 2 ^ 64 + 2 ^ 64 ≤ vHi.toNat * 2 ^ 64 := by
          have := Nat.mul_le_mul_right (2 ^ 64) (show uHi.toNat + 1 ≤ vHi.toNat by omega)
          rwa [Nat.add_mul, Nat.one_mul] at this
        have h1 : uHi.toNat * 2 ^ 64 + uLo.toNat < uHi.toNat * 2 ^ 64 + 2 ^ 64 :=
          Nat.add_lt_add_left huLoLt _
        exact Nat.lt_of_lt_of_le h1 (Nat.le_trans hMul (Nat.le_add_right _ _))
      · intro h
        by_cases hGe : vHi.toNat ≤ uHi.toNat
        · exfalso
          have hMul : vHi.toNat * 2 ^ 64 ≤ uHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hGe
          have hGeLo : vLo.toNat ≤ uLo.toNat := by omega
          exact Nat.not_lt.mpr (Nat.add_le_add hMul hGeLo) h
        · omega
  have hMsb : dHi.msb = decide (2 ^ 63 ≤ dHi.toNat) := by
    rw [BitVec.msb_eq_toInt]
    by_cases h : 2 ^ 63 ≤ dHi.toNat
    · have hLt : dHi.toInt < 0 := by
        rw [BitVec.toInt_eq_toNat_cond]
        have hNotLt : ¬ (2 * dHi.toNat < 2 ^ 64) := by omega
        simp only [hNotLt, ↓reduceIte]
        have hdLt : dHi.toNat < 2 ^ 64 := dHi.isLt
        omega
      simp [h, hLt]
    · have hGe : ¬ (dHi.toInt < 0) := by
        rw [BitVec.toInt_eq_toNat_cond]
        have hLt64 : 2 * dHi.toNat < 2 ^ 64 := by omega
        simp only [hLt64, ↓reduceIte]
        omega
      simp [h, hGe]
  constructor
  · rw [hMsb, hSubHi]
    by_cases hCmp : uHi.toNat < vHi.toNat + (if borrow then 1 else 0)
    · have hUV : U < V := hBorrowCmp.mp hCmp
      have hGe63 : 2 ^ 63 ≤ 2 ^ 64 + uHi.toNat - (vHi.toNat + (if borrow then 1 else 0)) := by
        cases borrow <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      simp [hCmp, hUV, hGe63]
    · have hNotUV : ¬ (U < V) := fun h => hCmp (hBorrowCmp.mpr h)
      have hLt63 : ¬ (2 ^ 63 ≤ uHi.toNat - (vHi.toNat + (if borrow then 1 else 0))) := by
        cases borrow <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      simp [hCmp, hNotUV, hLt63]
  · intro hGe
    have hNotCmp : ¬ (uHi.toNat < vHi.toNat + (if borrow then 1 else 0)) :=
      fun h => (Nat.not_lt.mpr hGe) (hBorrowCmp.mp h)
    have hDiff : dHi.toNat * 2 ^ 64 + dLo.toNat = U - V := by
      rw [hSubHi, hSubLo]
      simp only [hNotCmp, ↓reduceIte, U, V, borrow]
      by_cases hLo : uLo.toNat < vLo.toNat
      · simp only [hLo, decide_true, ↓reduceIte]
        have hGeHi : vHi.toNat + 1 ≤ uHi.toNat := by
          simp only [borrow, hLo, decide_true, ↓reduceIte] at hNotCmp; omega
        have h2 : (uHi.toNat - (vHi.toNat + 1)) * 2 ^ 64 + (vHi.toNat * 2 ^ 64 + 2 ^ 64) =
            uHi.toNat * 2 ^ 64 := by
          have := Nat.add_mul (uHi.toNat - (vHi.toNat + 1)) (vHi.toNat + 1) (2 ^ 64)
          rw [Nat.sub_add_cancel hGeHi] at this
          rw [Nat.add_mul, Nat.one_mul] at this
          exact this.symm
        have hLoAdd : (2 ^ 64 + uLo.toNat - vLo.toNat) + vLo.toNat = 2 ^ 64 + uLo.toNat := by omega
        apply Nat.eq_sub_of_add_eq
        calc (uHi.toNat - (vHi.toNat + 1)) * 2 ^ 64 + (2 ^ 64 + uLo.toNat - vLo.toNat) +
              (vHi.toNat * 2 ^ 64 + vLo.toNat)
            = (uHi.toNat - (vHi.toNat + 1)) * 2 ^ 64 + vHi.toNat * 2 ^ 64 +
              ((2 ^ 64 + uLo.toNat - vLo.toNat) + vLo.toNat) := by ac_rfl
          _ = (uHi.toNat - (vHi.toNat + 1)) * 2 ^ 64 + (vHi.toNat * 2 ^ 64 + 2 ^ 64) +
              uLo.toNat := by rw [hLoAdd]; ac_rfl
          _ = uHi.toNat * 2 ^ 64 + uLo.toNat := by rw [h2]
      · simp only [hLo, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hGeHi : vHi.toNat ≤ uHi.toNat := by
          simp only [borrow, hLo, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hNotCmp
          omega
        have h2 : (uHi.toNat - vHi.toNat) * 2 ^ 64 + vHi.toNat * 2 ^ 64 = uHi.toNat * 2 ^ 64 := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hGeHi]
        have hLoAdd : (uLo.toNat - vLo.toNat) + vLo.toNat = uLo.toNat := by omega
        apply Nat.eq_sub_of_add_eq
        calc (uHi.toNat - vHi.toNat) * 2 ^ 64 + (uLo.toNat - vLo.toNat) +
              (vHi.toNat * 2 ^ 64 + vLo.toNat)
            = ((uHi.toNat - vHi.toNat) * 2 ^ 64 + vHi.toNat * 2 ^ 64) +
              ((uLo.toNat - vLo.toNat) + vLo.toNat) := by ac_rfl
          _ = uHi.toNat * 2 ^ 64 + uLo.toNat := by rw [h2, hLoAdd]
    refine ⟨hDiff, ?_⟩
    by_cases hEq : U = V
    · have hD0 : dHi.toNat * 2 ^ 64 + dLo.toNat = 0 := by rw [hDiff, hEq, Nat.sub_self]
      have hHi0 : dHi = 0#64 := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_zero]
        by_cases h0 : dHi.toNat = 0
        · exact h0
        · exfalso
          have h1 : 1 * 2 ^ 64 ≤ dHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
          have hPos : 0 < 1 * 2 ^ 64 := by decide
          omega)
      have hLo0 : dLo = 0#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_zero]; omega)
      rw [hHi0, hLo0, decide_eq_true hEq]; rfl
    · have hNe : dHi ||| dLo ≠ 0#64 := by
        intro hc
        have hHi0 : dHi = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i _
          have h := congrArg (fun v : BitVec 64 => v.getLsbD i) hc
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h
          rw [BitVec.getLsbD_zero]; exact h.1
        have hLo0 : dLo = 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i _
          have h := congrArg (fun v : BitVec 64 => v.getLsbD i) hc
          simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h
          rw [BitVec.getLsbD_zero]; exact h.2
        rw [hHi0, hLo0, BitVec.toNat_zero, Nat.zero_mul, Nat.add_zero] at hDiff
        omega
      rw [beq_false_of_ne hNe, decide_eq_false hEq]

private theorem f128_pack_bfi (sx : Bool) {uHi uLo : BitVec 64} {e : Nat}
    (hULo : 2 ^ 112 ≤ uHi.toNat * 2 ^ 64 + uLo.toNat)
    (hUHi : uHi.toNat * 2 ^ 64 + uLo.toNat < 2 ^ 113)
    (hELo : 1 ≤ e) (hEHi : e ≤ 32766) :
    let top : BitVec 32 := (if sx then 0x8000#32 else 0#32) ||| BitVec.ofNat 32 e
    bvInsertBits 48 16 uHi (BitVec.zeroExtend 64 top) ++ uLo =
      BitVec.ofNat 128 (fpFormat128.packNat sx e (uHi.toNat * 2 ^ 64 + uLo.toNat - 2 ^ 112)) := by
  intro top
  have hUHiLo : 2 ^ 48 ≤ uHi.toNat := by
    have h2 : 2 ^ 112 = 2 ^ 48 * 2 ^ 64 := by decide
    have huLoLt : uLo.toNat < 2 ^ 64 := uLo.isLt
    by_cases h : 2 ^ 48 ≤ uHi.toNat
    · exact h
    · exfalso
      have hMul : uHi.toNat * 2 ^ 64 + 2 ^ 64 ≤ 2 ^ 48 * 2 ^ 64 := by
        have := Nat.mul_le_mul_right (2 ^ 64) (show uHi.toNat + 1 ≤ 2 ^ 48 by omega)
        rwa [Nat.add_mul, Nat.one_mul] at this
      omega
  have hUHiHi : uHi.toNat < 2 ^ 49 := by
    have h2 : 2 ^ 113 = 2 ^ 49 * 2 ^ 64 := by decide
    by_cases h : uHi.toNat < 2 ^ 49
    · exact h
    · exfalso
      have hMul : 2 ^ 49 * 2 ^ 64 ≤ uHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
      omega
  have hMantEq : uHi.toNat * 2 ^ 64 + uLo.toNat - 2 ^ 112 =
      (uHi.toNat - 2 ^ 48) * 2 ^ 64 + uLo.toNat := by
    have h1 : (uHi.toNat - 2 ^ 48) * 2 ^ 64 + 2 ^ 48 * 2 ^ 64 = uHi.toNat * 2 ^ 64 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hUHiLo]
    have h2 : 2 ^ 48 * 2 ^ 64 = 2 ^ 112 := by decide
    omega
  have hHiLow48 : uHi.toNat % 2 ^ 48 = uHi.toNat - 2 ^ 48 := by
    have h249 : 2 ^ 49 = 2 ^ 48 + 2 ^ 48 := by decide
    have hSubLt : uHi.toNat - 2 ^ 48 < 2 ^ 48 := by omega
    conv => lhs; rw [show uHi.toNat = 2 ^ 48 + (uHi.toNat - 2 ^ 48) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hSubLt]
  have hELt : e < 2 ^ 15 := by omega
  have hTopVal : top.toNat = (if sx then 2 ^ 15 else 0) + e := by
    simp only [top, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show e < 2 ^ 32 by omega)]
    cases sx
    · simp
    · simp only [↓reduceIte]
      have h8000 : (0x8000#32 : BitVec 32).toNat = 2 ^ 15 := by decide
      rw [h8000]
      simpa only [Nat.one_mul] using nat_or_mul_two_pow_eq_add (a := 1) hELt
  have hBfi : (bvInsertBits 48 16 uHi (BitVec.zeroExtend 64 top)).toNat =
      ((if sx then 2 ^ 15 else 0) + e) * 2 ^ 48 + (uHi.toNat - 2 ^ 48) := by
    unfold bvInsertBits
    dsimp only
    have hMaskLo : (~~~(BitVec.ofNat 64 (2 ^ 16 - 1) <<< 48)).toNat = 2 ^ 48 - 1 := by decide
    have hMaskTop : (BitVec.ofNat 64 (2 ^ 16 - 1)).toNat = 2 ^ 16 - 1 := by decide
    have hTopLt : top.toNat < 2 ^ 16 := by cases sx <;> simp [hTopVal] <;> omega
    have hPart1 : (uHi &&& ~~~(BitVec.ofNat 64 (2 ^ 16 - 1) <<< 48)).toNat = uHi.toNat - 2 ^ 48 := by
      rw [BitVec.toNat_and, hMaskLo, Nat.and_two_pow_sub_one_eq_mod, hHiLow48]
    have hPart2 : ((BitVec.zeroExtend 64 top &&& BitVec.ofNat 64 (2 ^ 16 - 1)) <<< 48).toNat =
        ((if sx then 2 ^ 15 else 0) + e) * 2 ^ 48 := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, hMaskTop, Nat.and_two_pow_sub_one_eq_mod,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hTopLt (by decide)),
        Nat.mod_eq_of_lt hTopLt, hTopVal, Nat.shiftLeft_eq]
      have hLt64 : ((if sx then 2 ^ 15 else 0) + e) * 2 ^ 48 < 2 ^ 64 := by
        have hPow : 2 ^ 16 * 2 ^ 48 = 2 ^ 64 := by decide
        have hLt16 : (if sx then 2 ^ 15 else 0) + e < 2 ^ 16 := by cases sx <;> simp <;> omega
        calc ((if sx then 2 ^ 15 else 0) + e) * 2 ^ 48
            < 2 ^ 16 * 2 ^ 48 := Nat.mul_lt_mul_of_pos_right hLt16 (Nat.two_pow_pos 48)
          _ = 2 ^ 64 := hPow
      exact Nat.mod_eq_of_lt hLt64
    rw [BitVec.toNat_or, hPart1, hPart2, Nat.or_comm]
    have hRemLt : uHi.toNat - 2 ^ 48 < 2 ^ 48 := by
      have h249 : 2 ^ 49 = 2 ^ 48 + 2 ^ 48 := by decide
      omega
    exact nat_or_mul_two_pow_eq_add hRemLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, hBfi, hMantEq, BitVec.toNat_ofNat]
  have hMantLt : (uHi.toNat - 2 ^ 48) * 2 ^ 64 + uLo.toNat < 2 ^ 112 := by
    rw [← hMantEq]
    have h213 : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by decide
    exact Nat.sub_lt_left_of_lt_add hULo (h213 ▸ hUHi)
  have h15 : (1 : Nat) <<< 15 = 2 ^ 15 := by decide
  have h112 : (1 : Nat) <<< 112 = 2 ^ 112 := by decide
  have h127 : (1 : Nat) <<< (15 + 112) = 2 ^ 127 := by decide
  have hPackVal : fpFormat128.packNat sx e ((uHi.toNat - 2 ^ 48) * 2 ^ 64 + uLo.toNat) =
      ((if sx then 2 ^ 15 else 0) + e) * 2 ^ 112 + ((uHi.toNat - 2 ^ 48) * 2 ^ 64 + uLo.toNat) := by
    unfold AsmCore.FpFormat.packNat fpFormat128
    dsimp only
    rw [h15, h112, h127, Nat.mod_eq_of_lt hELt, Nat.mod_eq_of_lt hMantLt, Nat.shiftLeft_eq]
    have hOr1 : (if sx = true then 2 ^ 127 else 0) ||| e * 2 ^ 112 =
        ((if sx then 2 ^ 15 else 0) + e) * 2 ^ 112 := by
      cases sx
      · simp
      · simp only [↓reduceIte]
        have hPow : 2 ^ 127 = 1 * 2 ^ 127 := (Nat.one_mul _).symm
        have hEMulLt : e * 2 ^ 112 < 2 ^ 127 := by
          have hP : 2 ^ 15 * 2 ^ 112 = 2 ^ 127 := by decide
          calc e * 2 ^ 112 < 2 ^ 15 * 2 ^ 112 := Nat.mul_lt_mul_of_pos_right hELt (Nat.two_pow_pos 112)
            _ = 2 ^ 127 := hP
        rw [hPow, nat_or_mul_two_pow_eq_add hEMulLt, Nat.one_mul,
          show 2 ^ 127 = 2 ^ 15 * 2 ^ 112 by decide, ← Nat.add_mul]
    rw [hOr1]
    exact nat_or_mul_two_pow_eq_add hMantLt
  rw [hPackVal]
  have hSumLt128 : ((if sx then 2 ^ 15 else 0) + e) * 2 ^ 112 +
      ((uHi.toNat - 2 ^ 48) * 2 ^ 64 + uLo.toNat) < 2 ^ 128 := by
    have hLe : (if sx then 2 ^ 15 else 0) + e ≤ 2 ^ 16 - 1 := by cases sx <;> simp <;> omega
    have hMul : ((if sx then 2 ^ 15 else 0) + e) * 2 ^ 112 ≤ (2 ^ 16 - 1) * 2 ^ 112 :=
      Nat.mul_le_mul_right _ hLe
    have hEq128 : (2 ^ 16 - 1) * 2 ^ 112 + 2 ^ 112 = 2 ^ 128 := by decide
    exact hEq128 ▸ Nat.add_lt_add_of_le_of_lt hMul hMantLt
  rw [Nat.mod_eq_of_lt hSumLt128, Nat.shiftLeft_eq, nat_or_mul_two_pow_eq_add uLo.isLt]
  have hPow : 2 ^ 48 * 2 ^ 64 = 2 ^ 112 := by decide
  rw [Nat.add_mul, Nat.mul_assoc, hPow, Nat.add_assoc]

end BitHelpers

section V5Proof

open AtomSep.Pure ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.F128Fmodf128ImplV4
open VerifiedLibraries.Musl.Generated.F128Fmodf128V4

private def fmodImplSym : SymId := 8

private def fmodImplSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cst16ZeroCanonId
  | 1 => pl.symAddr "__eqtf2"
  | 2 => pl.symAddr "__multf3"
  | 3 => pl.symAddr "__divtf3"
  | 4 => pl.symAddr "__unordtf2"
  | 5 => pl.symAddr "__letf2"
  | 6 => pl.atomAddr cst16Pow2_120CanonId
  | 7 => pl.atomAddr cst16Pow2_neg120CanonId
  | 8 => pl.atomAddr fmodf128ImplCanonAtom.id
  | _ => 0#64

private def fmodImplStackOf (eqStack leStack unordStack mulStack divStack : Nat) : SymId → Nat
  | 1 => eqStack
  | 2 => mulStack
  | 3 => divStack
  | 4 => unordStack
  | 5 => leStack
  | 8 => fmodf128ImplStackNeed eqStack leStack unordStack mulStack divStack
  | _ => 0

private def fmodCmpLeV4Spec : V4CallSpec SepProp where
  cc := 1
  pre args := ⌜∃ a b : BitVec 128, args = [.v128 a, .v128 b]⌝
  post args rets :=
    match args, rets with
    | [.v128 a, .v128 b], [.int .w64 r] => ⌜BitVec.truncate 32 r = f128CmpLe a b⌝
    | _, _ => ⌜False⌝

private def fmodUnordV4Spec : V4CallSpec SepProp where
  cc := 1
  pre args := ⌜∃ a b : BitVec 128, args = [.v128 a, .v128 b]⌝
  post args rets :=
    match args, rets with
    | [.v128 a, .v128 b], [.int .w64 r] => ⌜r = f128Unord a b⌝
    | _, _ => ⌜False⌝

private def fmodMulV4Spec : V4CallSpec SepProp where
  cc := 2
  pre args := ⌜∃ a b : BitVec 128, args = [.v128 a, .v128 b]⌝
  post args rets :=
    match args, rets with
    | [.v128 a, .v128 b], [.v128 r] => ⌜FmodMulDomain a b → F128ResultEq (f128Mul a b) r⌝
    | _, _ => ⌜False⌝

private def fmodDivV4Spec : V4CallSpec SepProp where
  cc := 2
  pre args := ⌜∃ a b : BitVec 128, args = [.v128 a, .v128 b]⌝
  post args rets :=
    match args, rets with
    | [.v128 a, .v128 b], [.v128 r] => ⌜FmodDivDomain a b → F128ResultEq (f128Div a b) r⌝
    | _, _ => ⌜False⌝

private def fmodImplV4Spec (_pl : LinkPlacement) : V4CallSpec SepProp where
  cc := 0
  pre args := ⌜∃ a b : BitVec 128, args = [.v128 a, .v128 b]⌝
  post args rets :=
    match args, rets with
    | [.v128 a, .v128 b], [.v128 r] => ⌜F128FmodRel a b r⌝
    | _, _ => ⌜False⌝

private def fmodImplExt (pl : LinkPlacement) : Arm64EnvCtx :=
  (((((Arm64EnvCtx.empty (fmodImplSymAddr pl) fmodf128Impl_ccTable).withCall 1 1 fmodCmpLeV4Spec)
    |>.withCall 2 2 fmodMulV4Spec)
    |>.withCall 3 2 fmodDivV4Spec)
    |>.withCall 4 1 fmodUnordV4Spec)
    |>.withCall 5 1 fmodCmpLeV4Spec

private def fmodImplProg : MidProg :=
  MidProg.add MidProg.empty fmodImplSym
    { fn := fmodf128Impl_l2, cc := 0,
      abPred := FrameChunksAbLayout fmodf128Impl_hints.frameSize fmodf128Impl_hints.chunks }

private theorem fmodImplProg_fns_1 : fmodImplProg.fns 1 = none := by
  unfold fmodImplProg; rw [MidProg.lookup_add_ne _ _ (by decide), MidProg.lookup_empty]
private theorem fmodImplProg_fns_2 : fmodImplProg.fns 2 = none := by
  unfold fmodImplProg; rw [MidProg.lookup_add_ne _ _ (by decide), MidProg.lookup_empty]
private theorem fmodImplProg_fns_3 : fmodImplProg.fns 3 = none := by
  unfold fmodImplProg; rw [MidProg.lookup_add_ne _ _ (by decide), MidProg.lookup_empty]
private theorem fmodImplProg_fns_4 : fmodImplProg.fns 4 = none := by
  unfold fmodImplProg; rw [MidProg.lookup_add_ne _ _ (by decide), MidProg.lookup_empty]
private theorem fmodImplProg_fns_5 : fmodImplProg.fns 5 = none := by
  unfold fmodImplProg; rw [MidProg.lookup_add_ne _ _ (by decide), MidProg.lookup_empty]

private theorem fmodImplExt_calls_1 (pl : LinkPlacement) :
    (fmodImplExt pl).calls 1 1 fmodCmpLeV4Spec :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
private theorem fmodImplExt_calls_2 (pl : LinkPlacement) :
    (fmodImplExt pl).calls 2 2 fmodMulV4Spec :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
private theorem fmodImplExt_calls_3 (pl : LinkPlacement) :
    (fmodImplExt pl).calls 3 2 fmodDivV4Spec :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
private theorem fmodImplExt_calls_4 (pl : LinkPlacement) :
    (fmodImplExt pl).calls 4 1 fmodUnordV4Spec :=
  Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
private theorem fmodImplExt_calls_5 (pl : LinkPlacement) :
    (fmodImplExt pl).calls 5 1 fmodCmpLeV4Spec :=
  Or.inl ⟨rfl, rfl, rfl⟩

private theorem sep_pure_left_elim {φ : Prop} {F Q : SepProp} (h : φ → (F ⊢ Q)) :
    (⌜φ⌝ ∗ F) ⊢ Q :=
  sepTree_extract_pure (.node (.leaf ⌜φ⌝) (.leaf F)) (.leaf F) φ Q rfl h

private theorem wpProgOps_call_fmodEq
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {F : SepProp} {a b : BitVec 128}
    (hArgs : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : ∀ r : BitVec 64, BitVec.truncate 32 r = f128CmpLe a b →
      F ⊢ wpOps (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o)
          rest (.int .w64 r :: env) k) :
    F ⊢ wpOps (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call 1 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (hNone := fmodImplProg_fns_1)
    (hExt := fmodImplExt_calls_1 pl) (F := F) ?_ ?_
  · rw [hArgs]; dsimp only [fmodCmpLeV4Spec]
    exact Entails.trans (by sep_perm : F ⊢ (emp ∗ F)) (sepConj_mono_left _ (pure_intro ⟨a, b, rfl⟩))
  · intro rets; rw [hArgs]
    match rets with
    | [.int .w64 r] =>
      dsimp only [fmodCmpLeV4Spec, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
      exact sep_pure_left_elim fun hr => hCont r hr
    | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
    | .int .w64 _ :: _ :: _ | .bool _ :: _ | .v128 _ :: _ =>
      dsimp only [fmodCmpLeV4Spec]
      exact sep_pure_left_elim fun h => False.elim h

private theorem wpProgOps_call_fmodLe
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {F : SepProp} {a b : BitVec 128}
    (hArgs : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : ∀ r : BitVec 64, BitVec.truncate 32 r = f128CmpLe a b →
      F ⊢ wpOps (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o)
          rest (.int .w64 r :: env) k) :
    F ⊢ wpOps (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call 5 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (hNone := fmodImplProg_fns_5)
    (hExt := fmodImplExt_calls_5 pl) (F := F) ?_ ?_
  · rw [hArgs]; dsimp only [fmodCmpLeV4Spec]
    exact Entails.trans (by sep_perm : F ⊢ (emp ∗ F)) (sepConj_mono_left _ (pure_intro ⟨a, b, rfl⟩))
  · intro rets; rw [hArgs]
    match rets with
    | [.int .w64 r] =>
      dsimp only [fmodCmpLeV4Spec, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
      exact sep_pure_left_elim fun hr => hCont r hr
    | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
    | .int .w64 _ :: _ :: _ | .bool _ :: _ | .v128 _ :: _ =>
      dsimp only [fmodCmpLeV4Spec]
      exact sep_pure_left_elim fun h => False.elim h

private theorem wpProgOps_call_fmodUnord
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {F : SepProp} {a b : BitVec 128}
    (hArgs : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : ∀ r : BitVec 64, r = f128Unord a b →
      F ⊢ wpOps (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o)
          rest (.int .w64 r :: env) k) :
    F ⊢ wpOps (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call 4 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (hNone := fmodImplProg_fns_4)
    (hExt := fmodImplExt_calls_4 pl) (F := F) ?_ ?_
  · rw [hArgs]; dsimp only [fmodUnordV4Spec]
    exact Entails.trans (by sep_perm : F ⊢ (emp ∗ F)) (sepConj_mono_left _ (pure_intro ⟨a, b, rfl⟩))
  · intro rets; rw [hArgs]
    match rets with
    | [.int .w64 r] =>
      dsimp only [fmodUnordV4Spec, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
      exact sep_pure_left_elim fun hr => hCont r hr
    | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _
    | .int .w64 _ :: _ :: _ | .bool _ :: _ | .v128 _ :: _ =>
      dsimp only [fmodUnordV4Spec]
      exact sep_pure_left_elim fun h => False.elim h

private theorem wpProgOps_call_fmodMul
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {F : SepProp} {a b : BitVec 128}
    (hArgs : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : ∀ r : BitVec 128, (FmodMulDomain a b → F128ResultEq (f128Mul a b) r) →
      F ⊢ wpOps (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o)
          rest (.v128 r :: env) k) :
    F ⊢ wpOps (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call 2 2 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (hNone := fmodImplProg_fns_2)
    (hExt := fmodImplExt_calls_2 pl) (F := F) ?_ ?_
  · rw [hArgs]; dsimp only [fmodMulV4Spec]
    exact Entails.trans (by sep_perm : F ⊢ (emp ∗ F)) (sepConj_mono_left _ (pure_intro ⟨a, b, rfl⟩))
  · intro rets; rw [hArgs]
    match rets with
    | [.v128 r] =>
      dsimp only [fmodMulV4Spec, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
      exact sep_pure_left_elim fun hr => hCont r hr
    | [] | .int _ _ :: _ | .bool _ :: _ | .v128 _ :: _ :: _ =>
      dsimp only [fmodMulV4Spec]
      exact sep_pure_left_elim fun h => False.elim h

private theorem wpProgOps_call_fmodDiv
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {F : SepProp} {a b : BitVec 128}
    (hArgs : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : ∀ r : BitVec 128, (FmodDivDomain a b → F128ResultEq (f128Div a b) r) →
      F ⊢ wpOps (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o)
          rest (.v128 r :: env) k) :
    F ⊢ wpOps (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call 3 2 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (hNone := fmodImplProg_fns_3)
    (hExt := fmodImplExt_calls_3 pl) (F := F) ?_ ?_
  · rw [hArgs]; dsimp only [fmodDivV4Spec]
    exact Entails.trans (by sep_perm : F ⊢ (emp ∗ F)) (sepConj_mono_left _ (pure_intro ⟨a, b, rfl⟩))
  · intro rets; rw [hArgs]
    match rets with
    | [.v128 r] =>
      dsimp only [fmodDivV4Spec, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
      exact sep_pure_left_elim fun hr => hCont r hr
    | [] | .int _ _ :: _ | .bool _ :: _ | .v128 _ :: _ :: _ =>
      dsimp only [fmodDivV4Spec]
      exact sep_pure_left_elim fun h => False.elim h

private theorem fmodImpl_progArch_symAddr_0 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
      { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr (fmodImplExt pl) 0 =
      pl.atomAddr cst16ZeroCanonId := rfl

private theorem fmodImpl_progArch_symAddr_6 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
      { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr (fmodImplExt pl) 6 =
      pl.atomAddr cst16Pow2_120CanonId := rfl

private theorem fmodImpl_progArch_symAddr_7 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
      { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr (fmodImplExt pl) 7 =
      pl.atomAddr cst16Pow2_neg120CanonId := rfl

private theorem fmod_cst16Zero_decode :
    Val.decodeLE .w128 (List.take MemW.w128.bytes (List.drop 0 cst16ZeroCanonAtom.bytes)) =
      .v128 0#128 := by decide

private theorem fmod_cst16Pow2_120_decode :
    Val.decodeLE .w128 (List.take MemW.w128.bytes (List.drop 0 cst16Pow2_120CanonAtom.bytes)) =
      .v128 f128Pow2_120 := by decide

private theorem fmod_cst16Pow2_neg120_decode :
    Val.decodeLE .w128 (List.take MemW.w128.bytes (List.drop 0 cst16Pow2_neg120CanonAtom.bytes)) =
      .v128 f128Pow2_neg120 := by decide

private theorem bv64_and_sign_ne_zero (x : BitVec 64) :
    ((x &&& 0x8000000000000000#64) != 0#64) = x.msb := by
  have hMask : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 := by decide
  rw [BitVec.msb_eq_getLsbD_last]
  have hLast : (64 - 1 : Nat) = 63 := rfl
  rw [hLast]
  by_cases h : x.getLsbD 63 = true
  · have hNe : x &&& 0x8000000000000000#64 ≠ 0#64 := by
      intro hc
      have hbit := congrArg (fun v : BitVec 64 => v.getLsbD 63) hc
      have hm : (0x8000000000000000#64 : BitVec 64).getLsbD 63 = true := by decide
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, h, hm] at hbit
      exact absurd hbit (by decide)
    rw [h, bne_iff_ne.mpr hNe]
  · have hF : x.getLsbD 63 = false := by cases h1 : x.getLsbD 63 <;> simp_all
    have hEq : x &&& 0x8000000000000000#64 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases h63 : i = 63
      · subst h63; rw [hF]; rfl
      · have hm : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
          rw [BitVec.getLsbD, hMask, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
        rw [hm, Bool.and_false]
    rw [hF, hEq]; rfl

private theorem bv64_ushiftRight_48_eq_zero_iff (uHi uLo : BitVec 64) :
    (uHi >>> 48#64 == 0#64) = decide (uHi.toNat * 2 ^ 64 + uLo.toNat < 2 ^ 112) := by
  have huLoLt : uLo.toNat < 2 ^ 64 := uLo.isLt
  have h2 : 2 ^ 112 = 2 ^ 48 * 2 ^ 64 := by decide
  have hShift : (uHi >>> 48#64).toNat = uHi.toNat / 2 ^ 48 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hIff : (uHi >>> 48#64 = 0#64) ↔ uHi.toNat < 2 ^ 48 := by
    constructor
    · intro h
      have h0 : uHi.toNat / 2 ^ 48 = 0 := by rw [← hShift, h]; rfl
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 48)).mp h0
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [hShift, Nat.div_eq_of_lt h]; rfl
  have hIff2 : uHi.toNat < 2 ^ 48 ↔ uHi.toNat * 2 ^ 64 + uLo.toNat < 2 ^ 112 := by
    constructor
    · intro h
      have hMul : uHi.toNat * 2 ^ 64 + 2 ^ 64 ≤ 2 ^ 48 * 2 ^ 64 := by
        have := Nat.mul_le_mul_right (2 ^ 64) (show uHi.toNat + 1 ≤ 2 ^ 48 by omega)
        rwa [Nat.add_mul, Nat.one_mul] at this
      rw [h2]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left huLoLt _) hMul
    · intro h
      by_cases hLt : uHi.toNat < 2 ^ 48
      · exact hLt
      · exfalso
        have hMul : 2 ^ 48 * 2 ^ 64 ≤ uHi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
        rw [h2] at h
        exact Nat.not_lt.mpr (Nat.le_trans hMul (Nat.le_add_right _ _)) h
  by_cases h : uHi.toNat * 2 ^ 64 + uLo.toNat < 2 ^ 112
  · have hEq : uHi >>> 48#64 = 0#64 := hIff.mpr (hIff2.mpr h)
    rw [hEq, beq_self_eq_true, decide_eq_true h]
  · have hNe : uHi >>> 48#64 ≠ 0#64 := fun heq => h (hIff2.mp (hIff.mp heq))
    rw [beq_false_of_ne hNe, decide_eq_false h]

private theorem block1_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (kRet : List Val → SepProp)
    (a b : BitVec 128) (F : SepProp)
    (hRet : ∀ r1 r2 : BitVec 128,
      (FmodMulDomain a b → F128ResultEq (f128Mul a b) r1) →
      (FmodDivDomain r1 r1 → F128ResultEq (f128Div r1 r1) r2) →
      (ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
       ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 b)) ∗ F) ⊢ kRet [.v128 r2]) :
    (ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
     ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 b)) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
        kRet kRet (fun o _ => onExit o) 1 [] := by
  prog_steps_block
  refine wpProgOps_call_fmodMul rfl fun r1 hr1 => ?_
  prog_steps_block
  refine wpProgOps_call_fmodDiv rfl fun r2 hr2 => ?_
  prog_steps_block
  rw [BitVec.or_self] at hr2
  exact Entails.trans (by sep_perm) (hRet r1 r2 hr1 hr2)

private theorem block26_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (kRet : List Val → SepProp)
    (a : BitVec 128) (F : SepProp)
    (hRet : ∀ r : BitVec 128, F128ResultEq (f128Mul a 0#128) r →
      (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗ F) ⊢ kRet [.v128 r]) :
    (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
        kRet kRet (fun o _ => onExit o) 26 [.v128 a] := by
  prog_steps_block
  refine wpProgOps_call_fmodMul rfl fun r hr => ?_
  have hr := hr (Or.inr (Or.inl (by decide)))
  prog_steps_block
  exact Entails.trans (by sep_perm) (hRet r hr)

private theorem bv32_toInt_ofInt_eq {e : Int} (hLo : -2 ^ 31 ≤ e) (hHi : e < 2 ^ 31) :
    (BitVec.ofInt 32 e).toInt = e := by
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  dsimp only
  have hMod32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
  rw [hMod32]
  by_cases h0 : 0 ≤ e
  · have hm : e % 4294967296 = e := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm]; split <;> omega
  · have hm : e % 4294967296 = e + 4294967296 := by
      have : e = (-1) * 4294967296 + (e + 4294967296) := by omega
      conv => lhs; rw [this]
      rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hm]; split <;> omega

private theorem block24_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (postRet : List Val → SepProp)
    (a : BitVec 128) (uHi uLo : BitVec 64) (e : Int) (F : SepProp)
    (hULo : 2 ^ 112 ≤ uHi.toNat * 2 ^ 64 + uLo.toNat)
    (hUHi : uHi.toNat * 2 ^ 64 + uLo.toNat < 2 ^ 113)
    (hELo : -111 ≤ e) (hEHi : e ≤ 32766)
    (hRet : ∀ r : BitVec 128,
      r = BitVec.ofNat 128
        (fpRoundDyadicRN fpFormat128 (f128Sign a) (uHi.toNat * 2 ^ 64 + uLo.toNat) (e - 16495) false) →
      (ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
       ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes ∗ F) ⊢
        |==> postRet [.v128 r]) :
    (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
     ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 104#64) 8 ∗
     ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
        (fun rets => |==> postRet rets) (fun rets => |==> postRet rets) (fun o _ => onExit o) 24
        [.int .w64 (BitVec.zeroExtend 64 (a.extractLsb' 112 16)),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 e)),
         .int .w64 uLo, .int .w64 uHi] := by
  have hTruncTop : BitVec.truncate 32 (BitVec.zeroExtend 64 (a.extractLsb' 112 16)) =
      BitVec.zeroExtend 32 (a.extractLsb' 112 16) := by
    apply BitVec.eq_of_toNat_eq; simp
  have hSignBits : BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x8000#32 =
      if f128Sign a then 0x8000#32 else 0#32 := f128_top16_sign a
  have hSle : (BitVec.ofInt 32 e).sle 0#32 = decide (e ≤ 0) := by
    rw [BitVec.sle_eq_decide, bv32_toInt_ofInt_eq (by omega) (by omega)]; rfl
  prog_steps_block
  rw [hTruncTop, hSignBits, hSle]
  by_cases hLe0 : e ≤ 0
  · simp only [hLe0, decide_true, ↓reduceIte]
    -- Block 28: subnormal pack (`e + 120 ∈ [9, 120]`) + `__multf3(q0, 2^-120)`
    prog_steps_block
    have hE120 : BitVec.ofInt 32 e + 120#32 = BitVec.ofNat 32 (e + 120).toNat := by
      have hAdd : BitVec.ofInt 32 e + BitVec.ofInt 32 120 = BitVec.ofInt 32 (e + 120) :=
        (BitVec.ofInt_add (n := 32) e 120).symm
      change BitVec.ofInt 32 e + BitVec.ofInt 32 120 = BitVec.ofNat 32 (e + 120).toNat
      rw [hAdd]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      have hMod : (e + 120) % ((2 ^ 32 : Nat) : Int) = e + 120 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hMod]; omega
    rw [hE120]
    have hMerge80 : ab 0 + 88#64 = (ab 0 + 80#64) + 8#64 := by bv_omega
    rw [hMerge80]
    let hi80 : BitVec 64 := bvInsertBits 48 16 uHi
      (BitVec.zeroExtend 64 (BitVec.ofNat 32 (e + 120).toNat |||
        if f128Sign a = true then 32768#32 else 0#32))
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w64 (.int .w64 uLo)) ∗
          ptsTo ((ab 0 + 80#64) + 8#64) .full (Val.encodeLE .w64 (.int .w64 hi80))) ∗
         (ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 104#64) 8 ∗
          ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes ∗ F))) ?_
    refine Entails.trans (sepConj_mono_left _ (ptsTo_merge_w64_to_w128 (ab 0 + 80#64) uLo hi80)) ?_
    prog_steps_block
    rw [fmodImpl_progArch_symAddr_7]
    prog_steps_block
    rw [fmod_cst16Pow2_neg120_decode]
    refine wpProgOps_call_fmodMul rfl fun r hr => ?_
    have hr := hr (Or.inr (Or.inl (by decide)))
    prog_steps_block
    have hComm : BitVec.ofNat 32 (e + 120).toNat ||| (if f128Sign a then 0x8000#32 else 0#32) =
        (if f128Sign a then 0x8000#32 else 0#32) ||| BitVec.ofNat 32 (e + 120).toNat :=
      BitVec.or_comm _ _
    dsimp only [hi80] at hr
    rw [hComm, f128_pack_bfi (f128Sign a) hULo hUHi (by omega) (by omega)] at hr
    have hrEq := f128Mul_subnormal_unscale_neg120 hULo hUHi hELo hLe0 hr
    have hMerge96 : (ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 104#64) 8) =
        ptsToUninit (ab 0 + 96#64) 16 := by
      have h := ptsToUninit_add (addr := ab 0 + 96#64) (m := 8) (n := 8) (by omega)
      rw [show ab 0 + 96#64 + 8#64 = ab 0 + 104#64 by bv_omega] at h
      exact h.symm
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + 80#64) .full (leBytes128 (hi80 ++ uLo)) ∗
         ((ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 104#64) 8) ∗
          ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes ∗ F))) ?_
    rw [hMerge96]
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (ab 0 + 80#64) (leBytes128 (hi80 ++ uLo)))) ?_
    rw [leBytes128_length]
    refine Entails.trans (bupd_frame_r _ _) ?_
    exact Entails.trans (bupd_mono (hRet r hrEq)) (Entails.of_eq (bupd_trans _))
  · simp only [hLe0, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 25: normal pack (`1 ≤ e ≤ 32766`)
    prog_steps_block
    have hENat : BitVec.ofInt 32 e = BitVec.ofNat 32 e.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      have hMod : e % ((2 ^ 32 : Nat) : Int) = e := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hMod]; omega
    rw [hENat]
    have hMerge96 : ab 0 + 104#64 = (ab 0 + 96#64) + 8#64 := by bv_omega
    rw [hMerge96]
    let hi96 : BitVec 64 := bvInsertBits 48 16 uHi
      (BitVec.zeroExtend 64 ((if f128Sign a = true then 32768#32 else 0#32) |||
        BitVec.ofNat 32 e.toNat))
    refine Entails.trans (by sep_perm : _ ⊢
        ((ptsTo (ab 0 + 96#64) .full (Val.encodeLE .w64 (.int .w64 uLo)) ∗
          ptsTo ((ab 0 + 96#64) + 8#64) .full (Val.encodeLE .w64 (.int .w64 hi96))) ∗
         (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
          ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes ∗ F))) ?_
    refine Entails.trans (sepConj_mono_left _ (ptsTo_merge_w64_to_w128 (ab 0 + 96#64) uLo hi96)) ?_
    prog_steps_block
    have hPack : hi96 ++ uLo =
        BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 (f128Sign a) (uHi.toNat * 2 ^ 64 + uLo.toNat) (e - 16495) false) := by
      dsimp only [hi96]
      rw [f128_pack_bfi (f128Sign a) hULo hUHi (by omega) (by omega)]
      apply congrArg (BitVec.ofNat 128)
      have hEeq : Int.ofNat e.toNat - 16495 = e - 16495 := by simp only [Int.ofNat_eq_natCast]; omega
      rw [← hEeq]
      exact (fpRoundDyadicRN_exact_normal (f128Sign a) hULo hUHi (by omega) (by omega)).symm
    have hMerge80 : (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8) =
        ptsToUninit (ab 0 + 80#64) 16 := by
      have h := ptsToUninit_add (addr := ab 0 + 80#64) (m := 8) (n := 8) (by omega)
      rw [show ab 0 + 80#64 + 8#64 = ab 0 + 88#64 by bv_omega] at h
      exact h.symm
    refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + 96#64) .full (leBytes128 (hi96 ++ uLo)) ∗
         ((ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8) ∗
          ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes ∗ F))) ?_
    rw [hMerge80]
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (ab 0 + 96#64) (leBytes128 (hi96 ++ uLo)))) ?_
    rw [leBytes128_length]
    refine Entails.trans (bupd_frame_r _ _) ?_
    exact Entails.trans (bupd_mono (Entails.trans (by sep_perm) (hRet _ hPack))) (Entails.of_eq (bupd_trans _))

private theorem block23_loop_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (kRet : List Val → SepProp)
    (w19 : BitVec 64) (P : SepProp) :
    ∀ (fuel : Nat) (uHi uLo : BitVec 64) (e : Int),
      let U := uHi.toNat * 2 ^ 64 + uLo.toNat
      0 < U → U < 2 ^ 112 → fuel = 112 - Nat.log2 U →
      (∀ (uHi' uLo' : BitVec 64),
        let U' := uHi'.toNat * 2 ^ 64 + uLo'.toNat
        U' = U * 2 ^ fuel → 2 ^ 112 ≤ U' → U' < 2 ^ 113 →
        P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
              { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
            kRet kRet (fun o _ => onExit o) 24
            [.int .w64 w19, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 (e - Int.ofNat fuel))),
             .int .w64 uLo', .int .w64 uHi']) →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
          kRet kRet (fun o _ => onExit o) 23
          [.int .w64 w19, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 e)),
           .int .w64 uLo, .int .w64 uHi] := by
  intro fuel
  induction fuel with
  | zero =>
    intro uHi uLo e U hPos hLt hFuel _
    exfalso
    have hLogLt : Nat.log2 U < 112 := (Nat.log2_lt (by omega)).mpr hLt
    omega
  | succ k ih =>
    intro uHi uLo e U hPos hLt hFuel h24
    have hULt127 : U < 2 ^ 127 := Nat.lt_trans hLt (by decide)
    have hShl := u128_shl1_props hULt127
    let newHi : BitVec 64 := (uHi <<< 1) ||| (uLo >>> 63)
    let newLo : BitVec 64 := uLo <<< 1
    have hNewU : newHi.toNat * 2 ^ 64 + newLo.toNat = 2 * U := hShl
    have hNewHiComm : (uLo >>> 63) ||| (uHi <<< 1) = newHi := BitVec.or_comm _ _
    have hSubE : BitVec.ofInt 32 e - 1#32 = BitVec.ofInt 32 (e - 1) := by
      have h := BitVec.ofInt_add (n := 32) e (-1)
      simpa [BitVec.sub_eq_add_neg, Int.sub_eq_add_neg] using h.symm
    prog_steps_block
    rw [hNewHiComm, hSubE]
    change P ⊢ if (newHi >>> 48#64 == 0#64) = true then _ else _
    rw [bv64_ushiftRight_48_eq_zero_iff newHi newLo, hNewU]
    have hLog2 : Nat.log2 (2 * U) = Nat.log2 U + 1 := by
      have h := nat_log2_mul_two_pow U hPos 1
      rw [Nat.pow_one, Nat.mul_comm] at h; exact h
    by_cases hLt2 : 2 * U < 2 ^ 112
    · simp only [hLt2, decide_true, ↓reduceIte]
      refine ih newHi newLo (e - 1) (by rw [hNewU]; exact Nat.mul_pos (by decide) hPos)
        (by rw [hNewU]; exact hLt2) (by rw [hNewU, hLog2]; omega) ?_
      intro uHi' uLo' U' hEq' hLo' hHi'
      have hPow : U' = U * 2 ^ (k + 1) := by
        rw [hEq', hNewU, Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm U 2]
      have hEeq : (e - 1) - Int.ofNat k = e - Int.ofNat (k + 1) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hEeq]
      exact h24 uHi' uLo' hPow hLo' hHi'
    · simp only [hLt2, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h213 : 2 ^ 113 = 2 * 2 ^ 112 := by decide
      have hGe : 2 ^ 112 ≤ 2 * U := Nat.le_of_not_lt hLt2
      have hLt113 : 2 * U < 2 ^ 113 := by
        rw [h213]; exact Nat.mul_lt_mul_of_pos_left hLt (by decide)
      have hLogEq : Nat.log2 (2 * U) = 112 := nat_log2_eq_112 hGe hLt113
      have hk0 : k = 0 := by omega
      subst hk0
      have hPow : newHi.toNat * 2 ^ 64 + newLo.toNat = U * 2 ^ 1 := by
        rw [hNewU, Nat.pow_one, Nat.mul_comm]
      have hEeq : e - 1 = e - Int.ofNat 1 := rfl
      rw [hEeq]
      exact h24 newHi newLo hPow (by rw [hNewU]; exact hGe) (by rw [hNewU]; exact hLt113)

private theorem block22_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (kRet : List Val → SepProp)
    (w19 : BitVec 64) (uHi uLo : BitVec 64) (e : Int) (P : SepProp)
    (hPos : 0 < uHi.toNat * 2 ^ 64 + uLo.toNat)
    (hLt113 : uHi.toNat * 2 ^ 64 + uLo.toNat < 2 ^ 113)
    (h24 : ∀ (s : Nat) (uHi' uLo' : BitVec 64),
      let U' := uHi'.toNat * 2 ^ 64 + uLo'.toNat
      U' = (uHi.toNat * 2 ^ 64 + uLo.toNat) * 2 ^ s →
      2 ^ 112 ≤ U' → U' < 2 ^ 113 →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
          kRet kRet (fun o _ => onExit o) 24
          [.int .w64 w19, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 (e - Int.ofNat s))),
           .int .w64 uLo', .int .w64 uHi']) :
    P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
        kRet kRet (fun o _ => onExit o) 22
        [.int .w64 w19, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 e)),
         .int .w64 uLo, .int .w64 uHi] := by
  prog_steps_block
  have hNe : (uHi >>> 48#64 != 0#64) = !(uHi >>> 48#64 == 0#64) := rfl
  change P ⊢ if (uHi >>> 48#64 != 0#64) = true then _ else _
  rw [hNe, bv64_ushiftRight_48_eq_zero_iff uHi uLo]
  by_cases hLt : uHi.toNat * 2 ^ 64 + uLo.toNat < 2 ^ 112
  · simp only [hLt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact block23_loop_wp onExit pl ab kRet w19 P (112 - Nat.log2 (uHi.toNat * 2 ^ 64 + uLo.toNat))
      uHi uLo e hPos hLt rfl (fun uHi' uLo' hEq hLo hHi => h24 _ uHi' uLo' hEq hLo hHi)
  · simp only [hLt, decide_false, Bool.not_false, ↓reduceIte]
    have hE0 : e = e - Int.ofNat 0 := (Int.sub_zero e).symm
    rw [hE0]
    exact h24 0 uHi uLo (by simp) (by omega) hLt113

private theorem evalSbb_w64 (a b : BitVec 64) (c : Bool) :
    evalSbb .w64 a b c = a - b - (if c then 1#64 else 0#64) := by
  cases c <;> rfl

private theorem block20_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (kRet : List Val → SepProp)
    (a : BitVec 128) (w19 dHi dLo : BitVec 64) (ey : Int) (P : SepProp)
    (hZero : (dHi ||| dLo == 0#64) = true →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
          kRet kRet (fun o _ => onExit o) 26 [.v128 a])
    (hNz : (dHi ||| dLo == 0#64) = false →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
          kRet kRet (fun o _ => onExit o) 22
          [.int .w64 w19, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ey)),
           .int .w64 dLo, .int .w64 dHi]) :
    P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
        kRet kRet (fun o _ => onExit o) 20
        [.v128 a, .int .w64 w19, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ey)),
         .int .w64 dLo, .int .w64 dHi] := by
  prog_steps_block
  cases hEq : (dHi ||| dLo == 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    exact hNz hEq
  · simp only [↓reduceIte]
    exact hZero hEq

private theorem block15_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (kRet : List Val → SepProp)
    (a : BitVec 128) (w19 uHi uLo vHi vLo : BitVec 64) (ey : Int) (P : SepProp)
    (hVHi : vHi.toNat * 2 ^ 64 + vLo.toNat < 2 ^ 113)
    (hUPos : 0 < uHi.toNat * 2 ^ 64 + uLo.toNat)
    (hULt2V : uHi.toNat * 2 ^ 64 + uLo.toNat < 2 * (vHi.toNat * 2 ^ 64 + vLo.toNat))
    (h26 : (uHi.toNat * 2 ^ 64 + uLo.toNat) % (vHi.toNat * 2 ^ 64 + vLo.toNat) = 0 →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
          kRet kRet (fun o _ => onExit o) 26 [.v128 a])
    (h22 : ∀ (rHi rLo : BitVec 64),
      let R := rHi.toNat * 2 ^ 64 + rLo.toNat
      R = (uHi.toNat * 2 ^ 64 + uLo.toNat) % (vHi.toNat * 2 ^ 64 + vLo.toNat) →
      0 < R → R < 2 ^ 113 →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
          kRet kRet (fun o _ => onExit o) 22
          [.int .w64 w19, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ey)),
           .int .w64 rLo, .int .w64 rHi]) :
    P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
        kRet kRet (fun o _ => onExit o) 15
        [.v128 a, .int .w64 w19, .int .w64 uLo, .int .w64 uHi,
         .int .w64 vLo, .int .w64 vHi, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ey))] := by
  let U := uHi.toNat * 2 ^ 64 + uLo.toNat
  let V := vHi.toNat * 2 ^ 64 + vLo.toNat
  have hVLt127 : V < 2 ^ 127 := Nat.lt_trans hVHi (by decide)
  have hULt127 : U < 2 ^ 127 :=
    Nat.lt_trans hULt2V (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hVHi (by omega)) (by decide))
  have hSub := u128_sub_props hULt127 hVLt127
  let dLo : BitVec 64 := uLo - vLo
  let borrow : Bool := decide (uLo.toNat < vLo.toNat)
  let dHi : BitVec 64 := uHi - vHi - (if borrow then 1#64 else 0#64)
  have hUlt : (uLo.ult vLo) = borrow := by simp [borrow, BitVec.ult]
  have hSignEq : ((dHi &&& 0x8000000000000000#64) == 0#64) = !(decide (U < V)) := by
    have hNe := bv64_and_sign_ne_zero dHi
    rw [hSub.1] at hNe
    have hBne : ((dHi &&& 0x8000000000000000#64) != 0#64) =
        !((dHi &&& 0x8000000000000000#64) == 0#64) := rfl
    rw [hBne] at hNe
    cases hc : (dHi &&& 0x8000000000000000#64 == 0#64) <;>
      cases hlt : decide (U < V) <;> rw [hc, hlt] at hNe <;> first | rfl | exact absurd hNe (by decide)
  prog_steps_block
  rw [hUlt, evalSbb_w64]
  change P ⊢ if ((dHi &&& 0x8000000000000000#64) == 0#64) = true then _ else _
  rw [hSignEq]
  by_cases hLt : U < V
  · simp only [hLt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    exact h22 uHi uLo (Nat.mod_eq_of_lt hLt).symm hUPos (Nat.lt_trans hLt hVHi)
  · simp only [hLt, decide_false, Bool.not_false, ↓reduceIte]
    have hGe : V ≤ U := by omega
    have hD := hSub.2 hGe
    have hModEq : U % V = U - V := by
      have h1 : U = (U - V) + V := (Nat.sub_add_cancel hGe).symm
      conv => lhs; rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine block20_wp onExit pl ab kRet a w19 dHi dLo ey P ?_ ?_
    · intro hEq0
      rw [hD.2] at hEq0
      have hUV : U = V := of_decide_eq_true hEq0
      exact h26 (by rw [hModEq, hUV, Nat.sub_self])
    · intro hNe0
      rw [hD.2] at hNe0
      have hUV : U ≠ V := of_decide_eq_false hNe0
      have hDPos : 0 < dHi.toNat * 2 ^ 64 + dLo.toNat := by
        rw [hD.1]; exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hGe (Ne.symm hUV))
      have hDLt : dHi.toNat * 2 ^ 64 + dLo.toNat < 2 ^ 113 := by
        rw [hD.1]
        have hSubLtV : U - V < V := Nat.sub_lt_left_of_lt_add hGe (by rw [← Nat.two_mul]; exact hULt2V)
        exact Nat.lt_trans hSubLtV hVHi
      exact h22 dHi dLo (by rw [hD.1, hModEq]) hDPos hDLt

private theorem block19_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (kRet : List Val → SepProp)
    (a : BitVec 128) (w19 uHi uLo vHi vLo : BitVec 64) (ey : Int) (F : SepProp)
    (hVHi : vHi.toNat * 2 ^ 64 + vLo.toNat < 2 ^ 113)
    (hUPos : 0 < uHi.toNat * 2 ^ 64 + uLo.toNat)
    (hULt2V : uHi.toNat * 2 ^ 64 + uLo.toNat < 2 * (vHi.toNat * 2 ^ 64 + vLo.toNat))
    (h26 : (uHi.toNat * 2 ^ 64 + uLo.toNat) % (vHi.toNat * 2 ^ 64 + vLo.toNat) = 0 →
      (ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
          kRet kRet (fun o _ => onExit o) 26 [.v128 a])
    (h22 : ∀ (rHi rLo : BitVec 64),
      let R := rHi.toNat * 2 ^ 64 + rLo.toNat
      R = (uHi.toNat * 2 ^ 64 + uLo.toNat) % (vHi.toNat * 2 ^ 64 + vLo.toNat) →
      0 < R → R < 2 ^ 113 →
      (ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
          kRet kRet (fun o _ => onExit o) 22
          [.int .w64 w19, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ey)),
           .int .w64 rLo, .int .w64 rHi]) :
    (ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
        kRet kRet (fun o _ => onExit o) 19
        [.int .w64 w19, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ey)),
         .int .w64 uLo, .int .w64 uHi, .int .w64 vLo, .int .w64 vHi] := by
  let U := uHi.toNat * 2 ^ 64 + uLo.toNat
  let V := vHi.toNat * 2 ^ 64 + vLo.toNat
  have hVLt127 : V < 2 ^ 127 := Nat.lt_trans hVHi (by decide)
  have hULt127 : U < 2 ^ 127 :=
    Nat.lt_trans hULt2V (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hVHi (by omega)) (by decide))
  have hSub := u128_sub_props hULt127 hVLt127
  let dLo : BitVec 64 := uLo - vLo
  let borrow : Bool := decide (uLo.toNat < vLo.toNat)
  let dHi : BitVec 64 := uHi - vHi - (if borrow then 1#64 else 0#64)
  have hUlt : (uLo.ult vLo) = borrow := by simp [borrow, BitVec.ult]
  have hSignNe : ((dHi &&& 0x8000000000000000#64) != 0#64) = decide (U < V) := by
    rw [bv64_and_sign_ne_zero, hSub.1]
  prog_steps_block
  rw [hUlt, evalSbb_w64]
  change _ ⊢ if ((dHi &&& 0x8000000000000000#64) != 0#64) = true then _ else _
  rw [hSignNe]
  by_cases hLt : U < V
  · simp only [hLt, decide_true, ↓reduceIte]
    exact h22 uHi uLo (Nat.mod_eq_of_lt hLt).symm hUPos (Nat.lt_trans hLt hVHi)
  · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hGe : V ≤ U := by omega
    have hD := hSub.2 hGe
    have hModEq : U % V = U - V := by
      have h1 : U = (U - V) + V := (Nat.sub_add_cancel hGe).symm
      conv => lhs; rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine block20_wp onExit pl ab kRet a w19 dHi dLo ey _ ?_ ?_
    · intro hEq0
      rw [hD.2] at hEq0
      have hUV : U = V := of_decide_eq_true hEq0
      exact h26 (by rw [hModEq, hUV, Nat.sub_self])
    · intro hNe0
      rw [hD.2] at hNe0
      have hUV : U ≠ V := of_decide_eq_false hNe0
      have hDPos : 0 < dHi.toNat * 2 ^ 64 + dLo.toNat := by
        rw [hD.1]; exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hGe (Ne.symm hUV))
      have hDLt : dHi.toNat * 2 ^ 64 + dLo.toNat < 2 ^ 113 := by
        rw [hD.1]
        have hSubLtV : U - V < V := Nat.sub_lt_left_of_lt_add hGe (by rw [← Nat.two_mul]; exact hULt2V)
        exact Nat.lt_trans hSubLtV hVHi
      exact h22 dHi dLo (by rw [hD.1, hModEq]) hDPos hDLt

private theorem block12_loop_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (kRet : List Val → SepProp)
    (a : BitVec 128) (w19 vHi vLo : BitVec 64) (ey : Int) (P : SepProp)
    (hVHi : vHi.toNat * 2 ^ 64 + vLo.toNat < 2 ^ 113)
    (hEyLo : -111 ≤ ey) (hEyHi : ey ≤ 32766) :
    ∀ (n : Nat) (uHi uLo : BitVec 64) (ex : Int),
      let U := uHi.toNat * 2 ^ 64 + uLo.toNat
      let V := vHi.toNat * 2 ^ 64 + vLo.toNat
      0 < U → U < 2 * V → ey < ex → ex ≤ 32766 → n = (ex - ey).toNat →
      ((U * 2 ^ n) % V = 0 →
        P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
              { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
            kRet kRet (fun o _ => onExit o) 26 [.v128 a]) →
      (∀ (uHi' uLo' : BitVec 64),
        let U' := uHi'.toNat * 2 ^ 64 + uLo'.toNat
        0 < U' → U' < 2 * V → U' % V = (U * 2 ^ n) % V →
        P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
              { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
            kRet kRet (fun o _ => onExit o) 15
            [.v128 a, .int .w64 w19, .int .w64 uLo', .int .w64 uHi',
             .int .w64 vLo, .int .w64 vHi, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ey))]) →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
          kRet kRet (fun o _ => onExit o) 12
          [.v128 a, .int .w64 w19, .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ex)),
           .int .w64 uLo, .int .w64 uHi, .int .w64 vLo, .int .w64 vHi,
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ey))] := by
  intro n
  induction n with
  | zero =>
    intro uHi uLo ex _ _ _ _ hGt _ hN _ _
    exfalso; omega
  | succ k ih =>
    intro uHi uLo ex U V hUPos hULt2V hGt hExHi hN h26 h15
    have hVLt127 : V < 2 ^ 127 := Nat.lt_trans hVHi (by decide)
    have hULt127 : U < 2 ^ 127 :=
      Nat.lt_trans hULt2V (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hVHi (by omega)) (by decide))
    have hSub := u128_sub_props hULt127 hVLt127
    let dLo : BitVec 64 := uLo - vLo
    let borrow : Bool := decide (uLo.toNat < vLo.toNat)
    let dHi : BitVec 64 := uHi - vHi - (if borrow then 1#64 else 0#64)
    have hUlt : (uLo.ult vLo) = borrow := by simp [borrow, BitVec.ult]
    have hSignNe : ((dHi &&& 0x8000000000000000#64) != 0#64) = decide (U < V) := by
      rw [bv64_and_sign_ne_zero, hSub.1]
    have hSubE : BitVec.ofInt 32 ex - 1#32 = BitVec.ofInt 32 (ex - 1) := by
      have h := BitVec.ofInt_add (n := 32) ex (-1)
      simpa [BitVec.sub_eq_add_neg, Int.sub_eq_add_neg] using h.symm
    prog_steps_block
    rw [hUlt, evalSbb_w64]
    change P ⊢ if ((dHi &&& 0x8000000000000000#64) != 0#64) = true then _ else _
    rw [hSignNe]
    by_cases hLt : U < V
    · simp only [hLt, decide_true, ↓reduceIte]
      let newHi : BitVec 64 := (uHi <<< 1) ||| (uLo >>> 63)
      let newLo : BitVec 64 := uLo <<< 1
      have hNewU : newHi.toNat * 2 ^ 64 + newLo.toNat = 2 * U := u128_shl1_props hULt127
      have hNewPos : 0 < newHi.toNat * 2 ^ 64 + newLo.toNat := by
        rw [hNewU]; exact Nat.mul_pos (by decide) hUPos
      have hNewLt2V : newHi.toNat * 2 ^ 64 + newLo.toNat < 2 * V := by
        rw [hNewU]; exact Nat.mul_lt_mul_of_pos_left hLt (by decide)
      have hComm : (uLo >>> 63) ||| (uHi <<< 1) = newHi := BitVec.or_comm _ _
      have hSle : (BitVec.ofInt 32 (ex - 1)).sle (BitVec.ofInt 32 ey) = decide (ex - 1 ≤ ey) := by
        rw [BitVec.sle_eq_decide, bv32_toInt_ofInt_eq (by omega) (by omega),
          bv32_toInt_ofInt_eq (by omega) (by omega)]
      prog_steps_block
      rw [hComm, hSubE, hSle]
      have hScaleMod : ((2 * U) * 2 ^ k) % V = (U * 2 ^ (k + 1)) % V := by
        rw [Nat.pow_succ', Nat.mul_comm 2 U, Nat.mul_assoc]
      by_cases hDone : ex - 1 ≤ ey
      · simp only [hDone, decide_true, ↓reduceIte]
        have hk0 : k = 0 := by omega
        subst hk0
        exact h15 newHi newLo hNewPos hNewLt2V (by rw [hNewU, Nat.pow_one, Nat.mul_comm])
      · simp only [hDone, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ih newHi newLo (ex - 1) hNewPos hNewLt2V (by omega) (by omega) (by omega) ?_ ?_
        · intro hZ; rw [hNewU, hScaleMod] at hZ; exact h26 hZ
        · intro uHi' uLo' U' hP' hL' hM'
          rw [hNewU, hScaleMod] at hM'
          exact h15 uHi' uLo' hP' hL' hM'
    · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hGe : V ≤ U := Nat.le_of_not_lt hLt
      have hD := hSub.2 hGe
      prog_steps_block
      change P ⊢ if (dHi ||| dLo == 0#64) = true then _ else _
      rw [hD.2]
      change P ⊢ if decide (U = V) = true then _ else _
      by_cases hEq : U = V
      · simp only [hEq, decide_true, ↓reduceIte]
        exact h26 (by rw [hEq, Nat.mul_mod_right])
      · simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hSubPos : 0 < U - V := Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hGe (Ne.symm hEq))
        have hSubLtV : U - V < V :=
          Nat.sub_lt_left_of_lt_add hGe (by rw [← Nat.two_mul]; exact hULt2V)
        have hDLt127 : dHi.toNat * 2 ^ 64 + dLo.toNat < 2 ^ 127 := by
          rw [hD.1]; exact Nat.lt_trans hSubLtV hVLt127
        let newHi : BitVec 64 := (dHi <<< 1) ||| (dLo >>> 63)
        let newLo : BitVec 64 := dLo <<< 1
        have hNewU : newHi.toNat * 2 ^ 64 + newLo.toNat = 2 * (U - V) := by
          rw [u128_shl1_props hDLt127, hD.1]
        have hNewPos : 0 < newHi.toNat * 2 ^ 64 + newLo.toNat := by
          rw [hNewU]; exact Nat.mul_pos (by decide) hSubPos
        have hNewLt2V : newHi.toNat * 2 ^ 64 + newLo.toNat < 2 * V := by
          rw [hNewU]; exact Nat.mul_lt_mul_of_pos_left hSubLtV (by decide)
        have hComm : (dLo >>> 63) ||| (dHi <<< 1) = newHi := BitVec.or_comm _ _
        have hSgt : (BitVec.ofInt 32 ey).slt (BitVec.ofInt 32 (ex - 1)) = decide (ey < ex - 1) := by
          rw [BitVec.slt_eq_decide, bv32_toInt_ofInt_eq (by omega) (by omega),
            bv32_toInt_ofInt_eq (by omega) (by omega)]
        prog_steps_block
        rw [hComm, hSubE, hSgt]
        have hScaleMod : (2 * (U - V) * 2 ^ k) % V = (U * 2 ^ (k + 1)) % V := by
          have h1 : 2 * (U - V) * 2 ^ k = (U - V) * 2 ^ (k + 1) := by
            rw [Nat.pow_succ', Nat.mul_comm 2 (U - V), Nat.mul_assoc]
          have h2 : U * 2 ^ (k + 1) = (U - V) * 2 ^ (k + 1) + V * 2 ^ (k + 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hGe]
          rw [h1, h2, Nat.mul_comm V (2 ^ (k + 1)), Nat.add_mul_mod_self_right]
        by_cases hCont : ey < ex - 1
        · simp only [hCont, decide_true, ↓reduceIte]
          refine ih newHi newLo (ex - 1) hNewPos hNewLt2V (by omega) (by omega) (by omega) ?_ ?_
          · intro hZ; rw [hNewU, hScaleMod] at hZ; exact h26 hZ
          · intro uHi' uLo' U' hP' hL' hM'
            rw [hNewU, hScaleMod] at hM'
            exact h15 uHi' uLo' hP' hL' hM'
        · simp only [hCont, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hk0 : k = 0 := by omega
          subst hk0
          have hM1 : (2 * (U - V)) % V = (U * 2 ^ 1) % V := by
            simpa only [Nat.pow_zero, Nat.mul_one] using hScaleMod
          exact h15 newHi newLo hNewPos hNewLt2V (by rw [hNewU, hM1])

private theorem f128CmpLe_zero_eq_zero_iff (b : BitVec 128) :
    (f128CmpLe b 0#128 == 0#32) = f128IsZero b := by
  have hZeroNotNaN : f128IsNaN 0#128 = false := by decide
  have hZeroIsZero : f128IsZero 0#128 = true := by decide
  unfold f128CmpLe f128Lt
  rw [hZeroNotNaN, hZeroIsZero]
  cases hNan : f128IsNaN b
  · cases hZ : f128IsZero b
    · simp only [Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hNe : b ≠ 0#128 := by
        intro hc; subst hc; exact absurd hZ (by decide)
      have hBeq : (b == 0#128) = false := beq_false_of_ne hNe
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      have hSign0 : f128Sign 0#128 = false := by decide
      rw [hSign0]
      cases f128Sign b <;> simp only [↓reduceIte]
      · split <;> decide
      · decide
    · simp only [Bool.false_or, Bool.and_true, ↓reduceIte]; rfl
  · simp only [Bool.true_or, ↓reduceIte]
    have hZ : f128IsZero b = false := by
      cases hz : f128IsZero b
      · rfl
      · exfalso
        have h1 := ((f128IsNaN_iff_exp_mant b).mp hNan).1
        have h2 := ((f128IsZero_iff_exp_mant b).mp hz).1
        omega
    rw [hZ]; rfl

private theorem f128_top16_of_sign_false {x : BitVec 128} (hS : f128Sign x = false) :
    BitVec.zeroExtend 32 (x.extractLsb' 112 16) = BitVec.ofNat 32 (f128Exp x).toNat := by
  have hSign := f128_top16_sign x
  rw [hS] at hSign
  simp only [Bool.false_eq_true, ↓reduceIte] at hSign
  have hExp := f128_top16_exp x
  have hEqAnd : BitVec.zeroExtend 32 (x.extractLsb' 112 16) =
      BitVec.zeroExtend 32 (x.extractLsb' 112 16) &&& 0x7fff#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and]
    by_cases h15 : i < 15
    · have hMask : (0x7fff#32).getLsbD i = true := by
        simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
        have hPow : (0x7fff : Nat) = 2 ^ 15 - 1 := by decide
        rw [hPow, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h15
      rw [hMask, Bool.and_true]
    · by_cases h16 : i < 16
      · have hi15 : i = 15 := by omega
        subst hi15
        have hBit := congrArg (fun v : BitVec 32 => v.getLsbD 15) hSign
        simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
          show (15 : Nat) < 32 by decide, decide_true, Bool.true_and, BitVec.getLsbD_zero] at hBit
        have hBit15 : (0x8000#32).getLsbD 15 = true := by decide
        rw [hBit15, Bool.and_true] at hBit
        have hMask15 : (0x7fff#32).getLsbD 15 = false := by decide
        rw [hBit, hMask15, Bool.false_and]
      · have hOob : (x.extractLsb' 112 16).getLsbD i = false :=
          BitVec.getLsbD_of_ge (x.extractLsb' 112 16) i (by omega)
        rw [hOob]; rfl
  apply BitVec.eq_of_toNat_eq
  rw [hEqAnd, hExp, BitVec.toNat_ofNat]
  have hLt : (f128Exp x).toNat < 2 ^ 32 := Nat.lt_trans (f128Exp x).isLt (by decide)
  exact (Nat.mod_eq_of_lt hLt).symm

private structure F128NormWitness (x xNorm : BitVec 128) (e : Int) : Type where
  mx : Nat
  kx : Nat
  eOrig : Int
  hUnpack : fpFormat128.unpackFp x = .finite (f128Sign x) mx eOrig
  hOrigLo : -16494 ≤ eOrig
  hUxEq : 2 ^ 112 + (f128Mant xNorm).toNat = mx * 2 ^ kx
  hExEq : eOrig = e - 16495 + Int.ofNat kx
  hELo : -111 ≤ e
  hEHi : e ≤ 32766
  hSub : (f128Exp x).toNat = 0 → e = 1 - Int.ofNat (112 - Nat.log2 (f128Mant x).toNat)
  hNorm : (f128Exp x).toNat ≠ 0 → e = Int.ofNat (f128Exp x).toNat

private def f128NormWitness_normal {x : BitVec 128}
    (hE0 : (f128Exp x).toNat ≠ 0) (hEMax : (f128Exp x).toNat ≠ 32767) :
    F128NormWitness x (f128Abs x) (Int.ofNat (f128Exp x).toNat) := by
  have hELt : (f128Exp x).toNat < 32767 := by
    have := (f128Exp x).isLt; omega
  exact {
    mx := 2 ^ 112 + (f128Mant x).toNat
    kx := 0
    eOrig := Int.ofNat (f128Exp x).toNat - 16495
    hUnpack := unpackFp128_normal hE0 hEMax
    hOrigLo := by simp only [Int.ofNat_eq_natCast]; omega
    hUxEq := by rw [f128Abs_mant, Nat.pow_zero, Nat.mul_one]
    hExEq := by simp only [Int.ofNat_eq_natCast]; omega
    hELo := by simp only [Int.ofNat_eq_natCast]; omega
    hEHi := by simp only [Int.ofNat_eq_natCast]; omega
    hSub := fun h => absurd h hE0
    hNorm := fun _ => rfl
  }

private def f128NormWitness_subnormal {x r : BitVec 128}
    (hE0 : (f128Exp x).toNat = 0) (hMNe : (f128Mant x).toNat ≠ 0)
    (hMul : F128ResultEq (f128Mul (f128Abs x) f128Pow2_120) r) :
    F128NormWitness x r (Int.ofNat (f128Exp r).toNat - 120) := by
  have hSub := f128Mul_subnormal_pow2_120 (x := f128Abs x) (f128Abs_sign x)
    (by rw [f128Abs_exp]; exact hE0) (by rw [f128Abs_mant]; exact hMNe) hMul
  dsimp only at hSub
  rw [f128Abs_mant] at hSub
  rcases hSub with ⟨hkLo, hkHi, _, hExpR, hMantR, _, _⟩
  let k := 112 - Nat.log2 (f128Mant x).toNat
  have hEEq : Int.ofNat (f128Exp r).toNat - 120 = 1 - Int.ofNat k := by
    rw [hExpR]; simp only [k, Int.ofNat_eq_natCast]; omega
  exact {
    mx := (f128Mant x).toNat
    kx := k
    eOrig := -16494
    hUnpack := unpackFp128_subnormal hE0 hMNe
    hOrigLo := by omega
    hUxEq := hMantR
    hExEq := by rw [hEEq]; simp only [k, Int.ofNat_eq_natCast]; omega
    hELo := by rw [hEEq]; simp only [k, Int.ofNat_eq_natCast]; omega
    hEHi := by rw [hEEq]; simp only [k, Int.ofNat_eq_natCast]; omega
    hSub := fun _ => hEEq
    hNorm := fun h => absurd hE0 h
  }

private theorem f128NormWitness_ey_le_ex {a b aNorm bNorm : BitVec 128} {ex ey : Int}
    (hNzB : f128IsZero b = false)
    (hLt : (f128Abs b).toNat < (f128Abs a).toNat)
    (hA : F128NormWitness a aNorm ex) (hB : F128NormWitness b bNorm ey) :
    ey ≤ ex := by
  have hAbsA := f128Abs_toNat_eq a
  have hAbsB := f128Abs_toNat_eq b
  have hMA : (f128Mant a).toNat < 2 ^ 112 := (f128Mant a).isLt
  have hMB : (f128Mant b).toNat < 2 ^ 112 := (f128Mant b).isLt
  by_cases hEA : (f128Exp a).toNat = 0
  · by_cases hEB : (f128Exp b).toNat = 0
    · have hMLt : (f128Mant b).toNat < (f128Mant a).toNat := by
        rw [hAbsA, hAbsB, hEA, hEB, Nat.zero_mul, Nat.zero_add, Nat.zero_add] at hLt
        exact hLt
      have hMBNe : (f128Mant b).toNat ≠ 0 := by
        intro hc
        have hZ := (f128IsZero_iff_exp_mant b).mpr ⟨hEB, hc⟩
        rw [hZ] at hNzB; cases hNzB
      have hMANe : (f128Mant a).toNat ≠ 0 := by omega
      have hLogLe : Nat.log2 (f128Mant b).toNat ≤ Nat.log2 (f128Mant a).toNat :=
        (Nat.le_log2 hMANe).mpr (Nat.le_trans (Nat.log2_self_le hMBNe) (Nat.le_of_lt hMLt))
      have hLogA : Nat.log2 (f128Mant a).toNat < 112 := (Nat.log2_lt hMANe).mpr hMA
      have hLogB : Nat.log2 (f128Mant b).toNat < 112 := (Nat.log2_lt hMBNe).mpr hMB
      rw [hA.hSub hEA, hB.hSub hEB]
      simp only [Int.ofNat_eq_natCast]; omega
    · exfalso
      have hGeB : 2 ^ 112 ≤ (f128Abs b).toNat := by
        rw [hAbsB]
        calc 2 ^ 112 = 1 * 2 ^ 112 := (Nat.one_mul _).symm
          _ ≤ (f128Exp b).toNat * 2 ^ 112 := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hEB)
          _ ≤ (f128Exp b).toNat * 2 ^ 112 + (f128Mant b).toNat := Nat.le_add_right _ _
      have hLtA : (f128Abs a).toNat < 2 ^ 112 := by
        rw [hAbsA, hEA, Nat.zero_mul, Nat.zero_add]; exact hMA
      omega
  · by_cases hEB : (f128Exp b).toNat = 0
    · have hMBNe : (f128Mant b).toNat ≠ 0 := by
        intro hc
        have hZ := (f128IsZero_iff_exp_mant b).mpr ⟨hEB, hc⟩
        rw [hZ] at hNzB; cases hNzB
      have hLogB : Nat.log2 (f128Mant b).toNat < 112 := (Nat.log2_lt hMBNe).mpr hMB
      rw [hA.hNorm hEA, hB.hSub hEB]
      simp only [Int.ofNat_eq_natCast]; omega
    · have hELe : (f128Exp b).toNat ≤ (f128Exp a).toNat := by
        by_cases h : (f128Exp b).toNat ≤ (f128Exp a).toNat
        · exact h
        · exfalso
          have hGt : (f128Exp a).toNat + 1 ≤ (f128Exp b).toNat := by omega
          have h1 : (f128Abs a).toNat < ((f128Exp a).toNat + 1) * 2 ^ 112 := by
            rw [hAbsA, Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hMA _
          have h2 : ((f128Exp a).toNat + 1) * 2 ^ 112 ≤ (f128Abs b).toNat := by
            rw [hAbsB]
            exact Nat.le_trans (Nat.mul_le_mul_right _ hGt) (Nat.le_add_right _ _)
          omega
      rw [hA.hNorm hEA, hB.hNorm hEB]
      simp only [Int.ofNat_eq_natCast]; omega

private theorem bupd_sep_combine {A B C D : SepProp}
    (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) : (A ∗ B) ⊢ |==> (C ∗ D) := by
  refine Entails.trans (sepConj_mono_left B h1) ?_
  refine Entails.trans (bupd_frame_r C B) ?_
  refine Entails.trans (bupd_mono ?_) (Entails.of_eq (bupd_trans _))
  refine Entails.trans (by sep_perm : (C ∗ B) ⊢ (B ∗ C)) ?_
  refine Entails.trans (sepConj_mono_left C h2) ?_
  refine Entails.trans (bupd_frame_r D C) ?_
  exact bupd_mono (by sep_perm : (D ∗ C) ⊢ (C ∗ D))

private theorem fmodImpl_reclaim_full16 (a : BitVec 64) (v : BitVec 128) :
    ptsTo a .full (Val.encodeLE .w128 (.v128 v)) ⊢ |==> ptsToUninit a 16 := by
  have h := ptsTo_uninit_of_full a (Val.encodeLE .w128 (.v128 v))
  have hLen : (Val.encodeLE .w128 (.v128 v)).length = 16 := by
    simp [Val.encodeLE, leBytes128_length]
  rw [hLen] at h; exact h

private theorem fmodImpl_reclaim_top16 (a : BitVec 64) (v : BitVec 128) :
    (ptsTo a .full ((leBytes128 v).take 14) ∗
     ptsTo (a + 14#64) .full (Val.encodeLE .w16 (.int .w16 (v.extractLsb' 112 16)))) ⊢
      |==> ptsToUninit a 16 :=
  Entails.trans (ptsTo_merge_w128_top16 a v) (fmodImpl_reclaim_full16 a v)

private theorem fmodImpl_reclaim_w64_pair (a : BitVec 64) (lo hi : BitVec 64) :
    (ptsTo a .full (Val.encodeLE .w64 (.int .w64 lo)) ∗
     ptsTo (a + 8#64) .full (Val.encodeLE .w64 (.int .w64 hi))) ⊢
      |==> ptsToUninit a 16 :=
  Entails.trans (ptsTo_merge_w64_to_w128 a lo hi) (fmodImpl_reclaim_full16 a _)

private theorem fmodImpl_alloca_eq (a : BitVec 64) :
    ptsToUninit a 240 =
      (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗
       ptsToUninit (a + 32#64) 16 ∗ ptsToUninit (a + 48#64) 16 ∗
       ptsToUninit (a + 64#64) 16 ∗ ptsToUninit (a + 80#64) 16 ∗
       ptsToUninit (a + 96#64) 16 ∗ ptsToUninit (a + 112#64) 16 ∗
       ptsToUninit (a + 128#64) 16 ∗ ptsToUninit (a + 144#64) 16 ∗
       ptsToUninit (a + 160#64) 16 ∗ ptsToUninit (a + 176#64) 16 ∗
       ptsToUninit (a + 192#64) 16 ∗ ptsToUninit (a + 208#64) 16 ∗
       ptsToUninit (a + 224#64) 16) := by
  have step : ∀ (k r : Nat), 16 + r ≤ 2 ^ 64 →
      ptsToUninit (a + BitVec.ofNat 64 k) (16 + r) =
      (ptsToUninit (a + BitVec.ofNat 64 k) 16 ∗ ptsToUninit (a + BitVec.ofNat 64 (k + 16)) r) := by
    intro k r hr
    have h := ptsToUninit_add (addr := a + BitVec.ofNat 64 k) (m := 16) (n := r) hr
    have hAddr : a + BitVec.ofNat 64 k + BitVec.ofNat 64 16 = a + BitVec.ofNat 64 (k + 16) := by
      bv_omega
    rw [hAddr] at h; exact h
  have h0 : ptsToUninit a 240 = (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 224) :=
    ptsToUninit_add (addr := a) (m := 16) (n := 224) (by decide)
  rw [h0, step 16 208 (by decide), step 32 192 (by decide), step 48 176 (by decide),
    step 64 160 (by decide), step 80 144 (by decide), step 96 128 (by decide),
    step 112 112 (by decide), step 128 96 (by decide), step 144 80 (by decide),
    step 160 64 (by decide), step 176 48 (by decide), step 192 32 (by decide),
    step 208 16 (by decide)]

private theorem fmodImpl_split_alloca (a : BitVec 64) :
    ptsToUninit a 240 ⊢
      (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗
       ptsToUninit (a + 32#64) 16 ∗ ptsToUninit (a + 48#64) 16 ∗
       ptsToUninit (a + 64#64) 16 ∗ ptsToUninit (a + 80#64) 16 ∗
       ptsToUninit (a + 96#64) 16 ∗ ptsToUninit (a + 112#64) 16 ∗
       ptsToUninit (a + 128#64) 16 ∗ ptsToUninit (a + 144#64) 16 ∗
       ptsToUninit (a + 160#64) 16 ∗ ptsToUninit (a + 176#64) 16 ∗
       ptsToUninit (a + 192#64) 16 ∗ ptsToUninit (a + 208#64) 16 ∗
       ptsToUninit (a + 224#64) 16) :=
  Entails.of_eq (fmodImpl_alloca_eq a)

private theorem fmodImpl_merge_alloca (a : BitVec 64) :
    (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗
     ptsToUninit (a + 32#64) 16 ∗ ptsToUninit (a + 48#64) 16 ∗
     ptsToUninit (a + 64#64) 16 ∗ ptsToUninit (a + 80#64) 16 ∗
     ptsToUninit (a + 96#64) 16 ∗ ptsToUninit (a + 112#64) 16 ∗
     ptsToUninit (a + 128#64) 16 ∗ ptsToUninit (a + 144#64) 16 ∗
     ptsToUninit (a + 160#64) 16 ∗ ptsToUninit (a + 176#64) 16 ∗
     ptsToUninit (a + 192#64) 16 ∗ ptsToUninit (a + 208#64) 16 ∗
     ptsToUninit (a + 224#64) 16) ⊢
      ptsToUninit a 240 :=
  Entails.of_eq (fmodImpl_alloca_eq a).symm

private theorem fmodImpl_reclaim_15
    {pl : LinkPlacement} {ab : AllocaId → BitVec 64} {a b r : BitVec 128}
    {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 Pers : SepProp}
    [SepPersistent Pers]
    (hBound : (ab 0).toNat + 240 ≤ 2 ^ 64)
    (hRel : F128FmodRel a b r)
    (h0 : P0 ⊢ |==> ptsToUninit (ab 0) 16)
    (h1 : P1 ⊢ |==> ptsToUninit (ab 0 + 16#64) 16)
    (h2 : P2 ⊢ |==> ptsToUninit (ab 0 + 32#64) 16)
    (h3 : P3 ⊢ |==> ptsToUninit (ab 0 + 48#64) 16)
    (h4 : P4 ⊢ |==> ptsToUninit (ab 0 + 64#64) 16)
    (h5 : P5 ⊢ |==> ptsToUninit (ab 0 + 80#64) 16)
    (h6 : P6 ⊢ |==> ptsToUninit (ab 0 + 96#64) 16)
    (h7 : P7 ⊢ |==> ptsToUninit (ab 0 + 112#64) 16)
    (h8 : P8 ⊢ |==> ptsToUninit (ab 0 + 128#64) 16)
    (h9 : P9 ⊢ |==> ptsToUninit (ab 0 + 144#64) 16)
    (h10 : P10 ⊢ |==> ptsToUninit (ab 0 + 160#64) 16)
    (h11 : P11 ⊢ |==> ptsToUninit (ab 0 + 176#64) 16)
    (h12 : P12 ⊢ |==> ptsToUninit (ab 0 + 192#64) 16)
    (h13 : P13 ⊢ |==> ptsToUninit (ab 0 + 208#64) 16)
    (h14 : P14 ⊢ |==> ptsToUninit (ab 0 + 224#64) 16) :
    (P0 ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ P7 ∗ P8 ∗ P9 ∗ P10 ∗ P11 ∗ P12 ∗ P13 ∗ P14 ∗ Pers) ⊢
      |==> (midAllocaRes arm64V4Arch.logic fmodf128Impl_l2.allocas ab ∗
            (fmodImplV4Spec pl).post [.v128 a, .v128 b] [.v128 r]) := by
  have hDrop : (P0 ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ P7 ∗ P8 ∗ P9 ∗ P10 ∗ P11 ∗ P12 ∗ P13 ∗ P14 ∗ Pers) ⊢
      (P0 ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ P7 ∗ P8 ∗ P9 ∗ P10 ∗ P11 ∗ P12 ∗ P13 ∗ P14) := by
    sep_perm
  have hComb :
      (P0 ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ P7 ∗ P8 ∗ P9 ∗ P10 ∗ P11 ∗ P12 ∗ P13 ∗ P14) ⊢
        |==> (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
              ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
              ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16 ∗
              ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 16 ∗
              ptsToUninit (ab 0 + 128#64) 16 ∗ ptsToUninit (ab 0 + 144#64) 16 ∗
              ptsToUninit (ab 0 + 160#64) 16 ∗ ptsToUninit (ab 0 + 176#64) 16 ∗
              ptsToUninit (ab 0 + 192#64) 16 ∗ ptsToUninit (ab 0 + 208#64) 16 ∗
              ptsToUninit (ab 0 + 224#64) 16) :=
    bupd_sep_combine h0 (bupd_sep_combine h1 (bupd_sep_combine h2 (bupd_sep_combine h3
      (bupd_sep_combine h4 (bupd_sep_combine h5 (bupd_sep_combine h6 (bupd_sep_combine h7
        (bupd_sep_combine h8 (bupd_sep_combine h9 (bupd_sep_combine h10 (bupd_sep_combine h11
          (bupd_sep_combine h12 (bupd_sep_combine h13 h14)))))))))))))
  refine Entails.trans hDrop (Entails.trans hComb (bupd_mono ?_))
  refine Entails.trans (fmodImpl_merge_alloca (ab 0)) ?_
  have hAlloca : midAllocaRes arm64V4Arch.logic fmodf128Impl_l2.allocas ab =
      (⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 240 ∗ emp) := by
    change midAllocaRes arm64V4Arch.logic [{ size := 240, align := 16 }] ab = _
    rw [midAllocaRes_singleton]; rfl
  rw [hAlloca]
  dsimp only [fmodImplV4Spec]
  refine Entails.trans (by sep_perm : ptsToUninit (ab 0) 240 ⊢ (emp ∗ ptsToUninit (ab 0) 240 ∗ emp)) ?_
  refine Entails.trans (sepConj_mono (pure_intro hBound) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ((⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 240 ∗ emp) ∗ emp)) ?_
  exact sepConj_mono_right _ (pure_intro hRel)

private theorem fmodImpl_rem_pipeline
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64)
    (a b aNorm bNorm : BitVec 128) (ex ey : Int)
    (uHi uLo vHi vLo : BitVec 64) (F : SepProp)
    (hFinA : (f128Exp a).toNat ≠ 32767)
    (hNormA : F128NormWitness a aNorm ex)
    (hNormB : F128NormWitness b bNorm ey)
    (hExGe : ey ≤ ex)
    (hUVal : uHi.toNat * 2 ^ 64 + uLo.toNat = 2 ^ 112 + (f128Mant aNorm).toNat)
    (hVVal : vHi.toNat * 2 ^ 64 + vLo.toNat = 2 ^ 112 + (f128Mant bNorm).toNat)
    (hReclaim : ∀ (r : BitVec 128), F128FmodRel a b r →
      (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
       ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
       ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes ∗ F) ⊢
        |==> (midAllocaRes arm64V4Arch.logic fmodf128Impl_l2.allocas ab ∗
              (fmodImplV4Spec pl).post [.v128 a, .v128 b] [.v128 r])) :
    let P := ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
      ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
      ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes ∗ F
    let kRet : List Val → SepProp := fun rets =>
      |==> (midAllocaRes arm64V4Arch.logic fmodf128Impl_l2.allocas ab ∗
            (fmodImplV4Spec pl).post [.v128 a, .v128 b] rets)
    let rAlg := ((uHi.toNat * 2 ^ 64 + uLo.toNat) * 2 ^ (ex - ey).toNat) %
                (vHi.toNat * 2 ^ 64 + vLo.toNat)
    (rAlg = 0 →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
          kRet kRet (fun o _ => onExit o) 26 [.v128 a]) ∧
    (∀ (rHi rLo : BitVec 64),
      let R := rHi.toNat * 2 ^ 64 + rLo.toNat
      R = rAlg → 0 < R → R < 2 ^ 113 →
      P ⊢ wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
          kRet kRet (fun o _ => onExit o) 22
          [.int .w64 (BitVec.zeroExtend 64 (a.extractLsb' 112 16)),
           .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ey)),
           .int .w64 rLo, .int .w64 rHi]) := by
  intro P kRet rAlg
  have hRem := f128Fmod_from_norm_rem hNormA.hUnpack hNormB.hUnpack
    hNormA.hOrigLo hNormB.hOrigLo
    (hUVal.trans hNormA.hUxEq) hNormA.hExEq
    (hVVal.trans hNormB.hUxEq) hNormB.hExEq
    hExGe hNormB.hEHi
  dsimp only at hRem
  constructor
  · intro hZ
    refine block26_wp onExit pl ab kRet a
      (ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
       ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
       ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes ∗ F) ?_
    intro r hMul
    have hEqR := f128Mul_zero_of_finite hFinA hMul
    have hFmod := hRem.1 hZ
    have hRel : F128FmodRel a b r := by
      unfold F128FmodRel F128ResultEq
      simp only [hFmod, f128IsNaN_of_packZero, Bool.false_eq_true, ↓reduceIte]
      exact hEqR
    exact hReclaim r hRel
  · intro rHi rLo R hREq hRPos hRLt113
    refine block22_wp onExit pl ab kRet (BitVec.zeroExtend 64 (a.extractLsb' 112 16))
      rHi rLo ey P hRPos hRLt113 ?_
    intro s uHi' uLo' U' hUEq hULo hUHi
    have hNz : rAlg ≠ 0 := by omega
    have hUFromAlg : U' = rAlg * 2 ^ s := hUEq.trans (congrArg (· * 2 ^ s) hREq)
    obtain ⟨hELo, hEHi, hFmod⟩ := hRem.2 s U' hNz hUFromAlg hULo hUHi
    have hSplit80 : ptsToUninit (ab 0 + 80#64) 16 ⊢
        (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8) := by
      have h := ptsToUninit_add (addr := ab 0 + 80#64) (m := 8) (n := 8) (by decide)
      have hA : (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 := by bv_omega
      rw [hA] at h; exact Entails.of_eq h
    have hSplit96 : ptsToUninit (ab 0 + 96#64) 16 ⊢
        (ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 104#64) 8) := by
      have h := ptsToUninit_add (addr := ab 0 + 96#64) (m := 8) (n := 8) (by decide)
      have hA : (ab 0 + 96#64) + 8#64 = ab 0 + 104#64 := by bv_omega
      rw [hA] at h; exact Entails.of_eq h
    dsimp only [P]
    refine Entails.trans (by sep_perm :
      (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
       ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
       ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes ∗ F) ⊢
      (ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
       (ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes ∗
        (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
         ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗ F)))) ?_
    refine Entails.trans (sepConj_mono hSplit80 (sepConj_mono hSplit96 (Entails.refl _))) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗
       ptsToUninit (ab 0 + 96#64) 8 ∗ ptsToUninit (ab 0 + 104#64) 8 ∗
       ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes ∗
       (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
        ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗ F))) ?_
    refine block24_wp onExit pl ab
      (fun rets => midAllocaRes arm64V4Arch.logic fmodf128Impl_l2.allocas ab ∗
                   (fmodImplV4Spec pl).post [.v128 a, .v128 b] rets)
      a uHi' uLo' (ey - Int.ofNat s)
      (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗ F)
      hULo hUHi hELo hEHi ?_
    intro r hEqR
    have hRel : F128FmodRel a b r := by
      unfold F128FmodRel F128ResultEq
      rw [hFmod]
      have hNotNaN : f128IsNaN r = false := by
        rw [hEqR]
        have hMin : fpFormat128.minExp2 = -16494 := by decide
        have hMax : fpFormat128.maxExp2 = 16271 := by decide
        have hPack : ∀ (eb m : Nat), eb < 32767 →
            f128IsNaN (BitVec.ofNat 128 (fpFormat128.packNat (f128Sign a) eb m)) = false := by
          intro eb m heb
          have hMod : fpFormat128.packNat (f128Sign a) eb m =
              fpFormat128.packNat (f128Sign a) eb (m % 2 ^ 112) := by
            unfold AsmCore.FpFormat.packNat fpFormat128; dsimp only
            have h112 : (1 : Nat) <<< 112 = 2 ^ 112 := by decide
            rw [h112, Nat.mod_mod]
          rw [hMod]
          exact f128IsNaN_of_packNat_normal heb (Nat.mod_lt _ (Nat.two_pow_pos 112))
        have hFin : ∀ (expOut : Int) (sigOut : Nat),
            f128IsNaN (BitVec.ofNat 128
              (if expOut > fpFormat128.maxExp2 then fpFormat128.packInf (f128Sign a)
               else if sigOut < 1 <<< fpFormat128.fracBits then fpFormat128.packNat (f128Sign a) 0 sigOut
               else fpFormat128.packNat (f128Sign a) (expOut - fpFormat128.minExp2 + 1).toNat
                 (sigOut - (1 <<< fpFormat128.fracBits)))) = false := by
          intro expOut sigOut
          by_cases hGt : expOut > fpFormat128.maxExp2
          · simp only [hGt, ↓reduceIte]; exact f128IsNaN_of_packInf _
          · simp only [hGt, ↓reduceIte]
            by_cases hLt : sigOut < 1 <<< fpFormat128.fracBits
            · simp only [hLt, ↓reduceIte]; exact hPack 0 sigOut (by omega)
            · simp only [hLt, ↓reduceIte]; rw [hMax] at hGt; rw [hMin]
              exact hPack _ _ (by omega)
        unfold fpRoundDyadicRN
        split
        · exact f128IsNaN_of_packZero _
        · exact hFin _ _
      rw [← hEqR, hNotNaN]; rfl
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
       ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
       ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes ∗ F))
      (hReclaim r hRel)

private theorem word128OfBytesLE_take16_leBytes128 (v : BitVec 128) :
    word128OfBytesLE (List.take 16 (List.drop 0 (leBytes128 v))) 0 = v := by
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq (leBytes128_length v)),
    AtomSep.Pure.word128OfBytesLE_leBytes128]

private theorem block9_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64)
    (a b aScaled bScaled aNorm bNorm : BitVec 128) (ex ey : Int)
    (hAbBound : (ab 0).toNat + 240 ≤ 2 ^ 64)
    (hZeroB : f128IsZero b = false)
    (hInfA : (f128Exp a).toNat ≠ 32767)
    (hAbsGt : (f128Abs b).toNat < (f128Abs a).toNat)
    (hNormA : F128NormWitness a aNorm ex)
    (hNormB : F128NormWitness b bNorm ey)
    (hCselB : (if (BitVec.zeroExtend 32 (b.extractLsb' 112 16) &&& 0x7fff#32) == 0#32 then
        BitVec.zeroExtend 32 (bScaled.extractLsb' 112 16) - 120#32
       else BitVec.zeroExtend 32 (b.extractLsb' 112 16) &&& 0x7fff#32) = BitVec.ofInt 32 ey) :
    ((ptsTo (ab 0 + 128#64) .full ((leBytes128 bScaled).take 14) ∗
      ptsTo (ab 0 + 142#64) .full (Val.encodeLE .w16 (.int .w16 (bScaled.extractLsb' 112 16)))) ∗
     ((ptsTo (ab 0 + 160#64) .full ((leBytes128 aScaled).take 14) ∗
       ptsTo (ab 0 + 174#64) .full (Val.encodeLE .w16 (.int .w16 (aScaled.extractLsb' 112 16)))) ∗
      ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 f128Pow2_120)) ∗
      ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
      ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
      ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 aNorm)) ∗
      ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
      ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 144#64) 16 ∗
      ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
      ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
      (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
       ptsTo (ab 0 + 222#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
      (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
       ptsTo (ab 0 + 238#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
      (ptsTo (pl.atomAddr cst16ZeroCanonId) .discarded cst16ZeroCanonAtom.bytes ∗
       ptsTo (pl.atomAddr cst16Pow2_120CanonId) .discarded cst16Pow2_120CanonAtom.bytes ∗
       ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes))) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic fmodf128Impl_l2.allocas ab ∗
                           (fmodImplV4Spec pl).post [.v128 a, .v128 b] rets))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic fmodf128Impl_l2.allocas ab ∗
                           (fmodImplV4Spec pl).post [.v128 a, .v128 b] rets))
        (fun o _ => onExit o) 9
        [.v128 bNorm,
         .int .w64 (BitVec.zeroExtend 64 (a.extractLsb' 112 16)),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (b.extractLsb' 112 16) &&& 0x7fff#32)),
         .int .w64 (ab 0 + 240#64),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofInt 32 ex)),
         .bool ((BitVec.zeroExtend 32 (b.extractLsb' 112 16) &&& 0x7fff#32) == 0#32),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (bScaled.extractLsb' 112 16) - 120#32))] := by
  let roZero := ptsTo (pl.atomAddr cst16ZeroCanonId) .discarded cst16ZeroCanonAtom.bytes
  let roP120 := ptsTo (pl.atomAddr cst16Pow2_120CanonId) .discarded cst16Pow2_120CanonAtom.bytes
  let roN120 := ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes
  have h142 : (ab 0 + 128#64) + 14#64 = ab 0 + 142#64 := by bv_omega
  have h174 : (ab 0 + 160#64) + 14#64 = ab 0 + 174#64 := by bv_omega
  have h222 : (ab 0 + 208#64) + 14#64 = ab 0 + 222#64 := by bv_omega
  have h238 : (ab 0 + 224#64) + 14#64 = ab 0 + 238#64 := by bv_omega
  prog_steps_block
  -- Split +144 (`aNorm`) into 64-bit halves for `ldp x8, x13, [x29, #-0x60]`
  refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm : _ ⊢
    (ptsTo (ab 0 + 144#64) .full (Val.encodeLE .w128 (.v128 aNorm)) ∗
     (ptsToUninit (ab 0 + 112#64) 16 ∗
      (ptsTo (ab 0 + 128#64) .full ((leBytes128 bScaled).take 14) ∗
       ptsTo (ab 0 + 142#64) .full (Val.encodeLE .w16 (.int .w16 (bScaled.extractLsb' 112 16)))) ∗
      (ptsTo (ab 0 + 160#64) .full ((leBytes128 aScaled).take 14) ∗
       ptsTo (ab 0 + 174#64) .full (Val.encodeLE .w16 (.int .w16 (aScaled.extractLsb' 112 16)))) ∗
      ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 f128Pow2_120)) ∗
      ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
      ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
      ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 aNorm)) ∗
      ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
      ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
      ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
      (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
       ptsTo (ab 0 + 222#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
      (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
       ptsTo (ab 0 + 238#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
      (roZero ∗ roP120 ∗ roN120)))) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_split_w128_to_w64 (ab 0 + 144#64) aNorm)) ?_
  have h152 : (ab 0 + 144#64) + 8#64 = ab 0 + 152#64 := by bv_omega
  rw [h152]
  prog_steps_block
  -- Split +112 (`bNorm`) into 64-bit halves for `ldp x10, x14, [sp, #0x70]`
  refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm : _ ⊢
    (ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w128 (.v128 bNorm)) ∗
     ((ptsTo (ab 0 + 144#64) .full (Val.encodeLE .w64 (.int .w64 (aNorm.extractLsb' 0 64))) ∗
       ptsTo (ab 0 + 152#64) .full (Val.encodeLE .w64 (.int .w64 (aNorm.extractLsb' 64 64)))) ∗
      (ptsTo (ab 0 + 128#64) .full ((leBytes128 bScaled).take 14) ∗
       ptsTo (ab 0 + 142#64) .full (Val.encodeLE .w16 (.int .w16 (bScaled.extractLsb' 112 16)))) ∗
      (ptsTo (ab 0 + 160#64) .full ((leBytes128 aScaled).take 14) ∗
       ptsTo (ab 0 + 174#64) .full (Val.encodeLE .w16 (.int .w16 (aScaled.extractLsb' 112 16)))) ∗
      ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 f128Pow2_120)) ∗
      ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
      ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
      ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 aNorm)) ∗
      ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
      ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
      ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
      (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
       ptsTo (ab 0 + 222#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
      (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
       ptsTo (ab 0 + 238#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
      (roZero ∗ roP120 ∗ roN120)))) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_split_w128_to_w64 (ab 0 + 112#64) bNorm)) ?_
  have h120 : (ab 0 + 112#64) + 8#64 = ab 0 + 120#64 := by bv_omega
  rw [h120]
  prog_steps_block
  rw [hCselB]
  have hEyLeEx := f128NormWitness_ey_le_ex hZeroB hAbsGt hNormA hNormB
  let uLo := aNorm.extractLsb' 0 64
  let uHi := bvInsertBits 0 48 0x1000000000000#64 (aNorm.extractLsb' 64 64)
  let vLo := bNorm.extractLsb' 0 64
  let vHi := bvInsertBits 0 48 0x1000000000000#64 (bNorm.extractLsb' 64 64)
  have hUVal : uHi.toNat * 2 ^ 64 + uLo.toNat = 2 ^ 112 + (f128Mant aNorm).toNat :=
    f128_bfxil_sig aNorm
  have hVVal : vHi.toNat * 2 ^ 64 + vLo.toNat = 2 ^ 112 + (f128Mant bNorm).toNat :=
    f128_bfxil_sig bNorm
  have h213 : 2 ^ 113 = 2 ^ 112 + 2 ^ 112 := by decide
  have hULo : 2 ^ 112 ≤ uHi.toNat * 2 ^ 64 + uLo.toNat := by
    rw [hUVal]; exact Nat.le_add_right _ _
  have hUHi : uHi.toNat * 2 ^ 64 + uLo.toNat < 2 ^ 113 := by
    rw [hUVal, h213]; exact Nat.add_lt_add_left (f128Mant aNorm).isLt _
  have hVLo : 2 ^ 112 ≤ vHi.toNat * 2 ^ 64 + vLo.toNat := by
    rw [hVVal]; exact Nat.le_add_right _ _
  have hVHi : vHi.toNat * 2 ^ 64 + vLo.toNat < 2 ^ 113 := by
    rw [hVVal, h213]; exact Nat.add_lt_add_left (f128Mant bNorm).isLt _
  have hUPos : 0 < uHi.toNat * 2 ^ 64 + uLo.toNat :=
    Nat.lt_of_lt_of_le (Nat.two_pow_pos 112) hULo
  have hULt2V : uHi.toNat * 2 ^ 64 + uLo.toNat < 2 * (vHi.toNat * 2 ^ 64 + vLo.toNat) :=
    Nat.lt_of_lt_of_le hUHi (by rw [h213, ← Nat.two_mul]; exact Nat.mul_le_mul_left 2 hVLo)
  let FRest : SepProp :=
    (ptsTo (ab 0 + 144#64) .full (Val.encodeLE .w64 (.int .w64 (aNorm.extractLsb' 0 64))) ∗
     ptsTo (ab 0 + 152#64) .full (Val.encodeLE .w64 (.int .w64 (aNorm.extractLsb' 64 64)))) ∗
    (ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w64 (.int .w64 (bNorm.extractLsb' 0 64))) ∗
     ptsTo (ab 0 + 120#64) .full (Val.encodeLE .w64 (.int .w64 (bNorm.extractLsb' 64 64)))) ∗
    (ptsTo (ab 0 + 128#64) .full ((leBytes128 bScaled).take 14) ∗
     ptsTo (ab 0 + 142#64) .full (Val.encodeLE .w16 (.int .w16 (bScaled.extractLsb' 112 16)))) ∗
    (ptsTo (ab 0 + 160#64) .full ((leBytes128 aScaled).take 14) ∗
     ptsTo (ab 0 + 174#64) .full (Val.encodeLE .w16 (.int .w16 (aScaled.extractLsb' 112 16)))) ∗
    ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 f128Pow2_120)) ∗
    ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
    ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 aNorm)) ∗
    ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
    ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
    (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
     ptsTo (ab 0 + 222#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
    (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
     ptsTo (ab 0 + 238#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
    (roZero ∗ roP120)
  have hPipe := fmodImpl_rem_pipeline onExit pl ab a b aNorm bNorm ex ey uHi uLo vHi vLo
    FRest hInfA hNormA hNormB hEyLeEx hUVal hVVal (fun r hRel => by
      dsimp only [FRest]
      rw [← h120, ← h142, ← h152, ← h174, ← h222, ← h238]
      refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm : _ ⊢
        (ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 f128Pow2_120)) ∗
         ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
         ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
         ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
         ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 aNorm)) ∗
         ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
         (ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w64 (.int .w64 (bNorm.extractLsb' 0 64))) ∗
          ptsTo ((ab 0 + 112#64) + 8#64) .full (Val.encodeLE .w64 (.int .w64 (bNorm.extractLsb' 64 64)))) ∗
         (ptsTo (ab 0 + 128#64) .full ((leBytes128 bScaled).take 14) ∗
          ptsTo ((ab 0 + 128#64) + 14#64) .full (Val.encodeLE .w16 (.int .w16 (bScaled.extractLsb' 112 16)))) ∗
         (ptsTo (ab 0 + 144#64) .full (Val.encodeLE .w64 (.int .w64 (aNorm.extractLsb' 0 64))) ∗
          ptsTo ((ab 0 + 144#64) + 8#64) .full (Val.encodeLE .w64 (.int .w64 (aNorm.extractLsb' 64 64)))) ∗
         (ptsTo (ab 0 + 160#64) .full ((leBytes128 aScaled).take 14) ∗
          ptsTo ((ab 0 + 160#64) + 14#64) .full (Val.encodeLE .w16 (.int .w16 (aScaled.extractLsb' 112 16)))) ∗
         ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
         ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
         (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
          ptsTo ((ab 0 + 208#64) + 14#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
         (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
          ptsTo ((ab 0 + 224#64) + 14#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
         (roZero ∗ roP120 ∗ roN120))) ?_
      exact fmodImpl_reclaim_15 hAbBound hRel
        (fmodImpl_reclaim_full16 _ _) (fmodImpl_reclaim_full16 _ _)
        (fmodImpl_reclaim_full16 _ _) (fmodImpl_reclaim_full16 _ _)
        (fmodImpl_reclaim_full16 _ _) (bupd_intro _) (bupd_intro _)
        (fmodImpl_reclaim_w64_pair _ _ _) (fmodImpl_reclaim_top16 _ _)
        (fmodImpl_reclaim_w64_pair _ _ _) (fmodImpl_reclaim_top16 _ _)
        (fmodImpl_reclaim_full16 _ _) (fmodImpl_reclaim_full16 _ _)
        (fmodImpl_reclaim_top16 _ _) (fmodImpl_reclaim_top16 _ _))
  dsimp only at hPipe
  have hSleExEy : (BitVec.ofInt 32 ex).sle (BitVec.ofInt 32 ey) = decide (ex ≤ ey) := by
    rw [BitVec.sle_eq_decide,
      bv32_toInt_ofInt_eq (by have := hNormA.hELo; omega) (by have := hNormA.hEHi; omega),
      bv32_toInt_ofInt_eq (by have := hNormB.hELo; omega) (by have := hNormB.hEHi; omega)]
  change _ ⊢ if (BitVec.ofInt 32 ex).sle (BitVec.ofInt 32 ey) = true then _ else _
  rw [hSleExEy]
  by_cases hExLeEy : ex ≤ ey
  · simp only [hExLeEy, decide_true, ↓reduceIte]
    have hExEqEy : ex = ey := by omega
    have hDiff0 : (ex - ey).toNat = 0 := by omega
    rw [hDiff0, Nat.pow_zero, Nat.mul_one] at hPipe
    rw [hExEqEy]
    refine Entails.trans (by dsimp only [FRest, Val.encodeLE]; sep_perm : _ ⊢
      (ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
       (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
        ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
        roN120 ∗ FRest))) ?_
    refine block19_wp onExit pl ab _ a
      (BitVec.zeroExtend 64 (a.extractLsb' 112 16)) uHi uLo vHi vLo ey _
      hVHi hUPos hULt2V ?_ ?_
    · intro hZ
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
         ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
         ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
         roN120 ∗ FRest)) (hPipe.1 hZ)
    · intro rHi rLo R hREq hRPos hRLt113
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
         ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
         ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
         roN120 ∗ FRest)) (hPipe.2 rHi rLo hREq hRPos hRLt113)
  · simp only [hExLeEy, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    refine Entails.trans (by dsimp only [FRest, Val.encodeLE]; sep_perm : _ ⊢
      (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
       ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
       roN120 ∗ FRest)) ?_
    refine block12_loop_wp onExit pl ab _ a
      (BitVec.zeroExtend 64 (a.extractLsb' 112 16)) vHi vLo ey _
      hVHi hNormB.hELo hNormB.hEHi (ex - ey).toNat uHi uLo ex
      hUPos hULt2V (by omega) hNormA.hEHi rfl hPipe.1 ?_
    intro uHi' uLo' U' hUPos' hULt2V' hModEq'
    refine block15_wp onExit pl ab _ a
      (BitVec.zeroExtend 64 (a.extractLsb' 112 16)) uHi' uLo' vHi vLo ey _
      hVHi hUPos' hULt2V' ?_ ?_
    · intro hZ'; rw [hModEq'] at hZ'; exact hPipe.1 hZ'
    · intro rHi rLo R hREq hRPos hRLt113
      rw [hModEq'] at hREq
      exact hPipe.2 rHi rLo hREq hRPos hRLt113

private theorem block7_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64)
    (a b aScaled aNorm : BitVec 128) (ex : Int)
    (hAbBound : (ab 0).toNat + 240 ≤ 2 ^ 64)
    (hZeroB : f128IsZero b = false)
    (hInfA : (f128Exp a).toNat ≠ 32767)
    (hFinB : (f128Exp b).toNat ≠ 32767)
    (hAbsGt : (f128Abs b).toNat < (f128Abs a).toNat)
    (hNormA : F128NormWitness a aNorm ex)
    (hCselA : (if (BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) == 0#32 then
        BitVec.zeroExtend 32 (aScaled.extractLsb' 112 16) - 120#32
       else BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) = BitVec.ofInt 32 ex) :
    ((ptsTo (ab 0 + 160#64) .full ((leBytes128 aScaled).take 14) ∗
      ptsTo (ab 0 + 174#64) .full (Val.encodeLE .w16 (.int .w16 (aScaled.extractLsb' 112 16)))) ∗
     (ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 f128Pow2_120)) ∗
      ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
      ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
      ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 aNorm)) ∗
      ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
      ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗
      ptsToUninit (ab 0 + 144#64) 16 ∗
      ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
      ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
      (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
       ptsTo (ab 0 + 222#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
      (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
       ptsTo (ab 0 + 238#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
      (ptsTo (pl.atomAddr cst16ZeroCanonId) .discarded cst16ZeroCanonAtom.bytes ∗
       ptsTo (pl.atomAddr cst16Pow2_120CanonId) .discarded cst16Pow2_120CanonAtom.bytes ∗
       ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes))) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic fmodf128Impl_l2.allocas ab ∗
                           (fmodImplV4Spec pl).post [.v128 a, .v128 b] rets))
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic fmodf128Impl_l2.allocas ab ∗
                           (fmodImplV4Spec pl).post [.v128 a, .v128 b] rets))
        (fun o _ => onExit o) 7
        [.int .w64 (BitVec.zeroExtend 64 (a.extractLsb' 112 16)),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (b.extractLsb' 112 16)) &&& 0x7fff#32)),
         .int .w64 (ab 0 + 240#64),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32)),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (aScaled.extractLsb' 112 16) - 120#32)),
         .bool ((BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) == 0#32)] := by
  let roZero := ptsTo (pl.atomAddr cst16ZeroCanonId) .discarded cst16ZeroCanonAtom.bytes
  let roP120 := ptsTo (pl.atomAddr cst16Pow2_120CanonId) .discarded cst16Pow2_120CanonAtom.bytes
  let roN120 := ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes
  prog_steps_block
  refine wpProgOps_call_fmodMul rfl fun bScaled hMulB => ?_
  rw [word128OfBytesLE_take16_leBytes128] at hMulB
  have hMulB := hMulB (Or.inr (Or.inl (by decide)))
  prog_steps_block
  refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm : _ ⊢
    (ptsTo (ab 0 + 128#64) .full (Val.encodeLE .w128 (.v128 bScaled)) ∗
     ((ptsTo (ab 0 + 160#64) .full ((leBytes128 aScaled).take 14) ∗
       ptsTo (ab 0 + 174#64) .full (Val.encodeLE .w16 (.int .w16 (aScaled.extractLsb' 112 16)))) ∗
      ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 f128Pow2_120)) ∗
      ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
      ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
      ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 aNorm)) ∗
      ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
      ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 144#64) 16 ∗
      ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
      ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
      (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
       ptsTo (ab 0 + 222#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
      (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
       ptsTo (ab 0 + 238#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
      (roZero ∗ roP120 ∗ roN120)))) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_split_w128_top16 (ab 0 + 128#64) bScaled)) ?_
  have h142 : (ab 0 + 128#64) + 14#64 = ab 0 + 142#64 := by bv_omega
  rw [h142]
  prog_steps_block
  rw [hCselA]
  have hTruncB : BitVec.truncate 32 (BitVec.zeroExtend 64 (b.extractLsb' 112 16)) =
      BitVec.zeroExtend 32 (b.extractLsb' 112 16) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hTruncB]
  have hExpBEq0 : ((BitVec.zeroExtend 32 (b.extractLsb' 112 16) &&& 0x7fff#32) == 0#32) =
      decide ((f128Exp b).toNat = 0) := by
    by_cases h : (f128Exp b).toNat = 0
    · have hv : (BitVec.zeroExtend 32 (b.extractLsb' 112 16) &&& 0x7fff#32) = 0#32 :=
        BitVec.eq_of_toNat_eq (by rw [f128_top16_exp, h]; rfl)
      rw [hv, beq_self_eq_true, decide_eq_true h]
    · have hv : (BitVec.zeroExtend 32 (b.extractLsb' 112 16) &&& 0x7fff#32) ≠ 0#32 := by
        intro hc; apply h; have := congrArg BitVec.toNat hc
        rw [f128_top16_exp] at this; exact this
      rw [beq_false_of_ne hv, decide_eq_false h]
  have hExpBNe0 : ((BitVec.zeroExtend 32 (b.extractLsb' 112 16) &&& 0x7fff#32) != 0#32) =
      !(decide ((f128Exp b).toNat = 0)) := by
    rw [← hExpBEq0]; rfl
  change _ ⊢ if ((BitVec.zeroExtend 32 (b.extractLsb' 112 16) &&& 0x7fff#32) != 0#32) = true then _ else _
  rw [hExpBNe0]
  by_cases hEB0 : (f128Exp b).toNat = 0
  · simp only [hEB0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    simp only [BitVec.or_self]
    have hMBNe : (f128Mant b).toNat ≠ 0 := by
      intro hc
      have hZ := (f128IsZero_iff_exp_mant b).mpr ⟨hEB0, hc⟩
      rw [hZ] at hZeroB; cases hZeroB
    have hSubB := f128Mul_subnormal_pow2_120 (x := f128Abs b) (f128Abs_sign b)
      (by rw [f128Abs_exp]; exact hEB0) (by rw [f128Abs_mant]; exact hMBNe) hMulB
    dsimp only at hSubB
    have hCselB : (if (BitVec.zeroExtend 32 (b.extractLsb' 112 16) &&& 0x7fff#32) == 0#32 then
        BitVec.zeroExtend 32 (bScaled.extractLsb' 112 16) - 120#32
       else BitVec.zeroExtend 32 (b.extractLsb' 112 16) &&& 0x7fff#32) =
        BitVec.ofInt 32 (Int.ofNat (f128Exp bScaled).toNat - 120) := by
      rw [hExpBEq0, decide_eq_true hEB0]
      simp only [↓reduceIte, f128_top16_of_sign_false hSubB.2.2.1]
      have hSub := BitVec.ofInt_add (n := 32) (Int.ofNat (f128Exp bScaled).toNat) (-120)
      simpa [BitVec.sub_eq_add_neg, Int.sub_eq_add_neg] using hSub.symm
    exact block9_wp onExit pl ab a b aScaled bScaled aNorm bScaled ex
      (Int.ofNat (f128Exp bScaled).toNat - 120) hAbBound hZeroB hInfA hAbsGt
      hNormA (f128NormWitness_subnormal hEB0 hMBNe hMulB) hCselB
  · simp only [hEB0, decide_false, Bool.not_false, ↓reduceIte]
    have hCselB : (if (BitVec.zeroExtend 32 (b.extractLsb' 112 16) &&& 0x7fff#32) == 0#32 then
        BitVec.zeroExtend 32 (bScaled.extractLsb' 112 16) - 120#32
       else BitVec.zeroExtend 32 (b.extractLsb' 112 16) &&& 0x7fff#32) =
        BitVec.ofInt 32 (Int.ofNat (f128Exp b).toNat) := by
      rw [hExpBEq0, decide_eq_false hEB0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [f128_top16_exp, BitVec.toNat_ofInt]
      have hLt : (f128Exp b).toNat < 2 ^ 32 := Nat.lt_trans (f128Exp b).isLt (by decide)
      simp only [Int.ofNat_eq_natCast, Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (Int.ofNat_lt.mpr hLt), Int.toNat_natCast]
    exact block9_wp onExit pl ab a b aScaled bScaled aNorm (f128Abs b) ex
      (Int.ofNat (f128Exp b).toNat) hAbBound hZeroB hInfA hAbsGt
      hNormA (f128NormWitness_normal hEB0 hFinB) hCselB

private theorem fmodf128Impl_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (a b : BitVec 128) :
    (ptsTo (pl.atomAddr cst16ZeroCanonId) .discarded cst16ZeroCanonAtom.bytes ∗
     ptsTo (pl.atomAddr cst16Pow2_120CanonId) .discarded cst16Pow2_120CanonAtom.bytes ∗
     ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes) ⊢
      wpProgCall arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
        { tlsBase := 0#64 } (fun o _ => onExit o)
        fmodImplSym 0 [.v128 a, .v128 b] ((fmodImplV4Spec pl).post [.v128 a, .v128 b]) := by
  let roZero := ptsTo (pl.atomAddr cst16ZeroCanonId) .discarded cst16ZeroCanonAtom.bytes
  let roP120 := ptsTo (pl.atomAddr cst16Pow2_120CanonId) .discarded cst16Pow2_120CanonAtom.bytes
  let roN120 := ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes
  refine wpProgCall_enter (A := arm64V4Arch) (P := fmodImplProg) (sym := fmodImplSym)
    (mf := { fn := fmodf128Impl_l2, cc := 0,
             abPred := FrameChunksAbLayout fmodf128Impl_hints.frameSize fmodf128Impl_hints.chunks })
    (by unfold fmodImplProg; exact MidProg.lookup_add_eq _ _ _) rfl ?_
  intro ab _
  have hAllocaEq : midAllocaRes arm64V4Arch.logic fmodf128Impl_l2.allocas ab =
      (⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 240 ∗ emp) := by
    change midAllocaRes arm64V4Arch.logic [{ size := 240, align := 16 }] ab = _
    rw [midAllocaRes_singleton]; rfl
  refine Entails.trans (sepConj_mono_right _ (Entails.of_eq hAllocaEq)) ?_
  refine Entails.trans (by sep_perm :
    ((roZero ∗ roP120 ∗ roN120) ∗ (⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 240 ∗ emp)) ⊢
    (⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 240 ∗ (roZero ∗ roP120 ∗ roN120)))) ?_
  refine sep_pure_left_elim fun hAbBound => ?_
  refine Entails.trans (sepConj_mono_left _ (fmodImpl_split_alloca (ab 0))) ?_
  dsimp only [wpFnTerm]
  -- Block 0: store a at +48, (b, a) at (+208, +224), load +0.0 from sym 0, split +208/+224 for ldurh
  prog_steps_block
  rw [fmodImpl_progArch_symAddr_0]
  dsimp only [roZero]
  prog_steps_block
  rw [fmod_cst16Zero_decode]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0 + 208#64) .full (Val.encodeLE .w128 (.v128 b)) ∗
     ptsTo (ab 0 + 224#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
     (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
      ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
      ptsToUninit (ab 0 + 64#64) 16 ∗
      ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
      ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗
      ptsToUninit (ab 0 + 144#64) 16 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
      ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 192#64) 16 ∗
      (roZero ∗ roP120 ∗ roN120)))) ?_
  refine Entails.trans (sepConj_mono (ptsTo_split_w128_top16 (ab 0 + 208#64) b)
    (sepConj_mono (ptsTo_split_w128_top16 (ab 0 + 224#64) a) (Entails.refl _))) ?_
  have h222 : (ab 0 + 208#64) + 14#64 = ab 0 + 222#64 := by bv_omega
  have h238 : (ab 0 + 224#64) + 14#64 = ab 0 + 238#64 := by bv_omega
  rw [h222, h238]
  prog_steps_block
  -- Shared Block 1 handler for all 3 edge exits (b == 0, b NaN, a NaN/Inf)
  have hBlock1 :
      (f128IsZero b = true ∨ f128IsNaN b = true ∨ (f128Exp a).toNat = 32767) →
      ((ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
        ptsTo (ab 0 + 222#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
       (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
        ptsTo (ab 0 + 238#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
       (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
        ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
        ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
        ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 b)) ∗
        ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
        ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗
        ptsToUninit (ab 0 + 144#64) 16 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
        ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 192#64) 16 ∗
        (roZero ∗ roP120 ∗ roN120))) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased fmodImplProg (fmodImplExt pl)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (fmodImplExt pl) { tlsBase := 0#64 } fmodf128Impl_l2 ab
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fmodf128Impl_l2.allocas ab ∗
                             (fmodImplV4Spec pl).post [.v128 a, .v128 b] rets))
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic fmodf128Impl_l2.allocas ab ∗
                             (fmodImplV4Spec pl).post [.v128 a, .v128 b] rets))
          (fun o _ => onExit o) 1 [] := by
    intro hEdge
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
       ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 b)) ∗
       (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
        ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
        ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
        ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗
        ptsToUninit (ab 0 + 144#64) 16 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
        ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 192#64) 16 ∗
        (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
         ptsTo (ab 0 + 222#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
        (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
         ptsTo (ab 0 + 238#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
        (roZero ∗ roP120 ∗ roN120)))) ?_
    refine block1_wp onExit pl ab _ a b _ ?_
    intro r1 r2 hr1 hr2
    have hr1' := hr1 (fmodMulDomain_of_edge hEdge)
    have hr2' := hr2 (fmodDivDomain_self_of_edge_mul hEdge hr1')
    have hRel := f128Div_self_isNaN_of_edge hEdge hr1' hr2'
    rw [← h222, ← h238]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
       ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
       ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
       ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 b)) ∗
       ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
       ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗
       ptsToUninit (ab 0 + 144#64) 16 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
       ptsToUninit (ab 0 + 176#64) 16 ∗ ptsToUninit (ab 0 + 192#64) 16 ∗
       (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
        ptsTo ((ab 0 + 208#64) + 14#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
       (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
        ptsTo ((ab 0 + 224#64) + 14#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
       (roZero ∗ roP120 ∗ roN120))) ?_
    exact fmodImpl_reclaim_15 hAbBound hRel (bupd_intro _) (bupd_intro _)
      (fmodImpl_reclaim_full16 _ _) (fmodImpl_reclaim_full16 _ _) (fmodImpl_reclaim_full16 _ _)
      (bupd_intro _) (bupd_intro _) (bupd_intro _) (bupd_intro _) (bupd_intro _)
      (bupd_intro _) (bupd_intro _) (bupd_intro _)
      (fmodImpl_reclaim_top16 _ _) (fmodImpl_reclaim_top16 _ _)
  -- Call __eqtf2(b, 0.0)
  refine wpProgOps_call_fmodEq rfl fun rEq0 hEq0 => ?_
  prog_steps_block
  rw [hEq0]
  simp only [BitVec.or_self]
  have hNe0 : (f128CmpLe b 0#128 != 0#32) = !(f128CmpLe b 0#128 == 0#32) := rfl
  change _ ⊢ if (f128CmpLe b 0#128 != 0#32) = true then _ else _
  rw [hNe0, f128CmpLe_zero_eq_zero_iff]
  cases hZeroB : f128IsZero b
  · -- b ≠ 0 → Block 2: __unordtf2(b, b)
    simp only [Bool.not_false, ↓reduceIte]
    prog_steps_block
    refine wpProgOps_call_fmodUnord rfl fun rUn hUn => ?_
    prog_steps_block
    rw [hUn]
    simp only [BitVec.or_self]
    have hUnEq : (BitVec.truncate 32 (f128Unord b b) != 0#32) = f128IsNaN b := by
      unfold f128Unord
      cases f128IsNaN b <;> decide
    change _ ⊢ if (BitVec.truncate 32 (f128Unord b b) != 0#32) = true then _ else _
    rw [hUnEq]
    cases hNanB : f128IsNaN b
    · -- b not NaN → Block 3: check expA == 0x7fff
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hTruncA : BitVec.truncate 32 (BitVec.zeroExtend 64 (a.extractLsb' 112 16)) =
          BitVec.zeroExtend 32 (a.extractLsb' 112 16) := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hTruncA]
      have hExpAEq : ((BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) == 0x7fff#32) =
          decide ((f128Exp a).toNat = 32767) := by
        by_cases h : (f128Exp a).toNat = 32767
        · have hv : (BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) = 0x7fff#32 :=
            BitVec.eq_of_toNat_eq (by rw [f128_top16_exp, h]; rfl)
          rw [hv, beq_self_eq_true, decide_eq_true h]
        · have hv : (BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) ≠ 0x7fff#32 := by
            intro hc; apply h
            have := congrArg BitVec.toNat hc
            rw [f128_top16_exp] at this; exact this
          rw [beq_false_of_ne hv, decide_eq_false h]
      change _ ⊢ if ((BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) == 0x7fff#32) = true then _ else _
      rw [hExpAEq]
      by_cases hInfA : (f128Exp a).toNat = 32767
      · simp only [hInfA, decide_true, ↓reduceIte]
        exact Entails.trans (by dsimp only [Val.encodeLE]; sep_perm) (hBlock1 (Or.inr (Or.inr hInfA)))
      · -- Block 4: clear sign bits at +176 and +192, call __letf2(absA, absB)
        simp only [hInfA, decide_false, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        -- Split +176 for sign clear of a
        refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm : _ ⊢
          (ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
           ((ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
             ptsTo (ab 0 + 222#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
            (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
             ptsTo (ab 0 + 238#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
            ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
            ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
            ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
            ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 b)) ∗
            ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
            ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗
            ptsToUninit (ab 0 + 144#64) 16 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
            ptsToUninit (ab 0 + 192#64) 16 ∗ (roZero ∗ roP120 ∗ roN120)))) ?_
        refine Entails.trans (sepConj_mono_left _ (ptsTo_split_w128_top8 (ab 0 + 176#64) a)) ?_
        have h191 : (ab 0 + 176#64) + 15#64 = ab 0 + 191#64 := by bv_omega
        rw [h191]
        prog_steps_block
        rw [← h191]
        have hByteA : BitVec.truncate 8 (BitVec.zeroExtend 32 (a.extractLsb' 120 8) &&& 0x7f#32) =
            a.extractLsb' 120 8 &&& 0x7f#8 := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hByteA]
        refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm : _ ⊢
          ((ptsTo (ab 0 + 176#64) .full ((leBytes128 a).take 15) ∗
            ptsTo ((ab 0 + 176#64) + 15#64) .full (Val.encodeLE .w8 (.int .w8 (a.extractLsb' 120 8 &&& 0x7f#8)))) ∗
           (ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (.v128 b)) ∗
            ((ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
              ptsTo (ab 0 + 222#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
             (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
              ptsTo (ab 0 + 238#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
             ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
             ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
             ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
             ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 b)) ∗
             ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
             ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗
             ptsToUninit (ab 0 + 144#64) 16 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
             (roZero ∗ roP120 ∗ roN120))))) ?_
        refine Entails.trans (sepConj_mono (ptsTo_merge_w128_clear_sign (ab 0 + 176#64) a)
          (sepConj_mono_left _ (ptsTo_split_w128_top8 (ab 0 + 192#64) b))) ?_
        have h207 : (ab 0 + 192#64) + 15#64 = ab 0 + 207#64 := by bv_omega
        rw [h207]
        prog_steps_block
        rw [← h207]
        have hByteB : BitVec.truncate 8 (BitVec.zeroExtend 32 (b.extractLsb' 120 8) &&& 0x7f#32) =
            b.extractLsb' 120 8 &&& 0x7f#8 := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hByteB]
        refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm : _ ⊢
          ((ptsTo (ab 0 + 192#64) .full ((leBytes128 b).take 15) ∗
            ptsTo ((ab 0 + 192#64) + 15#64) .full (Val.encodeLE .w8 (.int .w8 (b.extractLsb' 120 8 &&& 0x7f#8)))) ∗
           (ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
            (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
             ptsTo (ab 0 + 222#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
            (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
             ptsTo (ab 0 + 238#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
            ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
            ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
            ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
            ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 b)) ∗
            ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
            ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗
            ptsToUninit (ab 0 + 144#64) 16 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
            (roZero ∗ roP120 ∗ roN120)))) ?_
        refine Entails.trans (sepConj_mono_left _ (ptsTo_merge_w128_clear_sign (ab 0 + 192#64) b)) ?_
        prog_steps_block
        -- Call __letf2(absA, absB)
        refine wpProgOps_call_fmodLe rfl fun rLe hLe => ?_
        prog_steps_block
        rw [hLe]
        simp only [BitVec.or_self]
        have hCmp := f128CmpLe_abs_cases hInfA hZeroB hNanB
        have hSleCases : (f128CmpLe (f128Abs a) (f128Abs b)).sle 0#32 =
            decide ((f128Abs a).toNat ≤ (f128Abs b).toNat) := by
          by_cases hLt : (f128Abs a).toNat < (f128Abs b).toNat
          · rw [hCmp.1.mpr hLt, decide_eq_true (Nat.le_of_lt hLt)]; decide
          · by_cases hEq : (f128Abs a).toNat = (f128Abs b).toNat
            · rw [hCmp.2.1.mpr hEq, decide_eq_true (Nat.le_of_eq hEq)]; decide
            · have hGt : (f128Abs b).toNat < (f128Abs a).toNat := by omega
              rw [hCmp.2.2.mpr hGt, decide_eq_false (by omega)]; decide
        change _ ⊢ if (f128CmpLe (f128Abs a) (f128Abs b)).sle 0#32 = true then _ else _
        rw [hSleCases]
        by_cases hAbsLe : (f128Abs a).toNat ≤ (f128Abs b).toNat
        · -- Block 17: |a| ≤ |b| → __eqtf2(absA, absB)
          simp only [hAbsLe, decide_true, ↓reduceIte]
          prog_steps_block
          refine wpProgOps_call_fmodEq rfl fun rEqA hEqA => ?_
          prog_steps_block
          rw [hEqA]
          have hNeEq : (f128CmpLe (f128Abs a) (f128Abs b) != 0#32) =
              decide ((f128Abs a).toNat < (f128Abs b).toNat) := by
            by_cases hLt : (f128Abs a).toNat < (f128Abs b).toNat
            · rw [hCmp.1.mpr hLt, decide_eq_true hLt]; decide
            · have hEq : (f128Abs a).toNat = (f128Abs b).toNat := by omega
              rw [hCmp.2.1.mpr hEq, decide_eq_false hLt]; decide
          change _ ⊢ if (f128CmpLe (f128Abs a) (f128Abs b) != 0#32) = true then _ else _
          rw [hNeEq]
          by_cases hAbsLt : (f128Abs a).toNat < (f128Abs b).toNat
          · -- Block 27: |a| < |b| → return a
            simp only [hAbsLt, decide_true, ↓reduceIte]
            prog_steps_block
            have hRel : F128FmodRel a b a := by
              unfold F128FmodRel F128ResultEq
              rw [f128Fmod_of_abs_lt hInfA hZeroB hNanB hAbsLt]
              have hNanA : f128IsNaN a = false := by
                cases h1 : f128IsNaN a
                · rfl
                · exact absurd ((f128IsNaN_iff_exp_mant a).mp h1).1 hInfA
              rw [hNanA]; rfl
            rw [← h222, ← h238]
            refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm : _ ⊢
              (ptsToUninit (ab 0) 16 ∗
               ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
               ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
               ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
               ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
               ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
               ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗
               ptsToUninit (ab 0 + 144#64) 16 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
               ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
               ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
               (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
                ptsTo ((ab 0 + 208#64) + 14#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
               (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
                ptsTo ((ab 0 + 224#64) + 14#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
               (roZero ∗ roP120 ∗ roN120))) ?_
            exact fmodImpl_reclaim_15 hAbBound hRel (bupd_intro _)
              (fmodImpl_reclaim_full16 _ _) (fmodImpl_reclaim_full16 _ _)
              (fmodImpl_reclaim_full16 _ _) (fmodImpl_reclaim_full16 _ _)
              (bupd_intro _) (bupd_intro _) (bupd_intro _) (bupd_intro _) (bupd_intro _) (bupd_intro _)
              (fmodImpl_reclaim_full16 _ _) (fmodImpl_reclaim_full16 _ _)
              (fmodImpl_reclaim_top16 _ _) (fmodImpl_reclaim_top16 _ _)
          · -- Block 18 → Block 26: |a| = |b| → return a * +0.0
            simp only [hAbsLt, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hAbsEq : (f128Abs a).toNat = (f128Abs b).toNat := by omega
            prog_steps_block
            refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm : _ ⊢
              (ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
               (ptsToUninit (ab 0) 16 ∗
                ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
                ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
                ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
                ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
                ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗
                ptsToUninit (ab 0 + 144#64) 16 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
                ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
                ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
                (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
                 ptsTo (ab 0 + 222#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
                (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
                 ptsTo (ab 0 + 238#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
                (roZero ∗ roP120 ∗ roN120)))) ?_
            refine block26_wp onExit pl ab _ a _ ?_
            intro r hMul
            have hEqR := f128Mul_zero_of_finite hInfA hMul
            have hRel : F128FmodRel a b r := by
              unfold F128FmodRel F128ResultEq
              rw [f128Fmod_of_abs_eq hInfA hZeroB hAbsEq, f128IsNaN_of_packZero]
              exact hEqR
            rw [← h222, ← h238]
            refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm : _ ⊢
              (ptsToUninit (ab 0) 16 ∗
               ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
               ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
               ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
               ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
               ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
               ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗
               ptsToUninit (ab 0 + 144#64) 16 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗
               ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
               ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
               (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
                ptsTo ((ab 0 + 208#64) + 14#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
               (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
                ptsTo ((ab 0 + 224#64) + 14#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
               (roZero ∗ roP120 ∗ roN120))) ?_
            exact fmodImpl_reclaim_15 hAbBound hRel (bupd_intro _)
              (fmodImpl_reclaim_full16 _ _) (fmodImpl_reclaim_full16 _ _)
              (fmodImpl_reclaim_full16 _ _) (fmodImpl_reclaim_full16 _ _)
              (bupd_intro _) (bupd_intro _) (bupd_intro _) (bupd_intro _) (bupd_intro _) (bupd_intro _)
              (fmodImpl_reclaim_full16 _ _) (fmodImpl_reclaim_full16 _ _)
              (fmodImpl_reclaim_top16 _ _) (fmodImpl_reclaim_top16 _ _)
        · -- Block 5: |a| > |b| > 0, both finite non-zero!
          simp only [hAbsLe, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hAbsGt : (f128Abs b).toNat < (f128Abs a).toNat := by omega
          have hFinB : (f128Exp b).toNat ≠ 32767 := by
            intro hc
            have hGeB : 32767 * 2 ^ 112 ≤ (f128Abs b).toNat := by
              rw [f128Abs_toNat_eq, hc]; exact Nat.le_add_right _ _
            have hLtA : (f128Abs a).toNat < 32767 * 2 ^ 112 := by
              rw [f128Abs_toNat_eq]
              have hEA : (f128Exp a).toNat + 1 ≤ 32767 := by have := (f128Exp a).isLt; omega
              have h1 : (f128Exp a).toNat * 2 ^ 112 + (f128Mant a).toNat <
                  ((f128Exp a).toNat + 1) * 2 ^ 112 := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left (f128Mant a).isLt _
              exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hEA)
            omega
          have hNzA : f128IsZero a = false := by
            cases hza : f128IsZero a
            · rfl
            · exfalso
              have ⟨h1, h2⟩ := (f128IsZero_iff_exp_mant a).mp hza
              have hA0 : (f128Abs a).toNat = 0 := by rw [f128Abs_toNat_eq, h1, h2]
              omega
          prog_steps_block
          rw [fmodImpl_progArch_symAddr_6]
          dsimp only [roP120]
          prog_steps_block
          rw [fmod_cst16Pow2_120_decode]
          refine wpProgOps_call_fmodMul rfl fun aScaled hMulA => ?_
          have hMulA := hMulA (Or.inr (Or.inl (by decide)))
          prog_steps_block
          -- Split +160 (`aScaled`) to read `ldurh w8, [x29, #-0x42]` (`ab 0 + 174#64`)
          refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm : _ ⊢
            (ptsTo (ab 0 + 160#64) .full (Val.encodeLE .w128 (.v128 aScaled)) ∗
             (ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 f128Pow2_120)) ∗
              ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
              ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
              ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 a)) ∗
              ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
              ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
              ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗
              ptsToUninit (ab 0 + 144#64) 16 ∗
              ptsTo (ab 0 + 176#64) .full (Val.encodeLE .w128 (.v128 (f128Abs a))) ∗
              ptsTo (ab 0 + 192#64) .full (Val.encodeLE .w128 (.v128 (f128Abs b))) ∗
              (ptsTo (ab 0 + 208#64) .full ((leBytes128 b).take 14) ∗
               ptsTo (ab 0 + 222#64) .full (Val.encodeLE .w16 (.int .w16 (b.extractLsb' 112 16)))) ∗
              (ptsTo (ab 0 + 224#64) .full ((leBytes128 a).take 14) ∗
               ptsTo (ab 0 + 238#64) .full (Val.encodeLE .w16 (.int .w16 (a.extractLsb' 112 16)))) ∗
              (roZero ∗ roP120 ∗ roN120)))) ?_
          refine Entails.trans (sepConj_mono_left _ (ptsTo_split_w128_top16 (ab 0 + 160#64) aScaled)) ?_
          have h174 : (ab 0 + 160#64) + 14#64 = ab 0 + 174#64 := by bv_omega
          rw [h174]
          prog_steps_block
          -- Branch on `expA == 0` (Block 5 → Block 6 vs Block 7)
          have hExpAEq0 : ((BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) == 0#32) =
              decide ((f128Exp a).toNat = 0) := by
            by_cases h : (f128Exp a).toNat = 0
            · have hv : (BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) = 0#32 :=
                BitVec.eq_of_toNat_eq (by rw [f128_top16_exp, h]; rfl)
              rw [hv, beq_self_eq_true, decide_eq_true h]
            · have hv : (BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) ≠ 0#32 := by
                intro hc; apply h; have := congrArg BitVec.toNat hc
                rw [f128_top16_exp] at this; exact this
              rw [beq_false_of_ne hv, decide_eq_false h]
          have hExpANe0 : ((BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) != 0#32) =
              !(decide ((f128Exp a).toNat = 0)) := by
            rw [← hExpAEq0]; rfl
          change _ ⊢ if ((BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) != 0#32) = true then _ else _
          rw [hExpANe0]
          by_cases hEA0 : (f128Exp a).toNat = 0
          · -- Block 6: subnormal a (`aNorm = aScaled`, stored at +64)
            simp only [hEA0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            have hMANe : (f128Mant a).toNat ≠ 0 := by
              intro hc
              have hZ := (f128IsZero_iff_exp_mant a).mpr ⟨hEA0, hc⟩
              rw [hZ] at hNzA; cases hNzA
            have hSubA := f128Mul_subnormal_pow2_120 (x := f128Abs a) (f128Abs_sign a)
              (by rw [f128Abs_exp]; exact hEA0) (by rw [f128Abs_mant]; exact hMANe) hMulA
            dsimp only at hSubA
            have hCselA : (if (BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) == 0#32 then
                BitVec.zeroExtend 32 (aScaled.extractLsb' 112 16) - 120#32
               else BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) =
                BitVec.ofInt 32 (Int.ofNat (f128Exp aScaled).toNat - 120) := by
              rw [hExpAEq0, decide_eq_true hEA0]
              simp only [↓reduceIte, f128_top16_of_sign_false hSubA.2.2.1]
              have hSub := BitVec.ofInt_add (n := 32) (Int.ofNat (f128Exp aScaled).toNat) (-120)
              simpa [BitVec.sub_eq_add_neg, Int.sub_eq_add_neg] using hSub.symm
            exact Entails.trans (by dsimp only [Val.encodeLE]; sep_perm)
              (block7_wp onExit pl ab a b aScaled aScaled
                (Int.ofNat (f128Exp aScaled).toNat - 120) hAbBound hZeroB hInfA hFinB hAbsGt
                (f128NormWitness_subnormal hEA0 hMANe hMulA) hCselA)
          · -- Normal a (`aNorm = f128Abs a`)
            simp only [hEA0, decide_false, Bool.not_false, ↓reduceIte]
            have hCselA : (if (BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) == 0#32 then
                BitVec.zeroExtend 32 (aScaled.extractLsb' 112 16) - 120#32
               else BitVec.zeroExtend 32 (a.extractLsb' 112 16) &&& 0x7fff#32) =
                BitVec.ofInt 32 (Int.ofNat (f128Exp a).toNat) := by
              rw [hExpAEq0, decide_eq_false hEA0]
              simp only [Bool.false_eq_true, ↓reduceIte]
              apply BitVec.eq_of_toNat_eq
              rw [f128_top16_exp, BitVec.toNat_ofInt]
              have hLt : (f128Exp a).toNat < 2 ^ 32 := Nat.lt_trans (f128Exp a).isLt (by decide)
              simp only [Int.ofNat_eq_natCast, Int.emod_eq_of_lt (Int.natCast_nonneg _)
                (Int.ofNat_lt.mpr hLt), Int.toNat_natCast]
            exact Entails.trans (by dsimp only [Val.encodeLE]; sep_perm)
              (block7_wp onExit pl ab a b aScaled (f128Abs a)
                (Int.ofNat (f128Exp a).toNat) hAbBound hZeroB hInfA hFinB hAbsGt
                (f128NormWitness_normal hEA0 hInfA) hCselA)
    · -- b is NaN → Block 1
      simp only [↓reduceIte]
      exact Entails.trans (by dsimp only [Val.encodeLE]; sep_perm) (hBlock1 (Or.inr (Or.inl hNanB)))
  · -- b is ±0 → Block 1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact Entails.trans (by dsimp only [Val.encodeLE]; sep_perm) (hBlock1 (Or.inl hZeroB))

/-! ### Machine Linking for `fmod_f128` (`Arm64ExtSound` + `Arm64ProgLinked` → `AbiCallOk`) -/

private theorem fmodImpl_ext_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {eqStack leStack unordStack mulStack divStack : Nat}
    (hEq : AbiCallOk onExit (pl.symAddr "__eqtf2") ctx (fmodCmpLeSpec eqStack))
    (hLe : AbiCallOk onExit (pl.symAddr "__letf2") ctx (fmodCmpLeSpec leStack))
    (hUnord : AbiCallOk onExit (pl.symAddr "__unordtf2") ctx (fmodUnordSpec unordStack))
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (fmodMulSpec mulStack))
    (hDiv : AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fmodDivSpec divStack)) :
    Arm64ExtSound onExit ctx (fmodImplExt pl)
      (fmodImplStackOf eqStack leStack unordStack mulStack divStack) .sysv := by
  unfold fmodImplExt
  refine arm64ExtSound_withCall
    (arm64ExtSound_withCall
      (arm64ExtSound_withCall
        (arm64ExtSound_withCall
          (arm64ExtSound_withCall
            (arm64ExtSound_empty (fmodImplSymAddr pl) fmodf128Impl_ccTable
              (fmodImplStackOf eqStack leStack unordStack mulStack divStack))
            (cc := aapcs64CallConv 0 1 2 0 false)
            (sig := { argLocs := [.v 0, .v 1], retLocs := [.x 0], stackNeed := eqStack, flavor := .sysv })
            rfl rfl ?_)
          (cc := aapcs64CallConv 0 0 2 1 false)
          (sig := { argLocs := [.v 0, .v 1], retLocs := [.v 0], stackNeed := mulStack, flavor := .sysv })
          rfl rfl ?_)
        (cc := aapcs64CallConv 0 0 2 1 false)
        (sig := { argLocs := [.v 0, .v 1], retLocs := [.v 0], stackNeed := divStack, flavor := .sysv })
        rfl rfl ?_)
      (cc := aapcs64CallConv 0 1 2 0 false)
      (sig := { argLocs := [.v 0, .v 1], retLocs := [.x 0], stackNeed := unordStack, flavor := .sysv })
      rfl rfl ?_)
    (cc := aapcs64CallConv 0 1 2 0 false)
    (sig := { argLocs := [.v 0, .v 1], retLocs := [.x 0], stackNeed := leStack, flavor := .sysv })
    rfl rfl ?_
  · refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 1 2 0 false) (stackNeed := eqStack)
      (v4Spec := fmodCmpLeV4Spec) rfl (Nat.le_refl _)
      (fun rb => by dsimp only [fmodCmpLeSpec]; sep_perm) (fun _ _ => Entails.refl _) hEq
  · refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 0 2 1 false) (stackNeed := mulStack)
      (v4Spec := fmodMulV4Spec) rfl (Nat.le_refl _)
      (fun rb => by dsimp only [fmodMulSpec]; sep_perm) (fun _ _ => Entails.refl _) hMul
  · refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 0 2 1 false) (stackNeed := divStack)
      (v4Spec := fmodDivV4Spec) rfl (Nat.le_refl _)
      (fun rb => by dsimp only [fmodDivSpec]; sep_perm) (fun _ _ => Entails.refl _) hDiv
  · refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 1 2 0 false) (stackNeed := unordStack)
      (v4Spec := fmodUnordV4Spec) rfl (Nat.le_refl _)
      (fun rb => by dsimp only [fmodUnordSpec]; sep_perm) (fun _ _ => Entails.refl _) hUnord
  · refine abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 1 2 0 false) (stackNeed := leStack)
      (v4Spec := fmodCmpLeV4Spec) rfl (Nat.le_refl _)
      (fun rb => by dsimp only [fmodCmpLeSpec]; sep_perm) (fun _ _ => Entails.refl _) hLe

private theorem fmodImpl_prog_linked
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {eqStack leStack unordStack mulStack divStack : Nat}
    (hCode : ctx ⊢ CodeAtomLoaded fmodf128ImplCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded fmodf128ImplCanonAtom pl)
    (hDefEq : pl.undefWeak "__eqtf2" = false)
    (hDefLe : pl.undefWeak "__letf2" = false)
    (hDefUnord : pl.undefWeak "__unordtf2" = false)
    (hDefMul : pl.undefWeak "__multf3" = false)
    (hDefDiv : pl.undefWeak "__divtf3" = false)
    (hEq : AbiCallOk onExit (pl.symAddr "__eqtf2") ctx (fmodCmpLeSpec eqStack))
    (hLe : AbiCallOk onExit (pl.symAddr "__letf2") ctx (fmodCmpLeSpec leStack))
    (hUnord : AbiCallOk onExit (pl.symAddr "__unordtf2") ctx (fmodUnordSpec unordStack))
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (fmodMulSpec mulStack))
    (hDiv : AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fmodDivSpec divStack)) :
    Arm64ProgLinked onExit ctx fmodImplProg (fmodImplExt pl)
      (fmodImplStackOf eqStack leStack unordStack mulStack divStack) .sysv := by
  let maxCallee := Nat.max eqStack (Nat.max leStack (Nat.max unordStack (Nat.max mulStack divStack)))
  refine arm64ProgLinked_add
    (arm64ProgLinked_empty (fmodImpl_ext_sound hEq hLe hUnord hMul hDiv))
    (cc := fmodf128Impl_cc) rfl ?_
  intro envCtx hSym _ hConv hCalls
  have hStackEq : fmodImplStackOf eqStack leStack unordStack mulStack divStack fmodImplSym =
      fmodf128Impl_hints.frameSize + maxCallee := rfl
  rw [hStackEq]
  refine fmodf128Impl_lowerSoundWith onExit pl ctx envCtx maxCallee
    (fun d => fmodImplStackOf eqStack leStack unordStack mulStack divStack d.sym) hCode hVen ?_ ?_ ?_
  · intro d hd
    have hMem : d ∈ fmodf128Impl_hints.callees := hd
    simp only [fmodf128Impl_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    · exact Nat.le_trans (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · intro desc calleeCc sig spec hd hLk hSig hCall
    have hMem : desc ∈ fmodf128Impl_hints.callees := hd
    simp only [fmodf128Impl_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · refine ⟨hDefEq, ?_⟩
      have hFn := hCalls 1 1 calleeCc sig spec hLk hSig hCall
      have hAddr : (fmodImplExt pl).symAddr 1 = pl.resolveTarget (.sym "__eqtf2" true) 0 := by
        change pl.symAddr "__eqtf2" = pl.symAddr "__eqtf2" + 0#64; bv_omega
      rw [← hAddr]; exact hFn
    · refine ⟨hDefMul, ?_⟩
      have hFn := hCalls 2 2 calleeCc sig spec hLk hSig hCall
      have hAddr : (fmodImplExt pl).symAddr 2 = pl.resolveTarget (.sym "__multf3" true) 0 := by
        change pl.symAddr "__multf3" = pl.symAddr "__multf3" + 0#64; bv_omega
      rw [← hAddr]; exact hFn
    · refine ⟨hDefDiv, ?_⟩
      have hFn := hCalls 3 2 calleeCc sig spec hLk hSig hCall
      have hAddr : (fmodImplExt pl).symAddr 3 = pl.resolveTarget (.sym "__divtf3" true) 0 := by
        change pl.symAddr "__divtf3" = pl.symAddr "__divtf3" + 0#64; bv_omega
      rw [← hAddr]; exact hFn
    · refine ⟨hDefUnord, ?_⟩
      have hFn := hCalls 4 1 calleeCc sig spec hLk hSig hCall
      have hAddr : (fmodImplExt pl).symAddr 4 = pl.resolveTarget (.sym "__unordtf2" true) 0 := by
        change pl.symAddr "__unordtf2" = pl.symAddr "__unordtf2" + 0#64; bv_omega
      rw [← hAddr]; exact hFn
    · refine ⟨hDefLe, ?_⟩
      have hFn := hCalls 5 1 calleeCc sig spec hLk hSig hCall
      have hAddr : (fmodImplExt pl).symAddr 5 = pl.resolveTarget (.sym "__letf2" true) 0 := by
        change pl.symAddr "__letf2" = pl.symAddr "__letf2" + 0#64; bv_omega
      rw [← hAddr]; exact hFn
  · intro desc hd
    have hMem : desc ∈ fmodf128Impl_hints.dataRefs := hd
    simp only [fmodf128Impl_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · rw [hSym]
      change pl.atomAddr cst16ZeroCanonId + 0#64 = pl.atomAddr cst16ZeroCanonId + 0#64 + 0#64
      rw [BitVec.add_zero, BitVec.add_zero]
    · rw [hSym]
      change pl.atomAddr cst16Pow2_120CanonId + 0#64 = pl.atomAddr cst16Pow2_120CanonId + 0#64 + 0#64
      rw [BitVec.add_zero, BitVec.add_zero]
    · rw [hSym]
      change pl.atomAddr cst16Pow2_neg120CanonId + 0#64 =
        pl.atomAddr cst16Pow2_neg120CanonId + 0#64 + 0#64
      rw [BitVec.add_zero, BitVec.add_zero]

private theorem roData_cst16Zero_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded cst16ZeroCanonAtom pl ⊢
      ptsTo (pl.atomAddr cst16ZeroCanonId) .discarded cst16ZeroCanonAtom.bytes := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := cst16ZeroCanonAtom) (pl := pl)
    (off := 0) (len := 16) rfl (by decide) (by decide)
  have hAdd : pl.atomAddr cst16ZeroCanonAtom.id + BitVec.ofNat 64 0 = pl.atomAddr cst16ZeroCanonId :=
    BitVec.add_zero _
  have hTake : (cst16ZeroCanonAtom.bytes.drop 0).take 16 = cst16ZeroCanonAtom.bytes := by decide
  rw [hAdd, hTake] at h; exact h

private theorem roData_cst16Pow2_120_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded cst16Pow2_120CanonAtom pl ⊢
      ptsTo (pl.atomAddr cst16Pow2_120CanonId) .discarded cst16Pow2_120CanonAtom.bytes := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := cst16Pow2_120CanonAtom) (pl := pl)
    (off := 0) (len := 16) rfl (by decide) (by decide)
  have hAdd : pl.atomAddr cst16Pow2_120CanonAtom.id + BitVec.ofNat 64 0 =
      pl.atomAddr cst16Pow2_120CanonId := BitVec.add_zero _
  have hTake : (cst16Pow2_120CanonAtom.bytes.drop 0).take 16 = cst16Pow2_120CanonAtom.bytes := by
    decide
  rw [hAdd, hTake] at h; exact h

private theorem roData_cst16Pow2_neg120_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded cst16Pow2_neg120CanonAtom pl ⊢
      ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := cst16Pow2_neg120CanonAtom) (pl := pl)
    (off := 0) (len := 16) rfl (by decide) (by decide)
  have hAdd : pl.atomAddr cst16Pow2_neg120CanonAtom.id + BitVec.ofNat 64 0 =
      pl.atomAddr cst16Pow2_neg120CanonId := BitVec.add_zero _
  have hTake : (cst16Pow2_neg120CanonAtom.bytes.drop 0).take 16 =
      cst16Pow2_neg120CanonAtom.bytes := by decide
  rw [hAdd, hTake] at h; exact h

private theorem fmodf128Impl_of_callees_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {eqStack leStack unordStack mulStack divStack : Nat}
    (hCode : ctx ⊢ CodeAtomLoaded fmodf128ImplCanonAtom pl)
    (hRo0 : ctx ⊢ RODataAtomLoaded cst16ZeroCanonAtom pl)
    (hRo120 : ctx ⊢ RODataAtomLoaded cst16Pow2_120CanonAtom pl)
    (hRoN120 : ctx ⊢ RODataAtomLoaded cst16Pow2_neg120CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded fmodf128ImplCanonAtom pl)
    (hDefEq : pl.undefWeak "__eqtf2" = false)
    (hDefLe : pl.undefWeak "__letf2" = false)
    (hDefUnord : pl.undefWeak "__unordtf2" = false)
    (hDefMul : pl.undefWeak "__multf3" = false)
    (hDefDiv : pl.undefWeak "__divtf3" = false)
    (hEq : AbiCallOk onExit (pl.symAddr "__eqtf2") ctx (fmodCmpLeSpec eqStack))
    (hLe : AbiCallOk onExit (pl.symAddr "__letf2") ctx (fmodCmpLeSpec leStack))
    (hUnord : AbiCallOk onExit (pl.symAddr "__unordtf2") ctx (fmodUnordSpec unordStack))
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (fmodMulSpec mulStack))
    (hDiv : AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fmodDivSpec divStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr fmodf128ImplCanonAtom.id)
      (V4CallSpec.toCallSpec
        { argLocs := [.v 0, .v 1], retLocs := [.v 0],
          stackNeed := fmodf128ImplStackNeed eqStack leStack unordStack mulStack divStack,
          flavor := .sysv }
        (fmodImplV4Spec pl)) := by
  have hLinked := fmodImpl_prog_linked hCode hVen hDefEq hDefLe hDefUnord hDefMul hDefDiv
    hEq hLe hUnord hMul hDiv
  exact fnSpecAt_of_wpProgCall_ctx (tp := 0#64) (sym := fmodImplSym) (ccId := 0)
    (cc := fmodf128Impl_cc)
    (sig := { argLocs := [.v 0, .v 1], retLocs := [.v 0],
              stackNeed := fmodf128ImplStackNeed eqStack leStack unordStack mulStack divStack,
              flavor := .sysv })
    (spec := fmodImplV4Spec pl) hLinked rfl rfl fun args => by
      dsimp only [fmodImplV4Spec]
      refine Entails.trans (by sep_perm : (ctx ∗ ⌜∃ a b, args = [.v128 a, .v128 b]⌝) ⊢
        (⌜∃ a b, args = [.v128 a, .v128 b]⌝ ∗ ctx)) ?_
      refine sep_pure_left_elim fun ⟨a, b, hArgs⟩ => ?_
      subst hArgs
      have hRoTriple : ctx ⊢
          (ptsTo (pl.atomAddr cst16ZeroCanonId) .discarded cst16ZeroCanonAtom.bytes ∗
           ptsTo (pl.atomAddr cst16Pow2_120CanonId) .discarded cst16Pow2_120CanonAtom.bytes ∗
           ptsTo (pl.atomAddr cst16Pow2_neg120CanonId) .discarded cst16Pow2_neg120CanonAtom.bytes) := by
        refine Entails.trans (Entails.of_eq (pers_dup ctx)) ?_
        refine sepConj_mono (Entails.trans hRo0 (roData_cst16Zero_ptsTo pl)) ?_
        refine Entails.trans (Entails.of_eq (pers_dup ctx)) ?_
        exact sepConj_mono (Entails.trans hRo120 (roData_cst16Pow2_120_ptsTo pl))
          (Entails.trans hRoN120 (roData_cst16Pow2_neg120_ptsTo pl))
      exact Entails.trans hRoTriple (fmodf128Impl_wp onExit pl a b)

/-! ### ProofLib V5 Verification of `fmodf128` Wrapper (`4` insns, tail-calling `fmod_f128`) -/

private def fmodWrapSym : SymId := 1

private def fmodWrapSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr fmodf128ImplCanonId
  | 1 => pl.atomAddr fmodf128CanonAtom.id
  | _ => 0#64

private def fmodWrapStackOf (implStack : Nat) : SymId → Nat
  | 0 => implStack
  | 1 => fmodf128StackNeed implStack
  | _ => 0

private def fmodWrapV4Spec : V4CallSpec SepProp where
  cc := 0
  pre args := ⌜∃ a b : BitVec 128, args = [.v128 a, .v128 b]⌝
  post args rets :=
    match args, rets with
    | [.v128 a, .v128 b], [.v128 r] => ⌜F128FmodRel a b r⌝
    | _, _ => ⌜False⌝

private def fmodWrapImplV4Spec : V4CallSpec SepProp where
  cc := 1
  pre args := ⌜∃ a b : BitVec 128, args = [.v128 a, .v128 b]⌝
  post args rets :=
    match args, rets with
    | [.v128 a, .v128 b], [.v128 r] => ⌜F128FmodRel a b r⌝
    | _, _ => ⌜False⌝

private def fmodWrapExt (pl : LinkPlacement) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (fmodWrapSymAddr pl) fmodf128_ccTable).withCall 0 1 fmodWrapImplV4Spec

private def fmodWrapProg : MidProg :=
  MidProg.add MidProg.empty fmodWrapSym
    { fn := fmodf128_l2, cc := 0,
      abPred := FrameChunksAbLayout fmodf128_hints.frameSize fmodf128_hints.chunks }

private theorem fmodWrap_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (a b : BitVec 128) :
    emp ⊢ wpProgCall arm64V4Arch .erased fmodWrapProg (fmodWrapExt pl)
      { tlsBase := 0#64 } (fun o _ => onExit o)
      fmodWrapSym 0 [.v128 a, .v128 b] (fmodWrapV4Spec.post [.v128 a, .v128 b]) := by
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := fmodWrapProg) (sym := fmodWrapSym)
    (mf := { fn := fmodf128_l2, cc := 0,
             abPred := FrameChunksAbLayout fmodf128_hints.frameSize fmodf128_hints.chunks })
    (by unfold fmodWrapProg; exact MidProg.lookup_add_eq _ _ _) rfl rfl ?_
  intro ab _
  dsimp only [wpFnTerm]
  prog_steps_block
  refine arm64WpProgTerm_tailCall_ext (P := fmodWrapProg) (ext := fmodWrapExt pl)
    (spec := fmodWrapImplV4Spec) (F := emp)
    (by unfold fmodWrapProg; rw [MidProg.lookup_add_ne _ _ (by decide), MidProg.lookup_empty])
    (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
  · dsimp only [fmodWrapImplV4Spec, envGetList, envGet, List.map]
    refine Entails.trans (by sep_perm : emp ⊢ (emp ∗ emp))
      (sepConj_mono_left _ (pure_intro ⟨a, b, rfl⟩))
  · intro rets
    dsimp only [fmodWrapImplV4Spec, fmodWrapV4Spec, envGetList, envGet, List.map]
    sep_perm

private theorem fmodWrap_ext_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {implStack : Nat}
    (hImpl : AbiCallOk onExit (pl.atomAddr fmodf128ImplCanonId) ctx (fmodf128Spec implStack)) :
    Arm64ExtSound onExit ctx (fmodWrapExt pl) (fmodWrapStackOf implStack) .sysv := by
  unfold fmodWrapExt
  refine arm64ExtSound_withCall
    (arm64ExtSound_empty (fmodWrapSymAddr pl) fmodf128_ccTable (fmodWrapStackOf implStack))
    (cc := aapcs64CallConv 0 0 2 1 false)
    (sig := { argLocs := [.v 0, .v 1], retLocs := [.v 0], stackNeed := implStack, flavor := .sysv })
    rfl rfl ?_
  exact abiCallOk_seam_fnSpecAt (cc := aapcs64CallConv 0 0 2 1 false) (stackNeed := implStack)
    (v4Spec := fmodWrapImplV4Spec) rfl (Nat.le_refl _)
    (fun rb => by dsimp only [fmodf128Spec]; sep_perm) (fun _ _ => Entails.refl _) hImpl

private theorem fmodWrap_prog_linked
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {implStack : Nat}
    (hCode : ctx ⊢ CodeAtomLoaded fmodf128CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded fmodf128CanonAtom pl)
    (hImpl : AbiCallOk onExit (pl.atomAddr fmodf128ImplCanonId) ctx (fmodf128Spec implStack)) :
    Arm64ProgLinked onExit ctx fmodWrapProg (fmodWrapExt pl) (fmodWrapStackOf implStack) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty (fmodWrap_ext_sound hImpl))
    (cc := fmodf128_cc) rfl ?_
  intro envCtx hSym _ hConv hCalls
  have hStackEq : fmodWrapStackOf implStack fmodWrapSym = fmodf128_hints.frameSize + implStack := rfl
  rw [hStackEq]
  refine fmodf128_lowerSoundWith onExit pl ctx envCtx implStack
    (fun d => fmodWrapStackOf implStack d.sym) hCode hVen ?_ ?_
  · intro d hd
    have hMem : d ∈ fmodf128_hints.callees := hd
    simp only [fmodf128_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl
    exact Nat.le_refl _
  · intro desc calleeCc sig spec hd hLk hSig hCall
    have hMem : desc ∈ fmodf128_hints.callees := hd
    simp only [fmodf128_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl
    refine ⟨rfl, ?_⟩
    have hFn := hCalls 0 1 calleeCc sig spec hLk hSig hCall
    have hAddr : (fmodWrapExt pl).symAddr 0 =
        pl.resolveTarget (.atom fmodf128ImplCanonId 0) 0 := by
      change pl.atomAddr fmodf128ImplCanonId = pl.atomAddr fmodf128ImplCanonId + 0#64 + 0#64
      rw [BitVec.add_zero, BitVec.add_zero]
    rw [← hAddr]; exact hFn

private theorem fmodf128_of_impl_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {implStack : Nat}
    (hCode : ctx ⊢ CodeAtomLoaded fmodf128CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded fmodf128CanonAtom pl)
    (hImpl : AbiCallOk onExit (pl.atomAddr fmodf128ImplCanonId) ctx (fmodf128Spec implStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr fmodf128CanonAtom.id)
      (V4CallSpec.toCallSpec
        { argLocs := [.v 0, .v 1], retLocs := [.v 0],
          stackNeed := fmodf128StackNeed implStack, flavor := .sysv }
        fmodWrapV4Spec) := by
  have hLinked := fmodWrap_prog_linked hCode hVen hImpl
  exact fnSpecAt_of_wpProgCall_ctx (tp := 0#64) (sym := fmodWrapSym) (ccId := 0)
    (cc := fmodf128_cc)
    (sig := { argLocs := [.v 0, .v 1], retLocs := [.v 0],
              stackNeed := fmodf128StackNeed implStack, flavor := .sysv })
    (spec := fmodWrapV4Spec) hLinked rfl rfl fun args => by
      dsimp only [fmodWrapV4Spec]
      refine Entails.trans (by sep_perm : (ctx ∗ ⌜∃ a b, args = [.v128 a, .v128 b]⌝) ⊢
        (⌜∃ a b, args = [.v128 a, .v128 b]⌝ ∗ emp)) ?_
      refine sep_pure_left_elim fun ⟨a, b, hArgs⟩ => ?_
      subst hArgs
      exact fmodWrap_wp onExit pl a b

end V5Proof

public section

/-- Parametric verification of `compiler_rt.fmod.fmod_f128` (`166` insns) over a caller-supplied
    `CodeAtom`, `F128FmodRodataBundle`, and `AbiCallOk` contracts for `__eqtf2`, `__letf2`,
    `__unordtf2`, `__multf3`, and `__divtf3`. -/
theorem fmodf128Impl_of_callees_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (implAtom : CodeAtom) (rodata : F128FmodRodataBundle)
    (hcode : ctx ⊢ CodeAtomLoaded implAtom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt implAtom.id off = none)
    (eqStack leStack unordStack mulStack divStack : Nat)
    (hDefEq : pl.undefWeak "__eqtf2" = false)
    (hDefLe : pl.undefWeak "__letf2" = false)
    (hDefUnord : pl.undefWeak "__unordtf2" = false)
    (hDefMul : pl.undefWeak "__multf3" = false)
    (hDefDiv : pl.undefWeak "__divtf3" = false)
    (hEq : AbiCallOk onExit (pl.symAddr "__eqtf2") ctx (fmodCmpLeSpec eqStack))
    (hLe : AbiCallOk onExit (pl.symAddr "__letf2") ctx (fmodCmpLeSpec leStack))
    (hUnord : AbiCallOk onExit (pl.symAddr "__unordtf2") ctx (fmodUnordSpec unordStack))
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (fmodMulSpec mulStack))
    (hDiv : AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fmodDivSpec divStack))
    (hMatch : rodata.matchesFmodf128Impl implAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr implAtom.id) ctx
      (fmodf128Spec (fmodf128ImplStackNeed eqStack leStack unordStack mulStack divStack)) .sysv := by
  unfold F128FmodRodataBundle.matchesFmodf128Impl F128FmodRodataBundle.matchesRodata at hMatch
  simp only [Bool.and_eq_true] at hMatch
  rcases hMatch with ⟨hCodeMatch, ⟨hRo0Match, hRo120Match⟩, hRoN120Match⟩
  let idMap := rodata.idMap implAtom.id
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded fmodf128ImplCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hCodeMatch)
  have hRo0' : ctx ⊢ RODataAtomLoaded cst16ZeroCanonAtom pl' := by
    have hProj : rodata.loaded pl ⊢ RODataAtomLoaded rodata.cst16Zero pl := by
      unfold F128FmodRodataBundle.loaded; sep_perm
    exact Entails.trans hrodata (Entails.trans hProj
      (roDataAtomLoaded_of_matchesRODataAtomTemplate hRo0Match))
  have hRo120' : ctx ⊢ RODataAtomLoaded cst16Pow2_120CanonAtom pl' := by
    have hProj : rodata.loaded pl ⊢ RODataAtomLoaded rodata.cst16Pow2_120 pl := by
      unfold F128FmodRodataBundle.loaded; sep_perm
    exact Entails.trans hrodata (Entails.trans hProj
      (roDataAtomLoaded_of_matchesRODataAtomTemplate hRo120Match))
  have hRoN120' : ctx ⊢ RODataAtomLoaded cst16Pow2_neg120CanonAtom pl' := by
    have hProj : rodata.loaded pl ⊢ RODataAtomLoaded rodata.cst16Pow2_neg120 pl := by
      unfold F128FmodRodataBundle.loaded; sep_perm
    exact Entails.trans hrodata (Entails.trans hProj
      (roDataAtomLoaded_of_matchesRODataAtomTemplate hRoN120Match))
  have hIdCode : idMap fmodf128ImplCanonAtom.id = implAtom.id := by
    change idMap fmodf128ImplCanonId = implAtom.id
    simp [idMap, F128FmodRodataBundle.idMap]
  have hVen' : ctx ⊢ AtomVeneersLoaded fmodf128ImplCanonAtom pl' := by
    refine Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers fun off => ?_)
    change pl.veneerAt (idMap fmodf128ImplCanonAtom.id) off = none
    rw [hIdCode]; exact hven off
  have hFn := fmodf128Impl_of_callees_canon_fnSpecAt (pl := pl') hCode' hRo0' hRo120' hRoN120'
    hVen' hDefEq hDefLe hDefUnord hDefMul hDefDiv hEq hLe hUnord hMul hDiv
  have hAddr : pl'.atomAddr fmodf128ImplCanonAtom.id = pl.atomAddr implAtom.id := by
    change pl.atomAddr (idMap fmodf128ImplCanonAtom.id) = pl.atomAddr implAtom.id
    rw [hIdCode]
  rw [hAddr] at hFn
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.refl _) hFn
  change emp ⊢ ⌜∃ a b, [ProofLib.V4.Val.v128 rb.simd.v0, ProofLib.V4.Val.v128 rb.simd.v1] =
    [ProofLib.V4.Val.v128 a, ProofLib.V4.Val.v128 b]⌝
  exact pure_intro ⟨rb.simd.v0, rb.simd.v1, rfl⟩

/-- Symbol-addressed wrapper for `fmodf128Impl_of_callees_codeAtom_ok`. -/
theorem fmodf128Impl_of_callees_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {implAtom : CodeAtom} (rodata : F128FmodRodataBundle)
    (symName : String)
    (hsym : pl.symAddr symName = pl.atomAddr implAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded implAtom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt implAtom.id off = none)
    (eqStack leStack unordStack mulStack divStack : Nat)
    (hDefEq : pl.undefWeak "__eqtf2" = false)
    (hDefLe : pl.undefWeak "__letf2" = false)
    (hDefUnord : pl.undefWeak "__unordtf2" = false)
    (hDefMul : pl.undefWeak "__multf3" = false)
    (hDefDiv : pl.undefWeak "__divtf3" = false)
    (hEq : AbiCallOk onExit (pl.symAddr "__eqtf2") ctx (fmodCmpLeSpec eqStack))
    (hLe : AbiCallOk onExit (pl.symAddr "__letf2") ctx (fmodCmpLeSpec leStack))
    (hUnord : AbiCallOk onExit (pl.symAddr "__unordtf2") ctx (fmodUnordSpec unordStack))
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (fmodMulSpec mulStack))
    (hDiv : AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fmodDivSpec divStack))
    (hMatch : rodata.matchesFmodf128Impl implAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr symName) ctx
      (fmodf128Spec (fmodf128ImplStackNeed eqStack leStack unordStack mulStack divStack)) .sysv := by
  rw [hsym]
  exact fmodf128Impl_of_callees_codeAtom_ok implAtom rodata hcode hrodata hven
    eqStack leStack unordStack mulStack divStack hDefEq hDefLe hDefUnord hDefMul hDefDiv
    hEq hLe hUnord hMul hDiv hMatch

/-- Verification of the 4-instruction `fmodf128` wrapper parameterized over `AbiCallOk` for
    its tail-call target `implId`. -/
theorem fmodf128_of_impl_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (wrapAtom : CodeAtom) (implId : AtomId)
    (hcode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hven : ∀ off, pl.veneerAt wrapAtom.id off = none)
    (implStack : Nat)
    (hImpl : AbiCallOk onExit (pl.atomAddr implId) ctx (fmodf128Spec implStack))
    (hMatch : matchesFmodf128Wrapper wrapAtom implId = true := by decide) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx
      (fmodf128Spec (fmodf128StackNeed implStack)) .sysv := by
  unfold matchesFmodf128Wrapper at hMatch
  let idMap : AtomId → AtomId := fun id =>
    if id == fmodf128CanonId then wrapAtom.id
    else if id == fmodf128ImplCanonId then implId
    else id
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded fmodf128CanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatch)
  have hIdWrap : idMap fmodf128CanonAtom.id = wrapAtom.id := by
    change idMap fmodf128CanonId = wrapAtom.id
    simp [idMap]
  have hIdImpl : idMap fmodf128ImplCanonId = implId := by
    have hNe : fmodf128ImplCanonId ≠ fmodf128CanonId := by decide
    simp [idMap, hNe]
  have hVen' : ctx ⊢ AtomVeneersLoaded fmodf128CanonAtom pl' := by
    refine Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers fun off => ?_)
    change pl.veneerAt (idMap fmodf128CanonAtom.id) off = none
    rw [hIdWrap]; exact hven off
  have hImpl' : AbiCallOk onExit (pl'.atomAddr fmodf128ImplCanonId) ctx (fmodf128Spec implStack) := by
    change AbiCallOk onExit (pl.atomAddr (idMap fmodf128ImplCanonId)) ctx (fmodf128Spec implStack)
    rw [hIdImpl]; exact hImpl
  have hFn := fmodf128_of_impl_canon_fnSpecAt (pl := pl') hCode' hVen' hImpl'
  have hAddr : pl'.atomAddr fmodf128CanonAtom.id = pl.atomAddr wrapAtom.id := by
    change pl.atomAddr (idMap fmodf128CanonAtom.id) = pl.atomAddr wrapAtom.id
    rw [hIdWrap]
  rw [hAddr] at hFn
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.refl _) hFn
  change emp ⊢ ⌜∃ a b, [ProofLib.V4.Val.v128 rb.simd.v0, ProofLib.V4.Val.v128 rb.simd.v1] =
    [ProofLib.V4.Val.v128 a, ProofLib.V4.Val.v128 b]⌝
  exact pure_intro ⟨rb.simd.v0, rb.simd.v1, rfl⟩

/-- Symbol-addressed wrapper for `fmodf128_of_impl_codeAtom_ok`. -/
theorem fmodf128_of_impl_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {wrapAtom : CodeAtom} (implId : AtomId)
    (hsym : pl.symAddr "fmodf128" = pl.atomAddr wrapAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hven : ∀ off, pl.veneerAt wrapAtom.id off = none)
    (implStack : Nat)
    (hImpl : AbiCallOk onExit (pl.atomAddr implId) ctx (fmodf128Spec implStack))
    (hMatch : matchesFmodf128Wrapper wrapAtom implId = true := by decide) :
    AbiCallOk onExit (pl.symAddr "fmodf128") ctx
      (fmodf128Spec (fmodf128StackNeed implStack)) .sysv := by
  rw [hsym]
  exact fmodf128_of_impl_codeAtom_ok wrapAtom implId hcode hven implStack hImpl hMatch

/-- End-to-end verification of `fmodf128` bundling the wrapper atom, `fmod_f128` implementation
    atom, and its 3 `.rodata` constant atoms, parameterized over caller-provided `AbiCallOk`
    contracts for `__eqtf2`, `__letf2`, `__unordtf2`, `__multf3`, and `__divtf3`. -/
theorem fmodf128_of_callees_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (wrapAtom implAtom : CodeAtom) (rodata : F128FmodRodataBundle)
    (hWrapCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hImplCode : ctx ⊢ CodeAtomLoaded implAtom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hWrapVen : ∀ off, pl.veneerAt wrapAtom.id off = none)
    (hImplVen : ∀ off, pl.veneerAt implAtom.id off = none)
    (eqStack leStack unordStack mulStack divStack : Nat)
    (hDefEq : pl.undefWeak "__eqtf2" = false)
    (hDefLe : pl.undefWeak "__letf2" = false)
    (hDefUnord : pl.undefWeak "__unordtf2" = false)
    (hDefMul : pl.undefWeak "__multf3" = false)
    (hDefDiv : pl.undefWeak "__divtf3" = false)
    (hEq : AbiCallOk onExit (pl.symAddr "__eqtf2") ctx (fmodCmpLeSpec eqStack))
    (hLe : AbiCallOk onExit (pl.symAddr "__letf2") ctx (fmodCmpLeSpec leStack))
    (hUnord : AbiCallOk onExit (pl.symAddr "__unordtf2") ctx (fmodUnordSpec unordStack))
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (fmodMulSpec mulStack))
    (hDiv : AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fmodDivSpec divStack))
    (hMatch : rodata.matchesFmodf128Bundle wrapAtom implAtom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr wrapAtom.id) ctx
      (fmodf128Spec (fmodf128StackNeed (fmodf128ImplStackNeed eqStack leStack unordStack mulStack divStack)))
      .sysv := by
  unfold F128FmodRodataBundle.matchesFmodf128Bundle at hMatch
  simp only [Bool.and_eq_true] at hMatch
  have hImpl := fmodf128Impl_of_callees_codeAtom_ok implAtom rodata hImplCode hrodata hImplVen
    eqStack leStack unordStack mulStack divStack hDefEq hDefLe hDefUnord hDefMul hDefDiv
    hEq hLe hUnord hMul hDiv hMatch.2
  exact fmodf128_of_impl_codeAtom_ok wrapAtom implAtom.id hWrapCode hWrapVen
    (fmodf128ImplStackNeed eqStack leStack unordStack mulStack divStack) hImpl hMatch.1

/-- Symbol-addressed wrapper for `fmodf128_of_callees_codeAtom_ok`. -/
theorem fmodf128_of_callees_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {wrapAtom implAtom : CodeAtom} (rodata : F128FmodRodataBundle)
    (hsym : pl.symAddr "fmodf128" = pl.atomAddr wrapAtom.id)
    (hWrapCode : ctx ⊢ CodeAtomLoaded wrapAtom pl)
    (hImplCode : ctx ⊢ CodeAtomLoaded implAtom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hWrapVen : ∀ off, pl.veneerAt wrapAtom.id off = none)
    (hImplVen : ∀ off, pl.veneerAt implAtom.id off = none)
    (eqStack leStack unordStack mulStack divStack : Nat)
    (hDefEq : pl.undefWeak "__eqtf2" = false)
    (hDefLe : pl.undefWeak "__letf2" = false)
    (hDefUnord : pl.undefWeak "__unordtf2" = false)
    (hDefMul : pl.undefWeak "__multf3" = false)
    (hDefDiv : pl.undefWeak "__divtf3" = false)
    (hEq : AbiCallOk onExit (pl.symAddr "__eqtf2") ctx (fmodCmpLeSpec eqStack))
    (hLe : AbiCallOk onExit (pl.symAddr "__letf2") ctx (fmodCmpLeSpec leStack))
    (hUnord : AbiCallOk onExit (pl.symAddr "__unordtf2") ctx (fmodUnordSpec unordStack))
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (fmodMulSpec mulStack))
    (hDiv : AbiCallOk onExit (pl.symAddr "__divtf3") ctx (fmodDivSpec divStack))
    (hMatch : rodata.matchesFmodf128Bundle wrapAtom implAtom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "fmodf128") ctx
      (fmodf128Spec (fmodf128StackNeed (fmodf128ImplStackNeed eqStack leStack unordStack mulStack divStack)))
      .sysv := by
  rw [hsym]
  exact fmodf128_of_callees_codeAtom_ok wrapAtom implAtom rodata hWrapCode hImplCode hrodata
    hWrapVen hImplVen eqStack leStack unordStack mulStack divStack hDefEq hDefLe hDefUnord hDefMul
    hDefDiv hEq hLe hUnord hMul hDiv hMatch

end

end VerifiedLibraries.Musl.F128
