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
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate

import ProofLib.Arm64.V5
import VerifiedLibraries.Musl.Generated.F128Trunctfdf2V4
import VerifiedLibraries.MuslRust.Proofs.F128.F128TruncPure
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Tactics

/-!
# Verified `compiler_rt` `__trunctfdf2` (`VerifiedLibraries.Musl.Proofs.F128.Trunc`)

ProofLib V5 (`MidProg` / `wpFnTerm`) machine-code verification of the zero-relocation
`compiler_rt` `__trunctfdf2` (`long double → double`) template (`trunctfdf2CanonAtom`,
121 instructions, `stackNeed = 32`, `0` relocations) against exact IEEE-754
round-to-nearest-even narrowing `VerifiedLibraries.Musl.Pure.f128ToF64`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.F128

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.F128Trunctfdf2V4

public section

/-- `AbiSpec` for `compiler_rt` `__trunctfdf2(long double x) -> double`: exact IEEE-754
    `binary128` → `binary64` round-to-nearest-even narrowing (`f128ToF64`). -/
@[expose] def trunctfdf2Spec : AbiSpec where
  stackNeed := 32
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.simd.v0.truncate 64 = f128ToF64 rb.simd.v0⌝

#derive_abi_frames trunctfdf2Spec

end

/-! ## Pure Bit-Vector Lemmas -/

private theorem evalSbbBorrow_nan_iff (bound absHi lo : BitVec 64) :
    evalSbbBorrow W.w64 bound absHi ((0#64).ult lo) = true ↔
      bound < absHi ∨ (absHi = bound ∧ lo ≠ 0#64) := by
  unfold evalSbbBorrow
  simp only [W.bits, BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat,
    Nat.zero_mod, decide_eq_true_eq]
  constructor
  · intro h
    by_cases hlo : lo.toNat = 0
    · simp only [show ¬(0 < lo.toNat) by omega, ↓reduceIte, Nat.add_zero] at h
      exact Or.inl h
    · simp only [show 0 < lo.toNat by omega, ↓reduceIte] at h
      by_cases heq : absHi.toNat = bound.toNat
      · right
        exact ⟨BitVec.eq_of_toNat_eq heq, fun h0 => hlo (by simp [h0])⟩
      · left; omega
  · intro h
    cases h with
    | inl hlt =>
      split <;> omega
    | inr hpair =>
      obtain ⟨heq, hne⟩ := hpair
      have hpos : 0 < lo.toNat := by
        cases h0 : lo.toNat
        · exfalso; exact hne (BitVec.eq_of_toNat_eq (by simp [h0]))
        · omega
      simp only [hpos, ↓reduceIte]
      have : absHi.toNat = bound.toNat := congrArg BitVec.toNat heq
      omega

private theorem bvInsertBits_nan51 (v : BitVec 64) :
    bvInsertBits 0 51 0x7ff8000000000000#64 v =
      0x7ff8000000000000#64 ||| (v &&& 0x0007ffffffffffff#64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bvInsertBits_getLsbD 0 51 _ _ hi]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, Nat.zero_le, true_and, Nat.zero_add,
    Nat.sub_zero]
  by_cases h51 : i < 51
  · have h1 : (0x7ff8000000000000#64).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi]; revert i hi h51; decide
    have h2 : (0x0007ffffffffffff#64).getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem hi]; revert i hi h51; decide
    simp [h51, h1, h2]
  · have h2 : (0x0007ffffffffffff#64).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi]; revert i hi h51; decide
    simp [h51, h2]

private theorem bvInsertBits_sig48 (hi : BitVec 64) :
    bvInsertBits 0 48 0x0001000000000000#64 hi =
      0x0001000000000000#64 ||| (hi &&& 0x0000ffffffffffff#64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi64
  rw [bvInsertBits_getLsbD 0 48 _ _ hi64]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, Nat.zero_le, true_and, Nat.zero_add,
    Nat.sub_zero]
  by_cases h48 : i < 48
  · have h1 : (0x0001000000000000#64).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi64]; revert i hi64 h48; decide
    have h2 : (0x0000ffffffffffff#64).getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem hi64]; revert i hi64 h48; decide
    simp [h48, h1, h2]
  · have h2 : (0x0000ffffffffffff#64).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi64]; revert i hi64 h48; decide
    simp [h48, h2]

private theorem ule_max_normal_iff (hi : BitVec 64) :
    (hi &&& 0x7fffffffffffffff#64).ule 0x43feffffffffffff#64 = true ↔
      ¬(17407 ≤ ((hi &&& 0x7fffffffffffffff#64) >>> 48).toNat) := by
  rw [BitVec.ule_iff_le, BitVec.le_def]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  omega

private theorem trunc64_zext128 (v : BitVec 64) :
    (BitVec.zeroExtend 128 v).truncate 64 = v := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]

private theorem subnormal_round_tail
    (sig128 : BitVec 128) (s : Nat) (qBv remBv : BitVec 64)
    (hQ : qBv = BitVec.ofNat 64 (sig128.toNat / 2 ^ (s + 60)))
    (hGt : 576460752303423488#64 < remBv ↔ 2 ^ (s + 60 - 1) < sig128.toNat % 2 ^ (s + 60))
    (hEqH : remBv = 576460752303423488#64 ↔ sig128.toNat % 2 ^ (s + 60) = 2 ^ (s + 60 - 1))
    (hLsb : qBv &&& 1#64 = BitVec.ofNat 64 (sig128.toNat / 2 ^ (s + 60) % 2)) :
    (if remBv.ult 576460752303423489#64 then
      (if remBv == 576460752303423488#64 then qBv + (qBv &&& 1#64) else qBv)
    else qBv + 1#64) =
    BitVec.ofNat 64
      (sig128.toNat / 2 ^ (s + 60) +
        if 2 ^ (s + 60 - 1) < sig128.toNat % 2 ^ (s + 60) ∨
            (sig128.toNat % 2 ^ (s + 60) = 2 ^ (s + 60 - 1) ∧ sig128.toNat / 2 ^ (s + 60) % 2 = 1)
        then 1 else 0) := by
  have hUltIff : (remBv.ult 576460752303423489#64 = true) ↔ ¬(576460752303423488#64 < remBv) := by
    rw [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.lt_def]
    simp only [BitVec.toNat_ofNat]
    omega
  by_cases hGtCase : 576460752303423488#64 < remBv
  · have hUltF : remBv.ult 576460752303423489#64 = false := by
      cases hc : remBv.ult 576460752303423489#64
      · rfl
      · exact absurd hGtCase (hUltIff.mp hc)
    have hHalfLt : 2 ^ (s + 60 - 1) < sig128.toNat % 2 ^ (s + 60) := hGt.mp hGtCase
    simp only [hUltF, Bool.false_eq_true, ↓reduceIte, hHalfLt, true_or, hQ]
    rw [← BitVec.ofNat_add]
  · have hUltT : remBv.ult 576460752303423489#64 = true := hUltIff.mpr hGtCase
    have hNotHalfLt : ¬(2 ^ (s + 60 - 1) < sig128.toNat % 2 ^ (s + 60)) :=
      fun h => hGtCase (hGt.mpr h)
    simp only [hUltT, ↓reduceIte, hNotHalfLt, false_or]
    by_cases hEqCase : remBv = 576460752303423488#64
    · have hRemHalf : sig128.toNat % 2 ^ (s + 60) = 2 ^ (s + 60 - 1) := hEqH.mp hEqCase
      simp only [hEqCase, beq_self_eq_true, ↓reduceIte, hRemHalf, true_and]
      rw [hLsb, hQ]
      by_cases hOdd : sig128.toNat / 2 ^ (s + 60) % 2 = 1
      · simp only [hOdd, ↓reduceIte]
        rw [← BitVec.ofNat_add]
      · have hEven : sig128.toNat / 2 ^ (s + 60) % 2 = 0 := by omega
        simp only [hEven, show (0 : Nat) ≠ 1 by decide, ↓reduceIte, Nat.add_zero]
        exact BitVec.add_zero _
    · have hBeqF : (remBv == 576460752303423488#64) = false := beq_false_of_ne hEqCase
      have hRemNe : sig128.toNat % 2 ^ (s + 60) ≠ 2 ^ (s + 60 - 1) :=
        fun h => hEqCase (hEqH.mpr h)
      simp only [hBeqF, Bool.false_eq_true, ↓reduceIte, hRemNe, false_and, Nat.add_zero, hQ]

private theorem f128ToF64_subnormal (x : BitVec 128)
    (hExpLo : 15249 ≤ ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48).toNat)
    (hExpHi : ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48).toNat < 15361) :
    let lo := x.extractLsb' 0 64
    let hi := x.extractLsb' 64 64
    let sign64 := hi &&& 0x8000000000000000#64
    let exp := ((hi &&& 0x7fffffffffffffff#64) >>> 48).toNat
    let sig128 : BitVec 128 := (0x0001000000000000#64 ||| (hi &&& 0x0000ffffffffffff#64)) ++ lo
    let k := (15361 - exp) + 60
    let q := sig128.toNat / 2 ^ k
    let rem := sig128.toNat % 2 ^ k
    let half := 2 ^ (k - 1)
    let inc := if half < rem ∨ (rem = half ∧ q % 2 = 1) then 1 else 0
    f128ToF64 x = BitVec.ofNat 64 (q + inc) ||| sign64 := by
  intro lo hi sign64 exp sig128 k q rem half inc
  change 15249 ≤ exp at hExpLo
  change exp < 15361 at hExpHi
  have hNotNormal : ¬(15361 ≤ exp ∧ exp ≤ 17406) := by omega
  have hNotNaN : ¬(0x7fff000000000000#64 < (hi &&& 0x7fffffffffffffff#64) ∨
      ((hi &&& 0x7fffffffffffffff#64) = 0x7fff000000000000#64 ∧ lo ≠ 0#64)) := by
    intro h
    cases h with
    | inl hlt =>
      rw [BitVec.lt_def] at hlt
      have hDiv : exp = (hi &&& 0x7fffffffffffffff#64).toNat / 2 ^ 48 := by
        simp only [exp, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hBound : (0x7fff000000000000#64).toNat = 0x7fff * 2 ^ 48 := by decide
      omega
    | inr hpair =>
      have hExpEq : exp = ((0x7fff000000000000#64) >>> 48).toNat := by simp only [exp, hpair.1]
      have hVal : ((0x7fff000000000000#64) >>> 48).toNat = 0x7fff := by decide
      omega
  have hNotOver : ¬(17407 ≤ exp) := by omega
  have hNotZero : ¬(exp < 15249) := by omega
  unfold f128ToF64
  simp only [show x.extractLsb' 0 64 = lo from rfl, show x.extractLsb' 64 64 = hi from rfl,
    show ((hi &&& 0x7fffffffffffffff#64) >>> 48).toNat = exp from rfl,
    hNotNormal, hNotNaN, hNotOver, hNotZero, ↓reduceIte]
  rfl

set_option maxRecDepth 2000 in
private theorem subnormal_shift_round_eq
    (x : BitVec 128)
    (hExpLo : 15249 ≤ (((x.extractLsb' 64 64) &&& 0x7fffffffffffffff#64) >>> 48).toNat)
    (hExpHi : (((x.extractLsb' 64 64) &&& 0x7fffffffffffffff#64) >>> 48).toNat < 15361)
    (x10 x14 x11inv x15inv sigHi stickyHi shLo shHi qBv remBv : BitVec 64)
    (hx10Def : x10 = BitVec.zeroExtend 64 (15361#32 - BitVec.truncate 32 (((x.extractLsb' 64 64) &&& 0x7fffffffffffffff#64) >>> 48)))
    (hx14Def : x14 = BitVec.zeroExtend 64 ((BitVec.truncate 32 (((x.extractLsb' 64 64) &&& 0x7fffffffffffffff#64) >>> 48) - 1#32) &&& 127#32))
    (hx11Def : x11inv = BitVec.zeroExtend 64 (~~~(BitVec.truncate 32 (((x.extractLsb' 64 64) &&& 0x7fffffffffffffff#64) >>> 48) - 1#32)))
    (hx15Def : x15inv = BitVec.zeroExtend 64 (~~~(15361#32 - BitVec.truncate 32 (((x.extractLsb' 64 64) &&& 0x7fffffffffffffff#64) >>> 48))))
    (hSigDef : sigHi = bvInsertBits 0 48 0x0001000000000000#64 (x.extractLsb' 64 64))
    (hStickyDef : stickyHi =
      (if (x14 &&& 64#64 != 0#64) = true then 0#64 else (x.extractLsb' 0 64) <<< (x14.toNat % 64)) |||
      (if (x14 &&& 64#64 != 0#64) = true then (x.extractLsb' 0 64) <<< (x14.toNat % 64)
       else sigHi <<< (x14.toNat % 64) ||| (x.extractLsb' 0 64) >>> 1 >>> (x11inv.toNat % 64)))
    (hShLoDef : shLo =
      if (x10 &&& 64#64 != 0#64) = true then sigHi >>> (x10.toNat % 64)
      else sigHi <<< 1 <<< (x15inv.toNat % 64) ||| (x.extractLsb' 0 64) >>> (x10.toNat % 64))
    (hShHiDef : shHi =
      if (x10 &&& 64#64 != 0#64) = true then 0#64 else sigHi >>> (x10.toNat % 64))
    (hQDef : qBv = shLo >>> 60 ||| shHi <<< 4)
    (hRemDef : remBv = (shLo &&& 0x0fffffffffffffff#64) |||
      BitVec.zeroExtend 64 (if (stickyHi == 0#64) = true then 0#32 else 1#32)) :
    (if remBv.ult 576460752303423489#64 then
      (if remBv == 576460752303423488#64 then qBv + (qBv &&& 1#64) else qBv)
    else qBv + 1#64) ||| ((x.extractLsb' 64 64) &&& 0x8000000000000000#64) =
      f128ToF64 x := by
  let lo := x.extractLsb' 0 64
  let hi := x.extractLsb' 64 64
  let absHi := hi &&& 0x7fffffffffffffff#64
  let exp32 := BitVec.truncate 32 (absHi >>> 48)
  let exp := (absHi >>> 48).toNat
  change 15249 ≤ exp at hExpLo
  change exp < 15361 at hExpHi
  let s := 15361 - exp
  have hs1 : 1 ≤ s := by omega
  have hSig : sigHi = 0x0001000000000000#64 ||| (hi &&& 0x0000ffffffffffff#64) :=
    hSigDef.trans (bvInsertBits_sig48 hi)
  have hShift := VerifiedLibraries.MuslRust.shift128_right_sticky sigHi lo exp 15361
    (by decide) (by decide) (by decide) (by omega) (by omega)
  have hw10 : 15361#32 - exp32 = BitVec.ofNat 32 s := by
    apply BitVec.eq_of_toNat_eq
    simp only [exp32, BitVec.truncate, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    change (2 ^ 32 - exp % 2 ^ 32 + 15361 % 2 ^ 32) % 2 ^ 32 = s % 2 ^ 32
    omega
  have hw11 : exp32 - 1#32 = BitVec.ofNat 32 (exp - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [exp32, BitVec.truncate, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    change (2 ^ 32 - 1 % 2 ^ 32 + exp % 2 ^ 32) % 2 ^ 32 = (exp - 1) % 2 ^ 32
    omega
  have hx10 : x10 = BitVec.zeroExtend 64 (BitVec.ofNat 32 s) := hx10Def.trans (congrArg _ hw10)
  have hx14 : x14 = BitVec.zeroExtend 64 (BitVec.ofNat 32 (exp - 1) &&& 127#32) := by
    rw [hx14Def]; exact congrArg (fun v => BitVec.zeroExtend 64 (v &&& 127#32)) hw11
  have hx11 : x11inv = BitVec.zeroExtend 64 (~~~BitVec.ofNat 32 (exp - 1)) := by
    rw [hx11Def]; exact congrArg (fun v => BitVec.zeroExtend 64 (~~~v)) hw11
  have hx15 : x15inv = BitVec.zeroExtend 64 (~~~BitVec.ofNat 32 s) := by
    rw [hx15Def]; exact congrArg (fun v => BitVec.zeroExtend 64 (~~~v)) hw10
  have hStickyEq : stickyHi =
      ((if BitVec.zeroExtend 64 (BitVec.ofNat 32 (exp - 1) &&& 127#32) &&& 64#64 = 0#64 then
          lo <<< ((BitVec.zeroExtend 64 (BitVec.ofNat 32 (exp - 1) &&& 127#32)).toNat % 64)
        else 0#64) |||
       (if BitVec.zeroExtend 64 (BitVec.ofNat 32 (exp - 1) &&& 127#32) &&& 64#64 = 0#64 then
          sigHi <<< ((BitVec.zeroExtend 64 (BitVec.ofNat 32 (exp - 1) &&& 127#32)).toNat % 64) |||
          lo >>> 1 >>> ((BitVec.zeroExtend 64 (~~~BitVec.ofNat 32 (exp - 1))).toNat % 64)
        else lo <<< ((BitVec.zeroExtend 64 (BitVec.ofNat 32 (exp - 1) &&& 127#32)).toNat % 64))) := by
    rw [hStickyDef, hx14, hx11]
    by_cases h0 : BitVec.zeroExtend 64 (BitVec.ofNat 32 (exp - 1) &&& 127#32) &&& 64#64 = 0#64
    · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [h0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
  have hShLoEq : shLo =
      (if BitVec.zeroExtend 64 (BitVec.ofNat 32 s) &&& 64#64 = 0#64 then
         sigHi <<< 1 <<< ((BitVec.zeroExtend 64 (~~~BitVec.ofNat 32 s)).toNat % 64) |||
         lo >>> ((BitVec.zeroExtend 64 (BitVec.ofNat 32 s)).toNat % 64)
       else sigHi >>> ((BitVec.zeroExtend 64 (BitVec.ofNat 32 s)).toNat % 64)) := by
    rw [hShLoDef, hx10, hx15]
    by_cases h0 : BitVec.zeroExtend 64 (BitVec.ofNat 32 s) &&& 64#64 = 0#64
    · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [h0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
  have hShHiEq : shHi =
      (if BitVec.zeroExtend 64 (BitVec.ofNat 32 s) &&& 64#64 = 0#64 then
         sigHi >>> ((BitVec.zeroExtend 64 (BitVec.ofNat 32 s)).toNat % 64)
       else 0#64) := by
    rw [hShHiDef, hx10]
    by_cases h0 : BitVec.zeroExtend 64 (BitVec.ofNat 32 s) &&& 64#64 = 0#64
    · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [h0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
  have hsh : shHi ++ shLo = (sigHi ++ lo) >>> s := by
    rw [hShHiEq, hShLoEq]; exact hShift.1
  have hStickyIff : stickyHi ≠ 0#64 ↔ (sigHi ++ lo).toNat % 2 ^ s ≠ 0 := by
    rw [hStickyEq]; exact hShift.2
  let sticky : Bool := decide ((sigHi ++ lo).toNat % 2 ^ s ≠ 0)
  have hRemEq : remBv = ((shLo &&& 0x0fffffffffffffff#64) ||| if sticky = true then 1#64 else 0#64) := by
    rw [hRemDef]
    refine congrArg ((shLo &&& 0x0fffffffffffffff#64) ||| ·) ?_
    by_cases hst : stickyHi = 0#64
    · have hfalse : sticky = false := by
        simp only [sticky, decide_eq_false_iff_not]
        intro hc; exact (hStickyIff.mpr hc) hst
      simp only [hst, beq_self_eq_true, ↓reduceIte, hfalse, Bool.false_eq_true]; rfl
    · have htrue : sticky = true := by
        simp only [sticky, decide_eq_true_eq]
        exact hStickyIff.mp hst
      simp only [beq_false_of_ne hst, Bool.false_eq_true, ↓reduceIte, htrue]; rfl
  have hQComm : qBv = shHi <<< 4 ||| shLo >>> 60 := hQDef.trans (BitVec.or_comm _ _)
  have hRnd := VerifiedLibraries.MuslRust.f64_subnormal_round_eq
    (sigHi ++ lo) s hs1 shHi shLo sticky hsh rfl
  obtain ⟨hQ, hGt, hEqH, hLsb⟩ := hRnd
  rw [f128ToF64_subnormal x hExpLo hExpHi]
  change (if remBv.ult 576460752303423489#64 = true then
      if (remBv == 576460752303423488#64) = true then qBv + (qBv &&& 1#64) else qBv
    else qBv + 1#64) ||| (hi &&& 0x8000000000000000#64) = _
  refine congrArg (· ||| (hi &&& 0x8000000000000000#64)) ?_
  rw [hRemEq, hQComm]
  have hTail := subnormal_round_tail (sigHi ++ lo) s _ _ hQ hGt hEqH hLsb
  rw [hSig] at hTail
  exact hTail

/-! ## ProofLib V5 Machine Proof -/

private def trunctfdf2V4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args => ⌜∃ x : BitVec 128, args = [.v128 x]⌝
  post := fun args rets =>
    ⌜∀ x : BitVec 128, args = [.v128 x] →
      ∃ r : BitVec 128, rets = [.v128 r] ∧ r.truncate 64 = f128ToF64 x⌝

private theorem finish_reclaim (ab : AllocaId → BitVec 64) (x : BitVec 128) (r : BitVec 128)
    (hr : r.truncate 64 = f128ToF64 x) :
    ((ptsToU64 (ab 0) .full (x.extractLsb' 0 64) ∗ ptsToU64 (ab 0 + 8#64) .full (x.extractLsb' 64 64)) ∗
      ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ emp) ⊢
      |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗
        trunctfdf2V4Spec.post [.v128 x] [.v128 r]) := by
  rw [← ptsToU128_split64 (ab 0) .full x]
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (ab 0) (AsmCore.leBytes128 x))) ?_
  rw [AtomSep.length_leBytes128]
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine bupd_mono ?_
  have hPost : emp ⊢ trunctfdf2V4Spec.post [.v128 x] [.v128 r] :=
    pure_intro fun x' hx => by
      injection hx with hx'
      injection hx' with hx''
      subst hx''
      exact ⟨r, rfl, hr⟩
  refine Entails.trans (Entails.of_eq (by sep_perm))
    (sepConj_mono_right (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) hPost)

private theorem subnormal_tail_wp
    (onExit : ProcessOutcome → Prop)
    (x : BitVec 128) (ab : AllocaId → BitVec 64)
    (qBv remBv : BitVec 64)
    (hEq : (if remBv.ult 576460752303423489#64 then
              (if remBv == 576460752303423488#64 then qBv + (qBv &&& 1#64) else qBv)
            else qBv + 1#64) ||| (x.extractLsb' 64 64 &&& 0x8000000000000000#64) = f128ToF64 x) :
    ((ptsToU64 (ab 0) .full (x.extractLsb' 0 64) ∗ ptsToU64 (ab 0 + 8#64) .full (x.extractLsb' 64 64)) ∗
      ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ emp) ⊢
      if remBv.ult 576460752303423489#64 = true then
        wpBlockTerm arm64V4Arch .erased (Arm64EnvCtx.empty (fun _ => 0#64)) { tlsBase := 0#64 }
          trunctfdf2_l2 ab
          (fun rets => |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗
            trunctfdf2V4Spec.post [.v128 x] rets))
          (fun rets => |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗
            trunctfdf2V4Spec.post [.v128 x] rets))
          (fun o _ => onExit o) 13
          [.int .w64 (x.extractLsb' 64 64), .int .w64 qBv, .int .w64 remBv]
      else
        wpBlockTerm arm64V4Arch .erased (Arm64EnvCtx.empty (fun _ => 0#64)) { tlsBase := 0#64 }
          trunctfdf2_l2 ab
          (fun rets => |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗
            trunctfdf2V4Spec.post [.v128 x] rets))
          (fun rets => |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗
            trunctfdf2V4Spec.post [.v128 x] rets))
          (fun o _ => onExit o) 12
          [.int .w64 (x.extractLsb' 64 64), .int .w64 qBv] := by
  split
  next hUlt =>
    prog_steps_block
    split
    next hNe =>
      prog_steps_block
      refine finish_reclaim ab x _ ?_
      rw [trunc64_zext128]
      have hBeqF : (remBv == 576460752303423488#64) = false := by
        cases h : (remBv == 576460752303423488#64) <;> simp_all
      simpa [hUlt, hBeqF] using hEq
    next hEqTie =>
      prog_steps_block
      refine finish_reclaim ab x _ ?_
      rw [trunc64_zext128]
      have hBeqT : (remBv == 576460752303423488#64) = true := by
        cases h : (remBv == 576460752303423488#64) <;> simp_all
      rw [BitVec.add_comm (qBv &&& 1#64) qBv]
      simpa [hUlt, hBeqT] using hEq
  next hUlt =>
    prog_steps_block
    refine finish_reclaim ab x _ ?_
    rw [trunc64_zext128]
    simpa [hUlt] using hEq

set_option maxRecDepth 2000 in
private theorem subnormal_blk11_wp
    (onExit : ProcessOutcome → Prop)
    (x : BitVec 128) (ab : AllocaId → BitVec 64)
    (hExpGe : 15249 ≤ ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48).toNat)
    (hExpLt : ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48).toNat < 15361) :
    ((ptsToU64 (ab 0) .full (x.extractLsb' 0 64) ∗ ptsToU64 (ab 0 + 8#64) .full (x.extractLsb' 64 64)) ∗
      ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased (Arm64EnvCtx.empty (fun _ => 0#64)) { tlsBase := 0#64 }
        trunctfdf2_l2 ab
        (fun rets => |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗
          trunctfdf2V4Spec.post [.v128 x] rets))
        (fun rets => |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ∗
          trunctfdf2V4Spec.post [.v128 x] rets))
        (fun o _ => onExit o) 11
        [.int .w64 (x.extractLsb' 64 64), .int .w64 (x.extractLsb' 0 64),
          .int .w64 (BitVec.zeroExtend 64 (15361#32 - BitVec.truncate 32 ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48))),
          .int .w64 ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48)] := by
  generalize hx10 : BitVec.zeroExtend 64 (15361#32 - BitVec.truncate 32 ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48)) = x10
  prog_enter
  prog_pure_n 12
  generalize hx11 : BitVec.zeroExtend 64 (~~~(BitVec.truncate 32 ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48) - 1#32)) = x11inv
  generalize hx14 : BitVec.zeroExtend 64 (BitVec.truncate 32 ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48) - 1#32 &&& 127#32) = x14
  generalize hSig : bvInsertBits 0 48 (281474976710656#64) (x.extractLsb' 64 64) = sigHi
  prog_pure_n 19
  generalize hx15 : BitVec.zeroExtend 64 (~~~BitVec.truncate 32 x10) = x15inv
  generalize hSticky :
    ((if (x14 &&& 64#64 != 0#64) = true then 0#64 else x.extractLsb' 0 64 <<< (x14.toNat % 64)) |||
     (if (x14 &&& 64#64 != 0#64) = true then x.extractLsb' 0 64 <<< (x14.toNat % 64)
      else sigHi <<< (x14.toNat % 64) ||| x.extractLsb' 0 64 >>> 1 >>> (x11inv.toNat % 64))) = stickyHi
  prog_pure_n 17
  generalize hShLo :
    (if (x10 &&& 64#64 != 0#64) = true then sigHi >>> (x10.toNat % 64)
     else sigHi <<< 1 <<< (x15inv.toNat % 64) ||| x.extractLsb' 0 64 >>> (x10.toNat % 64)) = shLo
  generalize hShHi :
    (if (x10 &&& 64#64 != 0#64) = true then 0#64 else sigHi >>> (x10.toNat % 64)) = shHi
  prog_steps_block
  have hx15' : x15inv = BitVec.zeroExtend 64 (~~~(15361#32 - BitVec.truncate 32 ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48))) := by
    rw [← hx15, ← hx10]
    exact congrArg (fun u => BitVec.zeroExtend 64 (~~~u)) (by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.zeroExtend])
  exact subnormal_tail_wp onExit x ab _ _
    (subnormal_shift_round_eq x hExpGe hExpLt x10 x14 x11inv x15inv sigHi stickyHi shLo shHi _ _
      hx10.symm hx14.symm hx11.symm hx15' hSig.symm hSticky.symm hShLo.symm hShHi.symm rfl rfl)

set_option maxRecDepth 2000 in
private theorem trunctfdf2_wp
    (onExit : ProcessOutcome → Prop)
    (x : BitVec 128) (ab : AllocaId → BitVec 64) :
    allocaRes trunctfdf2_l2.allocas ab ⊢
      wpFnTerm arm64V4Arch .erased (Arm64EnvCtx.empty (fun _ => 0#64)) { tlsBase := 0#64 }
        trunctfdf2_l2 ab
        (fun rets => |==> (allocaRes trunctfdf2_l2.allocas ab ∗
          trunctfdf2V4Spec.post [.v128 x] rets))
        (fun rets => |==> (allocaRes trunctfdf2_l2.allocas ab ∗
          trunctfdf2V4Spec.post [.v128 x] rets))
        (fun o _ => onExit o) [.v128 x] := by
  have hAlloc : trunctfdf2_l2.allocas = [{ size := 16, align := 16 }] :=
    (L2.raiseFn_meta .erased trunctfdf2_l1 L2.L2Hints.default).2.2
  rw [hAlloc]
  prog_enter
  dsimp only [allocaRes, allocaResAux]
  prog_pure_n 2
  prog_store
  rw [show Val.encodeLE MemW.w128 (Val.v128 x) = AsmCore.leBytes128 x from rfl]
  rw [show ptsTo (ab 0) .full (AsmCore.leBytes128 x) =
      (ptsToU64 (ab 0) .full (x.extractLsb' 0 64) ∗ ptsToU64 (ab 0 + 8#64) .full (x.extractLsb' 64 64))
      from ptsToU128_split64 (ab 0) .full x]
  prog_steps_block
  split
  next hRange =>
    have hOutRange : ¬(15361 ≤ ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48).toNat ∧
        ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48).toNat ≤ 17406) := by
      have hLe : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) + 0xbc01000000000000#64 ≤
          (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) + 0xc3ff000000000000#64 :=
        BitVec.ule_iff_le.mp hRange
      exact (VerifiedLibraries.MuslRust.f64_normal_range_iff (x.extractLsb' 64 64)).mp hLe
    prog_steps_block
    split
    next hNaN =>
      have hNaNProp := (evalSbbBorrow_nan_iff 0x7fff000000000000#64 _ _).mp hNaN
      prog_steps_block
      refine finish_reclaim ab x _ ?_
      rw [trunc64_zext128, bvInsertBits_nan51, BitVec.or_comm (x.extractLsb' 0 64 >>> 60)]
      unfold f128ToF64
      simp only [hOutRange, hNaNProp, ↓reduceIte]
    next hNotNaN =>
      have hNotNaNProp : ¬(0x7fff000000000000#64 < (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) ∨
          ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) = 0x7fff000000000000#64 ∧
            x.extractLsb' 0 64 ≠ 0#64)) :=
        fun h => hNotNaN ((evalSbbBorrow_nan_iff 0x7fff000000000000#64 _ _).mpr h)
      prog_steps_block
      split
      next hUnder =>
        have hNotOver := (ule_max_normal_iff (x.extractLsb' 64 64)).mp hUnder
        have hExpLt : ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48).toNat < 15361 := by
          omega
        prog_steps_block
        split
        next hSub =>
          have hExpGe : 15249 ≤ ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48).toNat := by
            rw [BitVec.ule_iff_le, BitVec.le_def] at hSub
            simp only [BitVec.toNat_sub, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hSub
            omega
          exact subnormal_blk11_wp onExit x ab hExpGe hExpLt
        next hZero =>
          have hExpSmall : ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48).toNat < 15249 := by
            rw [BitVec.ule_iff_le, BitVec.le_def] at hZero
            simp only [BitVec.toNat_sub, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hZero
            omega
          prog_steps_block
          refine finish_reclaim ab x _ ?_
          rw [trunc64_zext128]
          unfold f128ToF64
          simp only [hOutRange, hNotNaNProp, hNotOver, hExpSmall, ↓reduceIte]
      next hOver =>
        have hGeOver : 17407 ≤ ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48).toNat :=
          Classical.byContradiction fun h => hOver ((ule_max_normal_iff (x.extractLsb' 64 64)).mpr h)
        prog_steps_block
        refine finish_reclaim ab x _ ?_
        rw [trunc64_zext128]
        unfold f128ToF64
        simp only [hOutRange, hNotNaNProp, hGeOver, ↓reduceIte]
  next hRange =>
    have hInRange : 15361 ≤ ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48).toNat ∧
        ((x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) >>> 48).toNat ≤ 17406 :=
      Classical.byContradiction fun hNot =>
        hRange (BitVec.ule_iff_le.mpr
          ((VerifiedLibraries.MuslRust.f64_normal_range_iff (x.extractLsb' 64 64)).mpr hNot))
    prog_steps_block
    split
    next hLe =>
      have hNotGt : ¬((0x0800000000000000#64 : BitVec 64) < (x.extractLsb' 0 64 &&& 0x0fffffffffffffff#64)) := by
        rw [BitVec.ule_iff_le, BitVec.le_def] at hLe
        rw [BitVec.lt_def]; omega
      prog_steps_block
      refine finish_reclaim ab x _ ?_
      rw [trunc64_zext128, BitVec.or_comm (x.extractLsb' 0 64 >>> 60)]
      unfold f128ToF64
      simp only [hInRange.1, hInRange.2, and_self, ↓reduceIte, hNotGt]
      by_cases hEqH : (x.extractLsb' 0 64 &&& 0x0fffffffffffffff#64) = 0x0800000000000000#64
      · simp only [hEqH, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      · simp only [hEqH, beq_false_of_ne hEqH, Bool.not_false, ↓reduceIte]
    next hGt =>
      have hGtProp : (0x0800000000000000#64 : BitVec 64) < (x.extractLsb' 0 64 &&& 0x0fffffffffffffff#64) := by
        rw [BitVec.ule_iff_le, BitVec.le_def] at hGt
        rw [BitVec.lt_def]; omega
      prog_steps_block
      prog_steps_block
      refine finish_reclaim ab x _ ?_
      rw [trunc64_zext128, BitVec.or_comm (x.extractLsb' 0 64 >>> 60),
        VerifiedLibraries.MuslRust.add_top_4000_1]
      unfold f128ToF64
      simp only [hInRange.1, hInRange.2, and_self, ↓reduceIte, hGtProp]

private theorem trunctfdf2_canon_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr trunctfdf2CanonAtom.id)
      (CodeAtomLoaded trunctfdf2CanonAtom pl) trunctfdf2Spec := by
  have hVen : CodeAtomLoaded trunctfdf2CanonAtom pl ⊢ AtomVeneersLoaded trunctfdf2CanonAtom pl :=
    Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Entails.trans (sepConj_elim_right _ _) (atomVeneersLoaded_of_noRelocs rfl))
  have hLower := trunctfdf2_lowerSound onExit pl
    (CodeAtomLoaded trunctfdf2CanonAtom pl) (Arm64EnvCtx.empty (fun _ => 0#64))
    Entails.rfl hVen
  have hBase : AbiCallOk onExit (pl.atomAddr trunctfdf2CanonAtom.id)
      (CodeAtomLoaded trunctfdf2CanonAtom pl)
      (V4CallSpec.toAbiSpec trunctfdf2_cc (trunctfdf2_hints.frameSize + trunctfdf2_hints.maxCalleeStack)
        trunctfdf2V4Spec) .sysv :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      refine pure_sepConj_elim_left fun ⟨x, hx⟩ => ?_
      subst hx
      exact trunctfdf2_wp onExit x ab
  refine AbiCallOk.conseq (by decide) (fun rb => ?_) (fun rb rb' => ?_) hBase
  · exact pure_intro ⟨rb.simd.v0, rfl⟩
  · refine pure_elim fun h => ?_
    obtain ⟨r, hr1, hr2⟩ := h rb.simd.v0 rfl
    have hEq : rb'.simd.v0 = r := by
      have : [Val.v128 rb'.simd.v0] = [Val.v128 r] := hr1
      injection this with h1
      injection h1
    exact pure_intro (by rw [hEq]; exact hr2)

private theorem matchesNoRelocAtom_trunctfdf2AtomOf (id : AtomId) :
    matchesNoRelocAtom trunctfdf2CanonAtom (trunctfdf2AtomOf id) = true := by
  simp only [matchesNoRelocAtom, trunctfdf2AtomOf, beq_self_eq_true, Bool.true_and]
  decide

public section

/-- Any zero-relocation `CodeAtom` matching `trunctfdf2CanonAtom` satisfies `trunctfdf2Spec`. -/
theorem trunctfdf2_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom trunctfdf2CanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) trunctfdf2Spec :=
  (trunctfdf2_canon_ok onExit (constAtomAddrPlacement atom.id pl)).mono_ctx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)

/-- `AtomId`-parametric canonical `trunctfdf2AtomOf id` satisfies `trunctfdf2Spec`. -/
theorem trunctfdf2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (trunctfdf2AtomOf id) pl) trunctfdf2Spec :=
  trunctfdf2_codeAtom_ok onExit (trunctfdf2AtomOf id) pl (matchesNoRelocAtom_trunctfdf2AtomOf id)

/-- Symbol-level `AbiCallOk` for `__trunctfdf2` backed by any matching zero-relocation `CodeAtom`. -/
theorem trunctfdf2_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__trunctfdf2" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom trunctfdf2CanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__trunctfdf2") ctx trunctfdf2Spec := by
  rw [hsym]
  exact (trunctfdf2_codeAtom_ok onExit atom pl hMatch).mono_ctx hcode

/-- Symbol-level `AbiCallOk` for `__trunctfdf2` backed by `trunctfdf2AtomOf id`. -/
theorem trunctfdf2_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__trunctfdf2" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (trunctfdf2AtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "__trunctfdf2") ctx trunctfdf2Spec :=
  trunctfdf2_codeAtom_sym_ok hsym hcode (matchesNoRelocAtom_trunctfdf2AtomOf id)

end

end VerifiedLibraries.Musl.F128
