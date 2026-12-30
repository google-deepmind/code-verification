/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.FloatFormat
public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeFormat
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.Base10e9Shr
public import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeModel
import VerifiedLibraries.Musl.Proofs.Pure.FmtFp.IeeeWiden

/-!
# Musl `fmt_fp` Pure Model, `F128` Equivalences & Special Values (`±0`, `±∞`, `NaN`)

Pure Lean 4 model of stock musl 1.2.5 `fmt_fp` on decimal conversions (`%e`/`%E`/`%f`/`%F`/
`%g`/`%G`), together with:
1. Equivalence lemmas relating the `binary128` helper operations to
   `VerifiedLibraries.Musl.Proofs.Pure.F128`.
2. Exact `%.*g` byte-for-byte equivalence on all special values (`±0`, `±∞`, `NaN`).
3. Convenience properties (`fmtFpDecBytes_alt_f0_one`, `fmtFpDecBytes_no_nul`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

/-! ## 1. `binary128` & Musl `fmt_fp` Pure Definitions -/

@[expose] def f128Sign (x : BitVec 128) : Bool := x.getMsbD 0
@[expose] def f128Abs (x : BitVec 128) : BitVec 128 := x &&& ((1#128 <<< 127) - 1#128)
@[expose] def f128Exp (x : BitVec 128) : BitVec 15 := x.extractLsb' 112 15
@[expose] def f128Mant (x : BitVec 128) : BitVec 112 := x.extractLsb' 0 112
@[expose] def f128IsNaN (x : BitVec 128) : Bool := f128Exp x == 0x7fff#15 && f128Mant x != 0#112
@[expose] def f128IsInf (x : BitVec 128) : Bool := f128Exp x == 0x7fff#15 && f128Mant x == 0#112
@[expose] def f128IsZero (x : BitVec 128) : Bool := f128Exp x == 0#15 && f128Mant x == 0#112

@[expose] def f128OfUInt32 (u : BitVec 32) : BitVec 128 :=
  if u == 0#32 then 0#128
  else
    let k := Nat.log2 u.toNat
    let exp : Nat := 16383 + k
    let frac : Nat := (u.toNat - 2 ^ k) * 2 ^ (112 - k)
    BitVec.ofNat 128 (exp * 2 ^ 112 + frac)

@[expose] def f128ToUInt32 (x : BitVec 128) : BitVec 32 :=
  if f128Sign x || f128Exp x < 16383#15 then 0#32
  else if f128Exp x ≥ 16415#15 then 0xffffffff#32
  else
    let shift := (f128Exp x).toNat - 16383
    let sig := 2 ^ 112 + (f128Mant x).toNat
    BitVec.ofNat 32 (sig / 2 ^ (112 - shift))

@[expose] def f128CmpLe (a b : BitVec 128) : BitVec 32 :=
  if f128IsNaN a || f128IsNaN b then 1#32
  else if a == b || (f128IsZero a && f128IsZero b) then 0#32
  else
    let aNeg := f128Sign a
    let bNeg := f128Sign b
    if aNeg && !bNeg then (-1#32)
    else if !aNeg && bNeg then 1#32
    else if !aNeg then (if a.toNat < b.toNat then (-1#32) else 1#32)
    else (if b.toNat < a.toNat then (-1#32) else 1#32)

@[expose] def f128FrexpNonneg (x : BitVec 128) : BitVec 128 × BitVec 32 :=
  if f128IsZero x then (0#128, 0#32)
  else if f128Exp x == 0#15 then
    let m := (f128Mant x).toNat
    let k := Nat.log2 m
    let shift := 112 - k
    let normMant := (m * 2 ^ shift) - 2 ^ 112
    let e2 : Int := -16381 - Int.ofNat shift
    (BitVec.ofNat 128 (0x3ffe * 2 ^ 112 + normMant), BitVec.ofInt 32 e2)
  else
    let e2 : Int := Int.ofNat (f128Exp x).toNat - 16382
    (BitVec.ofNat 128 (0x3ffe * 2 ^ 112 + (f128Mant x).toNat), BitVec.ofInt 32 e2)

@[expose] def f128AddSpecFn (a b : BitVec 128) : BitVec 128 :=
  VerifiedLibraries.Musl.Pure.f128Add a b

@[expose] def f128SubSpecFn (a b : BitVec 128) : BitVec 128 :=
  f128AddSpecFn a (b ^^^ (1#128 <<< 127))

@[expose] def f128MulSpecFn (a b : BitVec 128) : BitVec 128 :=
  VerifiedLibraries.Musl.Pure.f128Mul a b

@[expose] def flPadPos  : BitVec 32 := 0x00001#32
@[expose] def flAltForm : BitVec 32 := 0x00008#32
@[expose] def flMarkPos : BitVec 32 := 0x00800#32
@[expose] def flLeftAdj : BitVec 32 := 0x02000#32
@[expose] def flZeroPad : BitVec 32 := 0x10000#32

@[expose] def flPadMask (fl : BitVec 32) : BitVec 32 :=
  (fl &&& 0x1e000#32) &&& 0xffff3fff#32

/-- Whether `t` is one of the 6 decimal float conversion specifiers (`e`/`E`/`f`/`F`/`g`/`G`). -/
@[expose] def isDecFloatConv (t : BitVec 32) : Bool :=
  let lo := t ||| 0x20#32
  lo == 0x65#32 || lo == 0x66#32 || lo == 0x67#32

@[expose] def fmtFpPrefixBytes (y : BitVec 128) (fl : BitVec 32) : List (BitVec 8) :=
  if f128Sign y then [0x2d#8]
  else if (fl &&& flMarkPos) != 0#32 then [0x2b#8]
  else if (fl &&& flPadPos) != 0#32 then [0x20#8]
  else []

@[expose] def fmtFpSpecialBytes (y : BitVec 128) (w fl t : BitVec 32) : List (BitVec 8) :=
  let pref := fmtFpPrefixBytes y fl
  let isLower := (t &&& 0x20#32) != 0#32
  let body : List (BitVec 8) :=
    if f128IsNaN (f128Abs y) then
      if isLower then [0x6e#8, 0x61#8, 0x6e#8] else [0x4e#8, 0x41#8, 0x4e#8]
    else
      if isLower then [0x69#8, 0x6e#8, 0x66#8] else [0x49#8, 0x4e#8, 0x46#8]
  let l : Int := Int.ofNat (pref.length + 3)
  let padN : Nat := if l < w.toInt then (w.toInt - l).toNat else 0
  let leftPad := if (fl &&& flLeftAdj) == 0#32 then List.replicate padN 0x20#8 else []
  let rightPad := if flPadMask fl == flLeftAdj then List.replicate padN 0x20#8 else []
  leftPad ++ pref ++ body ++ rightPad

/-- Exact return value (`max(w, pl + 3)`) of `fmt_fp` on special values (`±∞` / `NaN`). -/
@[expose] def fmtFpSpecialRet (y : BitVec 128) (w fl : BitVec 32) : BitVec 32 :=
  let l : BitVec 32 := BitVec.ofNat 32 ((fmtFpPrefixBytes y fl).length + 3)
  if l.toInt ≥ w.toInt then l else w

@[expose] def f128Pow2_28 : BitVec 128 := 0x401b0000000000000000000000000000#128
@[expose] def f128OneBillion : BitVec 128 := 0x401cdcd6500000000000000000000000#128

@[expose] def fmtFpExtractAux (subFn mulFn : BitVec 128 → BitVec 128 → BitVec 128) :
    Nat → BitVec 128 → List (BitVec 32)
  | 0, _ => []
  | fuel + 1, y =>
    let q := f128ToUInt32 y
    let y' := mulFn (subFn y (f128OfUInt32 q)) f128OneBillion
    if f128CmpLe y' 0#128 == 0#32 then [q]
    else q :: fmtFpExtractAux subFn mulFn fuel y'

@[expose] def fmtFpCalcE (aIdx rIdx : Nat) (limbs : List (BitVec 32)) : Int :=
  match limbs with
  | [] => 0
  | l0 :: _ => 9 * (Int.ofNat rIdx - Int.ofNat aIdx) + Int.ofNat (floorLog10Limb l0.toNat)

@[expose] def fmtFpRoundPhase (rIdx aIdx p0 : Nat) (pNz : Bool) (tLower : BitVec 32)
    (limbs : List (BitVec 32)) : Nat × List (BitVec 32) × Int :=
  let e0 := fmtFpCalcE aIdx rIdx limbs
  let need : Int :=
    Int.ofNat p0
    - (if tLower == 0x66#32 then 0 else e0)
    - (if tLower == 0x67#32 && pNz then 1 else 0)
  let zIdx := aIdx + limbs.length
  let cond : Bool := decide (9 * (Int.ofNat zIdx - Int.ofNat rIdx - 1) > need)
  let (aIdx1, limbs1, e1) :=
    if !cond then (aIdx, limbs, e0)
    else
      let dIdxInt : Int := Int.ofNat rIdx + Int.fdiv need 9 + 1
      let dIdx : Nat := dIdxInt.toNat
      if dIdx < aIdx then
        (aIdx, [], e0)
      else
        let j : Nat := (need - 9 * Int.fdiv need 9).toNat
        let x : Nat := 10 ^ (9 - j)
        let relD : Nat := dIdx - aIdx
        let limbD : Nat := (limbs.getD relD 0#32).toNat
        let q : Nat := limbD / x
        let rem : Nat := limbD % x
        if rem == 0 && dIdx + 1 == zIdx then
          (aIdx, limbs, e0)
        else
          let odd : Bool :=
            if q % 2 == 1 then true
            else if x == 1000000000 && aIdx < dIdx then
              ((limbs.getD (relD - 1) 0#32).toNat % 2) == 1
            else false
          let roundUp : Bool :=
            if rem > x / 2 then true
            else if rem < x / 2 then false
            else if dIdx + 1 < zIdx then true
            else odd
          let baseD : Nat := limbD - rem
          if !roundUp then
            let ls' := (limbs.set relD (BitVec.ofNat 32 baseD)).take (relD + 1)
            (aIdx, ls', e0)
          else
            let sumD := baseD + x
            let (aIdx', ls') :=
              if sumD ≤ 999999999 then
                (aIdx, (limbs.set relD (BitVec.ofNat 32 sumD)).take (relD + 1))
              else if relD == 0 then
                (aIdx - 1, 1#32 :: (limbs.set 0 0#32).take 1)
              else
                let (a', l') := carryProp aIdx ((limbs.set relD 0#32).take (relD + 1)) (relD - 1)
                (a', l')
            (aIdx', ls', fmtFpCalcE aIdx' rIdx ls')
  (aIdx1, stripTrailingZeroLimbs limbs1, e1)

@[expose] def fmtFpAdjustG (rIdx aIdx p0 : Nat) (fl t : BitVec 32)
    (limbs : List (BitVec 32)) (e : Int) : BitVec 32 × Nat :=
  if (t ||| 0x20#32) != 0x67#32 then (t, p0)
  else
    let p1 := if p0 == 0 then 1 else p0
    let (t1, p2) :=
      if Int.ofNat p1 > e && e ≥ -4 then
        (t - 1#32, (Int.ofNat p1 - 1 - e).toNat)
      else
        (t - 2#32, p1 - 1)
    if (fl &&& flAltForm) != 0#32 then (t1, p2)
    else
      let zIdx := aIdx + limbs.length
      let lastVal := (limbs.getLastD 0#32).toNat
      let i : Nat := if limbs.length > 0 && lastVal ≠ 0 then trailingZerosLimb lastVal else 9
      let k0 : Int :=
        9 * (Int.ofNat zIdx - Int.ofNat rIdx - 1)
        + (if (t1 ||| 0x20#32) == 0x66#32 then 0 else e)
        - Int.ofNat i
      let k : Nat := if k0 ≥ 0 then k0.toNat else 0
      (t1, min p2 k)

@[expose] def fmtFpExpStr (t' : BitVec 32) (e : Int) : List (BitVec 8) :=
  let signByte : BitVec 8 := if e < 0 then 0x2d#8 else 0x2b#8
  let absE : Nat := if e < 0 then (-e).toNat else e.toNat
  [t'.truncate 8, signByte] ++ natToBaseBytes absE 10 2

@[expose] def fmtFpBodyF (rIdx aIdx p : Nat) (fl : BitVec 32)
    (limbs : List (BitVec 32)) : List (BitVec 8) :=
  let startIdx := min aIdx rIdx
  let intCount := rIdx + 1 - startIdx
  let intBytes : List (BitVec 8) :=
    (List.range intCount).flatMap fun off =>
      let idx := startIdx + off
      let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
      if off == 0 then fmtU32MinDigits v else fmtU32Pad9Digits v
  if p == 0 && (fl &&& flAltForm) == 0#32 then intBytes
  else
    let fracStart := rIdx + 1
    let zIdx := aIdx + limbs.length
    let fracLimbs : List (BitVec 32) :=
      if fracStart < zIdx then
        (List.range (zIdx - fracStart)).map fun off =>
          let idx := fracStart + off
          if idx ≥ aIdx then limbs.getD (idx - aIdx) 0#32 else 0#32
      else []
    let rec emitFrac (rem : Nat) : List (BitVec 32) → List (BitVec 8)
      | [] => List.replicate rem 0x30#8
      | l :: ls =>
        if rem == 0 then []
        else
          let ds := fmtU32Pad9Digits l.toNat
          if rem ≤ 9 then ds.take rem
          else ds ++ emitFrac (rem - 9) ls
    intBytes ++ [0x2e#8] ++ emitFrac p fracLimbs

@[expose] def fmtFpBodyE (p : Nat) (fl t' : BitVec 32) (e : Int)
    (limbs : List (BitVec 32)) : List (BitVec 8) :=
  let effLimbs := if limbs.isEmpty then [0#32] else limbs
  let firstDs := fmtU32MinDigits (effLimbs.headD 0#32).toNat
  let leadDig := firstDs.headD 0x30#8
  let leadRest := firstDs.drop 1
  let dotAndFrac : List (BitVec 8) :=
    if p == 0 && (fl &&& flAltForm) == 0#32 then []
    else
      let rec emitRest (rem : Nat) : List (BitVec 32) → List (BitVec 8)
        | [] => List.replicate rem 0x30#8
        | l :: ls =>
          if rem == 0 then []
          else
            let ds := fmtU32Pad9Digits l.toNat
            if rem ≤ 9 then ds.take rem
            else ds ++ emitRest (rem - 9) ls
      let tailBytes :=
        if p ≤ leadRest.length then leadRest.take p
        else leadRest ++ emitRest (p - leadRest.length) (effLimbs.drop 1)
      [0x2e#8] ++ tailBytes
  [leadDig] ++ dotAndFrac ++ fmtFpExpStr t' e

/-- Complete pure model of stock musl `fmt_fp` on decimal conversions (`%e`/`%E`/`%f`/`%F`/
    `%g`/`%G`), returning the exact byte sequence written to the output stream. -/
@[expose] def fmtFpDecBytes (y : BitVec 128) (w p fl t : BitVec 32) : List (BitVec 8) :=
  if f128Exp y == 0x7fff#15 then
    fmtFpSpecialBytes y w fl t
  else
    let pref := fmtFpPrefixBytes y fl
    let yAbs := f128Abs y
    let (y1, e2_0) := f128FrexpNonneg yAbs
    let y2 := f128AddSpecFn y1 y1
    let e2_1 : Int := if f128CmpLe y2 0#128 != 0#32 then e2_0.toInt - 1 else e2_0.toInt
    let p0 : Nat := if p.toInt < 0 then 6 else p.toInt.toNat
    let pNz : Bool := p.toInt < 0 || p.toInt ≠ 0
    let dCap : Nat := if p.toInt < 0 then 6 else (p0 + 45) / 9 + 1
    let (y3, e2_2) : BitVec 128 × Int :=
      if f128CmpLe y2 0#128 != 0#32 then (f128MulSpecFn y2 f128Pow2_28, e2_1 - 28)
      else (y2, e2_1)
    let rIdx : Nat := if e2_2 ≥ 0 then 1728 else 0
    let limbs0 := fmtFpExtractAux f128SubSpecFn f128MulSpecFn 12 y3
    let (aIdx1, limbs1) :=
      if e2_2 > 0 then shlLoop e2_2.toNat rIdx limbs0
      else (rIdx, limbs0)
    let isF0 := (t ||| 0x20#32) == 0x66#32
    let (aIdx2, limbs2) :=
      if e2_2 < 0 then shrLoop isF0 rIdx dCap (-e2_2).toNat aIdx1 limbs1
      else (aIdx1, limbs1)
    let (aIdx3, limbs3, e3) := fmtFpRoundPhase rIdx aIdx2 p0 pNz (t ||| 0x20#32) limbs2
    let (t', p') := fmtFpAdjustG rIdx aIdx3 p0 fl t limbs3 e3
    let body :=
      if (t' ||| 0x20#32) == 0x66#32 then fmtFpBodyF rIdx aIdx3 p' fl limbs3
      else fmtFpBodyE p' fl t' e3 limbs3
    let totalLen : Int := Int.ofNat (pref.length + body.length)
    let padN : Nat := if totalLen < w.toInt then (w.toInt - totalLen).toNat else 0
    let leftSpace := if flPadMask fl == 0#32 then List.replicate padN 0x20#8 else []
    let zeroPad := if flPadMask fl == flZeroPad then List.replicate padN 0x30#8 else []
    let rightSpace := if flPadMask fl == flLeftAdj then List.replicate padN 0x20#8 else []
    leftSpace ++ pref ++ zeroPad ++ body ++ rightSpace

/-- Exact return value (`max(w, output_len)`) of stock musl `fmt_fp` on decimal conversions
    (assuming no 32-bit `INT_MAX` overflow). -/
@[expose] def fmtFpDecRet (y : BitVec 128) (w p fl t : BitVec 32) : BitVec 32 :=
  if f128Exp y == 0x7fff#15 then
    fmtFpSpecialRet y w fl
  else
    let len32 : BitVec 32 := BitVec.ofNat 32 (fmtFpDecBytes y 0#32 p fl t).length
    if len32.toInt ≥ w.toInt then len32 else w

/-! ## 2. Basic Field Helpers & Special Values (`±0`, `±∞`, `NaN`) -/

theorem f128Sign_eq (y : BitVec 128) :
    f128Sign y = (((y.toNat >>> 127) &&& 1) != 0) := by
  unfold f128Sign
  rw [BitVec.getMsbD, show decide (0 < 128) = true by decide, Bool.true_and,
      show 128 - 1 - 0 = 127 by decide, BitVec.getLsbD, Nat.testBit,
      Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have hlt : y.toNat / 2 ^ 127 < 2 := by
    have h128 : 2 ^ 128 = 2 ^ 127 * 2 := by decide
    exact Nat.div_lt_of_lt_mul (by have := y.isLt; omega)
  cases h : y.toNat / 2 ^ 127 with
  | zero => decide
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; decide

theorem f128Exp_toNat (y : BitVec 128) :
    (f128Exp y).toNat = (y.toNat >>> 112) &&& ((1 <<< 15) - 1) := by
  unfold f128Exp
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      show ((1 <<< 15) - 1 : Nat) = 2 ^ 15 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem f128Mant_toNat (y : BitVec 128) :
    (f128Mant y).toNat = y.toNat &&& ((1 <<< 112) - 1) := by
  unfold f128Mant
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
      show ((1 <<< 112) - 1 : Nat) = 2 ^ 112 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem f128AbsMask_getLsbD (i : Nat) (hi : i < 127) :
    (((1#128 <<< 127) - 1#128 : BitVec 128).getLsbD i) = true := by
  have hval : ((1#128 <<< 127) - 1#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 127 - 1) := by decide
  rw [hval, BitVec.getLsbD_ofNat]
  simp only [show i < 128 by omega, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

theorem f128Exp_abs (y : BitVec 128) : f128Exp (f128Abs y) = f128Exp y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [f128Exp, f128Abs, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
    hi, decide_true, Bool.true_and]
  rw [f128AbsMask_getLsbD (112 + i) (by omega), Bool.and_true]

theorem f128Mant_abs (y : BitVec 128) : f128Mant (f128Abs y) = f128Mant y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [f128Mant, f128Abs, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
    hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [f128AbsMask_getLsbD i (by omega), Bool.and_true]

theorem f128Sign_abs (y : BitVec 128) : f128Sign (f128Abs y) = false := by
  unfold f128Sign f128Abs
  rw [BitVec.getMsbD, show decide (0 < 128) = true by decide, Bool.true_and,
      show 128 - 1 - 0 = 127 by decide, BitVec.getLsbD_and]
  have : ((1#128 <<< 127) - 1#128 : BitVec 128).getLsbD 127 = false := by decide
  rw [this, Bool.and_false]

/-! ## 3. Equivalences With `VerifiedLibraries.Musl.Proofs.Pure.F128` -/

theorem fpFormat128_eq_pure :
    fpFormat128 = VerifiedLibraries.Musl.Pure.fpFormat128 := rfl

theorem f128Exp_eq_pure (x : BitVec 128) :
    f128Exp x = VerifiedLibraries.Musl.Pure.f128Exp x := rfl

theorem f128Mant_eq_pure (x : BitVec 128) :
    f128Mant x = VerifiedLibraries.Musl.Pure.f128Mant x := rfl

theorem f128IsNaN_eq_pure (x : BitVec 128) :
    f128IsNaN x = VerifiedLibraries.Musl.Pure.f128IsNaN x := rfl

theorem f128IsInf_eq_pure (x : BitVec 128) :
    f128IsInf x = VerifiedLibraries.Musl.Pure.f128IsInf x := rfl

theorem f128OfUInt32_eq_pure (u : BitVec 32) :
    f128OfUInt32 u = VerifiedLibraries.Musl.Pure.f128OfUInt32 u := rfl

theorem f64ToF128_eq_pure (d : BitVec 64) :
    f64ToF128 d = VerifiedLibraries.Musl.Pure.f64ToF128 d := rfl

theorem f128AddSpecFn_eq_pure (a b : BitVec 128) :
    f128AddSpecFn a b = VerifiedLibraries.Musl.Pure.f128Add a b := rfl

theorem f128MulSpecFn_eq_pure (a b : BitVec 128) :
    f128MulSpecFn a b = VerifiedLibraries.Musl.Pure.f128Mul a b := rfl

theorem f128Sign_eq_pure (x : BitVec 128) :
    f128Sign x = VerifiedLibraries.Musl.Pure.f128Sign x := by
  rw [f128Sign_eq, VerifiedLibraries.Musl.Pure.f128Sign]
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have hx := x.isLt
  have h128 : 2 ^ 128 = 2 ^ 127 * 2 := by decide
  by_cases hge : x.toNat ≥ 2 ^ 127
  · have hq : x.toNat / 2 ^ 127 = 1 := by
      have hlt2 : x.toNat / 2 ^ 127 < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hge1 : 1 ≤ x.toNat / 2 ^ 127 := Nat.div_pos hge (by decide)
      omega
    simp [hge, hq]
  · have hq : x.toNat / 2 ^ 127 = 0 := Nat.div_eq_of_lt (by omega)
    simp [hge, hq]

theorem f128Abs_eq_pure (x : BitVec 128) :
    f128Abs x = VerifiedLibraries.Musl.Pure.f128Abs x := by
  unfold f128Abs VerifiedLibraries.Musl.Pure.f128Abs
  have hm : ((1#128 <<< 127) - 1#128 : BitVec 128) = 0x7fffffffffffffffffffffffffffffff#128 := by decide
  rw [hm]

theorem f128IsZero_eq_pure (x : BitVec 128) :
    f128IsZero x = VerifiedLibraries.Musl.Pure.f128IsZero x := by
  unfold f128IsZero VerifiedLibraries.Musl.Pure.f128IsZero
  rw [← f128Abs_eq_pure]
  have habs_toNat : (f128Abs x).toNat = (f128Exp x).toNat * 2 ^ 112 + (f128Mant x).toNat := by
    have hm : ((1#128 <<< 127) - 1#128 : BitVec 128).toNat = 2 ^ 127 - 1 := by decide
    have hmod : (f128Abs x).toNat = x.toNat % 2 ^ 127 := by
      unfold f128Abs; rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    have he : (f128Exp x).toNat = (x.toNat % 2 ^ 127) / 2 ^ 112 := by
      rw [f128Exp_toNat, Nat.shiftRight_eq_div_pow,
          show ((1 <<< 15) - 1 : Nat) = 2 ^ 15 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      have h127 : 2 ^ 127 = 2 ^ 15 * 2 ^ 112 := by decide
      rw [h127, Nat.mod_mul_left_div_self]
    have hma : (f128Mant x).toNat = (x.toNat % 2 ^ 127) % 2 ^ 112 := by
      rw [f128Mant_toNat, show ((1 <<< 112) - 1 : Nat) = 2 ^ 112 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]
      have h127 : 2 ^ 127 = 2 ^ 112 * 2 ^ 15 := by decide
      rw [h127, Nat.mod_mul_right_mod]
    rw [hmod, he, hma, Nat.mul_comm _ (2 ^ 112), Nat.div_add_mod]
  by_cases h0 : f128Abs x = 0#128
  · have hnat : (f128Abs x).toNat = 0 := by rw [h0]; rfl
    have he0 : (f128Exp x).toNat = 0 := by
      have : (f128Exp x).toNat * 2 ^ 112 = 0 := by omega
      exact (Nat.mul_eq_zero.mp this).resolve_right (by decide)
    have hm0 : (f128Mant x).toNat = 0 := by omega
    have he : f128Exp x = 0#15 := BitVec.eq_of_toNat_eq he0
    have hm : f128Mant x = 0#112 := BitVec.eq_of_toNat_eq hm0
    simp [h0, he, hm]
  · have hne : (f128Abs x == 0#128) = false := beq_false_of_ne h0
    have hnat : (f128Abs x).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
    by_cases he : f128Exp x = 0#15
    · have he0 : (f128Exp x).toNat = 0 := by rw [he]; rfl
      have hm_ne : f128Mant x ≠ 0#112 := fun hm => by
        have hm0 : (f128Mant x).toNat = 0 := by rw [hm]; rfl
        omega
      simp [hne, he, beq_false_of_ne hm_ne]
    · simp [hne, beq_false_of_ne he]

theorem f128ToUInt32_eq_pure (x : BitVec 128) :
    f128ToUInt32 x = VerifiedLibraries.Musl.Pure.f128ToUInt32 x := by
  unfold f128ToUInt32 VerifiedLibraries.Musl.Pure.f128ToUInt32
  rw [f128Sign_eq_pure, f128Exp_eq_pure, f128Mant_eq_pure]
  have hlt : (VerifiedLibraries.Musl.Pure.f128Exp x < 16383#15) =
      ((VerifiedLibraries.Musl.Pure.f128Exp x).toNat < 16383) := by
    simp [BitVec.lt_def]
  have hge : (VerifiedLibraries.Musl.Pure.f128Exp x ≥ 16415#15) =
      ((VerifiedLibraries.Musl.Pure.f128Exp x).toNat ≥ 16415) := by
    simp [BitVec.le_def]
  simp only [hlt, hge, decide_eq_true_eq]

theorem f128CmpLe_eq_pure (a b : BitVec 128) :
    f128CmpLe a b = VerifiedLibraries.Musl.Pure.f128CmpLe a b := by
  unfold f128CmpLe VerifiedLibraries.Musl.Pure.f128CmpLe VerifiedLibraries.Musl.Pure.f128Lt
  rw [f128IsNaN_eq_pure, f128IsNaN_eq_pure, f128IsZero_eq_pure, f128IsZero_eq_pure,
      f128Sign_eq_pure, f128Sign_eq_pure]
  by_cases hnan : VerifiedLibraries.Musl.Pure.f128IsNaN a || VerifiedLibraries.Musl.Pure.f128IsNaN b
  · simp [hnan]
  · simp only [hnan, Bool.false_eq_true, ↓reduceIte]
    by_cases hzz : VerifiedLibraries.Musl.Pure.f128IsZero a && VerifiedLibraries.Musl.Pure.f128IsZero b
    · simp [hzz]
    · simp only [hzz, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hab : a == b
      · simp [hab]
      · simp only [hab, Bool.false_eq_true, ↓reduceIte]
        cases hsa : VerifiedLibraries.Musl.Pure.f128Sign a <;>
          cases hsb : VerifiedLibraries.Musl.Pure.f128Sign b <;>
          simp [BitVec.lt_def]

private theorem unpackFp_not_nan_of_f128IsNaN_false (x : BitVec 128) (hx : f128IsNaN x = false) :
    match VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp x with | .nan _ => False | _ => True := by
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackRaw VerifiedLibraries.Musl.Pure.fpFormat128
  simp only [AsmCore.FpFormat.maxExp]
  have hxm : (x.toNat &&& ((1 <<< 112) - 1)) = (f128Mant x).toNat := (f128Mant_toNat x).symm
  have hxe : ((x.toNat >>> 112) &&& ((1 <<< 15) - 1)) = (f128Exp x).toNat := (f128Exp_toNat x).symm
  change match (if ((x.toNat >>> 112) &&& ((1 <<< 15) - 1)) == (1 <<< 15) - 1 then
    if (x.toNat &&& ((1 <<< 112) - 1)) == 0 then AsmCore.UnpackedFp.inf _
    else AsmCore.UnpackedFp.nan _ else _) with | .nan _ => False | _ => True
  rw [hxe, hxm]
  unfold f128IsNaN at hx
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hx
  by_cases hexp : (f128Exp x).toNat = (1 <<< 15) - 1
  · have hexp_bv : f128Exp x = 0x7fff#15 := BitVec.eq_of_toNat_eq (by simpa using hexp)
    have hmant_bv : f128Mant x = 0#112 := hx.resolve_left (fun h => h hexp_bv)
    have hmant0 : (f128Mant x).toNat = 0 := by rw [hmant_bv]; rfl
    simp [hexp, hmant0]
  · simp only [beq_false_of_ne hexp, Bool.false_eq_true, ↓reduceIte]
    have htriv : ∀ (c : Bool) s1 s2 e2 m2,
        match (if c = true then AsmCore.UnpackedFp.zero s1 else AsmCore.UnpackedFp.finite s2 e2 m2) with
        | .nan _ => False | _ => True := fun c _ _ _ _ => by cases c <;> trivial
    exact htriv _ _ _ _ _

private theorem f128IsNaN_true_of_unpackFp_nan (x : BitVec 128) (s : Bool)
    (hx : VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp x = .nan s) :
    f128IsNaN x = true := by
  by_cases h : f128IsNaN x = true
  · exact h
  · have hf : f128IsNaN x = false := by cases hc : f128IsNaN x <;> simp [hc] at h ⊢
    have hnot := unpackFp_not_nan_of_f128IsNaN_false x hf
    rw [hx] at hnot
    exact False.elim hnot

theorem f128SubSpecFn_eq_pure (a b : BitVec 128) (hb : f128IsNaN b = false) :
    f128SubSpecFn a b = VerifiedLibraries.Musl.Pure.f128Sub a b := by
  have hneg : b ^^^ (1#128 <<< 127) = VerifiedLibraries.Musl.Pure.fpNegPure VerifiedLibraries.Musl.Pure.fpFormat128 b := by
    change b ^^^ (1#128 <<< 127) = b ^^^ BitVec.ofNat 128 (1 <<< (15 + 112))
    have h1 : (1#128 <<< 127 : BitVec 128) = BitVec.ofNat 128 (1 <<< (15 + 112)) := by decide
    rw [h1]
  have hneg_eq : VerifiedLibraries.Musl.Pure.fpNegPure VerifiedLibraries.Musl.Pure.fpFormat128 b =
      VerifiedLibraries.Musl.Pure.f128Neg b := by
    change b ^^^ BitVec.ofNat 128 (1 <<< (15 + 112)) = b ^^^ (0x8000000000000000#64 ++ 0#64)
    have h1 : (0x8000000000000000#64 ++ 0#64 : BitVec 128) = BitVec.ofNat 128 (1 <<< (15 + 112)) := by decide
    rw [h1]
  have hnotnan_b := unpackFp_not_nan_of_f128IsNaN_false b hb
  have hnotnan_negb : match VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp
      (VerifiedLibraries.Musl.Pure.fpNegPure VerifiedLibraries.Musl.Pure.fpFormat128 b) with
      | .nan _ => False | _ => True := by
    rw [hneg_eq]
    apply unpackFp_not_nan_of_f128IsNaN_false
    rw [f128IsNaN_eq_pure, VerifiedLibraries.Musl.Pure.f128IsNaN_neg, ← f128IsNaN_eq_pure, hb]
  unfold f128SubSpecFn f128AddSpecFn VerifiedLibraries.Musl.Pure.f128Add
    VerifiedLibraries.Musl.Pure.f128Sub VerifiedLibraries.Musl.Pure.fpSubRN
    VerifiedLibraries.Musl.Pure.fpProcessNaNs2
  rw [hneg]
  cases ha : VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp a with
  | nan sig =>
    cases sig
    · cases hb' : VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp b with
      | nan _ => rw [hb'] at hnotnan_b; exact False.elim hnotnan_b
      | inf _ =>
        unfold VerifiedLibraries.Musl.Pure.fpAddRN VerifiedLibraries.Musl.Pure.fpProcessNaNs2
        rw [ha]
        cases hnb' : VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp
            (VerifiedLibraries.Musl.Pure.fpNegPure VerifiedLibraries.Musl.Pure.fpFormat128 b) with
        | nan _ => rw [hnb'] at hnotnan_negb; exact False.elim hnotnan_negb
        | inf _ => rfl
        | zero _ => rfl
        | finite _ _ _ => rfl
      | zero _ =>
        unfold VerifiedLibraries.Musl.Pure.fpAddRN VerifiedLibraries.Musl.Pure.fpProcessNaNs2
        rw [ha]
        cases hnb' : VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp
            (VerifiedLibraries.Musl.Pure.fpNegPure VerifiedLibraries.Musl.Pure.fpFormat128 b) with
        | nan _ => rw [hnb'] at hnotnan_negb; exact False.elim hnotnan_negb
        | inf _ => rfl
        | zero _ => rfl
        | finite _ _ _ => rfl
      | finite _ _ _ =>
        unfold VerifiedLibraries.Musl.Pure.fpAddRN VerifiedLibraries.Musl.Pure.fpProcessNaNs2
        rw [ha]
        cases hnb' : VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp
            (VerifiedLibraries.Musl.Pure.fpNegPure VerifiedLibraries.Musl.Pure.fpFormat128 b) with
        | nan _ => rw [hnb'] at hnotnan_negb; exact False.elim hnotnan_negb
        | inf _ => rfl
        | zero _ => rfl
        | finite _ _ _ => rfl
    · unfold VerifiedLibraries.Musl.Pure.fpAddRN VerifiedLibraries.Musl.Pure.fpProcessNaNs2
      rw [ha]
  | inf _ =>
    cases hb' : VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp b with
    | nan _ => rw [hb'] at hnotnan_b; exact False.elim hnotnan_b
    | inf _ => rfl
    | zero _ => rfl
    | finite _ _ _ => rfl
  | zero _ =>
    cases hb' : VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp b with
    | nan _ => rw [hb'] at hnotnan_b; exact False.elim hnotnan_b
    | inf _ => rfl
    | zero _ => rfl
    | finite _ _ _ => rfl
  | finite _ _ _ =>
    cases hb' : VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp b with
    | nan _ => rw [hb'] at hnotnan_b; exact False.elim hnotnan_b
    | inf _ => rfl
    | zero _ => rfl
    | finite _ _ _ => rfl

theorem f128SubSpecFn_resultEq_pure (a b : BitVec 128) :
    VerifiedLibraries.Musl.Pure.F128ResultEq
      (VerifiedLibraries.Musl.Pure.f128Sub a b) (f128SubSpecFn a b) := by
  by_cases hb : f128IsNaN b = false
  · exact VerifiedLibraries.Musl.Pure.f128ResultEq_of_eq (f128SubSpecFn_eq_pure a b hb)
  · have hbT : f128IsNaN b = true := by cases h : f128IsNaN b <;> simp [h] at hb ⊢
    have hneg_eq : b ^^^ (1#128 <<< 127) = VerifiedLibraries.Musl.Pure.f128Neg b := by
      unfold VerifiedLibraries.Musl.Pure.f128Neg
      have : (0x8000000000000000#64 ++ 0#64 : BitVec 128) = (1#128 <<< 127 : BitVec 128) := by decide
      rw [this]
    have hnan_of_unpack : ∀ x : BitVec 128,
        f128IsNaN x = true → ∃ s, VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp x = .nan s := by
      intro x hx
      unfold f128IsNaN at hx
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hx
      unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackRaw VerifiedLibraries.Musl.Pure.fpFormat128
      simp only [AsmCore.FpFormat.maxExp]
      have hxe : ((x.toNat >>> 112) &&& ((1 <<< 15) - 1)) = (f128Exp x).toNat := (f128Exp_toNat x).symm
      have hxm : (x.toNat &&& ((1 <<< 112) - 1)) = (f128Mant x).toNat := (f128Mant_toNat x).symm
      change ∃ s, (if ((x.toNat >>> 112) &&& ((1 <<< 15) - 1)) == (1 <<< 15) - 1 then
        if (x.toNat &&& ((1 <<< 112) - 1)) == 0 then AsmCore.UnpackedFp.inf _
        else AsmCore.UnpackedFp.nan _ else _) = .nan s
      rw [hxe, hxm, hx.1]
      have hm_ne : (f128Mant x).toNat ≠ 0 := fun h => hx.2 (BitVec.eq_of_toNat_eq h)
      simp only [show ((0x7fff#15 : BitVec 15).toNat == (1 <<< 15) - 1) = true by decide,
        beq_false_of_ne hm_ne, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
    have hnan_quiet : ∀ x : BitVec 128, f128IsNaN x = true →
        VerifiedLibraries.Musl.Pure.f128IsNaN (x ||| BitVec.ofNat 128 (1 <<< 111)) = true := by
      intro x hx
      rw [← f128IsNaN_eq_pure]
      unfold f128IsNaN at hx ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hx ⊢
      have he : f128Exp (x ||| BitVec.ofNat 128 (1 <<< 111)) = f128Exp x := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [f128Exp, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hi, decide_true, Bool.true_and]
        have hbit : (BitVec.ofNat 128 (1 <<< 111)).getLsbD (112 + i) = false := by
          rw [BitVec.getLsbD_ofNat, show (1 <<< 111 : Nat) = 2 ^ 111 by decide, Nat.testBit_two_pow]
          simp [show 111 ≠ 112 + i by omega]
        rw [hbit, Bool.or_false]
      have hm : f128Mant (x ||| BitVec.ofNat 128 (1 <<< 111)) ≠ 0#112 := by
        intro h0
        have hbit := congrArg (fun v : BitVec 112 => v.getLsbD 111) h0
        simp only [f128Mant, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
          show (111 : Nat) < 112 by decide, decide_true, Bool.true_and, Nat.zero_add,
          BitVec.getLsbD_zero] at hbit
        have h1 : (BitVec.ofNat 128 (1 <<< 111)).getLsbD 111 = true := by decide
        rw [h1, Bool.or_true] at hbit; simp at hbit
      exact ⟨by rw [he, hx.1], hm⟩
    have hqbit : BitVec.ofNat VerifiedLibraries.Musl.Pure.fpFormat128.width
        (1 <<< (VerifiedLibraries.Musl.Pure.fpFormat128.fracBits - 1)) =
        BitVec.ofNat 128 (1 <<< 111) := rfl
    have hb_neg_nan : f128IsNaN (VerifiedLibraries.Musl.Pure.f128Neg b) = true := by
      rw [f128IsNaN_eq_pure, VerifiedLibraries.Musl.Pure.f128IsNaN_neg, ← f128IsNaN_eq_pure, hbT]
    obtain ⟨sb, hbu⟩ := hnan_of_unpack b hbT
    obtain ⟨sbn, hbnu⟩ := hnan_of_unpack (VerifiedLibraries.Musl.Pure.f128Neg b) hb_neg_nan
    have hexp_nan : VerifiedLibraries.Musl.Pure.f128IsNaN (VerifiedLibraries.Musl.Pure.f128Sub a b) = true := by
      unfold VerifiedLibraries.Musl.Pure.f128Sub VerifiedLibraries.Musl.Pure.fpSubRN
        VerifiedLibraries.Musl.Pure.fpProcessNaNs2
      rw [hbu]
      cases ha : VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp a with
      | nan sa =>
        have haN := f128IsNaN_true_of_unpackFp_nan a sa ha
        cases sa <;> cases sb
        · simp [← f128IsNaN_eq_pure, haN]
        · exact hnan_quiet b hbT
        · exact hnan_quiet a haN
        · exact hnan_quiet a haN
      | inf _ =>
        cases sb
        · simp [← f128IsNaN_eq_pure, hbT]
        · exact hnan_quiet b hbT
      | zero _ =>
        cases sb
        · simp [← f128IsNaN_eq_pure, hbT]
        · exact hnan_quiet b hbT
      | finite _ _ _ =>
        cases sb
        · simp [← f128IsNaN_eq_pure, hbT]
        · exact hnan_quiet b hbT
    have hact_nan : VerifiedLibraries.Musl.Pure.f128IsNaN (f128SubSpecFn a b) = true := by
      unfold f128SubSpecFn f128AddSpecFn VerifiedLibraries.Musl.Pure.f128Add
        VerifiedLibraries.Musl.Pure.fpAddRN VerifiedLibraries.Musl.Pure.fpProcessNaNs2
      rw [hneg_eq, hbnu]
      cases ha : VerifiedLibraries.Musl.Pure.fpFormat128.unpackFp a with
      | nan sa =>
        have haN := f128IsNaN_true_of_unpackFp_nan a sa ha
        cases sa <;> cases sbn
        · simp [← f128IsNaN_eq_pure, haN]
        · exact hnan_quiet _ hb_neg_nan
        · exact hnan_quiet a haN
        · exact hnan_quiet a haN
      | inf _ =>
        cases sbn
        · simp [← f128IsNaN_eq_pure, hb_neg_nan]
        · exact hnan_quiet _ hb_neg_nan
      | zero _ =>
        cases sbn
        · simp [← f128IsNaN_eq_pure, hb_neg_nan]
        · exact hnan_quiet _ hb_neg_nan
      | finite _ _ _ =>
        cases sbn
        · simp [← f128IsNaN_eq_pure, hb_neg_nan]
        · exact hnan_quiet _ hb_neg_nan
    exact VerifiedLibraries.Musl.Pure.f128ResultEq_of_nan hexp_nan hact_nan

theorem f128FrexpNonneg_eq_frexplModel (x : BitVec 128)
    (hSign : f128Sign x = false) (hNotSpecial : f128Exp x ≠ 0x7fff#15) :
    f128FrexpNonneg x = VerifiedLibraries.Musl.Pure.frexplModel x := by
  have hSignPure : VerifiedLibraries.Musl.Pure.f128Sign x = false := by
    rw [← f128Sign_eq_pure]; exact hSign
  have hExpNe : (f128Exp x).toNat ≠ 0x7fff := fun h => hNotSpecial (BitVec.eq_of_toNat_eq h)
  unfold f128FrexpNonneg VerifiedLibraries.Musl.Pure.frexplModel
  rw [← f128Exp_eq_pure, ← f128Mant_eq_pure, hSignPure]
  simp only [beq_false_of_ne hExpNe, Bool.false_eq_true, ↓reduceIte]
  by_cases hExp0 : f128Exp x = 0#15
  · have hExp0N : (f128Exp x).toNat = 0 := by rw [hExp0]; rfl
    by_cases hMant0 : f128Mant x = 0#112
    · have hMant0N : (f128Mant x).toNat = 0 := by rw [hMant0]; rfl
      have hZero : f128IsZero x = true := by unfold f128IsZero; simp [hExp0, hMant0]
      have hx0 : x = 0#128 := by
        have hza : VerifiedLibraries.Musl.Pure.f128IsZero x = true := by
          rw [← f128IsZero_eq_pure]; exact hZero
        unfold VerifiedLibraries.Musl.Pure.f128IsZero at hza
        simp only [beq_iff_eq] at hza
        have hlt : x.toNat < 2 ^ 127 := by
          unfold VerifiedLibraries.Musl.Pure.f128Sign at hSignPure
          simp only [decide_eq_false_iff_not] at hSignPure; omega
        have habs : (VerifiedLibraries.Musl.Pure.f128Abs x).toNat = x.toNat := by
          unfold VerifiedLibraries.Musl.Pure.f128Abs
          rw [BitVec.toNat_and, show (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 by decide,
              Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
        have hx0n : x.toNat = 0 := by rw [← habs, hza]; rfl
        exact BitVec.eq_of_toNat_eq hx0n
      simp only [hZero, hExp0N, hMant0N, beq_self_eq_true, ↓reduceIte]
      exact Prod.ext hx0.symm rfl
    · have hMantNe : (f128Mant x).toNat ≠ 0 := fun h => hMant0 (BitVec.eq_of_toNat_eq h)
      have hNotZero : f128IsZero x = false := by
        unfold f128IsZero; simp [hExp0, beq_false_of_ne hMant0]
      simp only [hNotZero, hExp0, show (0#15 == 0#15) = true by decide,
        show ((0#15 : BitVec 15).toNat == 0) = true by decide, beq_false_of_ne hMantNe,
        Bool.false_eq_true, ↓reduceIte, BitVec.zero_or]
      have hk_le : Nat.log2 (f128Mant x).toNat < 112 := by
        by_cases h : Nat.log2 (f128Mant x).toNat < 112
        · exact h
        · have h1 : 2 ^ 112 ≤ 2 ^ Nat.log2 (f128Mant x).toNat := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ Nat.log2 (f128Mant x).toNat ≤ (f128Mant x).toNat := Nat.log2_self_le hMantNe
          have h3 := (f128Mant x).isLt
          omega
      have hmant_eq : (f128Mant x).toNat * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) - 2 ^ 112 =
          ((f128Mant x).toNat - 2 ^ Nat.log2 (f128Mant x).toNat) * 2 ^ (112 - Nat.log2 (f128Mant x).toNat) := by
        rw [Nat.sub_mul, ← Nat.pow_add, show Nat.log2 (f128Mant x).toNat + (112 - Nat.log2 (f128Mant x).toNat) = 112 by omega]
      have hexp_eq : (-16381 - Int.ofNat (112 - Nat.log2 (f128Mant x).toNat) : Int) =
          (Nat.log2 (f128Mant x).toNat : Int) - 16493 := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hmant_eq, hexp_eq]
  · have hExpNe0 : (f128Exp x).toNat ≠ 0 := fun h => hExp0 (BitVec.eq_of_toNat_eq h)
    have hNotZero : f128IsZero x = false := by
      unfold f128IsZero; simp [beq_false_of_ne hExp0]
    simp only [hNotZero, beq_false_of_ne hExp0, beq_false_of_ne hExpNe0, Bool.false_eq_true, ↓reduceIte]
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      unfold VerifiedLibraries.Musl.Pure.f128SetExp3ffe
      have hval_lt : 0x3ffe * 2 ^ 112 + (f128Mant x).toNat < 2 ^ 127 := by
        have hm := (f128Mant x).isLt
        have : 0x3ffe * 2 ^ 112 + 2 ^ 112 ≤ 2 ^ 127 := by decide
        omega
      have h128_lt : 0x3ffe * 2 ^ 112 + (f128Mant x).toNat < 2 ^ 128 := by
        have : 2 ^ 127 < 2 ^ 128 := by decide
        omega
      have hm_lt : (f128Mant x).toNat < 2 ^ 112 := (f128Mant x).isLt
      have hlt_x : x.toNat < 2 ^ 127 := by
        unfold VerifiedLibraries.Musl.Pure.f128Sign at hSignPure
        simp only [decide_eq_false_iff_not] at hSignPure; omega
      have hsign_bit : x.getLsbD 127 = false := by
        rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt_x]; rfl
      by_cases hi64 : i < 64
      · simp only [BitVec.getLsbD_append, hi64, decide_true, ↓reduceIte, BitVec.getLsbD_extractLsb',
          Nat.zero_add, BitVec.getLsbD_ofNat, hi, Bool.true_and]
        have h1 : (0x3ffe * 2 ^ 112 + (f128Mant x).toNat).testBit i = (f128Mant x).toNat.testBit i := by
          have hsp : 0x3ffe * 2 ^ 112 = 2 ^ (i + 1) * (0x3ffe * 2 ^ (112 - (i + 1))) := by
            have : 2 ^ 112 = 2 ^ (i + 1) * 2 ^ (112 - (i + 1)) := by rw [← Nat.pow_add]; congr 1; omega
            rw [this]; ac_rfl
          rw [hsp, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have h2 : 2 ^ (i + 1) * (0x3ffe * 2 ^ (112 - (i + 1))) = 2 ^ i * (2 * (0x3ffe * 2 ^ (112 - (i + 1)))) := by
            rw [Nat.pow_succ]; ac_rfl
          rw [h2, Nat.mul_add_div (Nat.pow_pos (by omega))]; simp
        rw [h1]
        have hm_bit : (f128Mant x).toNat.testBit i = x.getLsbD i := by
          rw [← BitVec.getLsbD]
          change (x.extractLsb' 0 112).getLsbD i = x.getLsbD i
          simp [show i < 112 by omega]
        exact hm_bit
      · simp only [BitVec.getLsbD_append, hi64, ↓reduceIte,
          BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb',
          show i - 64 < 64 by omega, decide_true, Bool.true_and, BitVec.getLsbD_ofNat, hi]
        by_cases hi112 : i < 112
        · have h1 : (0x3ffe * 2 ^ 112 + (f128Mant x).toNat).testBit i = (f128Mant x).toNat.testBit i := by
            have hsp : 0x3ffe * 2 ^ 112 = 2 ^ (i + 1) * (0x3ffe * 2 ^ (112 - (i + 1))) := by
              have : 2 ^ 112 = 2 ^ (i + 1) * 2 ^ (112 - (i + 1)) := by rw [← Nat.pow_add]; congr 1; omega
              rw [this]; ac_rfl
            rw [hsp, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            have h2 : 2 ^ (i + 1) * (0x3ffe * 2 ^ (112 - (i + 1))) = 2 ^ i * (2 * (0x3ffe * 2 ^ (112 - (i + 1)))) := by
              rw [Nat.pow_succ]; ac_rfl
            rw [h2, Nat.mul_add_div (Nat.pow_pos (by omega))]; simp
          have hm_bit : (f128Mant x).toNat.testBit i = x.getLsbD i := by
            rw [← BitVec.getLsbD]
            change (x.extractLsb' 0 112).getLsbD i = x.getLsbD i
            simp [hi112]
          have hmask1 : Nat.testBit 0x8000ffffffffffff (i - 64) = true :=
            (by decide : ∀ j < 48, Nat.testBit 0x8000ffffffffffff j = true) (i - 64) (by omega)
          have hmask2 : Nat.testBit 0x3ffe000000000000 (i - 64) = false :=
            (by decide : ∀ j < 48, Nat.testBit 0x3ffe000000000000 j = false) (i - 64) (by omega)
          simp only [h1, hm_bit, hmask1, hmask2, Bool.and_true, Bool.or_false, show 64 + (i - 64) = i by omega]
        · by_cases hi127 : i < 127
          · have h1 : (0x3ffe * 2 ^ 112 + (f128Mant x).toNat).testBit i = (0x3ffe : Nat).testBit (i - 112) := by
              rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
              have hpow : 2 ^ i = 2 ^ 112 * 2 ^ (i - 112) := by rw [← Nat.pow_add]; congr 1; omega
              rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm 0x3ffe (2 ^ 112),
                  Nat.mul_add_div (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hm_lt, Nat.add_zero]
            have hmask1 : Nat.testBit 0x8000ffffffffffff (i - 64) = false :=
              (by decide : ∀ j < 63, 48 ≤ j → Nat.testBit 0x8000ffffffffffff j = false) (i - 64) (by omega) (by omega)
            have hmask2 : Nat.testBit 0x3ffe000000000000 (i - 64) = (0x3ffe : Nat).testBit (i - 112) := by
              have h := (by decide : ∀ j < 63, 48 ≤ j →
                  Nat.testBit 0x3ffe000000000000 j = (0x3ffe : Nat).testBit (j - 48)) (i - 64) (by omega) (by omega)
              rwa [show i - 64 - 48 = i - 112 by omega] at h
            rw [h1, hmask1, hmask2, Bool.and_false, Bool.false_or]
          · have hi_eq : i = 127 := by omega
            subst hi_eq
            have h1 : (0x3ffe * 2 ^ 112 + (f128Mant x).toNat).testBit 127 = false :=
              Nat.testBit_lt_two_pow hval_lt
            have hmask1 : Nat.testBit 0x8000ffffffffffff 63 = true := by decide
            have hmask2 : Nat.testBit 0x3ffe000000000000 63 = false := by decide
            rw [h1, show 127 - 64 = 63 by decide, hmask1, hmask2, show 64 + 63 = 127 by decide,
                hsign_bit]
            rfl
    · apply BitVec.eq_of_toInt_eq
      have hlt : (f128Exp x).toNat < 32768 := (f128Exp x).isLt
      rw [BitVec.toInt_ofInt]
      have hsub : BitVec.ofNat 32 (f128Exp x).toNat - 16382#32 =
          BitVec.ofInt 32 (Int.ofNat (f128Exp x).toNat - 16382) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
        have h1 : (f128Exp x).toNat % 2 ^ 32 = (f128Exp x).toNat := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : (16382 : Nat) % 2 ^ 32 = 16382 := by decide
        rw [h2]
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [hsub, BitVec.toInt_ofInt]

/-! ## 4. Special Values (`±0`, `±∞`, `NaN`) & Convenience Lemmas -/

/-- Exact `%.*g` match on `±∞` and `NaN` (`f128Exp y = 0x7fff#15`). -/
theorem fmtFpDecBytes_g_special (y : BitVec 128) (prec : Nat)
    (hExp : f128Exp y = 0x7fff#15) :
    fmtFpDecBytes y 0#32 (BitVec.ofNat 32 prec) 0#32 0x67#32 =
      fmtIeeeAtPrec y.toNat f128Fmt prec := by
  have hs : (((y.toNat >>> (1 + f128Fmt.expBits + f128Fmt.sigBits - 1)) &&& 1) != 0) = f128Sign y :=
    (f128Sign_eq y).symm
  have he : ((y.toNat >>> f128Fmt.sigBits) &&& ((1 <<< f128Fmt.expBits) - 1)) = (f128Exp y).toNat :=
    (f128Exp_toNat y).symm
  have hm : (y.toNat &&& ((1 <<< f128Fmt.sigBits) - 1)) = (f128Mant y).toNat :=
    (f128Mant_toNat y).symm
  rw [fmtIeeeAtPrec_eq_of_unpack y.toNat f128Fmt prec (f128Sign y) (f128Exp y).toNat (f128Mant y).toNat hs he hm]
  unfold fmtFpDecBytes fmtFpSpecialBytes fmtFpPrefixBytes f128IsNaN
  rw [hExp, f128Exp_abs, f128Mant_abs, hExp]
  have h1 : (0x7fff#15 : BitVec 15).toNat = 32767 := by decide
  have h2 : ((1 <<< f128Fmt.expBits) - 1 : Nat) = 32767 := by decide
  rw [h1, h2]
  by_cases hMant : f128Mant y = 0#112
  · have hm0 : (f128Mant y).toNat = 0 := by rw [hMant]; rfl
    simp only [hMant, beq_self_eq_true, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases f128Sign y <;> decide
  · have hmnz : (f128Mant y).toNat ≠ 0 := fun h => hMant (BitVec.eq_of_toNat_eq h)
    have hmb : (f128Mant y != 0#112) = true := by
      have h0 : (f128Mant y == 0#112) = false := beq_false_of_ne hMant
      simp [bne, h0]
    have hmn : ((f128Mant y).toNat != 0) = true := by
      have h0 : ((f128Mant y).toNat == 0) = false := beq_false_of_ne hmnz
      simp [bne, h0]
    simp only [hmb, hmn, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    cases f128Sign y <;> decide

/-- Exact `%.*g` match on `±0.0` (`f128IsZero y = true`) for `1 ≤ prec ≤ 36`. -/
theorem fmtFpDecBytes_g_zero (y : BitVec 128) (prec : Nat)
    (hZero : f128IsZero y = true) (hp : 1 ≤ prec) (hp36 : prec ≤ 36) :
    fmtFpDecBytes y 0#32 (BitVec.ofNat 32 prec) 0#32 0x67#32 =
      fmtIeeeAtPrec y.toNat f128Fmt prec := by
  have hExp : f128Exp y = 0#15 := by
    unfold f128IsZero at hZero
    simp only [Bool.and_eq_true, beq_iff_eq] at hZero
    exact hZero.1
  have hMant : f128Mant y = 0#112 := by
    unfold f128IsZero at hZero
    simp only [Bool.and_eq_true, beq_iff_eq] at hZero
    exact hZero.2
  have hs : (((y.toNat >>> (1 + f128Fmt.expBits + f128Fmt.sigBits - 1)) &&& 1) != 0) = f128Sign y :=
    (f128Sign_eq y).symm
  have he : ((y.toNat >>> f128Fmt.sigBits) &&& ((1 <<< f128Fmt.expBits) - 1)) = 0 := by
    change (y.toNat >>> 112) &&& ((1 <<< 15) - 1) = 0
    rw [← f128Exp_toNat, hExp]; rfl
  have hm : (y.toNat &&& ((1 <<< f128Fmt.sigBits) - 1)) = 0 := by
    change y.toNat &&& ((1 <<< 112) - 1) = 0
    rw [← f128Mant_toNat, hMant]; rfl
  rw [fmtIeeeAtPrec_eq_of_unpack y.toNat f128Fmt prec (f128Sign y) 0 0 hs he hm]
  have hyAbs : f128Abs y = 0#128 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi112 : i < 112
    · have h1 := congrArg (fun bv : BitVec 112 => bv.getLsbD i) (f128Mant_abs y)
      rw [hMant] at h1
      simp only [f128Mant, BitVec.getLsbD_extractLsb', hi112, decide_true, Bool.true_and,
        Nat.zero_add, BitVec.getLsbD_zero] at h1
      simpa using h1
    · by_cases hi127 : i < 127
      · have h1 := congrArg (fun bv : BitVec 15 => bv.getLsbD (i - 112)) (f128Exp_abs y)
        rw [hExp] at h1
        have hlt15 : i - 112 < 15 := by omega
        have hsum : 112 + (i - 112) = i := by omega
        simp only [f128Exp, BitVec.getLsbD_extractLsb', hlt15, decide_true, Bool.true_and,
          hsum, BitVec.getLsbD_zero] at h1
        simpa using h1
      · have hi127_eq : i = 127 := by omega
        subst hi127_eq
        have h1 := f128Sign_abs y
        rw [f128Sign, BitVec.getMsbD, show decide (0 < 128) = true by decide, Bool.true_and,
            show 128 - 1 - 0 = 127 by decide] at h1
        simpa using h1
  have hp_toInt : (BitVec.ofNat 32 prec).toInt = Int.ofNat prec := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : prec < 2 ^ 32),
      show 2 * prec < 2 ^ 32 by omega, ↓reduceIte]
    rfl
  have hp_neg : ¬ ((BitVec.ofNat 32 prec).toInt < 0) := by rw [hp_toInt]; simp only [Int.ofNat_eq_natCast]; omega
  have hp_toNat : (BitVec.ofNat 32 prec).toInt.toNat = prec := by rw [hp_toInt]; simp only [Int.ofNat_eq_natCast]; omega
  have hp_nz : ((BitVec.ofNat 32 prec).toInt ≠ 0) := by rw [hp_toInt]; simp only [Int.ofNat_eq_natCast]; omega
  have hfrexp0 : f128FrexpNonneg 0#128 = (0#128, 0#32) := by decide
  have hadd0 : f128AddSpecFn 0#128 0#128 = 0#128 := by decide
  have hcmp0 : f128CmpLe 0#128 0#128 = 0#32 := by decide
  have hextr0 : fmtFpExtractAux f128SubSpecFn f128MulSpecFn 12 0#128 = [0#32] := by decide
  have hround0 : fmtFpRoundPhase 1728 1728 prec true 0x67#32 [0#32] = (1728, [], 0) := by
    unfold fmtFpRoundPhase
    have he0 : fmtFpCalcE 1728 1728 [0#32] = 0 := by decide
    have hcond : decide (9 * (Int.ofNat (1728 + [0#32].length) - Int.ofNat 1728 - 1) > Int.ofNat prec - 0 - 1) = false :=
      decide_eq_false (by simp only [List.length_singleton, Int.ofNat_eq_natCast]; omega)
    simp only [he0, show (0x67#32 == 0x66#32) = false by decide,
      show (0x67#32 == 0x67#32) = true by decide, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      hcond, Bool.not_false]
    decide
  have hadj0 : fmtFpAdjustG 1728 1728 prec 0#32 0x67#32 [] 0 = (0x66#32, 0) := by
    unfold fmtFpAdjustG
    have h1 : decide (Int.ofNat prec > 0) = true :=
      decide_eq_true (by simp only [Int.ofNat_eq_natCast]; omega)
    have h2 : (prec == 0) = false := by simp; omega
    simp only [h2, Bool.false_eq_true, ↓reduceIte, h1,
      show (0x67#32 ||| 0x20#32 != 0x67#32) = false by decide,
      show (0 : Int) ≥ -4 by decide, decide_true, Bool.and_self,
      show (0#32 &&& flAltForm != 0#32) = false by decide,
      show (0x67#32 - 1#32 : BitVec 32) = 0x66#32 by decide,
      List.length_nil, List.getLastD_nil, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      show ¬ (0 > 0) by decide, decide_false, Bool.false_and,
      show (0x66#32 ||| 0x20#32 == 0x66#32) = true by decide,
      show ¬ (9 * (Int.ofNat (1728 + 0) - Int.ofNat 1728 - 1) + 0 - Int.ofNat 9 ≥ 0) by decide,
      Nat.min_zero]
  have hbody0 : fmtFpBodyF 1728 1728 0 0#32 [] = [0x30#8] := by decide
  unfold fmtFpDecBytes
  simp only [hExp, hyAbs, hfrexp0, hadd0, hcmp0,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    show (0#15 == 0x7fff#15) = false by decide,
    show (0#32 : BitVec 32).toInt = 0 by decide,
    show (0 : Int) ≥ 0 by decide,
    show ¬ ((0 : Int) > 0) by decide,
    hextr0, hp_neg, hp_toNat, decide_false, decide_eq_true hp_nz, Bool.false_or,
    show (0x67#32 ||| 0x20#32) = 0x67#32 by decide]
  rw [hround0]
  dsimp only
  rw [hadj0]
  dsimp only
  simp only [show (0x66#32 ||| 0x20#32) = 0x66#32 by decide,
    beq_self_eq_true, ↓reduceIte, hbody0, fmtFpPrefixBytes, flPadMask,
    show (0#32 &&& flMarkPos) = 0#32 by decide,
    show (0#32 &&& flPadPos) = 0#32 by decide,
    show (0#32 &&& 0x1e000#32) &&& 0xffff3fff#32 = 0#32 by decide,
    show (0#32 == flZeroPad) = false by decide,
    show (0#32 == flLeftAdj) = false by decide,
    show ((1 <<< f128Fmt.expBits) - 1 : Nat) = 32767 by decide,
    show (0 == 32767) = false by decide, Bool.and_self, Bool.false_eq_true]
  cases f128Sign y <;> decide

/-- Exact formatting of `1.0` under `"%#.0f"`: produces `"1."` (`[0x31#8, 0x2e#8]`). -/
theorem fmtFpDecBytes_alt_f0_one :
    fmtFpDecBytes (f64ToF128 0x3ff0000000000000#64) 0#32 0#32 flAltForm 0x66#32 =
      bytesOfAscii "1." := by
  decide +kernel

private theorem natToBaseBytes_go_no_nul (b : Nat) (hb : 2 ≤ b) (hb16 : b ≤ 16) :
    ∀ (fuel cur : Nat) (acc : List (BitVec 8)),
      (0#8 : BitVec 8) ∉ acc → (0#8 : BitVec 8) ∉ natToBaseBytes.go b fuel cur acc := by
  intro fuel
  induction fuel with
  | zero => intro _ acc hacc; simpa [natToBaseBytes.go] using hacc
  | succ fuel' ih =>
    intro cur acc hacc
    unfold natToBaseBytes.go
    have hd_lt : cur % b < 16 := Nat.lt_of_lt_of_le (Nat.mod_lt cur (by omega)) hb16
    have hch_ne : (if cur % b < 10 then BitVec.ofNat 8 (0x30 + cur % b)
        else BitVec.ofNat 8 (0x61 + (cur % b - 10))) ≠ 0#8 := by
      split
      · intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x30 + cur % b < 2 ^ 8)] at this
        omega
      · intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x61 + (cur % b - 10) < 2 ^ 8)] at this
        omega
    have hcons : (0#8 : BitVec 8) ∉ (if cur % b < 10 then BitVec.ofNat 8 (0x30 + cur % b)
        else BitVec.ofNat 8 (0x61 + (cur % b - 10))) :: acc := by
      simp [hacc, Ne.symm hch_ne]
    dsimp only
    split
    · exact hcons
    · exact ih (cur / b) _ hcons

private theorem no_nul_append {a b : List (BitVec 8)}
    (ha : (0#8 : BitVec 8) ∉ a) (hb : (0#8 : BitVec 8) ∉ b) :
    (0#8 : BitVec 8) ∉ a ++ b :=
  fun h => (List.mem_append.mp h).elim ha hb

private theorem no_nul_ite_replicate (c : Bool) (n : Nat) (b : BitVec 8) (hb : b ≠ 0#8) :
    (0#8 : BitVec 8) ∉ (if c = true then List.replicate n b else []) := by
  cases c
  · simp
  · intro h; exact hb (List.mem_replicate.mp h).2.symm

private theorem natToBaseBytes_no_nul (v base padLen : Nat) (hb16 : base ≤ 16) :
    (0#8 : BitVec 8) ∉ natToBaseBytes v base padLen := by
  unfold natToBaseBytes
  have hb_lo : 2 ≤ (if base < 2 then 10 else base) := by split <;> omega
  have hb_hi : (if base < 2 then 10 else base) ≤ 16 := by split <;> omega
  have hraw : (0#8 : BitVec 8) ∉ natToBaseBytes.go (if base < 2 then 10 else base) (Nat.log2 v + 2) v [] :=
    natToBaseBytes_go_no_nul _ hb_lo hb_hi _ _ [] (by simp)
  apply no_nul_append _ hraw
  by_cases hlt : (natToBaseBytes.go (if base < 2 then 10 else base) (Nat.log2 v + 2) v []).length < padLen
  · simp only [hlt, ↓reduceIte]
    intro h; rcases List.mem_replicate.mp h with ⟨_, h0⟩; cases h0
  · simp [hlt]

private theorem fmtU32MinDigits_no_nul (n : Nat) : (0#8 : BitVec 8) ∉ fmtU32MinDigits n := by
  unfold fmtU32MinDigits
  split
  · decide
  · exact natToBaseBytes_no_nul n 10 1 (by decide)

private theorem fmtU32Pad9Digits_no_nul (n : Nat) : (0#8 : BitVec 8) ∉ fmtU32Pad9Digits n :=
  natToBaseBytes_no_nul n 10 9 (by decide)

private theorem fmtFpPrefixBytes_no_nul (y : BitVec 128) (fl : BitVec 32) :
    (0#8 : BitVec 8) ∉ fmtFpPrefixBytes y fl := by
  unfold fmtFpPrefixBytes
  split
  · decide
  · split
    · decide
    · split <;> decide

private theorem fmtFpBodyF_emitFrac_no_nul :
    ∀ (rem : Nat) (ls : List (BitVec 32)),
      (0#8 : BitVec 8) ∉ fmtFpBodyF.emitFrac rem ls := by
  intro rem ls
  induction ls generalizing rem with
  | nil =>
    unfold fmtFpBodyF.emitFrac
    intro h; rcases List.mem_replicate.mp h with ⟨_, h0⟩; cases h0
  | cons l ls ih =>
    unfold fmtFpBodyF.emitFrac
    split
    · simp
    · split
      · intro h; exact fmtU32Pad9Digits_no_nul l.toNat (List.mem_of_mem_take h)
      · intro h
        rcases List.mem_append.mp h with h1 | h2
        · exact fmtU32Pad9Digits_no_nul l.toNat h1
        · exact ih (rem - 9) h2

private theorem fmtFpBodyE_emitRest_no_nul :
    ∀ (rem : Nat) (ls : List (BitVec 32)),
      (0#8 : BitVec 8) ∉ fmtFpBodyE.emitRest rem ls := by
  intro rem ls
  induction ls generalizing rem with
  | nil =>
    unfold fmtFpBodyE.emitRest
    intro h; rcases List.mem_replicate.mp h with ⟨_, h0⟩; cases h0
  | cons l ls ih =>
    unfold fmtFpBodyE.emitRest
    split
    · simp
    · split
      · intro h; exact fmtU32Pad9Digits_no_nul l.toNat (List.mem_of_mem_take h)
      · intro h
        rcases List.mem_append.mp h with h1 | h2
        · exact fmtU32Pad9Digits_no_nul l.toNat h1
        · exact ih (rem - 9) h2

private theorem fmtFpBodyF_no_nul (rIdx aIdx p : Nat) (fl : BitVec 32) (limbs : List (BitVec 32)) :
    (0#8 : BitVec 8) ∉ fmtFpBodyF rIdx aIdx p fl limbs := by
  unfold fmtFpBodyF
  have hint : ∀ (n : Nat) (f : Nat → List (BitVec 8)),
      (∀ off, (0#8 : BitVec 8) ∉ f off) → (0#8 : BitVec 8) ∉ (List.range n).flatMap f := by
    intro n f hf h
    rcases List.mem_flatMap.mp h with ⟨off, _, hmem⟩
    exact hf off hmem
  have hint0 : (0#8 : BitVec 8) ∉
      (List.range (rIdx + 1 - min aIdx rIdx)).flatMap (fun off =>
        let idx := min aIdx rIdx + off
        let v := if idx ≥ aIdx && idx < aIdx + limbs.length then (limbs.getD (idx - aIdx) 0#32).toNat else 0
        if off == 0 then fmtU32MinDigits v else fmtU32Pad9Digits v) := by
    apply hint
    intro off
    dsimp only
    split
    · exact fmtU32MinDigits_no_nul _
    · exact fmtU32Pad9Digits_no_nul _
  dsimp only
  split
  · exact hint0
  · intro h
    rcases List.mem_append.mp h with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact hint0 h1a
      · simp at h1b
    · exact fmtFpBodyF_emitFrac_no_nul _ _ h2

private theorem fmtFpBodyE_no_nul (p : Nat) (fl t' : BitVec 32) (e : Int) (limbs : List (BitVec 32))
    (ht' : t'.truncate 8 ≠ 0#8) :
    (0#8 : BitVec 8) ∉ fmtFpBodyE p fl t' e limbs := by
  unfold fmtFpBodyE fmtFpExpStr
  dsimp only
  have hfirst : (0#8 : BitVec 8) ∉ fmtU32MinDigits ((if limbs.isEmpty then [0#32] else limbs).headD 0#32).toNat :=
    fmtU32MinDigits_no_nul _
  have hlead : (fmtU32MinDigits ((if limbs.isEmpty then [0#32] else limbs).headD 0#32).toNat).headD 0x30#8 ≠ 0#8 := by
    cases h : fmtU32MinDigits ((if limbs.isEmpty then [0#32] else limbs).headD 0#32).toNat with
    | nil => decide
    | cons b _ =>
      intro h0
      simp only [List.headD_cons] at h0
      rw [h, h0] at hfirst
      exact hfirst (by simp)
  have hrest : (0#8 : BitVec 8) ∉ (fmtU32MinDigits ((if limbs.isEmpty then [0#32] else limbs).headD 0#32).toNat).drop 1 :=
    fun h => hfirst (List.mem_of_mem_drop h)
  have hdot : (0#8 : BitVec 8) ∉
      (if (p == 0 && (fl &&& flAltForm == 0#32)) = true then []
       else [0x2e#8] ++
         if p ≤ ((fmtU32MinDigits ((if limbs.isEmpty then [0#32] else limbs).headD 0#32).toNat).drop 1).length
         then ((fmtU32MinDigits ((if limbs.isEmpty then [0#32] else limbs).headD 0#32).toNat).drop 1).take p
         else (fmtU32MinDigits ((if limbs.isEmpty then [0#32] else limbs).headD 0#32).toNat).drop 1 ++
           fmtFpBodyE.emitRest (p - ((fmtU32MinDigits ((if limbs.isEmpty then [0#32] else limbs).headD 0#32).toNat).drop 1).length)
             ((if limbs.isEmpty then [0#32] else limbs).drop 1)) := by
    by_cases hskip : (p == 0 && (fl &&& flAltForm == 0#32)) = true
    · simp [hskip]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      apply no_nul_append (by decide)
      by_cases hle : p ≤ ((fmtU32MinDigits ((if limbs.isEmpty then [0#32] else limbs).headD 0#32).toNat).drop 1).length
      · simp only [hle, ↓reduceIte]
        exact fun h => hrest (List.mem_of_mem_take h)
      · simp only [hle, ↓reduceIte]
        exact no_nul_append hrest (fmtFpBodyE_emitRest_no_nul _ _)
  have hexp : (0#8 : BitVec 8) ∉
      [t'.truncate 8, if e < 0 then 0x2d#8 else 0x2b#8] ++ natToBaseBytes (if e < 0 then (-e).toNat else e.toNat) 10 2 := by
    intro h
    rcases List.mem_append.mp h with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h1a | h1b
      · exact ht' h1a.symm
      · split at h1b <;> cases h1b
    · exact natToBaseBytes_no_nul _ 10 2 (by decide) h2
  intro h
  rcases List.mem_append.mp h with h1 | h2
  · rcases List.mem_append.mp h1 with h1a | h1b
    · simp only [List.mem_singleton] at h1a; exact hlead h1a.symm
    · exact hdot h1b
  · exact hexp h2

private theorem fmtFpAdjustG_fst (rIdx aIdx p0 : Nat) (fl t : BitVec 32)
    (limbs : List (BitVec 32)) (e : Int) :
    let t' := (fmtFpAdjustG rIdx aIdx p0 fl t limbs e).1
    t' = t ∨ t' = t - 1#32 ∨ t' = t - 2#32 := by
  unfold fmtFpAdjustG
  by_cases h1 : ((t ||| 0x20#32) != 0x67#32) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (decide (Int.ofNat (if p0 == 0 then 1 else p0) > e) && decide (e ≥ -4)) = true
    · simp only [h2, ↓reduceIte]
      by_cases h3 : ((fl &&& flAltForm) != 0#32) = true <;> simp [h3]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : ((fl &&& flAltForm) != 0#32) = true <;> simp [h3]

private theorem fmtFpDecBytes_body_no_nul (rIdx aIdx p : Nat) (fl t' : BitVec 32) (e : Int)
    (limbs : List (BitVec 32)) (ht' : t'.truncate 8 ≠ 0#8) :
    (0#8 : BitVec 8) ∉
      (if (t' ||| 0x20#32) == 0x66#32 then fmtFpBodyF rIdx aIdx p fl limbs
       else fmtFpBodyE p fl t' e limbs) := by
  by_cases hf : ((t' ||| 0x20#32) == 0x66#32) = true
  · simp only [hf, ↓reduceIte]; exact fmtFpBodyF_no_nul _ _ _ _ _
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact fmtFpBodyE_no_nul _ _ _ _ _ ht'

/-- `fmtFpDecBytes` never emits a NUL (`0x00`) byte on any decimal float conversion specifier
    (`e`/`E`/`f`/`F`/`g`/`G`). -/
theorem fmtFpDecBytes_no_nul (y : BitVec 128) (w p fl t : BitVec 32)
    (ht : isDecFloatConv t = true) :
    (0#8 : BitVec 8) ∉ fmtFpDecBytes y w p fl t := by
  have ht_trunc_ne : ∀ t' : BitVec 32, (t' = t ∨ t' = t - 1#32 ∨ t' = t - 2#32) →
      t'.truncate 8 ≠ 0#8 := by
    intro t' hcases
    unfold isDecFloatConv at ht
    simp only [Bool.or_eq_true, beq_iff_eq] at ht
    have hbit6 : (t.truncate 8).getLsbD 6 = true := by
      have hlo : ((t ||| 0x20#32).truncate 8).getLsbD 6 = true := by
        rcases ht with (h | h) | h <;> rw [h] <;> decide
      simpa [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_or] using hlo
    have hge64 : 64 ≤ (t.truncate 8).toNat := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow] at hbit6
      by_cases hge : 64 ≤ (t.truncate 8).toNat
      · exact hge
      · have hq : (t.truncate 8).toNat / 2 ^ 6 = 0 := Nat.div_eq_of_lt (by omega)
        rw [hq] at hbit6; simp at hbit6
    have hlt256 : (t.truncate 8).toNat < 256 := (t.truncate 8).isLt
    rcases hcases with rfl | rfl | rfl
    · intro h0; rw [h0] at hge64; simp at hge64
    · intro h0
      have h1 : ((t - 1#32).truncate 8).toNat = ((t.truncate 8) - 1#8).toNat := by
        simp [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub]
        omega
      have h2 := congrArg BitVec.toNat h0
      rw [h1, BitVec.toNat_sub] at h2
      simp only [BitVec.toNat_ofNat] at h2
      omega
    · intro h0
      have h1 : ((t - 2#32).truncate 8).toNat = ((t.truncate 8) - 2#8).toNat := by
        simp [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub]
        omega
      have h2 := congrArg BitVec.toNat h0
      rw [h1, BitVec.toNat_sub] at h2
      simp only [BitVec.toNat_ofNat] at h2
      omega
  unfold fmtFpDecBytes
  by_cases hsp : (f128Exp y == 0x7fff#15) = true
  · simp only [hsp, ↓reduceIte]
    unfold fmtFpSpecialBytes
    apply no_nul_append
    · apply no_nul_append
      · apply no_nul_append
        · exact no_nul_ite_replicate _ _ 0x20#8 (by decide)
        · exact fmtFpPrefixBytes_no_nul y fl
      · by_cases hn : f128IsNaN (f128Abs y) = true <;>
          by_cases hu : ((t &&& 0x20#32) != 0#32) = true <;>
          simp [hn, hu] <;> decide
    · exact no_nul_ite_replicate _ _ 0x20#8 (by decide)
  · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
    apply no_nul_append
    · apply no_nul_append
      · apply no_nul_append
        · apply no_nul_append
          · exact no_nul_ite_replicate _ _ 0x20#8 (by decide)
          · exact fmtFpPrefixBytes_no_nul y fl
        · exact no_nul_ite_replicate _ _ 0x30#8 (by decide)
      · exact fmtFpDecBytes_body_no_nul _ _ _ _ _ _ _ (ht_trunc_ne _ (fmtFpAdjustG_fst _ _ _ _ _ _ _))
    · exact no_nul_ite_replicate _ _ 0x20#8 (by decide)

end

end VerifiedLibraries.Musl.Pure.FmtFp
