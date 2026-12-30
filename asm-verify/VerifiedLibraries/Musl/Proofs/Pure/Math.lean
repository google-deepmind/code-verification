/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure

/-!
# Pure IEEE-754 `binary64` & `libm` Models (`VerifiedLibraries.Musl.Proofs.Pure.Math`)

ISA-free, kernel-reducible pure mathematical models for IEEE-754 `binary64` (`BitVec 64`)
classification, format-generic RNE arithmetic (matching `AsmCore.FpFormat` and AArch64 default
`FPCR = 0` semantics), and musl / `compiler_rt` `<math.h>` functions (`fabs`, `__math_invalid`,
`__math_xflow`, `__math_oflow`, `__math_uflow`, `scalbn`, `ldexp`, `fmod`, `pow`).

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

public section

/-! ## 1. IEEE-754 `binary64` Constants & Bit Operations -/

/-- Default quiet `NaN` (`0x7ff8_0000_0000_0000#64`). -/
@[expose] def f64DefaultNaN : BitVec 64 := 0x7ff8_0000_0000_0000#64

/-- Positive zero (`+0.0`). -/
@[expose] def f64PosZero : BitVec 64 := 0x0000_0000_0000_0000#64

/-- Negative zero (`-0.0`). -/
@[expose] def f64NegZero : BitVec 64 := 0x8000_0000_0000_0000#64

/-- Positive infinity (`+∞`). -/
@[expose] def f64PosInf : BitVec 64 := 0x7ff0_0000_0000_0000#64

/-- Negative infinity (`-∞`). -/
@[expose] def f64NegInf : BitVec 64 := 0xfff0_0000_0000_0000#64

/-- Positive one (`+1.0`). -/
@[expose] def f64One : BitVec 64 := 0x3ff0_0000_0000_0000#64

/-- Negative one (`-1.0`). -/
@[expose] def f64NegOne : BitVec 64 := 0xbff0_0000_0000_0000#64

/-- Sign bit of `x` (`true` iff bit 63 is set). -/
@[expose] def f64Sign (x : BitVec 64) : Bool := x.getLsbD 63

/-- Clear sign bit (`|x|`). -/
@[expose] def f64Abs (x : BitVec 64) : BitVec 64 := x &&& 0x7fff_ffff_ffff_ffff#64

/-- Toggle sign bit (`-x`). -/
@[expose] def f64Neg (x : BitVec 64) : BitVec 64 := x ^^^ 0x8000_0000_0000_0000#64

/-- Pack `(sign, biasedExp, frac)` into IEEE-754 `binary64`. -/
@[expose] def f64Pack (sign : Bool) (biasedExp frac : Nat) : BitVec 64 :=
  BitVec.ofNat 64
    ((if sign then (1 <<< 63) else 0) ||| ((biasedExp % 2048) <<< 52) ||| (frac % (1 <<< 52)))

/-- Signed zero (`-0.0` if `sign = true`, `+0.0` otherwise). -/
@[expose] def f64PackZero (sign : Bool) : BitVec 64 :=
  if sign then f64NegZero else f64PosZero

/-- Signed infinity (`-∞` if `sign = true`, `+∞` otherwise). -/
@[expose] def f64PackInf (sign : Bool) : BitVec 64 :=
  if sign then f64NegInf else f64PosInf

/-- True iff `x` is any `binary64` NaN (`|x| > +∞`). -/
@[expose] def f64IsNaN (x : BitVec 64) : Bool := f64Abs x > f64PosInf

/-- True iff `x` is `+0.0` or `-0.0`. -/
@[expose] def f64IsZero (x : BitVec 64) : Bool := f64Abs x == 0#64

/-- True iff `x` is `+∞` or `-∞`. -/
@[expose] def f64IsInf (x : BitVec 64) : Bool := f64Abs x == f64PosInf

/-- Ordered IEEE-754 `binary64` equality (`NaN ≠ anything`, `+0.0 = -0.0`). -/
@[expose] def f64CmpEq (x y : BitVec 64) : Bool :=
  if f64IsNaN x || f64IsNaN y then false
  else if f64IsZero x && f64IsZero y then true
  else x == y

/-- Ordered IEEE-754 `binary64` strict less-than (`false` if either operand is `NaN`). -/
@[expose] def f64CmpLt (x y : BitVec 64) : Bool :=
  if f64IsNaN x || f64IsNaN y then false
  else if f64IsZero x && f64IsZero y then false
  else
    let sx := f64Sign x
    let sy := f64Sign y
    if sx != sy then sx
    else if !sx then x.toNat < y.toNat
    else x.toNat > y.toNat

/-- Ordered IEEE-754 `binary64` less-than-or-equal (`false` if either operand is `NaN`). -/
@[expose] def f64CmpLe (x y : BitVec 64) : Bool :=
  f64CmpLt x y || f64CmpEq x y

/-- Unpacked IEEE-754 `binary64` operand classification (`FZ = 0`). -/
inductive F64Class where
  | nan (signaling : Bool)
  | inf (sign : Bool)
  | zero (sign : Bool)
  | finite (sign : Bool) (sig : Nat) (exp2 : Int)
  deriving DecidableEq, BEq, Repr

/-- Unpack IEEE-754 `binary64` into `(sign, sig, exp2)` representing `(-1)^sign * sig * 2^exp2`. -/
@[expose] def f64Unpack (x : BitVec 64) : F64Class :=
  let raw := x.toNat
  let sign := raw >>> 63 == 1
  let exp := (raw >>> 52) % 2048
  let frac := raw % (1 <<< 52)
  if exp == 2047 then
    if frac == 0 then .inf sign
    else .nan (frac < (1 <<< 51))
  else if exp == 0 then
    if frac == 0 then .zero sign
    else .finite sign frac (-1074)
  else
    .finite sign ((1 <<< 52) + frac) ((exp : Int) - 1075)

/-- Bit length of a natural number (`0` for `0`, `Nat.log2 n + 1` for `n > 0`). -/
@[expose] def natBitLen (n : Nat) : Nat :=
  if n == 0 then 0 else Nat.log2 n + 1

/-- IEEE-754 round-to-nearest-even of `(-1)^sign * num * 2^exp2` to `binary64`.
    If `sticky = true`, the exact magnitude strictly exceeds `num * 2^exp2` by `< 2^exp2`. -/
@[expose] def f64RoundRN (sign : Bool) (num : Nat) (exp2 : Int) (sticky : Bool := false) :
    BitVec 64 :=
  if num == 0 then f64PackZero sign
  else
    let bl := natBitLen num
    let topExp : Int := exp2 + (bl : Int) - 1
    if topExp > 1023 then f64PackInf sign
    else if topExp < -1075 then f64PackZero sign
    else
      let targetShift : Int :=
        if topExp ≥ -1022 then (bl : Int) - 53
        else -1074 - exp2
      if targetShift ≤ 0 then
        let shiftUp := (-targetShift).toNat
        let sig := num <<< shiftUp
        if topExp ≥ -1022 then
          let biased := (topExp + 1023).toNat
          f64Pack sign biased (sig - (1 <<< 52))
        else
          f64Pack sign 0 sig
      else
        let sh := targetShift.toNat
        let q := num >>> sh
        let mask := (1 <<< sh) - 1
        let rem := num &&& mask
        let half := 1 <<< (sh - 1)
        let roundUp :=
          rem > half ||
          (rem == half && (sticky || (q % 2 == 1)))
        let q' := if roundUp then q + 1 else q
        if topExp ≥ -1022 then
          if q' ≥ (1 <<< 53) then
            let biased := (topExp + 1024).toNat
            if biased ≥ 2047 then f64PackInf sign
            else f64Pack sign biased ((q' >>> 1) - (1 <<< 52))
          else
            let biased := (topExp + 1023).toNat
            f64Pack sign biased (q' - (1 <<< 52))
        else
          if q' ≥ (1 <<< 52) then
            f64Pack sign 1 (q' - (1 <<< 52))
          else
            f64Pack sign 0 q'

/-- Exact integer floor of a finite IEEE-754 `binary64` as a Lean `Int`. -/
@[expose] def f64FloorInt? (x : BitVec 64) : Option Int :=
  match f64Unpack x with
  | .nan _ | .inf _ => none
  | .zero _ => some 0
  | .finite sign m e =>
    if e ≥ 0 then
      let mag : Int := Int.ofNat (m <<< e.toNat)
      some (if sign then -mag else mag)
    else
      let sh := (-e).toNat
      let q := m >>> sh
      let rem := m &&& ((1 <<< sh) - 1)
      if !sign then some (Int.ofNat q)
      else if rem == 0 then some (-Int.ofNat q)
      else some (-Int.ofNat (q + 1))

/-- Exact integer ceiling of a finite IEEE-754 `binary64` as a Lean `Int`. -/
@[expose] def f64CeilInt? (x : BitVec 64) : Option Int :=
  match f64FloorInt? (f64Neg x) with
  | none => none
  | some k => some (-k)

/-- Whether `y` is any finite integer (`floor(y) = ceil(y)`). -/
@[expose] def f64IsInt (y : BitVec 64) : Bool :=
  match f64FloorInt? y, f64CeilInt? y with
  | some fl, some cl => fl == cl
  | _, _ => false

/-- Whether `y` is an odd finite integer (IEEE-754-2008 §9.2.1 `pow` sign rules). -/
@[expose] def f64IsOddInt (y : BitVec 64) : Bool :=
  match f64FloorInt? y, f64CeilInt? y with
  | some fl, some cl => fl == cl && fl % 2 != 0
  | _, _ => false

/-! ## 2. Format-Generic Pure IEEE-754 RNE Arithmetic

Bit-exact pure mirror of AArch64 `FPCR = 0` (`.RNE`) floating-point arithmetic over
`AsmCore.FpFormat`, shared by `binary64` (`fpFormat64`) and `binary128` (`fpFormat128`) without
importing ISA state modules.
-/

/-- Canonical default quiet NaN raw bit pattern for `fmt`. -/
@[expose] def fpDefaultNaN (fmt : AsmCore.FpFormat) : Nat :=
  fmt.canonicalQNaN false

/-- Format-generic negation (flips the sign bit). -/
@[expose] def fpNegPure (fmt : AsmCore.FpFormat) (x : BitVec fmt.width) : BitVec fmt.width :=
  x ^^^ BitVec.ofNat fmt.width (1 <<< (fmt.expBits + fmt.fracBits))

/-- ARMv8-A `FPProcessNaNs` (`DN = 0`) value propagation for two operands. -/
@[expose] def fpProcessNaNs2 (fmt : AsmCore.FpFormat) (a b : BitVec fmt.width) :
    Option (BitVec fmt.width) :=
  let quietBit := BitVec.ofNat fmt.width (1 <<< (fmt.fracBits - 1))
  match fmt.unpackFp a, fmt.unpackFp b with
  | .nan true, _ => some (a ||| quietBit)
  | _, .nan true => some (b ||| quietBit)
  | .nan false, _ => some a
  | _, .nan false => some b
  | _, _ => none

/-- Shift `sig` right by `rshift ≥ 1` bits, returning `(quot, roundBit, stickyBit)`. -/
@[expose] def fpRshiftWithRoundSticky (maxShift sig rshift : Nat) (stickyIn : Bool) :
    Nat × Bool × Bool :=
  if rshift > maxShift then
    (0, false, (sig != 0) || stickyIn)
  else
    let q := sig >>> rshift
    let rBit := ((sig >>> (rshift - 1)) &&& 1) != 0
    let sMask := (1 <<< (rshift - 1)) - 1
    let sBit := ((sig &&& sMask) != 0) || stickyIn
    (q, rBit, sBit)

/-- Round an exact dyadic `(-1)^sign * (sig + stickyIn) * 2^exp2` to `fmt` under round-to-nearest,
    ties to even (`.RNE`), returning the packed raw `Nat` bit pattern. -/
@[expose] def fpRoundDyadicRN (fmt : AsmCore.FpFormat) (sign : Bool) (sig : Nat) (exp2 : Int)
    (stickyIn : Bool) : Nat :=
  if sig == 0 && !stickyIn then
    fmt.packZero sign
  else
    let bits : Nat := if sig == 0 then 0 else Nat.log2 sig + 1
    let targetBits : Nat := fmt.fracBits + 1
    let exp2Norm : Int := exp2 + Int.ofNat bits - Int.ofNat targetBits
    let isTiny : Bool := exp2Norm < fmt.minExp2
    let ulpExp2 : Int := if isTiny then fmt.minExp2 else exp2Norm
    let shift : Int := exp2 - ulpExp2
    let (quot, roundBit, stickyBit) : Nat × Bool × Bool :=
      if shift ≥ 0 then
        (sig <<< shift.toNat, false, stickyIn)
      else
        fpRshiftWithRoundSticky (bits + 1) sig (-shift).toNat stickyIn
    let inc := roundBit && (stickyBit || ((quot &&& 1) != 0))
    let qRounded := if inc then quot + 1 else quot
    let (qFinal, ulpExp2Final) : Nat × Int :=
      if qRounded ≥ (1 <<< (fmt.fracBits + 1)) then
        (qRounded >>> 1, ulpExp2 + 1)
      else
        (qRounded, ulpExp2)
    if ulpExp2Final > fmt.maxExp2 then
      fmt.packInf sign
    else if qFinal < (1 <<< fmt.fracBits) then
      fmt.packNat sign 0 qFinal
    else
      let biasedExp := (ulpExp2Final - fmt.minExp2 + 1).toNat
      let frac := qFinal - (1 <<< fmt.fracBits)
      fmt.packNat sign biasedExp frac

/-- Add two finite non-zero dyadic numbers and round to `fmt` under `.RNE`. -/
@[expose] def fpAddFiniteDyadicRN (fmt : AsmCore.FpFormat)
    (signA : Bool) (sigA : Nat) (expA : Int)
    (signB : Bool) (sigB : Nat) (expB : Int) : Nat :=
  let (s1, m1, e1, s2, m2, e2) :=
    if expA ≥ expB then (signA, sigA, expA, signB, sigB, expB)
    else (signB, sigB, expB, signA, sigA, expA)
  let diff : Nat := (e1 - e2).toNat
  let maxShift : Nat := 2 * fmt.fracBits + 6
  let (m1Aligned, m2Aligned, expAligned, sticky) : Nat × Nat × Int × Bool :=
    if diff ≤ maxShift then
      (m1 <<< diff, m2, e2, false)
    else
      let rshift := diff - maxShift
      let m2Shifted := if rshift > 256 then 0 else m2 >>> rshift
      let st := if rshift > 256 then (m2 != 0) else (m2 &&& ((1 <<< rshift) - 1)) != 0
      (m1 <<< maxShift, m2Shifted, e1 - Int.ofNat maxShift, st)
  if s1 == s2 then
    fpRoundDyadicRN fmt s1 (m1Aligned + m2Aligned) expAligned sticky
  else if !sticky then
    if m1Aligned == m2Aligned then
      fmt.packZero false
    else if m1Aligned > m2Aligned then
      fpRoundDyadicRN fmt s1 (m1Aligned - m2Aligned) expAligned false
    else
      fpRoundDyadicRN fmt s2 (m2Aligned - m1Aligned) expAligned false
  else
    fpRoundDyadicRN fmt s1 (m1Aligned - m2Aligned - 1) expAligned true

/-- Format-generic IEEE-754 addition (`.RNE`). -/
@[expose] def fpAddRN (fmt : AsmCore.FpFormat) (a b : BitVec fmt.width) : BitVec fmt.width :=
  match fpProcessNaNs2 fmt a b with
  | some res => res
  | none =>
    match fmt.unpackFp a, fmt.unpackFp b with
    | .inf sA, .inf sB =>
      if sA == sB then a else BitVec.ofNat fmt.width (fpDefaultNaN fmt)
    | .inf _, _ => a
    | _, .inf _ => b
    | .zero sA, .zero sB =>
      BitVec.ofNat fmt.width (fmt.packZero (sA && sB))
    | _, .zero _ => a
    | .zero _, _ => b
    | .finite sA sigA expA, .finite sB sigB expB =>
      BitVec.ofNat fmt.width (fpAddFiniteDyadicRN fmt sA sigA expA sB sigB expB)
    | _, _ => 0#(fmt.width)

/-- Format-generic IEEE-754 subtraction (`.RNE`). -/
@[expose] def fpSubRN (fmt : AsmCore.FpFormat) (a b : BitVec fmt.width) : BitVec fmt.width :=
  match fpProcessNaNs2 fmt a b with
  | some res => res
  | none => fpAddRN fmt a (fpNegPure fmt b)

/-- Format-generic IEEE-754 multiplication (`.RNE`). -/
@[expose] def fpMulRN (fmt : AsmCore.FpFormat) (a b : BitVec fmt.width) : BitVec fmt.width :=
  match fpProcessNaNs2 fmt a b with
  | some res => res
  | none =>
    let signOut := a.msb != b.msb
    match fmt.unpackFp a, fmt.unpackFp b with
    | .inf _, .zero _ | .zero _, .inf _ =>
      BitVec.ofNat fmt.width (fpDefaultNaN fmt)
    | .inf _, _ | _, .inf _ =>
      BitVec.ofNat fmt.width (fmt.packInf signOut)
    | .zero _, _ | _, .zero _ =>
      BitVec.ofNat fmt.width (fmt.packZero signOut)
    | .finite _ sigA expA, .finite _ sigB expB =>
      BitVec.ofNat fmt.width (fpRoundDyadicRN fmt signOut (sigA * sigB) (expA + expB) false)
    | _, _ => 0#(fmt.width)

/-- Format-generic IEEE-754 division (`.RNE`). -/
@[expose] def fpDivRN (fmt : AsmCore.FpFormat) (a b : BitVec fmt.width) : BitVec fmt.width :=
  match fpProcessNaNs2 fmt a b with
  | some res => res
  | none =>
    let signOut := a.msb != b.msb
    match fmt.unpackFp a, fmt.unpackFp b with
    | .inf _, .inf _ | .zero _, .zero _ =>
      BitVec.ofNat fmt.width (fpDefaultNaN fmt)
    | .inf _, _ | _, .zero _ =>
      BitVec.ofNat fmt.width (fmt.packInf signOut)
    | .zero _, _ | _, .inf _ =>
      BitVec.ofNat fmt.width (fmt.packZero signOut)
    | .finite _ sigA expA, .finite _ sigB expB =>
      let shift : Nat := 2 * fmt.fracBits + 4
      let num : Nat := sigA <<< shift
      BitVec.ofNat fmt.width
        (fpRoundDyadicRN fmt signOut (num / sigB) (expA - expB - Int.ofNat shift) (num % sigB != 0))
    | _, _ => 0#(fmt.width)

/-- Pure `binary64` addition matching `Arm64.fpAdd64` bit-for-bit. -/
@[expose] def f64AddArm (a b : BitVec 64) : BitVec 64 := fpAddRN AsmCore.fpFormat64 a b

/-- Pure `binary64` subtraction matching `Arm64.fpSub64` bit-for-bit. -/
@[expose] def f64SubArm (a b : BitVec 64) : BitVec 64 := fpSubRN AsmCore.fpFormat64 a b

/-- Pure `binary64` multiplication matching `Arm64.fpMul64` bit-for-bit. -/
@[expose] def f64MulArm (a b : BitVec 64) : BitVec 64 := fpMulRN AsmCore.fpFormat64 a b

/-- Pure `binary64` division matching `Arm64.fpDiv64` bit-for-bit. -/
@[expose] def f64DivArm (a b : BitVec 64) : BitVec 64 := fpDivRN AsmCore.fpFormat64 a b

/-! ## 3. Musl & `compiler_rt` `<math.h>` Pure Models -/

/-- IEEE-754 `binary64` result agreement: bit-exact on all non-NaN results, and any NaN accepted
    when `expected` is NaN. -/
@[expose] def F64ResultEq (expected actual : BitVec 64) : Prop :=
  if f64IsNaN expected then f64IsNaN actual = true else actual = expected

/-- Exact IEEE-754 `fmod(x, y)` (remainder of `x / y` truncated toward zero, sign of `x`),
    propagating NaN payloads per ARM64 `DN = 0` (`(x * y) / (x * y)`). -/
@[expose] def f64Fmod (x y : BitVec 64) : BitVec 64 :=
  match f64Unpack x, f64Unpack y with
  | .nan true, _ => x ||| 0x0008_0000_0000_0000#64
  | _, .nan true => y ||| 0x0008_0000_0000_0000#64
  | .nan false, _ => x
  | _, .nan false => y
  | .inf _, _ | _, .zero _ => f64DefaultNaN
  | .zero sx, _ => f64PackZero sx
  | .finite _ _ _, .inf _ => x
  | .finite sx mx ex, .finite _ my ey =>
    let emin := min ex ey
    let ax := mx <<< (ex - emin).toNat
    let ay := my <<< (ey - emin).toNat
    let r := ax % ay
    if r == 0 then f64PackZero sx
    else f64RoundRN sx r emin

/-- Relational IEEE-754 `fmod(x, y)` specification: any NaN payload on NaN/Inf/0-divisor inputs,
    and bit-exact equality with `f64Fmod x y` on all non-NaN results. -/
@[expose] def F64FmodRel (x y r : BitVec 64) : Prop :=
  F64ResultEq (f64Fmod x y) r

/-- Biased `binary64` power of two `2^(biasedExp - 1023)` as raw IEEE-754 bits. -/
@[expose] def pow2F64Bits (biasedExp : BitVec 32) : BitVec 64 :=
  BitVec.zeroExtend 64 biasedExp <<< 52

/-- Parameterized pure model of musl `scalbn(double x, int n)` over `mulFn`. -/
@[expose] def scalbnF64ModelOf (mulFn : BitVec 64 → BitVec 64 → BitVec 64)
    (x : BitVec 64) (n : BitVec 32) : BitVec 64 :=
  if 1023 < n.toInt then
    let x1 := mulFn x 0x7fe0000000000000#64
    if n.toInt ≤ 2046 then
      mulFn x1 (pow2F64Bits n)
    else
      let x2 := mulFn x1 0x7fe0000000000000#64
      let n2 := if n.toInt - 2046 ≤ 1023 then n - 2046#32 else 1023#32
      mulFn x2 (pow2F64Bits (n2 + 1023#32))
  else if -1022 ≤ n.toInt then
    mulFn x (pow2F64Bits (n + 1023#32))
  else
    let x1 := mulFn x 0x0360000000000000#64
    if -1022 ≤ n.toInt + 969 then
      mulFn x1 (pow2F64Bits (n + 1992#32))
    else
      let x2 := mulFn x1 0x0360000000000000#64
      let n2 := if -1022 ≤ n.toInt + 1938 then n + 1938#32 else BitVec.ofInt 32 (-1022)
      mulFn x2 (pow2F64Bits (n2 + 1023#32))

/-- Pure model of musl `scalbn(double x, int n)` using `f64MulArm`. -/
@[expose] def scalbnF64Model (x : BitVec 64) (n : BitVec 32) : BitVec 64 :=
  scalbnF64ModelOf f64MulArm x n

/-- Exact IEEE-754 `ldexp(x, exp)` returning `x * 2^exp` (`roundTiesToEven`),
    quietening signaling NaNs and preserving quiet NaN payloads per ARM64 `DN = 0`. -/
@[expose] def f64Ldexp (x : BitVec 64) (exp : Int) : BitVec 64 :=
  match f64Unpack x with
  | .nan true => x ||| 0x0008_0000_0000_0000#64
  | .nan false => x
  | .inf s => f64PackInf s
  | .zero s => f64PackZero s
  | .finite sign m e => f64RoundRN sign m (e + exp)

/-- Parameterized model of musl `__math_invalid(double x)`: `(x - x) / (x - x)`. -/
@[expose] def mathInvalidModelOf (subFn divFn : BitVec 64 → BitVec 64 → BitVec 64)
    (x : BitVec 64) : BitVec 64 :=
  divFn (subFn x x) (subFn x x)

/-- Pure model of musl `__math_invalid(double x)`: `fsub d0, d0, d0; fdiv d0, d0, d0`. -/
@[expose] def mathInvalidModel (x : BitVec 64) : BitVec 64 :=
  mathInvalidModelOf f64SubArm f64DivArm x

/-- Parameterized model of musl `__math_xflow(uint32_t sign, double y)`:
    `(sign == 0 ? y : -y) * y`. -/
@[expose] def mathXflowModelOf (mulFn : BitVec 64 → BitVec 64 → BitVec 64)
    (sign : BitVec 32) (y : BitVec 64) : BitVec 64 :=
  let y1 := if sign == 0#32 then y else f64Neg y
  mulFn y1 y

/-- Pure model of musl `__math_xflow(uint32_t sign, double y)`. -/
@[expose] def mathXflowModel (sign : BitVec 32) (y : BitVec 64) : BitVec 64 :=
  mathXflowModelOf f64MulArm sign y

/-- Pure model of musl `__math_oflow(uint32_t sign)`: `__math_xflow(sign, 0x1p769)`. -/
@[expose] def mathOflowModel (sign : BitVec 32) : BitVec 64 :=
  mathXflowModel sign 0x7000_0000_0000_0000#64

/-- Pure model of musl `__math_uflow(uint32_t sign)`: `__math_xflow(sign, 0x1p-767)`. -/
@[expose] def mathUflowModel (sign : BitVec 32) : BitVec 64 :=
  mathXflowModel sign 0x1000_0000_0000_0000#64

/-- Exact repeated multiplication `x ^ n` in `binary64` for small natural `n`. -/
@[expose] def f64PowNat (x : BitVec 64) : Nat → BitVec 64
  | 0 => f64One
  | n + 1 => f64MulArm x (f64PowNat x n)

/-- Relational IEEE-754-2008 §9.2.1 `binary64` power relation `F64PowRel x y r`:
    bit-exact on all IEEE-754 special cases (`y = ±0`, `x = 1`, `NaN`, `x = -1 ∧ isInf y`,
    `x = ±0`, `isInf x`, `isInf y`, `x < 0 ∧ !isInt y`), and requiring a non-NaN result with
    exact sign `f64Sign x && f64IsOddInt y` on general finite inputs. -/
@[expose] def F64PowRel (x y r : BitVec 64) : Prop :=
  if f64IsZero y || f64CmpEq x f64One then
    r = f64One
  else if f64IsNaN x || f64IsNaN y then
    f64IsNaN r = true
  else if f64CmpEq x f64NegOne && f64IsInf y then
    r = f64One
  else if f64IsZero x then
    if f64CmpLt y f64PosZero then
      r = f64PackInf (f64Sign x && f64IsOddInt y)
    else
      r = f64PackZero (f64Sign x && f64IsOddInt y)
  else if f64IsInf x then
    if f64Sign x then
      if f64CmpLt y f64PosZero then
        r = f64PackZero (f64IsOddInt y)
      else
        r = f64PackInf (f64IsOddInt y)
    else
      r = if f64CmpLt y f64PosZero then f64PosZero else f64PosInf
  else if f64IsInf y then
    let ax := f64Abs x
    if f64CmpLt f64One ax then
      r = if f64Sign y then f64PosZero else f64PosInf
    else
      r = if f64Sign y then f64PosInf else f64PosZero
  else if f64Sign x && !f64IsInt y then
    f64IsNaN r = true
  else
    f64IsNaN r = false ∧ f64Sign r = (f64Sign x && f64IsOddInt y)

/-! ## 4. Algebraic & Bit-Level Lemmas -/

theorem f64Abs_eq_and (x : BitVec 64) : f64Abs x = x &&& 0x7fff_ffff_ffff_ffff#64 := rfl

theorem f64Neg_eq_xor (x : BitVec 64) : f64Neg x = x ^^^ 0x8000_0000_0000_0000#64 := rfl

theorem f64Neg_involutive (x : BitVec 64) : f64Neg (f64Neg x) = x := by
  unfold f64Neg
  rw [BitVec.xor_assoc]
  simp

theorem f64Abs_idempotent (x : BitVec 64) : f64Abs (f64Abs x) = f64Abs x := by
  unfold f64Abs
  rw [BitVec.and_assoc]
  simp

theorem f64Abs_neg (x : BitVec 64) : f64Abs (f64Neg x) = f64Abs x := by
  apply BitVec.eq_of_toNat_eq
  unfold f64Abs f64Neg
  simp only [BitVec.toNat_and, BitVec.toNat_xor]
  have h1 : (0x8000_0000_0000_0000#64).toNat = 2 ^ 63 := by decide
  have h2 : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
  rw [h1, h2]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 63
  · have hne : 63 ≠ i := by omega
    simp [hi, hne]
  · simp [hi]

theorem f64Sign_eq_msb (x : BitVec 64) : f64Sign x = x.msb := by
  unfold f64Sign
  simp [BitVec.msb_eq_getLsbD_last]

theorem f64IsNaN_defaultNaN : f64IsNaN f64DefaultNaN = true := by decide
theorem f64IsNaN_posInf : f64IsNaN f64PosInf = false := by decide
theorem f64IsNaN_negInf : f64IsNaN f64NegInf = false := by decide
theorem f64IsNaN_posZero : f64IsNaN f64PosZero = false := by decide
theorem f64IsNaN_negZero : f64IsNaN f64NegZero = false := by decide
theorem f64IsNaN_one : f64IsNaN f64One = false := by decide
theorem f64IsNaN_negOne : f64IsNaN f64NegOne = false := by decide

theorem f64ResultEq_refl (x : BitVec 64) : F64ResultEq x x := by
  unfold F64ResultEq
  split <;> simp_all

theorem f64FmodRel_of_eq {x y r : BitVec 64} (h : r = f64Fmod x y) : F64FmodRel x y r := by
  subst h
  exact f64ResultEq_refl _

theorem mathOflowModel_zero : mathOflowModel 0#32 = f64PosInf := by decide

theorem mathOflowModel_ne_zero {sign : BitVec 32} (h : sign ≠ 0#32) :
    mathOflowModel sign = f64NegInf := by
  have hbeq : (sign == 0#32) = false := beq_false_of_ne h
  unfold mathOflowModel mathXflowModel mathXflowModelOf
  rw [hbeq]
  decide

theorem mathOflowModel_eq (sign : BitVec 32) :
    mathOflowModel sign = f64PackInf (sign != 0#32) := by
  by_cases h : sign = 0#32
  · subst h; decide
  · simp [mathOflowModel_ne_zero h, f64PackInf, bne_iff_ne, h]

theorem mathUflowModel_zero : mathUflowModel 0#32 = f64PosZero := by decide

theorem mathUflowModel_ne_zero {sign : BitVec 32} (h : sign ≠ 0#32) :
    mathUflowModel sign = f64NegZero := by
  have hbeq : (sign == 0#32) = false := beq_false_of_ne h
  unfold mathUflowModel mathXflowModel mathXflowModelOf
  rw [hbeq]
  decide

theorem mathUflowModel_eq (sign : BitVec 32) :
    mathUflowModel sign = f64PackZero (sign != 0#32) := by
  by_cases h : sign = 0#32
  · subst h; decide
  · simp [mathUflowModel_ne_zero h, f64PackZero, bne_iff_ne, h]

private theorem nat_and_mask (a k : Nat) : a &&& (2 ^ k - 1) = a % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod a k

private theorem f64_toNat_abs (x : BitVec 64) : (f64Abs x).toNat = x.toNat % 2 ^ 63 := by
  unfold f64Abs
  rw [BitVec.toNat_and]
  exact nat_and_mask x.toNat 63

private theorem f64IsNaN_iff_parts (x : BitVec 64) :
    f64IsNaN x = true ↔ (x.toNat / 2 ^ 52) % 2 ^ 11 = 2047 ∧ x.toNat % 2 ^ 52 ≠ 0 := by
  unfold f64IsNaN f64PosInf
  simp only [gt_iff_lt, BitVec.lt_def, f64_toNat_abs, decide_eq_true_eq]
  have hlt := x.isLt
  have hpos : (0x7ff0_0000_0000_0000#64).toNat = 2047 * 2 ^ 52 := by decide
  rw [hpos]
  omega

private theorem unpackFp64_eq (z : BitVec 64) :
    AsmCore.fpFormat64.unpackFp z =
      let raw := z.toNat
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
        .finite sign ((1 <<< 52) ||| frac) (Int.ofNat exp - 1023 - 52) := by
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
         .finite sign ((1 <<< 52) ||| frac) (Int.ofNat exp - 1023 - 52)) := by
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
    simp only [h1, h2, h3, h4, h5, h6, Nat.shiftRight_eq_div_pow, nat_and_mask, Nat.and_one_is_mod]
    simp only [h7]
    by_cases hE : (raw / 2 ^ 52 % 2 ^ 11 == 2047) = true
    · by_cases hF : (raw % 2 ^ 52 == 0) = true <;> simp [hE, hF]
    · by_cases hZ : (raw / 2 ^ 52 % 2 ^ 11 == 0) = true
      · by_cases hF : (raw % 2 ^ 52 == 0) = true <;> simp [hE, hZ, hF]
      · simp [hE, hZ]
  exact hraw z.toNat

private theorem unpackFp64_nan_iff (x : BitVec 64) :
    (∃ s, AsmCore.fpFormat64.unpackFp x = .nan s) ↔ f64IsNaN x = true := by
  rw [f64IsNaN_iff_parts, unpackFp64_eq]
  dsimp only
  constructor
  · rintro ⟨s, hs⟩
    split at hs
    · rename_i hexp
      split at hs
      · cases hs
      · rename_i hfrac
        exact ⟨by simpa using hexp, by simpa using hfrac⟩
    · split at hs
      · cases hs
      · split at hs <;> cases hs
  · rintro ⟨hexp, hfrac⟩
    refine ⟨((x.toNat % 2 ^ 52 / 2 ^ 51 % 2) == 0), ?_⟩
    simp [hexp, hfrac]

private theorem f64IsNaN_or_quietBit {x : BitVec 64} (h : f64IsNaN x = true) :
    f64IsNaN (x ||| 0x0008_0000_0000_0000#64) = true := by
  rw [f64IsNaN_iff_parts] at h ⊢
  have hor : (x ||| 0x0008_0000_0000_0000#64).toNat = x.toNat ||| 2 ^ 51 := by
    rw [BitVec.toNat_or]; rfl
  rw [hor]
  have hbit : ((x.toNat ||| 2 ^ 51) / 2 ^ 52) % 2 ^ 11 = (x.toNat / 2 ^ 52) % 2 ^ 11 := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib]
    have h0 : 2 ^ 51 >>> 52 = 0 := by decide
    rw [h0, Nat.or_zero, Nat.shiftRight_eq_div_pow]
  have htest : (x.toNat ||| 2 ^ 51).testBit 51 = true := by
    rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]
  have hne : (x.toNat ||| 2 ^ 51) % 2 ^ 52 ≠ 0 := by
    intro hz
    have htb : ((x.toNat ||| 2 ^ 51) % 2 ^ 52).testBit 51 = false := by simp [hz]
    rw [Nat.testBit_mod_two_pow] at htb
    simp [htest] at htb
  exact ⟨by rw [hbit]; exact h.1, hne⟩

private theorem fpProcessNaNs2_64_self_isNaN {x r : BitVec 64}
    (h : fpProcessNaNs2 AsmCore.fpFormat64 x x = some r) : f64IsNaN r = true := by
  unfold fpProcessNaNs2 at h
  cases hu : AsmCore.fpFormat64.unpackFp x with
  | nan s =>
    rw [hu] at h
    have hnan : f64IsNaN x = true := (unpackFp64_nan_iff x).mp ⟨s, hu⟩
    cases s
    · injection h with h'
      exact h' ▸ hnan
    · injection h with h'
      exact h' ▸ f64IsNaN_or_quietBit hnan
  | inf _ | zero _ | finite _ _ _ =>
    rw [hu] at h
    cases h

private theorem f64Neg_toNat (y : BitVec 64) :
    (f64Neg y).toNat = if y.toNat < 2 ^ 63 then y.toNat + 2 ^ 63 else y.toNat - 2 ^ 63 := by
  have hlt := y.isLt
  have hxor : (f64Neg y).toNat = y.toNat ^^^ 2 ^ 63 := by
    unfold f64Neg; rw [BitVec.toNat_xor]; rfl
  rw [hxor]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h63 : y.toNat < 2 ^ 63
  · simp only [h63, ↓reduceIte]
    have hcomm : y.toNat + 2 ^ 63 = 2 ^ 63 * 1 + y.toNat := by omega
    rw [hcomm, Nat.testBit_two_pow_mul_add 1 h63 i]
    by_cases hi : i < 63
    · have hne : 63 ≠ i := by omega
      simp [hi, hne]
    · by_cases heq : 63 = i
      · subst heq
        simp [Nat.testBit_lt_two_pow h63]
      · have hlt2 : y.toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le h63 (Nat.pow_le_pow_right (by omega) (by omega))
        have h1lt : 1 < 2 ^ (i - 63) := by
          have : 2 ^ 1 ≤ 2 ^ (i - 63) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hi, heq, Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow h1lt]
  · simp only [h63, ↓reduceIte]
    have hrem : y.toNat - 2 ^ 63 < 2 ^ 63 := by omega
    have hsum : y.toNat = 2 ^ 63 * 1 + (y.toNat - 2 ^ 63) := by omega
    have htb : y.toNat.testBit i =
        if i < 63 then (y.toNat - 2 ^ 63).testBit i else (1 : Nat).testBit (i - 63) :=
      (congrArg (fun n => n.testBit i) hsum).trans (Nat.testBit_two_pow_mul_add 1 hrem i)
    rw [htb]
    by_cases hi : i < 63
    · have hne : 63 ≠ i := by omega
      simp [hi, hne]
    · by_cases heq : 63 = i
      · subst heq
        simp [Nat.testBit_lt_two_pow hrem]
      · have h1lt : 1 < 2 ^ (i - 63) := by
          have : 2 ^ 1 ≤ 2 ^ (i - 63) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hlt2 : y.toNat - 2 ^ 63 < 2 ^ i :=
          Nat.lt_of_lt_of_le hrem (Nat.pow_le_pow_right (by omega) (by omega))
        simp [hi, heq, Nat.testBit_lt_two_pow h1lt, Nat.testBit_lt_two_pow hlt2]

private theorem unpackFp64_neg (y : BitVec 64) :
    match AsmCore.fpFormat64.unpackFp y with
    | .nan s => AsmCore.fpFormat64.unpackFp (fpNegPure AsmCore.fpFormat64 y) = .nan s
    | .inf s => AsmCore.fpFormat64.unpackFp (fpNegPure AsmCore.fpFormat64 y) = .inf (!s)
    | .zero s => AsmCore.fpFormat64.unpackFp (fpNegPure AsmCore.fpFormat64 y) = .zero (!s)
    | .finite s m e =>
        AsmCore.fpFormat64.unpackFp (fpNegPure AsmCore.fpFormat64 y) = .finite (!s) m e := by
  have hlt : y.toNat < 2 ^ 64 := y.isLt
  have hneg : fpNegPure AsmCore.fpFormat64 y = f64Neg y := rfl
  rw [hneg, unpackFp64_eq y, unpackFp64_eq (f64Neg y)]
  dsimp only
  have hraw : (f64Neg y).toNat =
      if y.toNat < 2 ^ 63 then y.toNat + 2 ^ 63 else y.toNat - 2 ^ 63 :=
    f64Neg_toNat y
  have hmod52 : (f64Neg y).toNat % 2 ^ 52 = y.toNat % 2 ^ 52 := by
    rw [hraw]; split <;> omega
  have hexpEq : ((f64Neg y).toNat / 2 ^ 52) % 2 ^ 11 = (y.toNat / 2 ^ 52) % 2 ^ 11 := by
    rw [hraw]; split <;> omega
  have hsignFlip : (((f64Neg y).toNat / 2 ^ 63) % 2 != 0) =
      !(((y.toNat / 2 ^ 63) % 2) != 0) := by
    rw [hraw]
    by_cases h63 : y.toNat < 2 ^ 63
    · simp only [h63, ↓reduceIte]
      have h1 : (y.toNat + 2 ^ 63) / 2 ^ 63 % 2 = 1 := by omega
      have h2 : y.toNat / 2 ^ 63 % 2 = 0 := by omega
      rw [h1, h2]; rfl
    · simp only [h63, ↓reduceIte]
      have h1 : (y.toNat - 2 ^ 63) / 2 ^ 63 % 2 = 0 := by omega
      have h2 : y.toNat / 2 ^ 63 % 2 = 1 := by omega
      rw [h1, h2]; rfl
  rw [hmod52, hexpEq, hsignFlip]
  by_cases hE : (y.toNat / 2 ^ 52 % 2 ^ 11 == 2047) = true
  · by_cases hF : (y.toNat % 2 ^ 52 == 0) = true <;> simp [hE, hF]
  · by_cases hZ : (y.toNat / 2 ^ 52 % 2 ^ 11 == 0) = true
    · by_cases hF : (y.toNat % 2 ^ 52 == 0) = true <;> simp [hE, hZ, hF]
    · simp [hE, hZ]

private theorem f64SubArm_self_eq (x : BitVec 64) :
    f64SubArm x x = f64PosZero ∨ f64IsNaN (f64SubArm x x) = true := by
  unfold f64SubArm fpSubRN
  cases hp : fpProcessNaNs2 AsmCore.fpFormat64 x x with
  | some r =>
    exact Or.inr (fpProcessNaNs2_64_self_isNaN hp)
  | none =>
    unfold fpAddRN
    have hnu := unpackFp64_neg x
    cases hu : AsmCore.fpFormat64.unpackFp x with
    | nan s =>
      unfold fpProcessNaNs2 at hp
      rw [hu] at hp
      cases s <;> cases hp
    | inf s =>
      rw [hu] at hnu
      have hp2 : fpProcessNaNs2 AsmCore.fpFormat64 x (fpNegPure AsmCore.fpFormat64 x) = none := by
        unfold fpProcessNaNs2; rw [hu, hnu]
      rw [hp2, hnu]
      have hne : (s == !s) = false := by cases s <;> rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr f64IsNaN_defaultNaN
    | zero s =>
      rw [hu] at hnu
      have hp2 : fpProcessNaNs2 AsmCore.fpFormat64 x (fpNegPure AsmCore.fpFormat64 x) = none := by
        unfold fpProcessNaNs2; rw [hu, hnu]
      rw [hp2, hnu]
      have hf : (s && !s) = false := by cases s <;> rfl
      simp only [hf]
      have hz : BitVec.ofNat AsmCore.fpFormat64.width (AsmCore.fpFormat64.packZero false) = f64PosZero := rfl
      exact Or.inl hz
    | finite s m e =>
      rw [hu] at hnu
      have hp2 : fpProcessNaNs2 AsmCore.fpFormat64 x (fpNegPure AsmCore.fpFormat64 x) = none := by
        unfold fpProcessNaNs2; rw [hu, hnu]
      rw [hp2, hnu]
      unfold fpAddFiniteDyadicRN
      have hneq : (s == !s) = false := by cases s <;> rfl
      have hdiff : (e - e).toNat = 0 := by omega
      simp only [ge_iff_le, Int.le_refl, ↓reduceIte, hdiff, Nat.zero_le, Nat.shiftLeft_zero,
        hneq, Bool.false_eq_true, Bool.not_false, beq_self_eq_true]
      have hz : BitVec.ofNat AsmCore.fpFormat64.width (AsmCore.fpFormat64.packZero false) = f64PosZero := rfl
      exact Or.inl hz

/-- `__math_invalid(x)` always produces a `binary64` NaN for every input `x`. -/
theorem f64IsNaN_mathInvalid (x : BitVec 64) : f64IsNaN (mathInvalidModel x) = true := by
  unfold mathInvalidModel mathInvalidModelOf
  rcases f64SubArm_self_eq x with h0 | hnan
  · rw [h0]; decide
  · unfold f64DivArm fpDivRN
    cases hp : fpProcessNaNs2 AsmCore.fpFormat64 (f64SubArm x x) (f64SubArm x x) with
    | some r => exact fpProcessNaNs2_64_self_isNaN hp
    | none =>
      exfalso
      rcases (unpackFp64_nan_iff (f64SubArm x x)).mpr hnan with ⟨s, hs⟩
      unfold fpProcessNaNs2 at hp
      rw [hs] at hp
      cases s <;> cases hp

end

end VerifiedLibraries.Musl.Pure
