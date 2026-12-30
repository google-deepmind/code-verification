/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.FloatFormat

/-!
# IEEE-754 x86-64 SSE/SSE2 Scalar Floating-Point Semantics

Computable, bit-exact IEEE-754 `binary32` (`BitVec 32`) and `binary64` (`BitVec 64`) scalar
floating-point operations for x86-64 SSE/SSE2 under default MXCSR (`0x1F80`: round-to-nearest-even,
all exceptions masked, no FTZ/DAZ, tininess detected after rounding).

Key x86-64 architectural conventions modeled here:
- Default quiet NaN indefinite: `0xffc00000` (`f32`) / `0xfff8000000000000` (`f64`).
- Binary NaN propagation prefers the first operand when both operands are NaN (quieting sNaNs).
- `MINSS`/`MINSD`/`MAXSS`/`MAXSD` return the second operand unmodified when either operand is NaN
  or both operands are signed zeros.
- `CVTTSS2SI`/`CVTTSD2SI` (and `CVTSS2SI`/`CVTSD2SI`) return signed integer indefinite
  (`0x80000000` for 32-bit, `0x8000000000000000` for 64-bit) on NaN, infinity, or overflow.
- `UCOMISS`/`UCOMISD`/`COMISS`/`COMISD` produce `(zf, pf, cf)` flags (`(true, true, true)` on NaN).
-/

@[expose] public section

namespace X86

/-! ## MXCSR Constants and Rounding Modes -/

/-- Default architectural MXCSR value after reset (`0x1F80`: RNE, all 6 exceptions masked). -/
def mxcsrDefault : BitVec 32 := 0x00001F80#32

/-- Whether `mxcsr` selects a modeled FP control configuration: `FTZ = 0` (bit 15), `DAZ = 0`
    (bit 6), and all 6 SIMD FP exceptions masked (`PM..IM`, bits `[12:7] = 0b111111`), while
    allowing arbitrary rounding mode `MXCSR.RC` (`bits[14:13]`) and sticky status flags
    (`bits[5:0]`). -/
@[inline] def mxcsrModeSupported (mxcsr : BitVec 32) : Bool :=
  (mxcsr &&& 0x00009FC0#32) == 0x00001F80#32

/-- MXCSR Invalid Operation flag (`IE`, bit 0). -/
def mxcsrIE : BitVec 32 := 0x00000001#32
/-- MXCSR Denormal flag (`DE`, bit 1). -/
def mxcsrDE : BitVec 32 := 0x00000002#32
/-- MXCSR Divide-by-Zero flag (`ZE`, bit 2). -/
def mxcsrZE : BitVec 32 := 0x00000004#32
/-- MXCSR Overflow flag (`OE`, bit 3). -/
def mxcsrOE : BitVec 32 := 0x00000008#32
/-- MXCSR Underflow flag (`UE`, bit 4). -/
def mxcsrUE : BitVec 32 := 0x00000010#32
/-- MXCSR Precision / Inexact flag (`PE`, bit 5). -/
def mxcsrPE : BitVec 32 := 0x00000020#32

/-- IEEE-754 floating-point rounding modes (`MXCSR.RC`, bits `[14:13]`). -/
inductive FpRoundMode where
  /-- Round to Nearest, ties to Even (`MXCSR.RC = 0b00`). -/
  | RNE
  /-- Round Down, towards Minus Infinity (`MXCSR.RC = 0b01`). -/
  | RTN
  /-- Round Up, towards Plus Infinity (`MXCSR.RC = 0b10`). -/
  | RTP
  /-- Round towards Zero / Truncate (`MXCSR.RC = 0b11`). -/
  | RTZ
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Decode a 2-bit rounding mode selector (`0=RNE, 1=RTN, 2=RTP, 3=RTZ`). -/
def FpRoundMode.ofBits2 (n : Nat) : FpRoundMode :=
  match n % 4 with
  | 0 => .RNE
  | 1 => .RTN
  | 2 => .RTP
  | _ => .RTZ

/-- Decode the 2-bit `MXCSR.RC` rounding mode field (`bits[14:13]`). -/
def FpRoundMode.ofMxcsr (mxcsr : BitVec 32) : FpRoundMode :=
  FpRoundMode.ofBits2 ((mxcsr >>> 13) &&& 3#32).toNat

/-- Result of scalar floating-point comparison (`UCOMISS`/`UCOMISD`/`COMISS`/`COMISD`).
    In `RFLAGS`, `OF`, `SF`, and `AF` are always cleared to `false`. -/
structure FpCmpResult where
  zf : Bool
  pf : Bool
  cf : Bool
  mxcsrFlags : BitVec 32
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## IEEE-754 Format Parameters and Unpacking -/

export AsmCore (FpFormat fpFormat32 fpFormat64 UnpackedFp)

namespace FpFormat
export AsmCore.FpFormat (
  width maxExp bias minExp2 maxExp2
  packNat packZero packInf packMaxFinite canonicalQNaN quietNaN
  unpackRaw isNaNRaw isSignalingNaNRaw isQuietNaNRaw isInfRaw isZeroRaw
  unpackFinite unpackFp
)
end FpFormat

/-- Architectural x86-64 SSE/SSE2 QNaN floating-point indefinite
    (`0xffc00000` for binary32, `0xfff8000000000000` for binary64). -/
def defaultNaN (fmt : FpFormat) : Nat :=
  fmt.canonicalQNaN true

/-! ## Dyadic Rounding and Helper Arithmetic -/

/-- x86-64 SSE binary NaN propagation: when either operand is NaN, returns the first NaN operand
    (converted to quiet if signaling) and raises `mxcsrIE` if either operand is a signaling NaN. -/
def processNaNs2 (fmt : FpFormat) (a b : BitVec fmt.width) : Option (BitVec fmt.width × BitVec 32) :=
  let quietBit := BitVec.ofNat fmt.width (1 <<< (fmt.fracBits - 1))
  match fmt.unpackFp a, fmt.unpackFp b with
  | .nan sA, .nan sB =>
    some (a ||| quietBit, if sA || sB then mxcsrIE else 0#32)
  | .nan sA, _ =>
    some (a ||| quietBit, if sA then mxcsrIE else 0#32)
  | _, .nan sB =>
    some (b ||| quietBit, if sB then mxcsrIE else 0#32)
  | _, _ => none

/-- Decide whether to increment a rounded magnitude given `sign`, `rm`, `isOdd`, `roundBit`, and `stickyBit`. -/
def fpRoundIncrement (sign : Bool) (rm : FpRoundMode) (isOdd roundBit stickyBit : Bool) : Bool :=
  match rm with
  | .RNE => roundBit && (stickyBit || isOdd)
  | .RTP => !sign && (roundBit || stickyBit)
  | .RTN => sign && (roundBit || stickyBit)
  | .RTZ => false

/-- Shift `sig` right by `rshift ≥ 1` bits, returning `(quot, roundBit, stickyBit)` with `stickyIn`
    folded into `stickyBit`. -/
def rshiftWithRoundSticky (maxShift sig rshift : Nat) (stickyIn : Bool) : Nat × Bool × Bool :=
  if rshift > maxShift then
    (0, false, (sig != 0) || stickyIn)
  else
    let q := sig >>> rshift
    let rBit := ((sig >>> (rshift - 1)) &&& 1) != 0
    let sMask := (1 <<< (rshift - 1)) - 1
    let sBit := ((sig &&& sMask) != 0) || stickyIn
    (q, rBit, sBit)

/-- Round an exact dyadic value `(-1)^sign * (sig + stickyIn) * 2^exp2` to `fmt` under `rm`,
    returning `(packedValue, mxcsrFlags)` with tininess detected after rounding. -/
def roundDyadic (fmt : FpFormat) (rm : FpRoundMode) (sign : Bool) (sig : Nat) (exp2 : Int)
    (stickyIn : Bool) : Nat × BitVec 32 :=
  if sig == 0 && !stickyIn then
    (fmt.packZero sign, 0#32)
  else
    let bits : Nat := if sig == 0 then 0 else Nat.log2 sig + 1
    let targetBits : Nat := fmt.fracBits + 1
    let exp2Norm : Int := exp2 + Int.ofNat bits - Int.ofNat targetBits
    let isTinyBefore : Bool := exp2Norm < fmt.minExp2
    let ulpExp2 : Int := if isTinyBefore then fmt.minExp2 else exp2Norm
    let shift : Int := exp2 - ulpExp2
    -- Note: callers only pass `stickyIn = true` when `sig` already carries at least `fmt.fracBits + 4`
    -- bits (so `shift < 0`); guard `shift > 0` defensively against non-zero `stickyIn`.
    let (quot, roundBit, stickyBit) : Nat × Bool × Bool :=
      if shift ≥ 0 then
        (sig <<< shift.toNat, false, stickyIn)
      else
        rshiftWithRoundSticky (bits + 1) sig (-shift).toNat stickyIn
    let inexact : Bool := roundBit || stickyBit
    let inc := fpRoundIncrement sign rm ((quot &&& 1) != 0) roundBit stickyBit
    let qRounded := if inc then quot + 1 else quot
    let (qFinal, ulpExp2Final) : Nat × Int :=
      if qRounded ≥ (1 <<< (fmt.fracBits + 1)) then
        (qRounded >>> 1, ulpExp2 + 1)
      else
        (qRounded, ulpExp2)
    if ulpExp2Final > fmt.maxExp2 then
      let val :=
        match rm with
        | .RNE => fmt.packInf sign
        | .RTZ => fmt.packMaxFinite sign
        | .RTP => if sign then fmt.packMaxFinite true else fmt.packInf false
        | .RTN => if sign then fmt.packInf true else fmt.packMaxFinite false
      (val, mxcsrOE ||| mxcsrPE)
    else
      let isTinyAfter : Bool :=
        if !isTinyBefore then
          false
        else if qFinal < (1 <<< fmt.fracBits) then
          true
        else if exp2Norm < fmt.minExp2 - 1 then
          true
        else
          -- IEEE-754 / x86 SSE detects tininess after rounding to destination precision
          -- (`targetBits`) with an unbounded exponent range (Intel SDM Vol. 1 Table 4-12).
          let shiftUnb : Int := exp2 - exp2Norm
          let (qUnb, rUnb, sUnb) : Nat × Bool × Bool :=
            if shiftUnb ≥ 0 then
              (sig <<< shiftUnb.toNat, false, stickyIn)
            else
              rshiftWithRoundSticky (bits + 1) sig (-shiftUnb).toNat stickyIn
          let incUnb := fpRoundIncrement sign rm ((qUnb &&& 1) != 0) rUnb sUnb
          let qUnbRounded := if incUnb then qUnb + 1 else qUnb
          qUnbRounded < (1 <<< targetBits)
      let flags : BitVec 32 :=
        (if isTinyAfter && inexact then mxcsrUE else 0#32) |||
        (if inexact then mxcsrPE else 0#32)
      if qFinal < (1 <<< fmt.fracBits) then
        (fmt.packNat sign 0 qFinal, flags)
      else
        let biasedExp := (ulpExp2Final - fmt.minExp2 + 1).toNat
        let frac := qFinal - (1 <<< fmt.fracBits)
        (fmt.packNat sign biasedExp frac, flags)

/-- Add two finite non-zero dyadic numbers and round to `fmt` under `rm`. -/
def addFiniteDyadic (fmt : FpFormat) (rm : FpRoundMode)
    (signA : Bool) (sigA : Nat) (expA : Int)
    (signB : Bool) (sigB : Nat) (expB : Int) : Nat × BitVec 32 :=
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
    roundDyadic fmt rm s1 (m1Aligned + m2Aligned) expAligned sticky
  else if !sticky then
    if m1Aligned == m2Aligned then
      (fmt.packZero (rm == .RTN), 0#32)
    else if m1Aligned > m2Aligned then
      roundDyadic fmt rm s1 (m1Aligned - m2Aligned) expAligned false
    else
      roundDyadic fmt rm s2 (m2Aligned - m1Aligned) expAligned false
  else
    roundDyadic fmt rm s1 (m1Aligned - m2Aligned - 1) expAligned true

/-- Exact integer floor square root helper testing bits from `k - 1` down to `0`. -/
def natSqrtBits (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let cand := acc + (1 <<< k)
    if cand * cand ≤ n then natSqrtBits n k cand else natSqrtBits n k acc

/-- Exact integer floor square root `⌊√n⌋`. -/
def natSqrt (n : Nat) : Nat :=
  if n == 0 then 0 else natSqrtBits n ((Nat.log2 n) / 2 + 1) 0

/-! ## Format-Generic SSE/SSE2 Operations -/

/-- Format-generic floating-point absolute value (clears sign bit). -/
def fpAbs (fmt : FpFormat) (x : BitVec fmt.width) : BitVec fmt.width :=
  x &&& BitVec.ofNat fmt.width ((1 <<< (fmt.expBits + fmt.fracBits)) - 1)

/-- Format-generic floating-point negation (flips sign bit). -/
def fpNeg (fmt : FpFormat) (x : BitVec fmt.width) : BitVec fmt.width :=
  x ^^^ BitVec.ofNat fmt.width (1 <<< (fmt.expBits + fmt.fracBits))

/-- Format-generic `NaN` test (`|x| > +Inf`). -/
def fpIsNaN (fmt : FpFormat) (x : BitVec fmt.width) : Bool :=
  fpAbs fmt x > BitVec.ofNat fmt.width (fmt.maxExp <<< fmt.fracBits)

/-- Format-generic signaling `NaN` test. -/
def fpIsSignalingNaN (fmt : FpFormat) (x : BitVec fmt.width) : Bool :=
  fpIsNaN fmt x && (x &&& BitVec.ofNat fmt.width (1 <<< (fmt.fracBits - 1))) == 0#(fmt.width)

/-- Format-generic `±0.0` test. -/
def fpIsZero (fmt : FpFormat) (x : BitVec fmt.width) : Bool :=
  fpAbs fmt x == 0#(fmt.width)

/-- Format-generic subnormal (denormal) operand test (`exp == 0 && frac != 0`). -/
def fpIsSubnormal (fmt : FpFormat) (x : BitVec fmt.width) : Bool :=
  let (_, exp, frac) := fmt.unpackRaw x.toNat
  exp == 0 && frac != 0

/-- Return `mxcsrDE` if `a` is subnormal, otherwise `0`. -/
def fpDenormFlag1 (fmt : FpFormat) (a : BitVec fmt.width) : BitVec 32 :=
  if fpIsSubnormal fmt a then mxcsrDE else BitVec.ofNat 32 0

/-- Return `mxcsrDE` if either `a` or `b` is subnormal, otherwise `0`. -/
def fpDenormFlag2 (fmt : FpFormat) (a b : BitVec fmt.width) : BitVec 32 :=
  if fpIsSubnormal fmt a || fpIsSubnormal fmt b then mxcsrDE else BitVec.ofNat 32 0

/-- Format-generic ordered IEEE-754 equality (`false` if either is `NaN`; `+0.0 == -0.0`). -/
def fpEq (fmt : FpFormat) (a b : BitVec fmt.width) : Bool :=
  !fpIsNaN fmt a && !fpIsNaN fmt b && ((fpIsZero fmt a && fpIsZero fmt b) || a == b)

/-- Format-generic ordered IEEE-754 strict less-than (`false` if either is `NaN` or both are `±0.0`). -/
def fpLt (fmt : FpFormat) (a b : BitVec fmt.width) : Bool :=
  !fpIsNaN fmt a && !fpIsNaN fmt b && !(fpIsZero fmt a && fpIsZero fmt b) &&
    (if a.msb != b.msb then a.msb
     else if a.msb then fpAbs fmt b < fpAbs fmt a
     else fpAbs fmt a < fpAbs fmt b)

/-- Format-generic IEEE-754 addition (`ADDSS`/`ADDSD`) returning `(result, mxcsrFlags)`. -/
def fpAdd (fmt : FpFormat) (rm : FpRoundMode) (a b : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  match processNaNs2 fmt a b with
  | some res => res
  | none =>
    let de := fpDenormFlag2 fmt a b
    match fmt.unpackFp a, fmt.unpackFp b with
    | .inf sA, .inf sB =>
      if sA == sB then (a, BitVec.ofNat 32 0) else (BitVec.ofNat fmt.width (defaultNaN fmt), mxcsrIE)
    | .inf _, _ => (a, de)
    | _, .inf _ => (b, de)
    | .zero sA, .zero sB =>
      let sOut := if sA == sB then sA else (rm == .RTN)
      (BitVec.ofNat fmt.width (fmt.packZero sOut), BitVec.ofNat 32 0)
    | _, .zero _ => (a, de)
    | .zero _, _ => (b, de)
    | .finite sA sigA expA, .finite sB sigB expB =>
      let (raw, flags) := addFiniteDyadic fmt rm sA sigA expA sB sigB expB
      (BitVec.ofNat fmt.width raw, flags ||| de)
    | _, _ => (BitVec.ofNat fmt.width 0, BitVec.ofNat 32 0)

/-- Format-generic IEEE-754 subtraction (`SUBSS`/`SUBSD`) returning `(result, mxcsrFlags)`. -/
def fpSub (fmt : FpFormat) (rm : FpRoundMode) (a b : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  match processNaNs2 fmt a b with
  | some res => res
  | none => fpAdd fmt rm a (fpNeg fmt b)

/-- Format-generic IEEE-754 multiplication (`MULSS`/`MULSD`) returning `(result, mxcsrFlags)`. -/
def fpMul (fmt : FpFormat) (rm : FpRoundMode) (a b : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  match processNaNs2 fmt a b with
  | some res => res
  | none =>
    let signOut := a.msb != b.msb
    let de := fpDenormFlag2 fmt a b
    match fmt.unpackFp a, fmt.unpackFp b with
    | .inf _, .zero _ | .zero _, .inf _ =>
      (BitVec.ofNat fmt.width (defaultNaN fmt), mxcsrIE)
    | .inf _, _ | _, .inf _ =>
      (BitVec.ofNat fmt.width (fmt.packInf signOut), de)
    | .zero _, _ | _, .zero _ =>
      (BitVec.ofNat fmt.width (fmt.packZero signOut), de)
    | .finite _ sigA expA, .finite _ sigB expB =>
      let (raw, flags) := roundDyadic fmt rm signOut (sigA * sigB) (expA + expB) false
      (BitVec.ofNat fmt.width raw, flags ||| de)
    | _, _ => (BitVec.ofNat fmt.width 0, BitVec.ofNat 32 0)

/-- Format-generic IEEE-754 division (`DIVSS`/`DIVSD`) returning `(result, mxcsrFlags)`. -/
def fpDiv (fmt : FpFormat) (rm : FpRoundMode) (a b : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  match processNaNs2 fmt a b with
  | some res => res
  | none =>
    let signOut := a.msb != b.msb
    let de := fpDenormFlag2 fmt a b
    match fmt.unpackFp a, fmt.unpackFp b with
    | .inf _, .inf _ | .zero _, .zero _ =>
      (BitVec.ofNat fmt.width (defaultNaN fmt), mxcsrIE)
    | .inf _, _ =>
      (BitVec.ofNat fmt.width (fmt.packInf signOut), de)
    | _, .zero _ =>
      (BitVec.ofNat fmt.width (fmt.packInf signOut), mxcsrZE)
    | .zero _, _ | _, .inf _ =>
      (BitVec.ofNat fmt.width (fmt.packZero signOut), de)
    | .finite _ sigA expA, .finite _ sigB expB =>
      let shift : Nat := 2 * fmt.fracBits + 4
      let num : Nat := sigA <<< shift
      let (raw, flags) := roundDyadic fmt rm signOut (num / sigB) (expA - expB - Int.ofNat shift) (num % sigB != 0)
      (BitVec.ofNat fmt.width raw, flags ||| de)
    | _, _ => (BitVec.ofNat fmt.width 0, BitVec.ofNat 32 0)

/-- Format-generic IEEE-754 square root (`SQRTSS`/`SQRTSD`) returning `(result, mxcsrFlags)`. -/
def fpSqrt (fmt : FpFormat) (rm : FpRoundMode) (a : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  match fmt.unpackFp a with
  | .nan true => (a ||| BitVec.ofNat fmt.width (1 <<< (fmt.fracBits - 1)), mxcsrIE)
  | .nan false | .zero _ | .inf false => (a, BitVec.ofNat 32 0)
  | .inf true | .finite true _ _ => (BitVec.ofNat fmt.width (defaultNaN fmt), mxcsrIE)
  | .finite false sig exp2 =>
    let bits := Nat.log2 sig + 1
    let minRadBits := 2 * (fmt.fracBits + 3) + 2
    let baseShift := if bits < minRadBits then minRadBits - bits else 0
    let shift := if (exp2 - Int.ofNat baseShift) % 2 == 0 then baseShift else baseShift + 1
    let radicand := sig <<< shift
    let expEven := exp2 - Int.ofNat shift
    let q := natSqrt radicand
    let (raw, flags) := roundDyadic fmt rm false q (expEven / 2) (radicand - q * q != 0)
    (BitVec.ofNat fmt.width raw, flags ||| fpDenormFlag1 fmt a)

/-- Format-generic x86-64 `MINSS`/`MINSD`: returns `a` if `a < b`, otherwise `b` (exact bits of
    `b` on any NaN or signed-zero tie). Raises `mxcsrIE` if either operand is NaN, or `mxcsrDE`
    if neither operand is NaN and at least one is subnormal. -/
def fpMin (fmt : FpFormat) (a b : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  let flags :=
    if fpIsNaN fmt a || fpIsNaN fmt b then mxcsrIE else fpDenormFlag2 fmt a b
  let res := if fpLt fmt a b then a else b
  (res, flags)

/-- Format-generic x86-64 `MAXSS`/`MAXSD`: returns `a` if `a > b`, otherwise `b` (exact bits of
    `b` on any NaN or signed-zero tie). Raises `mxcsrIE` if either operand is NaN, or `mxcsrDE`
    if neither operand is NaN and at least one is subnormal. -/
def fpMax (fmt : FpFormat) (a b : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  let flags :=
    if fpIsNaN fmt a || fpIsNaN fmt b then mxcsrIE else fpDenormFlag2 fmt a b
  let res := if fpLt fmt b a then a else b
  (res, flags)

/-- Format-generic x86-64 `UCOMISS`/`UCOMISD` (`ordered = false`) and `COMISS`/`COMISD`
    (`ordered = true`). -/
def fpCmp (fmt : FpFormat) (ordered : Bool) (a b : BitVec fmt.width) : FpCmpResult :=
  let anyNaN := fpIsNaN fmt a || fpIsNaN fmt b
  if anyNaN then
    let flags :=
      if ordered || fpIsSignalingNaN fmt a || fpIsSignalingNaN fmt b then mxcsrIE
      else BitVec.ofNat 32 0
    { zf := true, pf := true, cf := true, mxcsrFlags := flags }
  else
    let flags := fpDenormFlag2 fmt a b
    if fpEq fmt a b then
      { zf := true, pf := false, cf := false, mxcsrFlags := flags }
    else if fpLt fmt a b then
      { zf := false, pf := false, cf := true, mxcsrFlags := flags }
    else
      { zf := false, pf := false, cf := false, mxcsrFlags := flags }

/-- Format-generic x86-64 signed integer to float conversion (`CVTSI2SS`/`CVTSI2SD`). -/
def cvtSi2Fp (fmt : FpFormat) {intWidth : Nat} (rm : FpRoundMode) (x : BitVec intWidth) :
    BitVec fmt.width × BitVec 32 :=
  if x == 0#(intWidth) then
    (BitVec.ofNat fmt.width (fmt.packZero false), 0#32)
  else
    let sign : Bool := x.msb
    let mag : Nat := if sign then (0#(intWidth) - x).toNat else x.toNat
    let (raw, flags) := roundDyadic fmt rm sign mag 0 false
    (BitVec.ofNat fmt.width raw, flags)

/-- Format-generic x86-64 float to signed integer conversion (`CVTTSS2SI`/`CVTTSD2SI` with `rm = .RTZ`,
    or `CVTSS2SI`/`CVTSD2SI` with `rm`). Returns signed integer indefinite (`INT_MIN`: `0x80000000`
    for 32-bit, `0x8000000000000000` for 64-bit) with `mxcsrIE` on NaN, infinity, or out-of-range. -/
def cvtFp2Si (fmt : FpFormat) (intWidth : Nat) (rm : FpRoundMode) (x : BitVec fmt.width) :
    BitVec intWidth × BitVec 32 :=
  let intIndef : BitVec intWidth := BitVec.ofNat intWidth (1 <<< (intWidth - 1))
  let minInt : Int := -Int.ofNat (1 <<< (intWidth - 1))
  let maxInt : Int := Int.ofNat ((1 <<< (intWidth - 1)) - 1)
  match fmt.unpackFp x with
  | .nan _ | .inf _ => (intIndef, mxcsrIE)
  | .zero _ => (0#(intWidth), 0#32)
  | .finite sign sig exp2 =>
    if exp2 ≥ 0 then
      if exp2 > 70 then
        (intIndef, mxcsrIE)
      else
        let mag : Nat := sig <<< exp2.toNat
        let val : Int := if sign then -Int.ofNat mag else Int.ofNat mag
        if val < minInt || val > maxInt then (intIndef, mxcsrIE)
        else (BitVec.ofInt intWidth val, 0#32)
    else
      let (quot, roundBit, stickyBit) := rshiftWithRoundSticky 120 sig (-exp2).toNat false
      let inc := fpRoundIncrement sign rm ((quot &&& 1) != 0) roundBit stickyBit
      let mag := if inc then quot + 1 else quot
      let val : Int := if sign then -Int.ofNat mag else Int.ofNat mag
      if val < minInt || val > maxInt then
        (intIndef, mxcsrIE)
      else
        (BitVec.ofInt intWidth val, if roundBit || stickyBit then mxcsrPE else 0#32)

/-- Format-generic floating-point precision conversion (`CVTSS2SD`, `CVTSD2SS`). -/
def fpConvert (src dst : FpFormat) (rm : FpRoundMode) (x : BitVec src.width) :
    BitVec dst.width × BitVec 32 :=
  let (sign, _, frac) := src.unpackRaw x.toNat
  match src.unpackFp x with
  | .nan signaling =>
    let qfrac :=
      if dst.fracBits ≥ src.fracBits then
        (frac ||| (1 <<< (src.fracBits - 1))) <<< (dst.fracBits - src.fracBits)
      else
        (frac >>> (src.fracBits - dst.fracBits)) ||| (1 <<< (dst.fracBits - 1))
    (BitVec.ofNat dst.width (dst.packNat sign dst.maxExp qfrac), if signaling then mxcsrIE else 0#32)
  | .inf _ => (BitVec.ofNat dst.width (dst.packInf sign), 0#32)
  | .zero _ => (BitVec.ofNat dst.width (dst.packZero sign), 0#32)
  | .finite _ sig exp2 =>
    let (rawOut, flags) := roundDyadic dst rm sign sig exp2 false
    (BitVec.ofNat dst.width rawOut, flags ||| fpDenormFlag1 src x)

/-! ## Concrete `f32` (`SS`) and `f64` (`SD`) Wrappers (Default MXCSR `RNE`) -/

def addss (a b : BitVec 32) (rm : FpRoundMode := .RNE) : BitVec 32 × BitVec 32 :=
  fpAdd fpFormat32 rm a b

def addsd (a b : BitVec 64) (rm : FpRoundMode := .RNE) : BitVec 64 × BitVec 32 :=
  fpAdd fpFormat64 rm a b

def subss (a b : BitVec 32) (rm : FpRoundMode := .RNE) : BitVec 32 × BitVec 32 :=
  fpSub fpFormat32 rm a b

def subsd (a b : BitVec 64) (rm : FpRoundMode := .RNE) : BitVec 64 × BitVec 32 :=
  fpSub fpFormat64 rm a b

def mulss (a b : BitVec 32) (rm : FpRoundMode := .RNE) : BitVec 32 × BitVec 32 :=
  fpMul fpFormat32 rm a b

def mulsd (a b : BitVec 64) (rm : FpRoundMode := .RNE) : BitVec 64 × BitVec 32 :=
  fpMul fpFormat64 rm a b

def divss (a b : BitVec 32) (rm : FpRoundMode := .RNE) : BitVec 32 × BitVec 32 :=
  fpDiv fpFormat32 rm a b

def divsd (a b : BitVec 64) (rm : FpRoundMode := .RNE) : BitVec 64 × BitVec 32 :=
  fpDiv fpFormat64 rm a b

def sqrtss (a : BitVec 32) (rm : FpRoundMode := .RNE) : BitVec 32 × BitVec 32 :=
  fpSqrt fpFormat32 rm a

def sqrtsd (a : BitVec 64) (rm : FpRoundMode := .RNE) : BitVec 64 × BitVec 32 :=
  fpSqrt fpFormat64 rm a

def minss (a b : BitVec 32) : BitVec 32 × BitVec 32 :=
  fpMin fpFormat32 a b

def minsd (a b : BitVec 64) : BitVec 64 × BitVec 32 :=
  fpMin fpFormat64 a b

def maxss (a b : BitVec 32) : BitVec 32 × BitVec 32 :=
  fpMax fpFormat32 a b

def maxsd (a b : BitVec 64) : BitVec 64 × BitVec 32 :=
  fpMax fpFormat64 a b

def ucomiss (a b : BitVec 32) : FpCmpResult :=
  fpCmp fpFormat32 false a b

def ucomisd (a b : BitVec 64) : FpCmpResult :=
  fpCmp fpFormat64 false a b

def comiss (a b : BitVec 32) : FpCmpResult :=
  fpCmp fpFormat32 true a b

def comisd (a b : BitVec 64) : FpCmpResult :=
  fpCmp fpFormat64 true a b

def cvtsi2ss32 (x : BitVec 32) (rm : FpRoundMode := .RNE) : BitVec 32 × BitVec 32 :=
  cvtSi2Fp fpFormat32 rm x

def cvtsi2ss64 (x : BitVec 64) (rm : FpRoundMode := .RNE) : BitVec 32 × BitVec 32 :=
  cvtSi2Fp fpFormat32 rm x

def cvtsi2sd32 (x : BitVec 32) (rm : FpRoundMode := .RNE) : BitVec 64 × BitVec 32 :=
  cvtSi2Fp fpFormat64 rm x

def cvtsi2sd64 (x : BitVec 64) (rm : FpRoundMode := .RNE) : BitVec 64 × BitVec 32 :=
  cvtSi2Fp fpFormat64 rm x

def cvttss2si32 (x : BitVec 32) : BitVec 32 × BitVec 32 :=
  cvtFp2Si fpFormat32 32 .RTZ x

def cvttss2si64 (x : BitVec 32) : BitVec 64 × BitVec 32 :=
  cvtFp2Si fpFormat32 64 .RTZ x

def cvttsd2si32 (x : BitVec 64) : BitVec 32 × BitVec 32 :=
  cvtFp2Si fpFormat64 32 .RTZ x

def cvttsd2si64 (x : BitVec 64) : BitVec 64 × BitVec 32 :=
  cvtFp2Si fpFormat64 64 .RTZ x

def cvtss2si32 (x : BitVec 32) (rm : FpRoundMode := .RNE) : BitVec 32 × BitVec 32 :=
  cvtFp2Si fpFormat32 32 rm x

def cvtss2si64 (x : BitVec 32) (rm : FpRoundMode := .RNE) : BitVec 64 × BitVec 32 :=
  cvtFp2Si fpFormat32 64 rm x

def cvtsd2si32 (x : BitVec 64) (rm : FpRoundMode := .RNE) : BitVec 32 × BitVec 32 :=
  cvtFp2Si fpFormat64 32 rm x

def cvtsd2si64 (x : BitVec 64) (rm : FpRoundMode := .RNE) : BitVec 64 × BitVec 32 :=
  cvtFp2Si fpFormat64 64 rm x

def cvtss2sd (x : BitVec 32) (rm : FpRoundMode := .RNE) : BitVec 64 × BitVec 32 :=
  fpConvert fpFormat32 fpFormat64 rm x

/-- Format-generic floating-point predicate comparison (`CMPPS`/`CMPPD` using `imm[2:0]` predicates `0..7`):
    returns `(allOnesOrZeroMask, mxcsrFlags)`.
    - `0` (`EQ_OQ`), `3` (`UNORD_Q`), `4` (`NEQ_UQ`), `7` (`ORD_Q`) raise `mxcsrIE` only on SNaN;
    - `1` (`LT_OS`), `2` (`LE_OS`), `5` (`NLT_US`), `6` (`NLE_US`) raise `mxcsrIE` on any NaN. -/
def fpCmpPred (fmt : FpFormat) (pred3 : Nat) (a b : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  let p := pred3 % 8
  let anyNaN := fpIsNaN fmt a || fpIsNaN fmt b
  let anySNaN := fpIsSignalingNaN fmt a || fpIsSignalingNaN fmt b
  let signaling := p == 1 || p == 2 || p == 5 || p == 6
  let flags :=
    if anyNaN then
      if signaling || anySNaN then mxcsrIE else BitVec.ofNat 32 0
    else
      fpDenormFlag2 fmt a b
  let cond : Bool :=
    match p with
    | 0 => fpEq fmt a b
    | 1 => fpLt fmt a b
    | 2 => fpLt fmt a b || fpEq fmt a b
    | 3 => anyNaN
    | 4 => anyNaN || !fpEq fmt a b
    | 5 => anyNaN || !fpLt fmt a b
    | 6 => anyNaN || (!fpLt fmt a b && !fpEq fmt a b)
    | _ => !anyNaN
  let mask : BitVec fmt.width :=
    if cond then ~~~(BitVec.ofNat fmt.width 0) else BitVec.ofNat fmt.width 0
  (mask, flags)

/-- Format-generic floating-point round-to-integer (`ROUNDSS`/`ROUNDSD`/`ROUNDPS`/`ROUNDPD`).
    Rounds `x` to an integral floating-point value under `rm`, preserving the sign of zero,
    quieting signaling NaNs (`mxcsrIE`), raising `mxcsrPE` on inexact finite inputs unless
    `suppressPE = true`, and never signaling `mxcsrDE`. -/
def fpRoundToInt (fmt : FpFormat) (rm : FpRoundMode) (suppressPE : Bool) (x : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  match fmt.unpackFp x with
  | .nan signaling =>
    (x ||| BitVec.ofNat fmt.width (1 <<< (fmt.fracBits - 1)),
     if signaling then mxcsrIE else BitVec.ofNat 32 0)
  | .inf _ | .zero _ =>
    (x, BitVec.ofNat 32 0)
  | .finite sign sig exp2 =>
    if exp2 ≥ 0 then
      (x, BitVec.ofNat 32 0)
    else
      let rshift := (-exp2).toNat
      let (quot, roundBit, stickyBit) := rshiftWithRoundSticky (fmt.fracBits + 4) sig rshift false
      let inexact := roundBit || stickyBit
      let inc := fpRoundIncrement sign rm ((quot &&& 1) != 0) roundBit stickyBit
      let mag := if inc then quot + 1 else quot
      let flags := if inexact && !suppressPE then mxcsrPE else BitVec.ofNat 32 0
      if mag == 0 then
        (BitVec.ofNat fmt.width (fmt.packZero sign), flags)
      else
        let (raw, _) := roundDyadic fmt rm sign mag 0 false
        (BitVec.ofNat fmt.width raw, flags)

/-- Resolve rounding mode and precision-exception suppression from `ROUND*` `imm8` and `mxcsr`. -/
def roundImmControl (mxcsr : BitVec 32) (imm : BitVec 8) : FpRoundMode × Bool :=
  let rm := if imm.getLsbD 2 then FpRoundMode.ofMxcsr mxcsr else FpRoundMode.ofBits2 (imm.toNat % 4)
  let suppressPE := imm.getLsbD 3
  (rm, suppressPE)

def cvtsd2ss (x : BitVec 64) (rm : FpRoundMode := .RNE) : BitVec 32 × BitVec 32 :=
  fpConvert fpFormat64 fpFormat32 rm x

def roundss (x : BitVec 32) (rm : FpRoundMode) (suppressPE : Bool) : BitVec 32 × BitVec 32 :=
  fpRoundToInt fpFormat32 rm suppressPE x

def roundsd (x : BitVec 64) (rm : FpRoundMode) (suppressPE : Bool) : BitVec 64 × BitVec 32 :=
  fpRoundToInt fpFormat64 rm suppressPE x

def cmppsPred (pred3 : Nat) (a b : BitVec 32) : BitVec 32 × BitVec 32 :=
  fpCmpPred fpFormat32 pred3 a b

def cmppdPred (pred3 : Nat) (a b : BitVec 64) : BitVec 64 × BitVec 32 :=
  fpCmpPred fpFormat64 pred3 a b

/-! ## IEEE-754 Half-Precision (`F16C`), Single-Rounding `FMA3`, and 5-Bit AVX Comparisons -/

/-- IEEE-754 half-precision (`binary16`: 5 exponent bits, 10 fraction bits). -/
def fpFormat16 : FpFormat := { expBits := 5, fracBits := 10 }

/-- Convert IEEE-754 `binary16` to `binary32` (`VCVTPH2PS`), returning `(result, mxcsrFlags)`.
    Subnormals normalize exactly to `binary32` normals with no `mxcsrDE` flag; signaling NaNs
    raise `mxcsrIE` and are quieted with payload `[9:0]` shifted into `[22:13]`. -/
def f16ToF32WithFlags (bits : BitVec 16) : BitVec 32 × BitVec 32 :=
  let (sign, _, frac) := fpFormat16.unpackRaw bits.toNat
  match fpFormat16.unpackFp bits with
  | .nan signaling =>
    let qfrac := (frac ||| (1 <<< 9)) <<< 13
    (BitVec.ofNat 32 (fpFormat32.packNat sign fpFormat32.maxExp qfrac),
     if signaling then mxcsrIE else 0#32)
  | .inf _ => (BitVec.ofNat 32 (fpFormat32.packInf sign), 0#32)
  | .zero _ => (BitVec.ofNat 32 (fpFormat32.packZero sign), 0#32)
  | .finite _ sig exp2 =>
    let (rawOut, _) := roundDyadic fpFormat32 .RNE sign sig exp2 false
    (BitVec.ofNat 32 rawOut, 0#32)

/-- Pure IEEE-754 `binary16` to `binary32` conversion (`VCVTPH2PS`). -/
def f16ToF32 (bits : BitVec 16) : BitVec 32 :=
  (f16ToF32WithFlags bits).1

/-- Convert IEEE-754 `binary32` to `binary16` (`VCVTPS2PH`) under rounding mode `rm`, returning
    `(result, mxcsrFlags)` with exact overflow, subnormal underflow, and NaN payload truncation. -/
def f32ToF16WithFlags (bits : BitVec 32) (rm : FpRoundMode := .RNE) : BitVec 16 × BitVec 32 :=
  fpConvert fpFormat32 fpFormat16 rm bits

/-- Pure IEEE-754 `binary32` to `binary16` conversion (`VCVTPS2PH`) under rounding mode `rm`. -/
def f32ToF16 (bits : BitVec 32) (rm : FpRoundMode) : BitVec 16 :=
  (f32ToF16WithFlags bits rm).1

/-- Return `mxcsrDE` if any of `a`, `b`, or `c` is subnormal, otherwise `0`. -/
def fpDenormFlag3 (fmt : FpFormat) (a b c : BitVec fmt.width) : BitVec 32 :=
  if fpIsSubnormal fmt a || fpIsSubnormal fmt b || fpIsSubnormal fmt c then mxcsrDE
  else BitVec.ofNat 32 0

/-- x86-64 FMA3 NaN propagation (Intel SDM Vol. 1 Table 14-17): checks operands in exact
    `(multiplicand, multiplier, addend)` order `(a, b, c)`, returning the first NaN quieted
    (preserving its original sign bit and payload) and raising `mxcsrIE` iff any of `a`, `b`, `c`
    is a signaling NaN. -/
def processNaNs3 (fmt : FpFormat) (a b c : BitVec fmt.width) :
    Option (BitVec fmt.width × BitVec 32) :=
  let quietBit := BitVec.ofNat fmt.width (1 <<< (fmt.fracBits - 1))
  let anySNaN :=
    fpIsSignalingNaN fmt a || fpIsSignalingNaN fmt b || fpIsSignalingNaN fmt c
  let ie := if anySNaN then mxcsrIE else BitVec.ofNat 32 0
  if fpIsNaN fmt a then some (a ||| quietBit, ie)
  else if fpIsNaN fmt b then some (b ||| quietBit, ie)
  else if fpIsNaN fmt c then some (c ||| quietBit, ie)
  else none

/-- Add two exact finite non-zero dyadic numbers where either significand may be a full
    unrounded `2 * (fmt.fracBits + 1)`-bit FMA product, rounding once to `fmt` under `rm`. -/
def addFiniteDyadicWide (fmt : FpFormat) (rm : FpRoundMode)
    (signA : Bool) (sigA : Nat) (expA : Int)
    (signB : Bool) (sigB : Nat) (expB : Int) : Nat × BitVec 32 :=
  let (s1, m1, e1, s2, m2, e2) :=
    if expA ≥ expB then (signA, sigA, expA, signB, sigB, expB)
    else (signB, sigB, expB, signA, sigA, expA)
  let diff : Nat := (e1 - e2).toNat
  let maxShift : Nat := 3 * fmt.fracBits + 12
  let rshiftCap : Nat := 2 * fmt.fracBits + 8
  let (m1Aligned, m2Aligned, expAligned, sticky) : Nat × Nat × Int × Bool :=
    if diff ≤ maxShift then
      (m1 <<< diff, m2, e2, false)
    else
      let rshift := diff - maxShift
      let m2Shifted := if rshift > rshiftCap then 0 else m2 >>> rshift
      let st := if rshift > rshiftCap then (m2 != 0) else (m2 &&& ((1 <<< rshift) - 1)) != 0
      (m1 <<< maxShift, m2Shifted, e1 - Int.ofNat maxShift, st)
  if s1 == s2 then
    roundDyadic fmt rm s1 (m1Aligned + m2Aligned) expAligned sticky
  else if !sticky then
    if m1Aligned == m2Aligned then
      (fmt.packZero (rm == .RTN), 0#32)
    else if m1Aligned > m2Aligned then
      roundDyadic fmt rm s1 (m1Aligned - m2Aligned) expAligned false
    else
      roundDyadic fmt rm s2 (m2Aligned - m1Aligned) expAligned false
  else
    roundDyadic fmt rm s1 (m1Aligned - m2Aligned - 1) expAligned true

/-- Format-generic single-rounding IEEE-754 fused multiply-add:
    computes `((-1)^negProd * (a * b)) + ((-1)^negAdd * c)` with infinite intermediate precision,
    exact Intel SDM Vol. 1 Tables 14-16 & 14-17 NaN/Inf/zero rules, and `MXCSR` exception flags. -/
def fpFma (fmt : FpFormat) (rm : FpRoundMode) (negProd negAdd : Bool)
    (a b c : BitVec fmt.width) : BitVec fmt.width × BitVec 32 :=
  -- Per Intel SDM Vol. 1 Table 14-17 row 3 (and x86-64 silicon), `0 * Inf + QNaN` returns `Q(c)`
  -- without raising `MXCSR.IE` (only an SNaN operand signals Invalid here).
  match processNaNs3 fmt a b c with
  | some res => res
  | none =>
    let prodSign := (a.msb != b.msb) != negProd
    let addSign := c.msb != negAdd
    let de := fpDenormFlag3 fmt a b c
    match fmt.unpackFp a, fmt.unpackFp b, fmt.unpackFp c with
    | .inf _, .zero _, _ | .zero _, .inf _, _ =>
      (BitVec.ofNat fmt.width (defaultNaN fmt), mxcsrIE)
    | .inf _, _, .inf _ | _, .inf _, .inf _ =>
      if prodSign == addSign then
        (BitVec.ofNat fmt.width (fmt.packInf prodSign), de)
      else
        (BitVec.ofNat fmt.width (defaultNaN fmt), mxcsrIE)
    | .inf _, _, _ | _, .inf _, _ =>
      (BitVec.ofNat fmt.width (fmt.packInf prodSign), de)
    | _, _, .inf _ =>
      (BitVec.ofNat fmt.width (fmt.packInf addSign), de)
    | .zero _, _, .zero _ | _, .zero _, .zero _ =>
      let sOut := if prodSign == addSign then prodSign else (rm == .RTN)
      (BitVec.ofNat fmt.width (fmt.packZero sOut), de)
    | .zero _, _, .finite _ _ _ | _, .zero _, .finite _ _ _ =>
      (if negAdd then fpNeg fmt c else c, de)
    | .finite _ sigA expA, .finite _ sigB expB, .zero _ =>
      let (raw, flags) := roundDyadic fmt rm prodSign (sigA * sigB) (expA + expB) false
      (BitVec.ofNat fmt.width raw, flags ||| de)
    | .finite _ sigA expA, .finite _ sigB expB, .finite _ sigC expC =>
      let (raw, flags) :=
        addFiniteDyadicWide fmt rm prodSign (sigA * sigB) (expA + expB) addSign sigC expC
      (BitVec.ofNat fmt.width raw, flags ||| de)
    | _, _, _ =>
      (BitVec.ofNat fmt.width 0, BitVec.ofNat 32 0)

/-- Single-rounding `binary32` FMA with MXCSR flags (`negProd`/`negAdd` select `FMADD`/`FMSUB`/`FNMADD`/`FNMSUB`). -/
def fmaF32WithFlags (a b c : BitVec 32) (rm : FpRoundMode := .RNE)
    (negProd negAdd : Bool := false) : BitVec 32 × BitVec 32 :=
  fpFma fpFormat32 rm negProd negAdd a b c

/-- Single-rounding `binary64` FMA with MXCSR flags (`negProd`/`negAdd` select `FMADD`/`FMSUB`/`FNMADD`/`FNMSUB`). -/
def fmaF64WithFlags (a b c : BitVec 64) (rm : FpRoundMode := .RNE)
    (negProd negAdd : Bool := false) : BitVec 64 × BitVec 32 :=
  fpFma fpFormat64 rm negProd negAdd a b c

/-- Pure single-rounding `binary32` fused multiply-add `a * b + c`. -/
def fmaF32 (a b c : BitVec 32) (rm : FpRoundMode := .RNE) : BitVec 32 :=
  (fmaF32WithFlags a b c rm false false).1

/-- Pure single-rounding `binary64` fused multiply-add `a * b + c`. -/
def fmaF64 (a b c : BitVec 64) (rm : FpRoundMode := .RNE) : BitVec 64 :=
  (fmaF64WithFlags a b c rm false false).1

/-- Format-generic 5-bit AVX floating-point predicate comparison (`VCMPPS`/`VCMPPD`/`VCMPSS`/`VCMPSD`,
    all 32 predicates `imm[4:0]` per Intel SDM Vol. 2A Table 3-8). -/
def fpCmpPred5 (fmt : FpFormat) (imm : BitVec 8) (a b : BitVec fmt.width) :
    BitVec fmt.width × BitVec 32 :=
  let p := imm.toNat % 32
  let anyNaN := fpIsNaN fmt a || fpIsNaN fmt b
  let anySNaN := fpIsSignalingNaN fmt a || fpIsSignalingNaN fmt b
  let baseSig := (p % 4 == 1) || (p % 4 == 2)
  let signaling := if p < 16 then baseSig else !baseSig
  let flags :=
    if anyNaN then
      if signaling || anySNaN then mxcsrIE else BitVec.ofNat 32 0
    else
      fpDenormFlag2 fmt a b
  let matched : Bool :=
    match p % 16 with
    | 0  => fpEq fmt a b
    | 1  => fpLt fmt a b
    | 2  => fpLt fmt a b || fpEq fmt a b
    | 3  => anyNaN
    | 4  => anyNaN || !fpEq fmt a b
    | 5  => anyNaN || !fpLt fmt a b
    | 6  => anyNaN || (!fpLt fmt a b && !fpEq fmt a b)
    | 7  => !anyNaN
    | 8  => anyNaN || fpEq fmt a b
    | 9  => anyNaN || fpLt fmt a b
    | 10 => anyNaN || fpLt fmt a b || fpEq fmt a b
    | 11 => false
    | 12 => !anyNaN && !fpEq fmt a b
    | 13 => !anyNaN && !fpLt fmt a b
    | 14 => fpLt fmt b a
    | _  => true
  let mask : BitVec fmt.width :=
    match matched with
    | true  => ~~~(BitVec.ofNat fmt.width 0)
    | false => BitVec.ofNat fmt.width 0
  (mask, flags)

/-- 5-bit AVX `VCMPPS`/`VCMPSS` comparison on `binary32`. -/
def vcmppsPred (imm : BitVec 8) (a b : BitVec 32) : BitVec 32 × BitVec 32 :=
  fpCmpPred5 fpFormat32 imm a b

/-- 5-bit AVX `VCMPPD`/`VCMPSD` comparison on `binary64`. -/
def vcmppdPred (imm : BitVec 8) (a b : BitVec 64) : BitVec 64 × BitVec 32 :=
  fpCmpPred5 fpFormat64 imm a b

end X86
