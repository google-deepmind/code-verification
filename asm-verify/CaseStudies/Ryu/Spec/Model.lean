/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.FloatFormat
public import AsmCore.Pure.Ascii
public import AsmCore.Surface.Ascii

/-!
# Pure Specification Model for `ryu` (`CaseStudies.Ryu.Spec.Model`)

## Overview (10-Line Summary)
For any IEEE-754 binary float (`f64` or `f32`), `ryu::Buffer::format` produces the unique decimal
representation `d · 10^k` (`d : Nat`, `k : Int`) and ASCII string satisfying five properties:
1. **Special values**: any `NaN` renders as `"NaN"`, `±∞` as `"inf"` / `"-inf"`, and `±0.0` as
   `"0.0"` / `"-0.0"`.
2. **Round-trip (`RoundsTo`)**: `d · 10^k` rounds back to the input float under IEEE-754
   `roundTiesToEven` (equivalently, lies in Ryu's rounding interval `InRyuInterval`).
3. **Shortest (`IsShortest`)**: `d` has minimal base-10 digit length (`decimalLength d`) among all
   decimals that round to the input float.
4. **Closest & ties-to-even (`IsClosestAmongShortest`, `IsNormalizedDecimal`)**: among shortest
   candidates, `d · 10^k` is closest to the exact rational float value `m · 2^e`, with ties broken
   toward even `d` (`d % 2 = 0`) and trailing zeros stripped (`0 < d ∧ d % 10 ≠ 0`).
5. **Layout (`ryuLayout`, `RyuOutputSpec`)**: formatted in plain decimal (`-4 ≤ kk ≤ 16` for `f64`,
   `-5 ≤ kk ≤ 13` for `f32`, where `kk = decimalLength d + k`) or scientific `e` notation otherwise.

## File Organization (Top-Down)
- **Role**: `Role::Spec` (trusted, frozen). Definitions only, 0 theorems.
- **§1. Format Parameters and Exact Rational Values**: `RyuFormat` (`ryuFormat64`, `ryuFormat32`),
  `floatVal`, `decimalVal`, `decimalLength`, `digitsToAscii` (using `ascii!` / `asciic!` /
  `asciiCode!` and `natToDigits10` from `AsmCore`).
- **§2. Core Declarative Specification**: `RoundsTo` (Option A), `IsShortest`,
  `IsClosestAmongShortest`, `IsNormalizedDecimal`, `IsRyuDecimal`.
- **§3. String Layout and End-to-End Declarative Contract**: `ryuLayout` (`ryuLayout64`,
  `ryuLayout32`) and `RyuOutputSpec` (`RyuOutputSpec64`, `RyuOutputSpec32`).
- **§4. Acceptance Interval & Computable Reference Helper Arithmetic**: `InRyuInterval` (Option B),
  `shrinkInterval10`, `stripTrailingZeros10`, `chooseDecimal`, and `renderFloat` (`render64`,
  `render32`, executable by kernel `decide`).
-/

@[expose] public section

namespace CaseStudies.Ryu

open AsmCore

/-! ## 1. Format Parameters and Exact Rational Values -/

/-- Format parameters for `ryu::Buffer::format`: an IEEE-754 binary format `fp : FpFormat`
    together with `ryu::pretty`'s plain-notation exponent thresholds
    `[minPlainExp, maxPlainExp]`. -/
structure RyuFormat where
  fp          : FpFormat
  maxPlainExp : Int
  minPlainExp : Int
  deriving DecidableEq, Repr

/-- `binary64` (`f64`) format parameters (`11` exponent bits, `52` fraction bits, plain notation
    for `-4 ≤ kk ≤ 16`, written `-5 < kk` and `kk <= 16` in `ryu::pretty::format64`). -/
def ryuFormat64 : RyuFormat :=
  { fp := fpFormat64, maxPlainExp := 16, minPlainExp := -4 }

/-- `binary32` (`f32`) format parameters (`8` exponent bits, `23` fraction bits, plain notation
    for `-5 ≤ kk ≤ 13`, written `-6 < kk` and `kk <= 13` in `ryu::pretty::format32`). -/
def ryuFormat32 : RyuFormat :=
  { fp := fpFormat32, maxPlainExp := 13, minPlainExp := -5 }

/-- Magnitude bit-pattern `raw & (2^(width-1) - 1)` of a float in `fmt` (clears the sign bit). -/
def absRaw (fmt : FpFormat) (raw : Nat) : Nat :=
  raw &&& ((1 <<< (fmt.expBits + fmt.fracBits)) - 1)

/-- Exact rational magnitude `m · 2^e : Rat` of a float bit-pattern `raw` in `fmt`
    (with the sign bit cleared via `absRaw fmt raw`). -/
def floatVal (fmt : FpFormat) (raw : Nat) : Rat :=
  let (_, m, e) := fmt.unpackFinite (absRaw fmt raw)
  (m : Rat) * (2 : Rat) ^ e

/-- Exact rational value `d · 10^k : Rat` of a decimal representation `(d, k)`. -/
def decimalVal (d : Nat) (k : Int) : Rat :=
  (d : Rat) * (10 : Rat) ^ k

/-- Number of base-10 digits of a positive integer `d`. -/
def decimalLength (d : Nat) : Nat :=
  (natToDigits10 d).length

/-- Convert a list of decimal digit values (`0..9`) to ASCII bytes (`asciiCode!"0" = 48`). -/
def digitsToAscii (ds : List Nat) : List (BitVec 8) :=
  ds.map fun c => BitVec.ofNat 8 (asciiCode!"0" + c)

/-! ## 2. Core Declarative Specification of the Ryu Decimal `(d, k)` -/

/-- Option A (trusted nearest-float round-trip predicate): `d · 10^k` (`d > 0`) rounds to the
    positive finite float `xMag = absRaw fmt raw` under IEEE-754 roundTiesToEven.

    Among all non-negative float grid points `y ≤ fmt.packInf false` (from `+0.0` at `y = 0`,
    through all positive finite floats, up to the IEEE-754 unbounded-exponent overflow sentinel
    `2^(emax+1)` at `y = fmt.packInf false`), `xMag` minimizes the rational distance
    `|decimalVal d k - floatVal fmt y|`. Ties go to the float with even significand (`m % 2 = 0`);
    the overflow sentinel `2^(emax+1)` counts as even (`m = 2^fracBits`), so overflowing decimals
    at or beyond the tie point `2^(emax+1) - ulp/2` never round to `maxFinite`. -/
def RoundsTo (fmt : FpFormat) (raw : Nat) (d : Nat) (k : Int) : Prop :=
  let xMag := absRaw fmt raw
  let (_, m, _) := fmt.unpackFinite xMag
  let v := floatVal fmt xMag
  let dec := decimalVal d k
  0 < d ∧
  ∀ y ≤ fmt.packInf false,
    let vy := floatVal fmt y
    (dec - v).abs ≤ (dec - vy).abs ∧
    ((dec - vy).abs ≤ (dec - v).abs → y = xMag ∨ m % 2 = 0)

/-- **Shortest**: `(d, k)` rounds to `raw` under Option A and has minimal decimal digit length
    (`decimalLength d`) among all decimal candidates that round to `raw`. -/
def IsShortest (fmt : FpFormat) (raw : Nat) (d : Nat) (k : Int) : Prop :=
  RoundsTo fmt raw d k ∧
  ∀ d' k', RoundsTo fmt raw d' k' → decimalLength d ≤ decimalLength d'

/-- **Closest among shortest**: `(d, k)` is a shortest decimal for `raw`, and among all shortest
    candidates `(d', k')`, minimizes `|decimalVal d k - floatVal fmt raw|` with ties broken to
    even `d`. -/
def IsClosestAmongShortest (fmt : FpFormat) (raw : Nat) (d : Nat) (k : Int) : Prop :=
  let v := floatVal fmt raw
  let dec := decimalVal d k
  IsShortest fmt raw d k ∧
  ∀ d' k', IsShortest fmt raw d' k' →
    let dec' := decimalVal d' k'
    (dec - v).abs ≤ (dec' - v).abs ∧
    ((dec' - v).abs ≤ (dec - v).abs → dec = dec' ∨ d % 2 = 0)

/-- **Normalized**: `d` is positive and has no trailing decimal zeros (`d % 10 ≠ 0`). -/
def IsNormalizedDecimal (d : Nat) : Prop :=
  0 < d ∧ d % 10 ≠ 0

instance (d : Nat) : Decidable (IsNormalizedDecimal d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Complete declarative characterization of the Ryu decimal representation `(d, k)` of a
    finite non-zero float `raw` in `fmt`:
    - `IsClosestAmongShortest fmt raw d k` (which entails `IsShortest fmt raw d k` and
      `RoundsTo fmt raw d k`: `(d, k)` rounds back to `raw` under Option A, has minimal decimal
      digit length, and is closest to `floatVal fmt raw` among shortest candidates with ties
      broken to even `d`), and
    - `IsNormalizedDecimal d` (no trailing zeros: `0 < d ∧ d % 10 ≠ 0`). -/
def IsRyuDecimal (fmt : FpFormat) (raw : Nat) (d : Nat) (k : Int) : Prop :=
  IsClosestAmongShortest fmt raw d k ∧
  IsNormalizedDecimal d

/-- `binary64` specialization of `RoundsTo` (Option A). -/
abbrev RoundsTo64 (x : BitVec 64) (d : Nat) (k : Int) : Prop :=
  RoundsTo fpFormat64 x.toNat d k

/-- `binary64` specialization of `IsRyuDecimal`. -/
abbrev IsRyuDecimal64 (x : BitVec 64) (d : Nat) (k : Int) : Prop :=
  IsRyuDecimal fpFormat64 x.toNat d k

/-- `binary32` specialization of `RoundsTo` (Option A). -/
abbrev RoundsTo32 (x : BitVec 32) (d : Nat) (k : Int) : Prop :=
  RoundsTo fpFormat32 x.toNat d k

/-- `binary32` specialization of `IsRyuDecimal`. -/
abbrev IsRyuDecimal32 (x : BitVec 32) (d : Nat) (k : Int) : Prop :=
  IsRyuDecimal fpFormat32 x.toNat d k

/-! ## 3. String Layout and End-to-End Declarative Output Contract -/

/-- Format `(sign, d, k)` into ASCII bytes following `ryu::pretty` for `rfmt : RyuFormat`:
    let `digits` be the base-10 digits of `d`, `n = digits.length`, and `kk = n + k` (the
    decimal-point position in `0.d₀d₁… · 10^kk`).
    Prefix `'-'` (`asciic!"-"`) when `sign = true`.
    - `0 ≤ k ∧ kk ≤ rfmt.maxPlainExp`: `digits`, `k` zeros, `".0"` (e.g. `10000000.0`)
    - `0 < kk ∧ kk ≤ rfmt.maxPlainExp` (`k < 0`): `digits` with `'.'` inserted after `kk` digits (e.g. `3.25`)
    - `rfmt.minPlainExp ≤ kk ∧ kk ≤ 0`: `"0."`, `-kk` zeros, `digits` (e.g. `0.000123`)
    - otherwise (`e` notation with exponent `kk - 1`, no `+` sign):
      - `n = 1`: `d₀`, `'e'`, decimal(`kk - 1`) (e.g. `5e-324`, `1e30`)
      - `n > 1`: `d₀`, `'.'`, `d₁..d_{n-1}`, `'e'`, decimal(`kk - 1`) (e.g. `1.7976931348623157e308`) -/
def ryuLayout (rfmt : RyuFormat) (sign : Bool) (d : Nat) (k : Int) : List (BitVec 8) :=
  let digits := digitsToAscii (natToDigits10 d)
  let n : Nat := digits.length
  let kk : Int := (n : Int) + k
  let signBytes : List (BitVec 8) := if sign then ascii!"-" else []
  if 0 ≤ k && kk ≤ rfmt.maxPlainExp then
    signBytes ++ digits ++ List.replicate k.toNat (asciic!"0") ++ ascii!".0"
  else if 0 < kk && kk ≤ rfmt.maxPlainExp then
    let split := kk.toNat
    signBytes ++ digits.take split ++ ascii!"." ++ digits.drop split
  else if rfmt.minPlainExp ≤ kk && kk ≤ 0 then
    signBytes ++ ascii!"0." ++ List.replicate (-kk).toNat (asciic!"0") ++ digits
  else
    let mantissa :=
      match digits with
      | [] => []
      | [d0] => [d0]
      | d0 :: rest => d0 :: asciic!"." :: rest
    let expVal : Int := kk - 1
    let expSign : List (BitVec 8) := if expVal < 0 then ascii!"-" else []
    let expDigits := digitsToAscii (natToDigits10 expVal.natAbs)
    signBytes ++ mantissa ++ ascii!"e" ++ expSign ++ expDigits

/-- `binary64` specialization of `ryuLayout` (`maxPlainExp = 16`, `minPlainExp = -4`:
    `-4 ≤ kk ≤ 16`, written `-5 < kk` and `kk <= 16` in `ryu::pretty::format64`). -/
def ryuLayout64 (sign : Bool) (d : Nat) (k : Int) : List (BitVec 8) :=
  ryuLayout ryuFormat64 sign d k

/-- `binary32` specialization of `ryuLayout` (`maxPlainExp = 13`, `minPlainExp = -5`:
    `-5 ≤ kk ≤ 13`, written `-6 < kk` and `kk <= 13` in `ryu::pretty::format32`). -/
def ryuLayout32 (sign : Bool) (d : Nat) (k : Int) : List (BitVec 8) :=
  ryuLayout ryuFormat32 sign d k

/-- Format-generic declarative specification relating a float bit-pattern `raw` in `rfmt` to its
    output bytes `bytes : List (BitVec 8)`:
    - Every NaN (regardless of sign bit or payload) renders as `"NaN"`.
    - `+∞` renders as `"inf"` and `-∞` renders as `"-inf"`.
    - `+0.0` renders as `"0.0"` and `-0.0` renders as `"-0.0"`.
    - Every finite non-zero float has a decimal representation `(d, k)` satisfying
      `IsRyuDecimal rfmt.fp raw d k` (rounds back to `raw` under Option A, has minimal decimal
      digit length, is closest among shortest with ties to even `d`, and has no trailing zeros)
      such that `bytes = ryuLayout rfmt sign d k`. -/
def RyuOutputSpec (rfmt : RyuFormat) (raw : Nat) (bytes : List (BitVec 8)) : Prop :=
  let (sign, _, _) := rfmt.fp.unpackRaw raw
  if rfmt.fp.isNaNRaw raw then
    bytes = ascii!"NaN"
  else if rfmt.fp.isInfRaw raw then
    bytes = (if sign then ascii!"-inf" else ascii!"inf")
  else if rfmt.fp.isZeroRaw raw then
    bytes = (if sign then ascii!"-0.0" else ascii!"0.0")
  else
    ∃ d : Nat, ∃ k : Int,
      IsRyuDecimal rfmt.fp raw d k ∧
      bytes = ryuLayout rfmt sign d k

/-- `binary64` specialization of `RyuOutputSpec`. -/
abbrev RyuOutputSpec64 (x : BitVec 64) (bytes : List (BitVec 8)) : Prop :=
  RyuOutputSpec ryuFormat64 x.toNat bytes

/-- `binary32` specialization of `RyuOutputSpec`. -/
abbrev RyuOutputSpec32 (x : BitVec 32) (bytes : List (BitVec 8)) : Prop :=
  RyuOutputSpec ryuFormat32 x.toNat bytes

/-! ## 4. Acceptance Interval and Computable Reference Algorithm (`InRyuInterval`, `chooseDecimal`, `render64`, `render32`) -/

/-- Option B (Ryu's interval form): `d · 10^k` (`d > 0`) lies in the rounding interval
    `[(4m - 1 - mmShift) · 2^(e-2), (4m + 2) · 2^(e-2)]` around `v = m · 2^e`, where
    `mmShift = 0` at normal binade boundaries (`frac = 0 ∧ exp > 1`) and `1` otherwise, and
    the interval endpoints are included iff `m` is even (`m % 2 = 0`). -/
def InRyuInterval (fmt : FpFormat) (raw : Nat) (d : Nat) (k : Int) : Prop :=
  let xMag := absRaw fmt raw
  let (_, exp, frac) := fmt.unpackRaw xMag
  let (_, m, e) := fmt.unpackFinite xMag
  let mmShift : Nat := if frac == 0 && exp > 1 then 0 else 1
  let low  : Rat := ((4 * m - 1 - mmShift : Nat) : Rat) * (2 : Rat) ^ (e - 2)
  let dec  : Rat := decimalVal d k
  let high : Rat := ((4 * m + 2 : Nat) : Rat) * (2 : Rat) ^ (e - 2)
  0 < d ∧
  if m % 2 = 0 then
    low ≤ dec ∧ dec ≤ high
  else
    low < dec ∧ dec < high

instance (fmt : FpFormat) (raw : Nat) (d : Nat) (k : Int) :
    Decidable (InRyuInterval fmt raw d k) := by
  unfold InRyuInterval
  infer_instance

/-- `binary64` specialization of `InRyuInterval` (Option B). -/
abbrev InRyuInterval64 (x : BitVec 64) (d : Nat) (k : Int) : Prop :=
  InRyuInterval fpFormat64 x.toNat d k

/-- `binary32` specialization of `InRyuInterval` (Option B). -/
abbrev InRyuInterval32 (x : BitVec 32) (d : Nat) (k : Int) : Prop :=
  InRyuInterval fpFormat32 x.toNat d k

/-- Repeatedly divide the integer interval `[wl, wh]` and center `vc` by `10` as long as
    `⌈wl / 10⌉ ≤ ⌊wh / 10⌋`, tracking the last removed digit and trailing-zero flag of `vc`. -/
def shrinkInterval10 : Nat → Nat → Nat → Nat → Int → Nat → Bool →
    Nat × Nat × Nat × Int × Nat × Bool
  | 0, wl, vc, wh, k, lastDigit, tz => (wl, vc, wh, k, lastDigit, tz)
  | fuel + 1, wl, vc, wh, k, lastDigit, tz =>
    let nextWl := (wl + 9) / 10
    let nextWh := wh / 10
    if nextWl ≤ nextWh then
      let tz' := tz && (lastDigit == 0)
      shrinkInterval10 fuel nextWl (vc / 10) nextWh (k + 1) (vc % 10) tz'
    else
      (wl, vc, wh, k, lastDigit, tz)

/-- Strip trailing base-10 zeros from `(d, k)` (`d > 0`), incrementing `k` for each zero removed. -/
def stripTrailingZeros10 : Nat → Nat → Int → Nat × Int
  | 0, d, k => (d, k)
  | fuel + 1, d, k =>
    if d > 0 && d % 10 == 0 then
      stripTrailingZeros10 fuel (d / 10) (k + 1)
    else
      (d, k)

/-- Computable shortest-closest decimal selector for a finite non-zero float `raw` in `fmt`.
    Scales the exact rounding interval `[(4m - 1 - mmShift) · 2^(e-2), (4m + 2) · 2^(e-2)]` to
    integers at decimal exponent `k₀ = min(e - 2, 0)`, shrinks by powers of `10` via
    `shrinkInterval10` (with fuel `1200`, exceeding the maximum `752` base-10 digits of `5^1076`
    for `binary64` subnormals), rounds the center to nearest-even inside `[dLow, dHigh]`, and
    strips trailing zeros via `stripTrailingZeros10`. -/
def chooseDecimal (fmt : FpFormat) (raw : Nat) : Nat × Int :=
  let xMag := absRaw fmt raw
  let (_, exp, frac) := fmt.unpackRaw xMag
  let (_, m, e) := fmt.unpackFinite xMag
  let mmShift : Nat := if frac == 0 && exp > 1 then 0 else 1
  let ul : Nat := 4 * m - 1 - mmShift
  let uc : Nat := 4 * m
  let uh : Nat := 4 * m + 2
  let e2 : Int := e - 2
  let (vl, vc, vh, k0) : Nat × Nat × Nat × Int :=
    if e2 ≥ 0 then
      let scale := 2 ^ e2.toNat
      (ul * scale, uc * scale, uh * scale, 0)
    else
      let scale := 5 ^ (-e2).toNat
      (ul * scale, uc * scale, uh * scale, e2)
  let (wl, wh) : Nat × Nat :=
    if m % 2 == 0 then (vl, vh) else (vl + 1, vh - 1)
  let (dLow, qc, dHigh, k1, lastDigit, tz) :=
    shrinkInterval10 1200 wl vc wh k0 0 true
  let roundUp : Bool :=
    if qc < dLow then true
    else if qc ≥ dHigh then false
    else if lastDigit > 5 then true
    else if lastDigit < 5 then false
    else if !tz then true
    else qc % 2 == 1
  let d0 := if roundUp then qc + 1 else qc
  stripTrailingZeros10 32 d0 k1

/-- `binary64` specialization of `chooseDecimal`. -/
def chooseDecimal64 (x : BitVec 64) : Nat × Int :=
  chooseDecimal fpFormat64 x.toNat

/-- `binary32` specialization of `chooseDecimal`. -/
def chooseDecimal32 (x : BitVec 32) : Nat × Int :=
  chooseDecimal fpFormat32 x.toNat

/-- Computable reference renderer for `ryu::Buffer::format` parameterized by `rfmt : RyuFormat`. -/
def renderFloat (rfmt : RyuFormat) (raw : Nat) : List (BitVec 8) :=
  let (sign, _, _) := rfmt.fp.unpackRaw raw
  if rfmt.fp.isNaNRaw raw then
    ascii!"NaN"
  else if rfmt.fp.isInfRaw raw then
    if sign then ascii!"-inf" else ascii!"inf"
  else if rfmt.fp.isZeroRaw raw then
    if sign then ascii!"-0.0" else ascii!"0.0"
  else
    let (d, k) := chooseDecimal rfmt.fp raw
    ryuLayout rfmt sign d k

/-- Trusted computable reference function for `ryu::Buffer::format::<f64>`:
    maps any 64-bit `f64` bit pattern `x` to the exact ASCII bytes emitted by `ryu`. -/
def render64 (x : BitVec 64) : List (BitVec 8) :=
  renderFloat ryuFormat64 x.toNat

/-- Trusted computable reference function for `ryu::Buffer::format::<f32>`:
    maps any 32-bit `f32` bit pattern `x` to the exact ASCII bytes emitted by `ryu`. -/
def render32 (x : BitVec 32) : List (BitVec 8) :=
  renderFloat ryuFormat32 x.toNat

end CaseStudies.Ryu
