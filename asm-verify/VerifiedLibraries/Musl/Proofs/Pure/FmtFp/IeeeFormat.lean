/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes

/-!
# Exact IEEE-754 Shortest Round-Trip `%.*g` Decimal Formatting (`VerifiedLibraries.Musl.Pure.FmtFp`)

Pure Lean 4 IEEE-754 decimal normalization, round-to-nearest-even digit extraction, C99/musl
`%.*g` formatting, and shortest round-trip formatting for `binary16`, `bfloat16`, `binary32`,
`binary64`, and `binary128` using exact arbitrary-precision `Nat` arithmetic.

Imports **only** `AsmCore.Pure.Bytes` (`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure.FmtFp

public section

/-! ## 1. ASCII & Base-`B` Formatting Helpers -/

/-- Encode an ASCII string into a list of bytes. -/
@[expose] def bytesOfAscii (s : String) : List (BitVec 8) :=
  AsmCore.Process.bytesOfString s

/-- Format a natural number `v` in base `base` (`2 ≤ base ≤ 16`) with minimum zero-padded width
    `padLen`. -/
@[expose] def natToBaseBytes (v base padLen : Nat) : List (BitVec 8) :=
  let b := if base < 2 then 10 else base
  let rec go (fuel : Nat) (cur : Nat) (acc : List (BitVec 8)) : List (BitVec 8) :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      let d := cur % b
      let ch := if d < 10 then BitVec.ofNat 8 (0x30 + d) else BitVec.ofNat 8 (0x61 + (d - 10))
      let next := cur / b
      if next == 0 then ch :: acc
      else go fuel' next (ch :: acc)
  let raw := go (Nat.log2 v + 2) v []
  let pad := if raw.length < padLen then List.replicate (padLen - raw.length) 0x30#8 else []
  pad ++ raw

/-! ## 2. IEEE-754 Decimal Formatting Formats & Operations -/

/-- IEEE-754 binary floating-point format parameters with shortest round-trip precision bounds. -/
structure IeeeFormat where
  expBits   : Nat
  sigBits   : Nat
  bias      : Int
  dig       : Nat
  precBound : Nat
  deriving DecidableEq, Repr, Inhabited

/-- IEEE-754 single-precision (`binary32`) format parameters. -/
@[expose] def f32Fmt : IeeeFormat :=
  { expBits := 8, sigBits := 23, bias := 127, dig := 6, precBound := 9 }

/-- IEEE-754 double-precision (`binary64`) format parameters. -/
@[expose] def f64Fmt : IeeeFormat :=
  { expBits := 11, sigBits := 52, bias := 1023, dig := 15, precBound := 17 }

/-- IEEE-754 quadruple-precision (`binary128`) format parameters. -/
@[expose] def f128Fmt : IeeeFormat :=
  { expBits := 15, sigBits := 112, bias := 16383, dig := 33, precBound := 36 }

/-- Convert IEEE-754 `binary16` bits (`_Float16`) to `binary32` bits (`float`),
    matching AArch64 `fcvt s0, h0` (standard quiet NaN propagation). -/
@[expose] def f16ToF32Bits (bits : Nat) : Nat :=
  let sign := ((bits >>> 15) &&& 1) <<< 31
  let exp  := (bits >>> 10) &&& 0x1f
  let frac := bits &&& 0x03ff
  if exp == 0 then
    if frac == 0 then sign
    else
      let rec norm (fuel : Nat) (f : Nat) (e : Nat) : Nat × Nat :=
        match fuel with
        | 0 => (f, e)
        | fuel' + 1 =>
          if (f &&& 0x0400) == 0 then norm fuel' (f <<< 1) (e - 1)
          else (f, e)
      let (f', e') := norm 11 frac (127 - 14)
      let mant := (f' &&& 0x03ff) <<< 13
      sign ||| (e' <<< 23) ||| mant
  else if exp == 0x1f then
    if frac == 0 then sign ||| (0xff <<< 23)
    else sign ||| (0xff <<< 23) ||| (1 <<< 22) ||| (frac <<< 13)
  else
    let e := exp + (127 - 15)
    sign ||| (e <<< 23) ||| (frac <<< 13)

/-- Convert brain float16 (`__bf16`) to `binary32` bits (`float`). -/
@[expose] def bf16ToF32Bits (bits : Nat) : Nat :=
  (bits &&& 0xffff) <<< 16

/-- Extract exact normalized `(num, den, exp10)` such that `1 ≤ num / den < 10` and
    `m * 2^e == (num / den) * 10^exp10` for `m > 0`. -/
@[expose] def normalizeDecimal (m : Nat) (e : Int) : Nat × Nat × Int :=
  let num0 := if e ≥ 0 then m * (2 ^ e.toNat) else m
  let den0 := if e ≥ 0 then 1 else 2 ^ (-e).toNat
  let log2Floor : Int := Int.ofNat (Nat.log2 m) + e
  let exp10_0 : Int := Int.fdiv (log2Floor * 78913) 262144
  let (num1, den1) :=
    if exp10_0 > 0 then (num0, den0 * (10 ^ exp10_0.toNat))
    else if exp10_0 < 0 then (num0 * (10 ^ (-exp10_0).toNat), den0)
    else (num0, den0)
  let rec scaleUp : Nat → Nat → Nat → Int → Nat × Nat × Int
    | 0, num, den, exp10 => (num, den, exp10)
    | fuel + 1, num, den, exp10 =>
      if num < den then scaleUp fuel (num * 10) den (exp10 - 1)
      else (num, den, exp10)
  let rec scaleDown : Nat → Nat → Nat → Int → Nat × Nat × Int
    | 0, num, den, exp10 => (num, den, exp10)
    | fuel + 1, num, den, exp10 =>
      if num ≥ 10 * den then scaleDown fuel num (den * 10) (exp10 + 1)
      else (num, den, exp10)
  let (num2, den2, exp10_2) := scaleUp 16 num1 den1 exp10_0
  scaleDown 16 num2 den2 exp10_2

/-- Given normalized `(num, den, exp10)` with `1 ≤ num / den < 10`, compute `prec` decimal
    digits rounded to nearest-even, returning `(digits, adjustedExp10)`. -/
@[expose] def roundDecimalDigits (numIn den : Nat) (exp10In : Int) (prec : Nat) :
    List Nat × Int :=
  let rec extract (k num : Nat) (revDigits : List Nat) : List Nat × Nat :=
    match k with
    | 0 => (revDigits, num)
    | k' + 1 =>
      let d := num / den
      let rem := num % den
      extract k' (rem * 10) (d :: revDigits)
  let (revDigits, rem10) := extract prec numIn []
  let lastDig := revDigits.headD 0
  let roundUp :=
    if rem10 > 5 * den then true
    else if rem10 < 5 * den then false
    else (lastDig % 2) == 1
  if !roundUp then
    (revDigits.reverse, exp10In)
  else
    let rec addCarry (carry : Bool) : List Nat → Bool × List Nat
      | [] => (carry, [])
      | d :: rest =>
        if carry then
          if d == 9 then
            let (c', r') := addCarry true rest
            (c', 0 :: r')
          else
            let (c', r') := addCarry false rest
            (c', (d + 1) :: r')
        else
          (false, d :: rest)
    let (carryOut, revRounded) := addCarry true revDigits
    if carryOut then
      (1 :: List.replicate (prec - 1) 0, exp10In + 1)
    else
      (revRounded.reverse, exp10In)

/-- Check whether decimal value `digits * 10^(exp10 - (digits.length - 1))` rounds back
    under IEEE-754 round-to-nearest-even to the exact float `(rawExp, m, e)` in `fmt`. -/
@[expose] def decimalRoundtripsToIeee (digits : List Nat) (exp10 : Int) (rawExp : Nat)
    (m : Nat) (e : Int) (fmt : IeeeFormat) : Bool :=
  let dVal := digits.foldl (fun acc d => acc * 10 + d) 0
  let pow10 : Int := exp10 - Int.ofNat (digits.length - 1)
  let isEven := (m % 2) == 0
  let isBinadeBoundary := rawExp > 1 && m == (1 <<< fmt.sigBits)
  let cmpWithPow2 (boundM : Nat) (boundE : Int) : Ordering :=
    let lhs1 := if pow10 ≥ 0 then dVal * (10 ^ pow10.toNat) else dVal
    let rhs1 := if pow10 < 0 then boundM * (10 ^ (-pow10).toNat) else boundM
    let lhs2 := if boundE < 0 then lhs1 * (2 ^ (-boundE).toNat) else lhs1
    let rhs2 := if boundE ≥ 0 then rhs1 * (2 ^ boundE.toNat) else rhs1
    compare lhs2 rhs2
  let loOrd :=
    if isBinadeBoundary then cmpWithPow2 (4 * m - 1) (e - 2)
    else cmpWithPow2 (2 * m - 1) (e - 1)
  let hiOrd := cmpWithPow2 (2 * m + 1) (e - 1)
  let loOk := match loOrd with
    | .gt => true
    | .eq => isEven
    | .lt => false
  let hiOk := match hiOrd with
    | .lt => true
    | .eq => isEven
    | .gt => false
  loOk && hiOk

/-- Strip trailing zero digits from a decimal digit list, keeping at least one digit. -/
@[expose] def trimTrailingZeros (digits : List Nat) : List Nat :=
  let rec dropZero : List Nat → List Nat
    | [d] => [d]
    | 0 :: rest => dropZero rest
    | xs => xs
  (dropZero digits.reverse).reverse

/-- Format `(sign, digits, exp10, prec)` using C99/musl `%.*g` rules (no `#` flag, C locale `.`). -/
@[expose] def formatG (sign : Bool) (digits : List Nat) (exp10 : Int) (prec : Nat) :
    List (BitVec 8) :=
  let d := trimTrailingZeros digits
  let digByte (x : Nat) : BitVec 8 := BitVec.ofNat 8 (0x30 + x)
  let signBytes : List (BitVec 8) := if sign then [0x2d#8] else []
  let body : List (BitVec 8) :=
    if exp10 < -4 || exp10 ≥ Int.ofNat prec then
      let mant := match d with
        | [] => [0x30#8]
        | [d0] => [digByte d0]
        | d0 :: rest => digByte d0 :: 0x2e#8 :: rest.map digByte
      let (expSign, absE) := if exp10 ≥ 0 then (0x2b#8, exp10.toNat) else (0x2d#8, (-exp10).toNat)
      let expDigs := natToBaseBytes absE 10 2
      mant ++ [0x65#8, expSign] ++ expDigs
    else if exp10 < 0 then
      bytesOfAscii "0." ++ List.replicate (-exp10 - 1).toNat 0x30#8 ++ d.map digByte
    else
      let intDigits := (exp10 + 1).toNat
      if d.length ≤ intDigits then
        d.map digByte ++ List.replicate (intDigits - d.length) 0x30#8
      else
        (d.take intDigits).map digByte ++ [0x2e#8] ++ (d.drop intDigits).map digByte
  signBytes ++ body

/-- Shortest round-trip `%.*g` decimal formatting for IEEE-754 binary formats. -/
@[expose] def fmtIeeeShortest (bits : Nat) (fmt : IeeeFormat) : List (BitVec 8) :=
  let totalBits := 1 + fmt.expBits + fmt.sigBits
  let sign := ((bits >>> (totalBits - 1)) &&& 1) != 0
  let expMask := (1 <<< fmt.expBits) - 1
  let sigMask := (1 <<< fmt.sigBits) - 1
  let rawExp := (bits >>> fmt.sigBits) &&& expMask
  let rawSig := bits &&& sigMask
  if rawExp == expMask then
    if rawSig != 0 then
      bytesOfAscii (if sign then "-nan" else "nan")
    else
      bytesOfAscii (if sign then "-inf" else "inf")
  else if rawExp == 0 && rawSig == 0 then
    bytesOfAscii (if sign then "-0" else "0")
  else
    let isSubnormal := rawExp == 0
    let (m, e) : Nat × Int :=
      if isSubnormal then
        (rawSig, 1 - fmt.bias - Int.ofNat fmt.sigBits)
      else
        ((1 <<< fmt.sigBits) ||| rawSig, Int.ofNat rawExp - fmt.bias - Int.ofNat fmt.sigBits)
    let (num, den, exp10Base) := normalizeDecimal m e
    let startPrec := if isSubnormal then 1 else fmt.dig
    let rec tryPrec (prec : Nat) (steps : Nat) : List (BitVec 8) :=
      let (digits, exp10) := roundDecimalDigits num den exp10Base prec
      match steps with
      | 0 => formatG sign digits exp10 prec
      | steps' + 1 =>
        if prec ≥ fmt.precBound || decimalRoundtripsToIeee digits exp10 rawExp m e fmt then
          formatG sign digits exp10 prec
        else
          tryPrec (prec + 1) steps'
    tryPrec startPrec (fmt.precBound - startPrec)

/-- Shortest round-trip formatting for IEEE-754 `binary16`. -/
@[expose] def formatF16 (bits : Nat) : List (BitVec 8) :=
  fmtIeeeShortest (f16ToF32Bits (bits &&& 0xffff)) f32Fmt

/-- Shortest round-trip formatting for `bfloat16`. -/
@[expose] def formatBf16 (bits : Nat) : List (BitVec 8) :=
  fmtIeeeShortest (bf16ToF32Bits (bits &&& 0xffff)) f32Fmt

/-- Shortest round-trip formatting for IEEE-754 `binary32`. -/
@[expose] def formatF32 (bits : Nat) : List (BitVec 8) :=
  fmtIeeeShortest (bits &&& 0xffffffff) f32Fmt

/-- Shortest round-trip formatting for IEEE-754 `binary64`. -/
@[expose] def formatF64 (bits : Nat) : List (BitVec 8) :=
  fmtIeeeShortest (bits &&& 0xffffffffffffffff) f64Fmt

/-- Shortest round-trip formatting for IEEE-754 `binary128`. -/
@[expose] def formatF128 (bits : Nat) : List (BitVec 8) :=
  fmtIeeeShortest bits f128Fmt

end

end VerifiedLibraries.Musl.Pure.FmtFp
