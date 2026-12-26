/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure
public import VerifiedLibraries.Musl.Proofs.Pure.Math

/-!
# Pure IEEE-754 `binary128` (`long double`) Models (`VerifiedLibraries.Musl.Proofs.Pure.F128`)

ISA-free, kernel-reducible pure mathematical models for IEEE-754 `binary128` (`BitVec 128`)
classification, comparisons, widening/narrowing and 32-bit integer conversions, `frexpl` /
`scalbnl`, and RNE arithmetic (`__addtf3`, `__subtf3`, `__multf3`, `__divtf3`, `fmodf128`),
matching Zig 0.17.1 `compiler_rt` and musl `long double` semantics on AArch64.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Musl.Proofs.Pure.Math`
(`pure-import-boundary`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

public section

/-! ## 1. IEEE-754 `binary128` Format & Constants -/

/-- IEEE-754 quadruple-precision (`binary128`: 15 exponent bits, 112 fraction bits). -/
@[expose] def fpFormat128 : AsmCore.FpFormat := { expBits := 15, fracBits := 112 }

/-- Canonical quiet NaN in `binary128` (`0x7fff800000000000_0000000000000000`). -/
@[expose] def f128DefaultQNaN : BitVec 128 := 0x7fff800000000000#64 ++ 0#64

/-- Positive zero (`+0.0L`). -/
@[expose] def f128PosZero : BitVec 128 := 0#128

/-- Negative zero (`-0.0L`). -/
@[expose] def f128NegZero : BitVec 128 := 0x8000000000000000#64 ++ 0#64

/-- Positive infinity (`+∞L`). -/
@[expose] def f128PosInf : BitVec 128 := 0x7fff000000000000#64 ++ 0#64

/-- Negative infinity (`-∞L`). -/
@[expose] def f128NegInf : BitVec 128 := 0xffff000000000000#64 ++ 0#64

/-- Positive one (`+1.0L`). -/
@[expose] def f128One : BitVec 128 := 0x3fff000000000000#64 ++ 0#64

/-! ## 2. Bit Operations, Classification & Comparisons -/

/-- Sign bit of `x` (`true` iff bit 127 is set). -/
@[expose] def f128Sign (x : BitVec 128) : Bool :=
  x.toNat ≥ 2 ^ 127

/-- Clear bit 127 (`|x|`). -/
@[expose] def f128Abs (x : BitVec 128) : BitVec 128 :=
  x &&& 0x7fffffffffffffffffffffffffffffff#128

/-- Flip bit 127 (`-x`). -/
@[expose] def f128Neg (x : BitVec 128) : BitVec 128 :=
  x ^^^ (0x8000000000000000#64 ++ 0#64)

/-- Combine magnitude of `x` with sign bit of `y` (`copysignl`). -/
@[expose] def f128Copysign (x y : BitVec 128) : BitVec 128 :=
  f128Abs x ||| (y &&& 0x80000000000000000000000000000000#128)

/-- 15-bit biased exponent (`bits [126:112]`). -/
@[expose] def f128Exp (x : BitVec 128) : BitVec 15 :=
  x.extractLsb' 112 15

/-- 112-bit trailing significand (`bits [111:0]`). -/
@[expose] def f128Mant (x : BitVec 128) : BitVec 112 :=
  x.extractLsb' 0 112

/-- True iff `x` is a `binary128` NaN (`exp = 0x7fff ∧ mant ≠ 0`). -/
@[expose] def f128IsNaN (x : BitVec 128) : Bool :=
  f128Exp x == 0x7fff#15 && f128Mant x != 0#112

/-- True iff `x` is `+0.0L` or `-0.0L`. -/
@[expose] def f128IsZero (x : BitVec 128) : Bool :=
  f128Abs x == 0#128

/-- True iff `x` is `+∞L` or `-∞L`. -/
@[expose] def f128IsInf (x : BitVec 128) : Bool :=
  f128Exp x == 0x7fff#15 && f128Mant x == 0#112

/-- musl `__fpclassifyl` class code:
    `0 = FP_NAN`, `1 = FP_INFINITE`, `2 = FP_ZERO`, `3 = FP_SUBNORMAL`, `4 = FP_NORMAL`. -/
@[expose] def f128Classify (x : BitVec 128) : BitVec 64 :=
  if f128Exp x == 0#15 then
    if f128Mant x == 0#112 then 2#64 else 3#64
  else if f128Exp x == 0x7fff#15 then
    if f128Mant x == 0#112 then 1#64 else 0#64
  else
    4#64

/-- Strict IEEE-754 total-value `<` on non-NaN `binary128` numbers (`-0` and `+0` are equal). -/
@[expose] def f128Lt (a b : BitVec 128) : Bool :=
  if f128IsZero a && f128IsZero b then false
  else match f128Sign a, f128Sign b with
  | true, false  => true
  | false, true  => false
  | false, false => a < b
  | true, true   => b < a

/-- `compiler_rt` `__cmptf2` / `__eqtf2` / `__netf2` / `__lttf2` / `__letf2` result (`w0`):
    returns `1` on NaN (unordered), `0` if equal (including `±0`), `-1` if `a < b`, `1` if `a > b`. -/
@[expose] def f128CmpLe (a b : BitVec 128) : BitVec 32 :=
  if f128IsNaN a || f128IsNaN b then 1#32
  else if f128IsZero a && f128IsZero b then 0#32
  else if a == b then 0#32
  else if f128Lt a b then (-1#32)
  else 1#32

/-- `compiler_rt` `__getf2` result (`w0`):
    returns `-1` on NaN (unordered), `0` if equal (including `±0`), `-1` if `a < b`, `1` if `a > b`. -/
@[expose] def f128CmpGe (a b : BitVec 128) : BitVec 32 :=
  if f128IsNaN a || f128IsNaN b then (-1#32)
  else f128CmpLe a b

/-- `compiler_rt` `__unordtf2(a, b)` result (`x0`): `1` iff either operand is NaN, else `0`. -/
@[expose] def f128Unord (a b : BitVec 128) : BitVec 64 :=
  if f128IsNaN a || f128IsNaN b then 1#64 else 0#64

/-! ## 3. Widening, Narrowing & 32-Bit Integer Conversions -/

/-- Exact widening conversion from IEEE-754 `binary64` to `binary128` (`__extenddftf2`).
    Normalizes `binary64` subnormals, re-biases normal exponents (`+15360`), and preserves sign
    and payload on infinities and NaNs without quieting signaling NaNs. -/
@[expose] def f64ToF128 (d : BitVec 64) : BitVec 128 :=
  let sign128 : BitVec 128 := if d.msb then (1#128 <<< 127) else 0#128
  let exp := (d.extractLsb' 52 11).toNat
  let mant := (d.extractLsb' 0 52).toNat
  if exp == 0 then
    if mant == 0 then sign128
    else
      let k := Nat.log2 mant
      sign128 ||| BitVec.ofNat 128 ((15309 + k) * 2 ^ 112 + (mant - 2 ^ k) * 2 ^ (112 - k))
  else if exp == 2047 then
    sign128 ||| BitVec.ofNat 128 (0x7fff * 2 ^ 112 + mant * 2 ^ 60)
  else
    sign128 ||| BitVec.ofNat 128 ((exp + 15360) * 2 ^ 112 + mant * 2 ^ 60)

/-- Exact widening conversion from IEEE-754 `binary32` to `binary128` (`__extendsftf2`).
    Normalizes `binary32` subnormals, re-biases normal exponents (`+16256`), and preserves sign
    and payload on infinities and NaNs without quieting signaling NaNs. -/
@[expose] def f32ToF128 (s : BitVec 32) : BitVec 128 :=
  let sign128 : BitVec 128 := if s.msb then (1#128 <<< 127) else 0#128
  let exp := (s.extractLsb' 23 8).toNat
  let mant := (s.extractLsb' 0 23).toNat
  if exp == 0 then
    if mant == 0 then sign128
    else
      let k := Nat.log2 mant
      sign128 ||| BitVec.ofNat 128 ((16234 + k) * 2 ^ 112 + (mant - 2 ^ k) * 2 ^ (112 - k))
  else if exp == 255 then
    sign128 ||| BitVec.ofNat 128 (0x7fff * 2 ^ 112 + mant * 2 ^ 89)
  else
    sign128 ||| BitVec.ofNat 128 ((exp + 16256) * 2 ^ 112 + mant * 2 ^ 89)

/-- IEEE-754 `binary128` → `binary64` round-to-nearest-even narrowing (`__trunctfdf2`). -/
@[expose] def f128ToF64 (x : BitVec 128) : BitVec 64 :=
  let lo := x.extractLsb' 0 64
  let hi := x.extractLsb' 64 64
  let sign64 := hi &&& 0x8000000000000000#64
  let absHi := hi &&& 0x7fffffffffffffff#64
  let exp := (absHi >>> 48).toNat
  if 15361 ≤ exp ∧ exp ≤ 17406 then
    let top := (absHi <<< 4) ||| (lo >>> 60)
    let base := top + 0x4000000000000000#64
    let rem := lo &&& 0x0fffffffffffffff#64
    let mag :=
      if (0x0800000000000000#64 : BitVec 64) < rem then base + 1#64
      else if rem = 0x0800000000000000#64 then base + (top &&& 1#64)
      else base
    mag ||| sign64
  else if 0x7fff000000000000#64 < absHi ∨ (absHi = 0x7fff000000000000#64 ∧ lo ≠ 0#64) then
    let payload := ((absHi <<< 4) ||| (lo >>> 60)) &&& 0x0007ffffffffffff#64
    (0x7ff8000000000000#64 ||| payload) ||| sign64
  else if 17407 ≤ exp then
    0x7ff0000000000000#64 ||| sign64
  else if exp < 15249 then
    sign64
  else
    let sig128 : BitVec 128 := (0x0001000000000000#64 ||| (hi &&& 0x0000ffffffffffff#64)) ++ lo
    let k := (15361 - exp) + 60
    let q := sig128.toNat / 2 ^ k
    let rem := sig128.toNat % 2 ^ k
    let half := 2 ^ (k - 1)
    let inc := if half < rem ∨ (rem = half ∧ q % 2 = 1) then 1 else 0
    BitVec.ofNat 64 (q + inc) ||| sign64

/-- IEEE-754 `binary128` → `binary32` round-to-nearest-even narrowing (`__trunctfsf2`). -/
@[expose] def f128ToF32 (x : BitVec 128) : BitVec 32 :=
  let lo := x.extractLsb' 0 64
  let hi := x.extractLsb' 64 64
  let sign32 := BitVec.truncate 32 (hi >>> 32) &&& 0x80000000#32
  let absHi := hi &&& 0x7fffffffffffffff#64
  let exp := (absHi >>> 48).toNat
  if 16257 ≤ exp ∧ exp ≤ 16510 then
    let top32 := BitVec.truncate 32 (absHi >>> 25)
    let base := top32 + 0x40000000#32
    let remHi := absHi &&& 0x01ffffff#64
    let gtHalf := (0x01000000#64 : BitVec 64) < remHi ∨ (remHi = 0x01000000#64 ∧ lo ≠ 0#64)
    let eqHalf := remHi = 0x01000000#64 ∧ lo = 0#64
    let mag :=
      if gtHalf then base + 1#32
      else if eqHalf then base + (top32 &&& 1#32)
      else base
    mag ||| sign32
  else if 0x7fff000000000000#64 < absHi ∨ (absHi = 0x7fff000000000000#64 ∧ lo ≠ 0#64) then
    let payload := BitVec.truncate 32 ((absHi >>> 25) &&& 0x003fffff#64)
    (0x7fc00000#32 ||| payload) ||| sign32
  else if 16511 ≤ exp then
    0x7f800000#32 ||| sign32
  else if exp < 16145 then
    sign32
  else
    let sig128 : BitVec 128 := (0x0001000000000000#64 ||| (hi &&& 0x0000ffffffffffff#64)) ++ lo
    let k := (16257 - exp) + 89
    let q := sig128.toNat / 2 ^ k
    let rem := sig128.toNat % 2 ^ k
    let half := 2 ^ (k - 1)
    let inc := if half < rem ∨ (rem = half ∧ q % 2 = 1) then 1 else 0
    BitVec.ofNat 32 (q + inc) ||| sign32

/-- Exact conversion from unsigned 32-bit integer `u` to IEEE-754 `binary128` (`__floatunsitf`). -/
@[expose] def f128OfUInt32 (u : BitVec 32) : BitVec 128 :=
  if u == 0#32 then 0#128
  else
    let k := Nat.log2 u.toNat
    BitVec.ofNat 128 ((16383 + k) * 2 ^ 112 + (u.toNat - 2 ^ k) * 2 ^ (112 - k))

/-- Exact conversion from signed two's-complement 32-bit integer `s` to IEEE-754 `binary128`
    (`__floatsitf`). -/
@[expose] def f128OfInt32 (s : BitVec 32) : BitVec 128 :=
  if s == 0#32 then 0#128
  else
    let mag : BitVec 32 := if s.msb then -s else s
    (if s.msb then (1#128 <<< 127) else 0#128) ||| f128OfUInt32 mag

/-- Saturating truncation from IEEE-754 `binary128` to unsigned 32-bit integer matching Zig 0.17.1
    `compiler_rt` `__fixunstfsi`:
    returns `0` for negative values (including `-NaN`) and `exp < 16383`, saturates to
    `0xffffffff` for non-negative values with `exp ≥ 16415` (including `+∞` and `+NaN`), and
    truncates toward zero otherwise. -/
@[expose] def f128ToUInt32 (x : BitVec 128) : BitVec 32 :=
  if f128Sign x || decide ((f128Exp x).toNat < 16383) then 0#32
  else if decide ((f128Exp x).toNat ≥ 16415) then 0xffffffff#32
  else BitVec.ofNat 32 ((2 ^ 112 + (f128Mant x).toNat) / 2 ^ (112 - ((f128Exp x).toNat - 16383)))

/-- Saturating truncation from IEEE-754 `binary128` to signed 32-bit integer matching Zig 0.17.1
    `compiler_rt` `__fixtfsi`:
    returns `0` for `exp < 16383`, saturates to `INT32_MIN` (`0x80000000`) / `INT32_MAX`
    (`0x7fffffff`) according to sign for `exp ≥ 16414` (including `±∞` and `±NaN`), and truncates
    toward zero otherwise. -/
@[expose] def f128ToInt32 (x : BitVec 128) : BitVec 32 :=
  if decide ((f128Exp x).toNat < 16383) then 0#32
  else if decide ((f128Exp x).toNat ≥ 16414) then
    if f128Sign x then 0x80000000#32 else 0x7fffffff#32
  else
    let mag := BitVec.ofNat 32
      ((2 ^ 112 + (f128Mant x).toNat) / 2 ^ (112 - ((f128Exp x).toNat - 16383)))
    if f128Sign x then -mag else mag

/-! ## 4. `frexpl` & `scalbnl` Models -/

/-- Replace the 15-bit exponent field of a `binary128` value with `0x3ffe` (`0.5 ≤ |ret| < 1`). -/
@[expose] def f128SetExp3ffe (x : BitVec 128) : BitVec 128 :=
  let lo := x.extractLsb' 0 64
  let hi := x.extractLsb' 64 64
  ((hi &&& 0x8000ffffffffffff#64) ||| 0x3ffe000000000000#64) ++ lo

/-- Pure model of Zig 0.17.1 `frexpl(long double x, int *e)` returning `(mant, expWord)`.
    Writes `0` to `*e` and returns `x` on NaN, `±∞`, and `±0.0L`; normalizes subnormals directly
    via leading-zero count without calling `__multf3`. -/
@[expose] def frexplModel (x : BitVec 128) : BitVec 128 × BitVec 32 :=
  let exp := (f128Exp x).toNat
  let mant := (f128Mant x).toNat
  if exp == 0x7fff then
    (x, 0#32)
  else if exp == 0 then
    if mant == 0 then
      (x, 0#32)
    else
      let k := Nat.log2 mant
      let sign128 : BitVec 128 := if f128Sign x then (1#128 <<< 127) else 0#128
      let newMant := (mant - 2 ^ k) * 2 ^ (112 - k)
      let res := sign128 ||| BitVec.ofNat 128 (0x3ffe * 2 ^ 112 + newMant)
      (res, BitVec.ofInt 32 ((k : Int) - 16493))
  else
    (f128SetExp3ffe x, BitVec.ofNat 32 exp - 16382#32)

/-- Biased `binary128` power of two `2^(biasedExp - 16383)` as raw IEEE-754 bits. -/
@[expose] def pow2F128Bits (biasedExp : BitVec 32) : BitVec 128 :=
  (BitVec.zeroExtend 64 (biasedExp.extractLsb' 0 16) <<< 48) ++ 0#64

/-- Pure model of musl `scalbnl(long double x, int n)` parameterized by `mulFn` (`__multf3`). -/
@[expose] def scalbnlModel (mulFn : BitVec 128 → BitVec 128 → BitVec 128)
    (x : BitVec 128) (n : BitVec 32) : BitVec 128 :=
  let cPos : BitVec 128 := 0x7ffe000000000000#64 ++ 0#64
  let cNeg : BitVec 128 := 0x0072000000000000#64 ++ 0#64
  if 16383 < n.toInt then
    let x1 := mulFn x cPos
    let n1 := n - 16383#32
    if 16383 < n1.toInt then
      let x2 := mulFn x1 cPos
      let n2 := if (n - 32766#32).toInt ≤ 16383 then n - 32766#32 else 16383#32
      mulFn x2 (pow2F128Bits (n2 + 16383#32))
    else
      mulFn x1 (pow2F128Bits (n1 + 16383#32))
  else if -16382 ≤ n.toInt then
    mulFn x (pow2F128Bits (n + 16383#32))
  else
    let x1 := mulFn x cNeg
    let n1 := n + 16269#32
    if -16382 ≤ n1.toInt then
      mulFn x1 (pow2F128Bits (n1 + 16383#32))
    else
      let x2 := mulFn x1 cNeg
      let n2 := if -16382 ≤ (n + 32538#32).toInt then n + 32538#32 else BitVec.ofInt 32 (-16382)
      mulFn x2 (pow2F128Bits (n2 + 16383#32))

/-! ## 5. IEEE-754 `binary128` Arithmetic & Result Equivalence -/

/-- Exact IEEE-754 `binary128` addition (`.RNE`). -/
@[expose] def f128Add (a b : BitVec 128) : BitVec 128 :=
  fpAddRN fpFormat128 a b

/-- Exact IEEE-754 `binary128` subtraction (`.RNE`). -/
@[expose] def f128Sub (a b : BitVec 128) : BitVec 128 :=
  fpSubRN fpFormat128 a b

/-- Exact IEEE-754 `binary128` multiplication (`.RNE`). -/
@[expose] def f128Mul (a b : BitVec 128) : BitVec 128 :=
  fpMulRN fpFormat128 a b

/-- Exact IEEE-754 `binary128` division (`.RNE`). -/
@[expose] def f128Div (a b : BitVec 128) : BitVec 128 :=
  fpDivRN fpFormat128 a b

/-- Exact IEEE-754 `binary128` `fmodl(a, b)` (remainder of `a / b` truncated toward zero,
    sign of `a`). -/
@[expose] def f128Fmod (a b : BitVec 128) : BitVec 128 :=
  match fpFormat128.unpackFp a, fpFormat128.unpackFp b with
  | .nan _, _ | _, .nan _ | .inf _, _ | _, .zero _ => f128DefaultQNaN
  | .zero sx, _ => BitVec.ofNat 128 (fpFormat128.packZero sx)
  | .finite _ _ _, .inf _ => a
  | .finite sx mx ex, .finite _ my ey =>
    let emin := min ex ey
    let ax := mx <<< (ex - emin).toNat
    let ay := my <<< (ey - emin).toNat
    let r := ax % ay
    if r == 0 then BitVec.ofNat 128 (fpFormat128.packZero sx)
    else BitVec.ofNat 128 (fpRoundDyadicRN fpFormat128 sx r emin false)

/-- IEEE-754 `binary128` result agreement: bit-exact equality on all non-NaN results, and any
    `binary128` NaN accepted when `expected` is NaN (decoupling NaN payload conventions across
    `compiler_rt` and architectural NaN propagation). -/
@[expose] def F128ResultEq (expected actual : BitVec 128) : Prop :=
  if f128IsNaN expected then f128IsNaN actual = true else actual = expected

/-- Relational IEEE-754 `binary128` `fmodl` specification. -/
@[expose] def F128FmodRel (a b r : BitVec 128) : Prop :=
  F128ResultEq (f128Fmod a b) r

/-- Concrete `scalbnl` model instantiated with `f128Mul`. -/
@[expose] def scalbnlModelStd (x : BitVec 128) (n : BitVec 32) : BitVec 128 :=
  scalbnlModel f128Mul x n

/-! ## 6. Algebraic & Bit-Level Lemmas -/

theorem f128Neg_involutive (x : BitVec 128) : f128Neg (f128Neg x) = x := by
  unfold f128Neg
  rw [BitVec.xor_assoc]
  simp

theorem f128Abs_idempotent (x : BitVec 128) : f128Abs (f128Abs x) = f128Abs x := by
  unfold f128Abs
  rw [BitVec.and_assoc]
  simp

theorem f128Abs_neg (x : BitVec 128) : f128Abs (f128Neg x) = f128Abs x := by
  apply BitVec.eq_of_toNat_eq
  unfold f128Abs f128Neg
  simp only [BitVec.toNat_and, BitVec.toNat_xor]
  have h1 : (0x8000000000000000#64 ++ 0#64).toNat = 2 ^ 127 := by decide
  have h2 : (0x7fffffffffffffffffffffffffffffff#128).toNat = 2 ^ 127 - 1 := by decide
  rw [h1, h2]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 127
  · have hne : 127 ≠ i := by omega
    simp [hi, hne]
  · simp [hi]

theorem f128Copysign_self (x : BitVec 128) : f128Copysign x x = x := by
  apply BitVec.eq_of_toNat_eq
  unfold f128Copysign f128Abs
  simp only [BitVec.toNat_or, BitVec.toNat_and]
  have h1 : (0x7fffffffffffffffffffffffffffffff#128).toNat = 2 ^ 127 - 1 := by decide
  have h2 : (0x80000000000000000000000000000000#128).toNat = 2 ^ 127 := by decide
  rw [h1, h2]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 127
  · have hne : 127 ≠ i := by omega
    simp [hi, hne]
  · by_cases heq : 127 = i
    · subst heq; simp
    · have hlt : x.toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      simp [hi, heq, Nat.testBit_lt_two_pow hlt]

theorem f128Sign_eq_msb (x : BitVec 128) : f128Sign x = x.msb := by
  unfold f128Sign
  rw [BitVec.msb_eq_decide]

theorem f128IsNaN_defaultQNaN : f128IsNaN f128DefaultQNaN = true := by decide
theorem f128IsNaN_posInf : f128IsNaN f128PosInf = false := by decide
theorem f128IsNaN_negInf : f128IsNaN f128NegInf = false := by decide
theorem f128IsNaN_posZero : f128IsNaN f128PosZero = false := by decide
theorem f128IsNaN_negZero : f128IsNaN f128NegZero = false := by decide
theorem f128IsNaN_one : f128IsNaN f128One = false := by decide

theorem f128IsZero_neg (x : BitVec 128) : f128IsZero (f128Neg x) = f128IsZero x := by
  unfold f128IsZero
  rw [f128Abs_neg]

theorem f128Exp_neg (x : BitVec 128) : f128Exp (f128Neg x) = f128Exp x := by
  apply BitVec.eq_of_toNat_eq
  unfold f128Exp f128Neg
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_xor]
  have h1 : (0x8000000000000000#64 ++ 0#64).toNat = 2 ^ 127 := by decide
  rw [h1]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i < 15
  · have hne : 127 ≠ i + 112 := by omega
    simp [hi, hne]
  · simp [hi]

theorem f128Mant_neg (x : BitVec 128) : f128Mant (f128Neg x) = f128Mant x := by
  apply BitVec.eq_of_toNat_eq
  unfold f128Mant f128Neg
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_xor]
  have h1 : (0x8000000000000000#64 ++ 0#64).toNat = 2 ^ 127 := by decide
  rw [h1]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i < 112
  · have hne : 127 ≠ i := by omega
    simp [hi, hne]
  · simp [hi]

theorem f128IsNaN_neg (x : BitVec 128) : f128IsNaN (f128Neg x) = f128IsNaN x := by
  unfold f128IsNaN
  rw [f128Exp_neg, f128Mant_neg]

theorem f128Unord_symm (a b : BitVec 128) : f128Unord a b = f128Unord b a := by
  unfold f128Unord
  rw [Bool.or_comm]

theorem f128Unord_eq_one_iff (a b : BitVec 128) :
    f128Unord a b = 1#64 ↔ f128IsNaN a = true ∨ f128IsNaN b = true := by
  unfold f128Unord
  cases ha : f128IsNaN a <;> cases hb : f128IsNaN b <;> decide

theorem f128ResultEq_refl (x : BitVec 128) : F128ResultEq x x := by
  unfold F128ResultEq
  split <;> simp_all

theorem f128ResultEq_of_eq {expected actual : BitVec 128} (h : actual = expected) :
    F128ResultEq expected actual := by
  subst h
  exact f128ResultEq_refl _

theorem f128ResultEq_of_nan {expected actual : BitVec 128}
    (hExp : f128IsNaN expected = true) (hAct : f128IsNaN actual = true) :
    F128ResultEq expected actual := by
  unfold F128ResultEq
  simp [hExp, hAct]

theorem f128ResultEq_of_not_nan {expected actual : BitVec 128}
    (hExp : f128IsNaN expected = false) (hEq : actual = expected) :
    F128ResultEq expected actual := by
  unfold F128ResultEq
  simp [hExp, hEq]

theorem f128FmodRel_of_eq {a b r : BitVec 128} (h : r = f128Fmod a b) : F128FmodRel a b r :=
  f128ResultEq_of_eq h

theorem f64ToF128_zero : f64ToF128 f64PosZero = f128PosZero := by decide
theorem f64ToF128_one : f64ToF128 f64One = f128One := by decide
theorem f32ToF128_zero : f32ToF128 0#32 = f128PosZero := by decide
theorem f128ToF64_one : f128ToF64 f128One = f64One := by decide
theorem f128OfUInt32_zero : f128OfUInt32 0#32 = f128PosZero := by decide
theorem f128OfInt32_zero : f128OfInt32 0#32 = f128PosZero := by decide

end

end VerifiedLibraries.Musl.Pure
