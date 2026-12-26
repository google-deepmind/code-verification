/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.Pure.Math

/-!
# Pure Musl `scanexp` & `decfloat` Models (`VerifiedLibraries.Musl.Proofs.Pure.Decfloat`)

ISA-free, kernel-reducible pure models of Zig 0.17.1 / musl `scanexp` and `decfloat`
(`src/internal/floatscan.c`), parameterized over `F128Ops` (`__addtf3`, `__subtf3`,
`__multf3`, `__divtf3`, `fmodl`, `scalbnl`) with canonical instantiation `muslF128Ops`.

Imports **only** `VerifiedLibraries.Musl.Proofs.Pure.F128` and
`VerifiedLibraries.Musl.Proofs.Pure.Math`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

public section

/-! ## 1. Abstract `binary128` Operations & Result Types -/

/-- Abstract IEEE-754 `binary128` runtime operations used by `decfloat` and `hexfloat`. -/
structure F128Ops where
  addFn     : BitVec 128 → BitVec 128 → BitVec 128
  subFn     : BitVec 128 → BitVec 128 → BitVec 128
  mulFn     : BitVec 128 → BitVec 128 → BitVec 128
  divFn     : BitVec 128 → BitVec 128 → BitVec 128
  fmodFn    : BitVec 128 → BitVec 128 → BitVec 128
  scalbnlFn : BitVec 128 → BitVec 32 → BitVec 128

/-- Canonical concrete `F128Ops` instantiated with standard IEEE-754 `binary128` models. -/
@[expose] def muslF128Ops : F128Ops :=
  { addFn     := f128Add
    subFn     := f128Sub
    mulFn     := f128Mul
    divFn     := f128Div
    fmodFn    := f128Fmod
    scalbnlFn := scalbnlModelStd }

/-- Pure result of `decfloat`, `hexfloat`, or `__floatscan` on a NUL-terminated buffer. -/
structure FloatscanResult where
  retVal        : BitVec 128
  consumed      : Nat
  errnoOpt      : Option (BitVec 32)
  didResetShlim : Bool
  deriving DecidableEq, Repr

/-! ## 2. Exact IEEE-754 `binary128` & Table Constants -/

/-- Positive zero (`+0.0L`). -/
@[expose] def f128Zero : BitVec 128 := f128PosZero

/-- Canonical quiet NaN (`NAN` in `floatscan.o` `.rodata`). -/
@[expose] def f128QNaN : BitVec 128 := f128DefaultQNaN

/-- `1000000000.0L` (`1e9L`). -/
@[expose] def f128OneE9 : BitVec 128 := 0x401cdcd650000000#64 ++ 0#64

/-- `LDBL_EPSILON = 2^-112`. -/
@[expose] def f128Eps : BitVec 128 := 0x3f8f000000000000#64 ++ 0#64

/-- `LDBL_MIN = 2^-16382`. -/
@[expose] def f128LdblMin : BitVec 128 := 0x0001000000000000#64 ++ 0#64

/-- `LDBL_MAX = (2 - 2^-112) * 2^16383`. -/
@[expose] def f128LdblMax : BitVec 128 := 0x7ffeffffffffffff#64 ++ 0xffffffffffffffff#64

/-- `2 / LDBL_EPSILON = 2^113`. -/
@[expose] def f128Two113 : BitVec 128 := 0x4070000000000000#64 ++ 0#64

/-- `0.5L = 2^-1`. -/
@[expose] def f128Half : BitVec 128 := 0x3ffe000000000000#64 ++ 0#64

/-- `0.25L = 2^-2`. -/
@[expose] def f128Quarter : BitVec 128 := 0x3ffd000000000000#64 ++ 0#64

/-- `0.75L = 3 * 2^-2`. -/
@[expose] def f128ThreeQuarters : BitVec 128 := 0x3ffe800000000000#64 ++ 0#64

/-- `0.0625L = 2^-4 = 1 / 16`. -/
@[expose] def f128Sixteenth : BitVec 128 := 0x3ffb000000000000#64 ++ 0#64

/-- Musl `decfloat.p10s[0..7]` (`10^1 .. 10^8`). -/
@[expose] def decfloatP10s (i : Nat) : BitVec 32 :=
  match i with
  | 0 => 10#32
  | 1 => 100#32
  | 2 => 1000#32
  | 3 => 10000#32
  | 4 => 100000#32
  | 5 => 1000000#32
  | 6 => 10000000#32
  | 7 => 100000000#32
  | _ => 0#32

/-- Musl `decfloat` threshold table `LD_B1B_MAX` (`2^113 - 1` in base `10^9`). -/
@[expose] def decfloatTh (i : Nat) : BitVec 32 :=
  match i with
  | 0 => 10384593#32
  | 1 => 717069655#32
  | 2 => 257060992#32
  | 3 => 658440191#32
  | _ => 0#32

/-- Significand bit precision for `prec = 0` (`float`), `1` (`double`), `2` (`long double`). -/
@[expose] def floatscanBits (prec : Nat) : BitVec 32 :=
  match prec with
  | 0 => 24#32
  | 1 => 53#32
  | _ => 113#32

/-- Minimum subnormal exponent (`*_MIN_EXP - *_MANT_DIG`) for `prec = 0, 1, 2`. -/
@[expose] def floatscanEmin (prec : Nat) : BitVec 32 :=
  match prec with
  | 0 => BitVec.ofInt 32 (-149)
  | 1 => BitVec.ofInt 32 (-1074)
  | _ => BitVec.ofInt 32 (-16494)

/-- Exact conversion from unsigned 32-bit integer to IEEE-754 `binary64`. -/
@[expose] def f64OfUInt32 (u : BitVec 32) : BitVec 64 :=
  if u == 0#32 then 0#64
  else
    let k := Nat.log2 u.toNat
    BitVec.ofNat 64 ((1023 + k) * 2 ^ 52 + (u.toNat - 2 ^ k) * 2 ^ (52 - k))

/-- Exact conversion from signed two's-complement 32-bit integer to IEEE-754 `binary64`
    (`scvtf d0, w0`). -/
@[expose] def f64OfInt32 (s : BitVec 32) : BitVec 64 :=
  if s == 0#32 then 0#64
  else
    let mag : BitVec 32 := if s.msb then -s else s
    (if s.msb then (1#64 <<< 63) else 0#64) ||| f64OfUInt32 mag

/-- Pure `binary64` signed-int multiplication widened to `binary128`
    (`(long double)(sign * rhs)`), used for `sign * 0.0` and rounding nudges (`0.25`, `0.5`, `0.75`). -/
@[expose] def f128SignMulF64 (sign : BitVec 32) (rhsF64 : BitVec 64) : BitVec 128 :=
  f64ToF128 (f64MulArm (f64OfInt32 sign) rhsF64)

/-! ## 3. Pure `scanexp` Model (`floatscan.c` lines 36–60) -/

/-- ASCII decimal digit predicate (`'0'..'9'`). -/
@[expose] def isDecimalDigitByte (b : BitVec 8) : Bool :=
  decide ((b - 0x30#8).toNat ≤ 9)

/-- Accumulate decimal exponent digits matching `scanexp`'s three loops:
    accumulates `10 * acc + d` while `acc < LLONG_MAX / 100` (`92233720368547758`),
    then drains remaining decimal digits without changing `acc`. -/
@[expose] def scanexpAccum (acc : Nat) : List (BitVec 8) → Nat × Nat
  | [] => (acc, 0)
  | b :: rest =>
    if isDecimalDigitByte b then
      let d := (b - 0x30#8).toNat
      let acc' := if acc < 92233720368547758 then 10 * acc + d else acc
      let (res, cnt) := scanexpAccum acc' rest
      (res, cnt + 1)
    else
      (acc, 0)

/-- Pure model of musl's `scanexp(FILE *f, int pok)` over unread buffer bytes `bs`.
    Returns `(exponentOrLlongMin, bytesConsumed)`. -/
@[expose] def scanexpPure (bs : List (BitVec 8)) (pok : BitVec 32) : BitVec 64 × Nat :=
  match bs with
  | [] => (0x8000000000000000#64, 0)
  | b0 :: rest =>
    if b0 = 0x2b#8 ∨ b0 = 0x2d#8 then
      let neg := b0 == 0x2d#8
      match rest with
      | [] => (0x8000000000000000#64, if pok = 0#32 then 1 else 0)
      | b1 :: rest' =>
        if isDecimalDigitByte b1 then
          let (acc, cnt) := scanexpAccum 0 (b1 :: rest')
          (if neg then -BitVec.ofNat 64 acc else BitVec.ofNat 64 acc, 1 + cnt)
        else
          (0x8000000000000000#64, if pok = 0#32 then 1 else 0)
    else if isDecimalDigitByte b0 then
      let (acc, cnt) := scanexpAccum 0 (b0 :: rest)
      (BitVec.ofNat 64 acc, cnt)
    else
      (0x8000000000000000#64, 0)

/-! ## 4. Ring-Buffer Helpers (`KMAX = 2048`, `MASK = 2047`) -/

/-- Read element `i % 2048` of the base-`10^9` ring buffer `x[2048]`. -/
@[expose] def ringGet (arr : List (BitVec 32)) (i : Nat) : BitVec 32 :=
  arr.getD (i % 2048) 0#32

/-- Write element `i % 2048` of the base-`10^9` ring buffer `x[2048]`. -/
@[expose] def ringSet (arr : List (BitVec 32)) (i : Nat) (v : BitVec 32) : List (BitVec 32) :=
  arr.set (i % 2048) v

/-! ## 5. Pure `decfloat` Model (`floatscan.c` lines 63–312) -/

/-- Skip leading `'0'` bytes starting with `c` already read from the stream.
    Returns `(nextByte, consumedFromBs, gotdig)`. -/
@[expose] def decfloatSkipZeros (c : BitVec 8) (gotdig : Bool) :
    List (BitVec 8) → BitVec 8 × Nat × Bool
  | [] => (c, 0, gotdig)
  | b :: rest =>
    if c = 0x30#8 then
      let (c', n, gd) := decfloatSkipZeros b true rest
      (c', n + 1, gd)
    else
      (c, 0, gotdig)

/-- Skip fractional leading `'0'` bytes after `'.'`, decrementing `lrp` per `'0'`.
    Returns `(nextByte, consumedFromBs, lrpDelta, gotdig)`. -/
@[expose] def decfloatSkipFracZeros (c : BitVec 8) (lrp : BitVec 64) (gotdig : Bool) :
    List (BitVec 8) → BitVec 8 × Nat × BitVec 64 × Bool
  | [] => (c, 0, lrp, gotdig)
  | b :: rest =>
    if c = 0x30#8 then
      let (c', n, lrp', gd) := decfloatSkipFracZeros b (lrp - 1#64) true rest
      (c', n + 1, lrp', gd)
    else
      (c, 0, lrp, gotdig)

/-- State of the `decfloat` base-`10^9` digit accumulation loop (`floatscan.c` lines 93–115). -/
structure DecParseState where
  arr      : List (BitVec 32)
  k        : Nat
  j        : Nat
  dc       : BitVec 64
  lrp      : BitVec 64
  lnz      : BitVec 32
  gotdig   : Bool
  gotrad   : Bool
  c        : BitVec 8
  consumed : Nat

/-- Parse significant decimal digits and optional `'.'` into base-`10^9` limbs (`KMAX = 2048`). -/
@[expose] def decfloatParseDigits (st : DecParseState) : List (BitVec 8) → DecParseState
  | [] => st
  | b :: rest =>
    if st.c = 0x2e#8 then
      if st.gotrad then st
      else
        decfloatParseDigits
          { st with lrp := st.dc, gotrad := true, c := b, consumed := st.consumed + 1 }
          rest
    else if isDecimalDigitByte st.c then
      let d : BitVec 32 := BitVec.zeroExtend 32 (st.c - 0x30#8)
      let dc' := st.dc + 1#64
      if st.k < 2045 then
        let lnz' := if st.c = 0x30#8 then st.lnz else BitVec.truncate 32 dc'
        let nv := if st.j = 0 then d else st.arr.getD st.k 0#32 * 10#32 + d
        let arr' := st.arr.set st.k nv
        let j' := st.j + 1
        let (k', j'') := if j' = 9 then (st.k + 1, 0) else (st.k, j')
        decfloatParseDigits
          { st with arr := arr', k := k', j := j'', dc := dc', lnz := lnz',
                    gotdig := true, c := b, consumed := st.consumed + 1 }
          rest
      else
        let (arr', lnz') :=
          if st.c = 0x30#8 then (st.arr, st.lnz)
          else (st.arr.set 2044 (st.arr.getD 2044 0#32 ||| 1#32), 18396#32)
        decfloatParseDigits
          { st with arr := arr', dc := dc', lnz := lnz', c := b, consumed := st.consumed + 1 }
          rest
    else
      st

/-- Align an incomplete final base-`10^9` limb `x[k]` by multiplying by `10^(9 - j)`. -/
@[expose] def decfloatPadPartial (arr : List (BitVec 32)) (k j : Nat) : List (BitVec 32) × Nat :=
  if j = 0 then (arr, k)
  else if j ≤ 8 then
    (arr.set k (arr.getD k 0#32 * decfloatP10s (8 - j)), k + 1)
  else
    (arr, k + 1)

/-- Drop trailing zero limbs from `z` down toward `0` (`for (; !x[z-1]; z--)`). -/
@[expose] def decfloatStripZeros (arr : List (BitVec 32)) : Nat → Nat
  | 0 => 0
  | z + 1 => if arr.getD z 0#32 = 0#32 then decfloatStripZeros arr z else z + 1

/-- Inner loop of radix-point alignment (`floatscan.c` lines 183–192): divide `steps` limbs
    starting at `idx` by `p10`. -/
@[expose] def decfloatAlign9Loop (arr : List (BitVec 32)) (p10 : BitVec 32) (z : Nat)
    (steps idx a : Nat) (rp : BitVec 32) (carry : BitVec 32) :
    List (BitVec 32) × Nat × Nat × BitVec 32 :=
  match steps with
  | 0 =>
    if carry = 0#32 then (arr, a, z, rp)
    else (arr.set z carry, a, z + 1, rp)
  | s + 1 =>
    let cur := arr.getD idx 0#32
    let mul := BitVec.sdiv 1000000000#32 p10
    let q := BitVec.udiv cur p10
    let rem := cur - q * p10
    let nv := q + carry
    let arr' := arr.set idx nv
    let carry' := mul * rem
    let (a', rp') := if nv = 0#32 ∧ idx = a then ((a + 1) % 2048, rp - 9#32) else (a, rp)
    decfloatAlign9Loop arr' p10 z s (idx + 1) a' rp' carry'

/-- Align radix point `rp` to a multiple of 9 (`floatscan.c` lines 179–194). -/
@[expose] def decfloatAlign9 (arr : List (BitVec 32)) (z : Nat) (rp : BitVec 32) :
    List (BitVec 32) × Nat × Nat × BitVec 32 :=
  let remSigned := rp.toInt.tmod 9
  if remSigned = 0 then
    (arr, 0, z, rp)
  else
    let rpm9 : Int := if rp.toInt < 0 then remSigned + 9 else remSigned
    let p10 := decfloatP10s (8 - rpm9).toNat
    let (arr', a', z', rp') := decfloatAlign9Loop arr p10 z z 0 0 rp 0#32
    (arr', a', z', rp' + BitVec.ofInt 32 (9 - rpm9))

/-- Single limb step of the `2^29` upscale inner loop (`floatscan.c` lines 201–208). -/
@[expose] def decfloatMul29Step (x carry : BitVec 32) : BitVec 32 × BitVec 32 :=
  let tmp : BitVec 64 := (BitVec.zeroExtend 64 x <<< 29) + BitVec.zeroExtend 64 carry
  if tmp ≤ 1000000000#64 then
    (BitVec.truncate 32 tmp, 0#32)
  else
    let q : BitVec 32 := BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000))
    let r : BitVec 32 := BitVec.truncate 32 tmp - q * 1000000000#32
    (r, q)

/-- Inner loop of `decfloat` upscale (`floatscan.c` lines 200–211), walking backwards from `z - 1` to `a`. -/
@[expose] def decfloatShiftLeftInner (arr : List (BitVec 32)) (a z : Nat)
    (steps cur : Nat) (carry : BitVec 32) : List (BitVec 32) × Nat × BitVec 32 :=
  match steps with
  | 0 => (arr, z, carry)
  | s + 1 =>
    let (nv, carry') := decfloatMul29Step (ringGet arr cur) carry
    let arr' := ringSet arr cur nv
    let z' := if cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a then cur else z
    if cur = a then (arr', z', carry')
    else decfloatShiftLeftInner arr' a z' s ((cur + 2047) % 2048) carry'

/-- Single outer iteration of `decfloat` upscale (`floatscan.c` lines 197–221). -/
@[expose] def decfloatShiftLeftOnce (arr : List (BitVec 32)) (a z : Nat)
    (rp e2 : BitVec 32) : List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 32 :=
  let ringLen := (z + 2048 - a % 2048) % 2048
  let start := (z + 2047) % 2048
  let (arr1, z1, carry) := decfloatShiftLeftInner arr (a % 2048) (z % 2048) ringLen start 0#32
  let e2' := e2 - 29#32
  if carry = 0#32 then
    (arr1, a % 2048, z1, rp, e2')
  else
    let a' := (a + 2047) % 2048
    let rp' := rp + 9#32
    if z1 = a' then
      let prev := (z1 + 2047) % 2048
      let prev2 := (prev + 2047) % 2048
      let arr2 := ringSet arr1 prev2 (ringGet arr1 prev2 ||| ringGet arr1 prev)
      (ringSet arr2 a' carry, a', prev, rp', e2')
    else
      (ringSet arr1 a' carry, a', z1, rp', e2')

/-- Upscale continuation guard: `rp < 36 ∨ (rp = 36 ∧ x[a] < th[0])`. -/
@[expose] def decfloatNeedShiftLeft (arr : List (BitVec 32)) (a : Nat) (rp : BitVec 32) : Bool :=
  decide (rp.toInt < 36) || (decide (rp = 36#32) && decide ((ringGet arr a).toNat < (decfloatTh 0).toNat))

/-- Bounded-fuel wrapper for `decfloat` upscale loop. -/
@[expose] def decfloatShiftLeftFuel (arr : List (BitVec 32)) (a z : Nat)
    (rp e2 : BitVec 32) : Nat → List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 32
  | 0 => (arr, a, z, rp, e2)
  | fuel + 1 =>
    if decfloatNeedShiftLeft arr a rp then
      let (arr', a', z', rp', e2') := decfloatShiftLeftOnce arr a z rp e2
      decfloatShiftLeftFuel arr' a' z' rp' e2' fuel
    else
      (arr, a, z, rp, e2)

/-- Structurally recursive limb comparison helper for `decfloatNeedShiftRight`. -/
@[expose] def decfloatNeedShiftRightAux (arr : List (BitVec 32)) (a z : Nat)
    (rp : BitVec 32) : Nat → Nat → Bool
  | 0, _ => decide (rp ≠ 36#32)
  | rem + 1, i =>
    let k := (a + i) % 2048
    if k = z % 2048 then decide (rp ≠ 36#32)
    else
      let w := (ringGet arr k).toNat
      let t := (decfloatTh i).toNat
      if w < t then decide (rp ≠ 36#32)
      else if w > t then true
      else decfloatNeedShiftRightAux arr a z rp rem (i + 1)

/-- Downscale continuation guard (`floatscan.c` lines 227–235): true unless `rp == 36` and
    the top 4 limbs `x[a..a+3]` are `≤ LD_B1B_MAX` (`2^113 - 1`). -/
@[expose] def decfloatNeedShiftRight (arr : List (BitVec 32)) (a z : Nat) (rp : BitVec 32) : Bool :=
  decfloatNeedShiftRightAux arr a z rp 4 0

/-- Inner loop of `decfloat` downscale (`floatscan.c` lines 239–248), walking forwards from `a` to `z`. -/
@[expose] def decfloatShiftRightInner (arr : List (BitVec 32)) (a z : Nat)
    (sh : Nat) (mask mul : BitVec 32) (steps cur : Nat)
    (rp carry : BitVec 32) : List (BitVec 32) × Nat × BitVec 32 × BitVec 32 :=
  match steps with
  | 0 => (arr, a, rp, carry)
  | s + 1 =>
    let curVal := ringGet arr cur
    let rem := curVal &&& mask
    let nv := (curVal >>> sh) + carry
    let arr' := ringSet arr cur nv
    let carry' := mul * rem
    let (a', rp') := if nv = 0#32 ∧ cur = a then ((a + 1) % 2048, rp - 9#32) else (a, rp)
    decfloatShiftRightInner arr' a' z sh mask mul s ((cur + 1) % 2048) rp' carry'

/-- Single outer iteration of `decfloat` downscale (`floatscan.c` lines 224–255). -/
@[expose] def decfloatShiftRightOnce (arr : List (BitVec 32)) (a z : Nat)
    (rp e2 : BitVec 32) : List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 32 :=
  let (sh, mask, mul) :=
    if 45 < rp.toInt then (9, 511#32, 1953125#32) else (1, 1#32, 500000000#32)
  let e2' := e2 + BitVec.ofNat 32 sh
  let ringLen := (z + 2048 - a % 2048) % 2048
  let (arr1, a1, rp1, carry) :=
    decfloatShiftRightInner arr (a % 2048) (z % 2048) sh mask mul ringLen (a % 2048) rp 0#32
  if carry = 0#32 then
    (arr1, a1, z % 2048, rp1, e2')
  else
    let zNext := (z + 1) % 2048
    if zNext = a1 then
      let prev := (z + 2047) % 2048
      (ringSet arr1 prev (ringGet arr1 prev ||| 1#32), a1, z % 2048, rp1, e2')
    else
      (ringSet arr1 (z % 2048) carry, a1, zNext, rp1, e2')

/-- Bounded-fuel wrapper for `decfloat` downscale loop. -/
@[expose] def decfloatShiftRightFuel (arr : List (BitVec 32)) (a z : Nat)
    (rp e2 : BitVec 32) : Nat → List (BitVec 32) × Nat × Nat × BitVec 32 × BitVec 32
  | 0 => (arr, a, z, rp, e2)
  | fuel + 1 =>
    if decfloatNeedShiftRight arr a z rp then
      let (arr', a', z', rp', e2') := decfloatShiftRightOnce arr a z rp e2
      decfloatShiftRightFuel arr' a' z' rp' e2' fuel
    else
      (arr, a, z, rp, e2)

/-- Assemble top 4 limbs into `binary128`, apply denormal clamping, bias/tail rounding,
    overflow/underflow `ERANGE` detection, and `scalbnl` (`floatscan.c` lines 257–311). -/
@[expose] def decfloatRound (ops : F128Ops) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign e2 : BitVec 32) : BitVec 128 × Option (BitVec 32) :=
  -- Ensure 4 limbs starting at `a`, zero-padding at `z` if needed
  let i0 := a % 2048
  let (arr0, z0) := if i0 = z % 2048 then (ringSet arr (z % 2048) 0#32, (z + 1) % 2048) else (arr, z % 2048)
  let y0 := ops.addFn (ops.mulFn f128OneE9 f128Zero) (f128OfUInt32 (ringGet arr0 i0))
  let i1 := (a + 1) % 2048
  let (arr1, z1) := if i1 = z0 then (ringSet arr0 z0 0#32, (z0 + 1) % 2048) else (arr0, z0)
  let y1 := ops.addFn (ops.mulFn f128OneE9 y0) (f128OfUInt32 (ringGet arr1 i1))
  let i2 := (a + 2) % 2048
  let (arr2, z2) := if i2 = z1 then (ringSet arr1 z1 0#32, (z1 + 1) % 2048) else (arr1, z1)
  let y2 := ops.addFn (ops.mulFn f128OneE9 y1) (f128OfUInt32 (ringGet arr2 i2))
  let i3 := (a + 3) % 2048
  let (arr3, z3) := if i3 = z2 then (ringSet arr2 z2 0#32, (z2 + 1) % 2048) else (arr2, z2)
  let y3 := ops.addFn (ops.mulFn f128OneE9 y2) (f128OfUInt32 (ringGet arr3 i3))
  let yInit := ops.mulFn y3 (f128OfInt32 sign)
  let e2Plus113 : BitVec 32 := e2 + 113#32
  let bitsSub : BitVec 32 := e2Plus113 - emin
  let (bits', denormal0) :=
    if bitsSub.toInt < bits.toInt then
      (if bitsSub.msb then 0#32 else bitsSub, true)
    else
      (bits, false)
  let (yPre, frac0, bias) :=
    if bits'.toInt < 113 then
      let b0 := f64ToF128 (scalbnF64Model f64One (225#32 - bits'))
      let b1 := f128Copysign b0 yInit
      let modArg := f64ToF128 (scalbnF64Model f64One (113#32 - bits'))
      let rem := ops.fmodFn yInit modArg
      let ySub := ops.subFn yInit rem
      let yPlus := ops.addFn ySub b1
      (yPlus, rem, b1)
    else
      (yInit, f128Zero, f128Zero)
  let i4 := (a + 4) % 2048
  let i5 := (a + 5) % 2048
  let frac1 :=
    if i4 = z3 then frac0
    else
      let t := (ringGet arr3 i4).toNat
      if t < 500000000 then
        if t = 0 ∧ i5 = z3 then frac0
        else ops.addFn frac0 (f128SignMulF64 sign 0x3fd0000000000000#64)
      else if t > 500000000 then
        ops.addFn frac0 (f128SignMulF64 sign 0x3fe8000000000000#64)
      else
        let nudge := if i5 = z3 then 0x3fe0000000000000#64 else 0x3fe8000000000000#64
        ops.addFn frac0 (f128SignMulF64 sign nudge)
  let frac2 :=
    if i4 ≠ z3 ∧ 2 ≤ (113#32 - bits').toInt then
      if f128CmpLe (ops.fmodFn frac1 f128One) f128Zero = 0#32 then
        ops.addFn frac1 f128One
      else frac1
    else frac1
  let yRounded := ops.subFn (ops.addFn yPre frac2) bias
  let emax : BitVec 32 := (0#32 - emin) - bits + 3#32
  let e2Masked : BitVec 32 := e2Plus113 &&& 0x7fffffff#32
  if e2Masked.toInt ≤ (emax - 5#32).toInt then
    (ops.scalbnlFn yRounded e2, none)
  else
    let twoOverEps := ops.divFn (f128OfInt32 2#32) f128Eps
    let (yFinal, e2Final, denormal1) :=
      if (f128CmpGe (f128Abs yRounded) twoOverEps).msb then
        (yRounded, e2, denormal0)
      else
        let den' := if denormal0 && decide (bits' = bitsSub) then false else denormal0
        (ops.mulFn yRounded f128Half, e2 + 1#32, den')
    let isErr : Bool :=
      decide (emax.toInt < (e2Final + 113#32).toInt) ||
      (denormal1 && decide (f128CmpLe frac2 f128Zero ≠ 0#32))
    (ops.scalbnlFn yFinal e2Final, if isErr then some 34#32 else none)

/-- Complete pure model of musl's `decfloat(f, c0, bits, emin, sign, pok)` on a NUL-terminated
    suffix `bs` after `c0` has already been read. -/
@[expose] def decfloatPure (ops : F128Ops) (bs : List (BitVec 8)) (c0 : BitVec 8)
    (bits emin sign pok : BitVec 32) : FloatscanResult :=
  let (c1, n1, gd1) := decfloatSkipZeros c0 false bs
  let bs1 := bs.drop n1
  let (c2, n2, lrp0, gd2, gr2) :=
    if c1 = 0x2e#8 then
      match bs1 with
      | [] => (c1, 0, 0#64, gd1, true)
      | b :: rest =>
        let (c', m, lrp', gd') := decfloatSkipFracZeros b 0#64 gd1 rest
        (c', m + 1, lrp', gd', true)
    else
      (c1, 0, 0#64, gd1, false)
  let bs2 := bs1.drop n2
  let initSt : DecParseState :=
    { arr := List.replicate 2048 0#32, k := 0, j := 0, dc := 0#64, lrp := lrp0,
      lnz := 0#32, gotdig := gd2, gotrad := gr2, c := c2, consumed := 1 + n1 + n2 }
  let st := decfloatParseDigits initSt bs2
  let lrp1 := if st.gotrad then st.lrp else st.dc
  if !st.gotdig then
    { retVal := f128Zero, consumed := st.consumed - 1,
      errnoOpt := some 22#32, didResetShlim := true }
  else
    let bsAfter := bs.drop (st.consumed - 1)
    let (lrp2, consAfter, abortShlim) :=
      if (st.c ||| 0x20#8) = 0x65#8 then
        let (e10, eCons) := scanexpPure bsAfter pok
        if e10 = 0x8000000000000000#64 then
          if pok ≠ 0#32 then (lrp1, st.consumed + eCons - 1, false)
          else (lrp1, st.consumed + eCons, true)
        else
          (lrp1 + e10, st.consumed + eCons, false)
      else
        (lrp1, st.consumed - 1, false)
    if abortShlim then
      { retVal := f128Zero, consumed := consAfter, errnoOpt := none, didResetShlim := true }
    else
      let x0 := st.arr.getD 0 0#32
      if x0 = 0#32 then
        { retVal := f128SignMulF64 sign 0#64, consumed := consAfter,
          errnoOpt := none, didResetShlim := false }
      else if lrp2 = st.dc ∧ st.dc.toInt < 10 ∧ (30 < bits.toInt ∨ (x0 >>> bits.toNat) = 0#32) then
        { retVal := ops.mulFn (f128OfInt32 sign) (f128OfUInt32 x0), consumed := consAfter,
          errnoOpt := none, didResetShlim := false }
      else
        let signF := f128OfInt32 sign
        let maxLrp : Int := (-emin.toInt).tdiv 2
        if maxLrp < lrp2.toInt then
          { retVal := ops.mulFn (ops.mulFn signF f128LdblMax) f128LdblMax,
            consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
        else if lrp2.toInt < emin.toInt - 226 then
          { retVal := ops.mulFn (ops.mulFn signF f128LdblMin) f128LdblMin,
            consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
        else
          let (arrP, kP) := decfloatPadPartial st.arr st.k st.j
          let rp32 := BitVec.truncate 32 lrp2
          let canSmall :=
            st.lnz.toInt < 9 ∧ st.lnz.toInt ≤ rp32.toInt ∧ rp32.toInt < 18 ∧
            (rp32.toInt ≤ 9 ∨
              let bitlim := bits.toInt - 3 * (rp32.toInt - 9)
              30 < bitlim ∨ (arrP.getD 0 0#32 >>> bitlim.toNat) = 0#32)
          if canSmall then
            let x0P := arrP.getD 0 0#32
            let base := ops.mulFn signF (f128OfUInt32 x0P)
            let rv :=
              if rp32 = 9#32 then base
              else if rp32.toInt < 9 then
                ops.divFn base (f128OfInt32 (decfloatP10s (8 - rp32.toInt).toNat))
              else
                ops.mulFn base (f128OfInt32 (decfloatP10s (rp32.toInt - 10).toNat))
            { retVal := rv, consumed := consAfter, errnoOpt := none, didResetShlim := false }
          else
            let zStrip := decfloatStripZeros arrP kP
            let (arrA, aA, zA, rpA) := decfloatAlign9 arrP zStrip rp32
            let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000
            let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L 60000
            let (rv, eo) := decfloatRound ops arrR aR zR bits emin sign e2R
            { retVal := rv, consumed := consAfter, errnoOpt := eo, didResetShlim := false }

/-! ## 6. Pure Constant & `scanexpPure` Sanity Lemmas -/

theorem f128OfUInt32_oneE9 : f128OfUInt32 1000000000#32 = f128OneE9 := by decide
theorem f128Div_two_eps : f128Div (f128OfInt32 2#32) f128Eps = f128Two113 := by decide
theorem f128Div_one_sixteen : f128Div f128One (f128OfInt32 16#32) = f128Sixteenth := by decide
theorem f64ToF128_half : f64ToF128 0x3fe0000000000000#64 = f128Half := by decide
theorem f64ToF128_quarter : f64ToF128 0x3fd0000000000000#64 = f128Quarter := by decide
theorem f64ToF128_threeQuarters : f64ToF128 0x3fe8000000000000#64 = f128ThreeQuarters := by decide

theorem f128Mul_ldblMax_pos :
    f128Mul (f128Mul (f128OfInt32 1#32) f128LdblMax) f128LdblMax = f128PosInf := by decide

theorem f128Mul_ldblMax_neg :
    f128Mul (f128Mul (f128OfInt32 (-1#32)) f128LdblMax) f128LdblMax = f128NegInf := by decide

theorem f128Mul_ldblMin_pos :
    f128Mul (f128Mul (f128OfInt32 1#32) f128LdblMin) f128LdblMin = f128PosZero := by decide

theorem f128Mul_ldblMin_neg :
    f128Mul (f128Mul (f128OfInt32 (-1#32)) f128LdblMin) f128LdblMin = f128NegZero := by decide

theorem f128SignMulF64_zero_pos : f128SignMulF64 1#32 0#64 = f128PosZero := by decide
theorem f128SignMulF64_zero_neg : f128SignMulF64 (-1#32) 0#64 = f128NegZero := by decide
theorem f128SignMulF64_quarter_pos :
    f128SignMulF64 1#32 0x3fd0000000000000#64 = f128Quarter := by decide
theorem f128SignMulF64_quarter_neg :
    f128SignMulF64 (-1#32) 0x3fd0000000000000#64 = f128Neg f128Quarter := by decide
theorem f128SignMulF64_half_pos :
    f128SignMulF64 1#32 0x3fe0000000000000#64 = f128Half := by decide
theorem f128SignMulF64_threeQuarters_pos :
    f128SignMulF64 1#32 0x3fe8000000000000#64 = f128ThreeQuarters := by decide

theorem scanexpPure_pos : scanexpPure [0x2b#8, 0x31#8, 0x32#8, 0x00#8] 1#32 = (12#64, 3) := by
  decide

theorem scanexpPure_neg : scanexpPure [0x2d#8, 0x34#8, 0x32#8, 0x00#8] 1#32 = (-42#64, 3) := by
  decide

theorem scanexpPure_bad_pok1 :
    scanexpPure [0x2b#8, 0x78#8, 0x00#8] 1#32 = (0x8000000000000000#64, 0) := by
  decide

theorem scanexpPure_bad_pok0 :
    scanexpPure [0x2b#8, 0x78#8, 0x00#8] 0#32 = (0x8000000000000000#64, 1) := by
  decide

end

end VerifiedLibraries.Musl.Pure
