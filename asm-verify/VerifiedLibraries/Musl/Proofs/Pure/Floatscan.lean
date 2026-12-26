/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.Decfloat

/-!
# Pure Musl `hexfloat`, `__floatscan`, & `strtod` Models (`VerifiedLibraries.Musl.Proofs.Pure.Floatscan`)

ISA-free, kernel-reducible pure models of Zig 0.17.1 / musl `hexfloat`, `__floatscan`
(`src/internal/floatscan.c`), and `strtox` / `strtof` / `strtod` / `strtold`
(`src/stdlib/strtod.c`), parameterized over `F128Ops`.

Imports **only** `VerifiedLibraries.Musl.Proofs.Pure.Decfloat`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Pure

public section

/-! ## 1. Character Predicates & Prefix Matching -/

/-- POSIX C-locale ASCII whitespace predicate matching musl `isspace(c)`:
    `' '` (`0x20`) or `'\t'..'\r'` (`0x09..0x0d`). -/
@[expose] def isSpaceByte (b : BitVec 8) : Bool :=
  b == 0x20#8 || decide ((b - 0x09#8).toNat < 5)

/-- Count leading ASCII whitespace bytes in `bs`. -/
@[expose] def countSpaces : List (BitVec 8) → Nat
  | [] => 0
  | b :: rest => if isSpaceByte b then countSpaces rest + 1 else 0

/-- ASCII hexadecimal digit predicate (`'0'..'9'`, `'a'..'f'`, `'A'..'F'`). -/
@[expose] def isAsciiHexByte (b : BitVec 8) : Bool :=
  isDecimalDigitByte b || decide (((b ||| 0x20#8) - 0x61#8).toNat ≤ 5)

/-- Numeric value (`0..15`) of an ASCII hexadecimal digit byte. -/
@[expose] def asciiHexVal (b : BitVec 8) : BitVec 32 :=
  if b.toNat ≤ 0x39 then BitVec.zeroExtend 32 (b - 0x30#8)
  else BitVec.zeroExtend 32 ((b ||| 0x20#8) - 0x57#8)

/-- NaN n-char-sequence byte predicate (`[A-Za-z0-9_]`, `floatscan.c` line 476). -/
@[expose] def isNanSeqByte (b : BitVec 8) : Bool :=
  isDecimalDigitByte b || decide (((b &&& 0xdf#8) - 0x41#8).toNat ≤ 25) || b == 0x5f#8

/-- Case-insensitive prefix match length (`(b | 32) == pat[i]`) for `"infinity"` / `"nan"`. -/
@[expose] def matchLowerPrefix : List (BitVec 8) → List (BitVec 8) → Nat
  | [], _ => 0
  | _, [] => 0
  | p :: ps, b :: bs =>
    if (b ||| 0x20#8) == p then 1 + matchLowerPrefix ps bs else 0

/-- Consume a `nan(...)` n-char sequence after `'('` has been read (`floatscan.c` lines 474–487).
    Returns `(sawClosingParen, bytesReadIncludingStop)`. -/
@[expose] def floatscanNanSeq (cnt : Nat) : List (BitVec 8) → Bool × Nat
  | [] => (false, cnt)
  | b :: rest =>
    if isNanSeqByte b then floatscanNanSeq (cnt + 1) rest
    else if b = 0x29#8 then (true, cnt + 1)
    else (false, cnt + 1)

/-! ## 2. Pure `hexfloat` Model (`floatscan.c` lines 314–424) -/

/-- State of the `hexfloat` mantissa accumulation loop (`floatscan.c` lines 339–358). -/
structure HexParseState where
  mant     : BitVec 32
  frac     : BitVec 128
  scale    : BitVec 128
  dc       : BitVec 64
  rp       : BitVec 64
  gotrad   : Bool
  gotdig   : Bool
  gottail  : Bool
  c        : BitVec 8
  consumed : Nat

/-- Parse hexadecimal mantissa digits and optional `'.'` (`floatscan.c` lines 339–358).
    For `LDBL_MANT_DIG = 113`, `(LDBL_MANT_DIG + 3) / 4 + 1 = 30`, so digits `8 ≤ dc ≤ 29`
    accumulate into `frac` via `scale /= 16` (`ops.divFn scale 16.0L`). -/
@[expose] def hexfloatDigits (ops : F128Ops) (st : HexParseState) :
    List (BitVec 8) → HexParseState
  | [] => st
  | b :: rest =>
    if st.c = 0x2e#8 then
      if st.gotrad then st
      else
        hexfloatDigits ops
          { st with rp := st.dc, gotrad := true, c := b, consumed := st.consumed + 1 }
          rest
    else if isAsciiHexByte st.c then
      let d := asciiHexVal st.c
      let (mant', frac', scale', gottail') :=
        if st.dc.toInt < 8 then
          ((st.mant <<< 4) + d, st.frac, st.scale, st.gottail)
        else if st.dc.toInt < 30 then
          let sc' := ops.divFn st.scale (f128OfInt32 16#32)
          let fr' := ops.addFn st.frac (ops.mulFn (f128OfInt32 d) sc')
          (st.mant, fr', sc', st.gottail)
        else if d ≠ 0#32 ∧ !st.gottail then
          let fr' := ops.addFn st.frac (ops.mulFn f128Half st.scale)
          (st.mant, fr', st.scale, true)
        else
          (st.mant, st.frac, st.scale, st.gottail)
      hexfloatDigits ops
        { st with mant := mant', frac := frac', scale := scale', gottail := gottail',
                  dc := st.dc + 1#64, gotdig := true, c := b, consumed := st.consumed + 1 }
        rest
    else
      st

/-- Normalize nonzero 32-bit hex mantissa `x` until MSB (`bit 31`) is set (`floatscan.c` lines 397–406). -/
@[expose] def hexfloatNorm (ops : F128Ops) (mant : BitVec 32) (frac : BitVec 128)
    (e2 : BitVec 64) : Nat → BitVec 32 × BitVec 128 × BitVec 64
  | 0 => (mant, frac, e2)
  | fuel + 1 =>
    if mant.msb then (mant, frac, e2)
    else
      let mant1 := mant <<< 1
      let geHalf := !(f128CmpGe frac f128Half).msb
      let (mant2, frac') :=
        if geHalf then (mant1 + 1#32, ops.addFn frac (ops.subFn frac f128One))
        else (mant1, ops.addFn frac frac)
      hexfloatNorm ops mant2 frac' (e2 - 1#64) fuel

/-- Complete pure model of musl's `hexfloat(f, bits, emin, sign, pok)` on a NUL-terminated
    suffix `bs` immediately after `"0x"` / `"0X"`. `consumed` includes the `"0x"` prefix (2 bytes). -/
@[expose] def hexfloatPure (ops : F128Ops) (bs : List (BitVec 8))
    (bits emin sign pok : BitVec 32) : FloatscanResult :=
  match bs with
  | [] => { retVal := f128Zero, consumed := 0, errnoOpt := none, didResetShlim := true }
  | b0 :: rest0 =>
    let (c1, n1, gd1) := decfloatSkipZeros b0 false rest0
    let bs1 := rest0.drop n1
    let (c2, n2, rp0, gd2, gr2) :=
      if c1 = 0x2e#8 then
        match bs1 with
        | [] => (c1, 0, 0#64, gd1, true)
        | b :: rest =>
          let (c', m, rp', gd') := decfloatSkipFracZeros b 0#64 gd1 rest
          (c', m + 1, rp', gd', true)
      else
        (c1, 0, 0#64, gd1, false)
    let bs2 := bs1.drop n2
    let st0 : HexParseState :=
      { mant := 0#32, frac := f128Zero, scale := f128One, dc := 0#64, rp := rp0,
        gotrad := gr2, gotdig := gd2, gottail := false, c := c2, consumed := 3 + n1 + n2 }
    let st := hexfloatDigits ops st0 bs2
    if !st.gotdig then
      let consErr :=
        if pok ≠ 0#32 then
          if st.gotrad then st.consumed - 3 else st.consumed - 2
        else st.consumed - 1
      { retVal := f128SignMulF64 sign 0#64, consumed := consErr,
        errnoOpt := none, didResetShlim := pok = 0#32 }
    else
      let rp1 := if st.gotrad then st.rp else st.dc
      let mantSh :=
        if st.dc.toInt < 8 then
          if 0 ≤ st.dc.toInt then st.mant <<< (4 * (8 - st.dc.toNat)) else 0#32
        else st.mant
      let bsAfter := bs.drop (st.consumed - 2)
      let (expVal, consAfter, abortShlim) :=
        if (st.c ||| 0x20#8) = 0x70#8 then
          let (e, ec) := scanexpPure bsAfter pok
          if e = 0x8000000000000000#64 then
            if pok ≠ 0#32 then (0#64, st.consumed + ec - 1, false)
            else (0#64, st.consumed + ec, true)
          else
            (e, st.consumed + ec, false)
        else
          (0#64, st.consumed - 1, false)
      if abortShlim then
        { retVal := f128Zero, consumed := consAfter, errnoOpt := none, didResetShlim := true }
      else if mantSh = 0#32 then
        { retVal := f128SignMulF64 sign 0#64, consumed := consAfter,
          errnoOpt := none, didResetShlim := false }
      else
        let e2Init : BitVec 64 := expVal + ((rp1 - 8#64) <<< 2)
        let signF := f128OfInt32 sign
        if (-emin.toInt) < e2Init.toInt then
          { retVal := ops.mulFn (ops.mulFn signF f128LdblMax) f128LdblMax,
            consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
        else if e2Init.toInt < emin.toInt - 226 then
          { retVal := ops.mulFn (ops.mulFn signF f128LdblMin) f128LdblMin,
            consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
        else
          let (mantN, fracN, e2N) := hexfloatNorm ops mantSh st.frac e2Init 32
          let bitsSub : Int := e2N.toInt + 32 - emin.toInt
          let bits' : BitVec 32 :=
            if bitsSub < bits.toInt then
              if bitsSub < 0 then 0#32 else BitVec.ofInt 32 bitsSub
            else bits
          let bias :=
            if bits'.toInt < 113 then
              let b0 := f64ToF128 (scalbnF64Model f64One (144#32 - bits'))
              f128Copysign b0 signF
            else f128Zero
          let (mantR, fracR) :=
            if bits'.toInt < 32 ∧ f128CmpLe fracN f128Zero ≠ 0#32 ∧ (mantN &&& 1#32) = 0#32 then
              (mantN + 1#32, f128Zero)
            else
              (mantN, fracN)
          let yMant := ops.mulFn signF (f128OfUInt32 mantR)
          let yFrac := ops.mulFn signF fracR
          let yFinal := ops.subFn (ops.addFn (ops.addFn bias yMant) yFrac) bias
          let isErr := f128CmpLe yFinal f128Zero == 0#32
          { retVal := ops.scalbnlFn yFinal (BitVec.truncate 32 e2N),
            consumed := consAfter,
            errnoOpt := if isErr then some 34#32 else none,
            didResetShlim := false }

/-! ## 3. Pure `__floatscan` Model (`floatscan.c` lines 426–507) -/

/-- Complete pure model of musl's `__floatscan(f, prec, pok)` on a NUL-terminated buffer `bs`. -/
@[expose] def floatscanPure (ops : F128Ops) (bs : List (BitVec 8))
    (prec pok : BitVec 32) : FloatscanResult :=
  if 2 < prec.toNat then
    { retVal := f128Zero, consumed := 0, errnoOpt := none, didResetShlim := false }
  else
    let bits := floatscanBits prec.toNat
    let emin := floatscanEmin prec.toNat
    let spIdx := countSpaces bs
    match bs.drop spIdx with
    | [] =>
      { retVal := f128Zero, consumed := spIdx, errnoOpt := some 22#32, didResetShlim := true }
    | b0 :: rest0 =>
      let (sign, infVal, cIdx, afterSign) :=
        if b0 = 0x2d#8 then (BitVec.ofInt 32 (-1), f128NegInf, spIdx + 1, rest0)
        else if b0 = 0x2b#8 then (1#32, f128PosInf, spIdx + 1, rest0)
        else (1#32, f128PosInf, spIdx, b0 :: rest0)
      match afterSign with
      | [] =>
        { retVal := f128Zero, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }
      | c0 :: rest1 =>
        let infPat : List (BitVec 8) := [0x69#8, 0x6e#8, 0x66#8, 0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x79#8]
        let iInf := matchLowerPrefix infPat afterSign
        if iInf == 3 || iInf == 8 || (3 < iInf && pok != 0#32) then
          { retVal := infVal,
            consumed := cIdx + if iInf == 8 then 8 else 3,
            errnoOpt := none,
            didResetShlim := false }
        else if iInf != 0 then
          { retVal := f128Zero, consumed := cIdx + iInf,
            errnoOpt := some 22#32, didResetShlim := true }
        else
          let nanPat : List (BitVec 8) := [0x6e#8, 0x61#8, 0x6e#8]
          let iNan := matchLowerPrefix nanPat afterSign
          if iNan == 3 then
            match afterSign.drop 3 with
            | 0x28#8 :: rest4 =>
              let (okParen, seqLen) := floatscanNanSeq 0 rest4
              if okParen then
                { retVal := f128QNaN, consumed := cIdx + 4 + seqLen,
                  errnoOpt := none, didResetShlim := false }
              else if pok != 0#32 then
                { retVal := f128QNaN, consumed := cIdx + 3,
                  errnoOpt := none, didResetShlim := false }
              else
                { retVal := f128Zero, consumed := cIdx + 3 + seqLen,
                  errnoOpt := some 22#32, didResetShlim := true }
            | _ =>
              { retVal := f128QNaN, consumed := cIdx + 3,
                errnoOpt := none, didResetShlim := false }
          else if iNan != 0 then
            { retVal := f128Zero, consumed := cIdx + iNan,
              errnoOpt := some 22#32, didResetShlim := true }
          else if c0 = 0x30#8 then
            match rest1 with
            | c1 :: rest2 =>
              if (c1 ||| 0x20#8) = 0x78#8 then
                let hr := hexfloatPure ops rest2 bits emin sign pok
                { hr with consumed := cIdx + hr.consumed }
              else
                let dr := decfloatPure ops rest1 c0 bits emin sign pok
                { dr with consumed := cIdx + dr.consumed }
            | [] =>
              let dr := decfloatPure ops [] c0 bits emin sign pok
              { dr with consumed := cIdx + dr.consumed }
          else
            let dr := decfloatPure ops rest1 c0 bits emin sign pok
            { dr with consumed := cIdx + dr.consumed }

/-! ## 4. Pure `strtox` / `strtof` / `strtod` / `strtold` Models (`strtod.c` lines 6–30) -/

/-- Pure result of `strtox` / `strtold` (`long double`). -/
structure StrtoxResult where
  retVal   : BitVec 128
  consumed : Nat
  errnoOut : BitVec 32
  deriving DecidableEq, Repr

/-- Pure result of `strtod` (`double`). -/
structure StrtodResult where
  retVal   : BitVec 64
  consumed : Nat
  errnoOut : BitVec 32
  deriving DecidableEq, Repr

/-- Pure result of `strtof` (`float`). -/
structure StrtofResult where
  retVal   : BitVec 32
  consumed : Nat
  errnoOut : BitVec 32
  deriving DecidableEq, Repr

/-- Pure model of musl's `strtox(s, p, prec)` (`strtod.c` lines 6–15). -/
@[expose] def strtoxPure (ops : F128Ops) (bs : List (BitVec 8))
    (prec oldErrno : BitVec 32) : StrtoxResult :=
  let r := floatscanPure ops bs prec 1#32
  { retVal   := r.retVal
    consumed := if r.didResetShlim then 0 else r.consumed
    errnoOut := r.errnoOpt.getD oldErrno }

/-- Pure model of musl's `strtof(s, p)` (`strtod.c` lines 17–20). -/
@[expose] def strtofPure (ops : F128Ops) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) : StrtofResult :=
  let r := strtoxPure ops bs 0#32 oldErrno
  { retVal := f128ToF32 r.retVal, consumed := r.consumed, errnoOut := r.errnoOut }

/-- Pure model of musl's `strtod(s, p)` (`strtod.c` lines 22–25). -/
@[expose] def strtodPure (ops : F128Ops) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) : StrtodResult :=
  let r := strtoxPure ops bs 1#32 oldErrno
  { retVal := f128ToF64 r.retVal, consumed := r.consumed, errnoOut := r.errnoOut }

/-- Pure model of musl's `strtold(s, p)` (`strtod.c` lines 27–30). -/
@[expose] def strtoldPure (ops : F128Ops) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) : StrtoxResult :=
  strtoxPure ops bs 2#32 oldErrno

/-! ## 5. Bit-Level Equivalence & End-to-End Sanity Theorems -/

theorem isSpaceByte_zero : isSpaceByte 0#8 = false := rfl

theorem isSpaceByte_iff (b : BitVec 8) :
    isSpaceByte b = true ↔ (b = 0x20#8 ∨ BitVec.zeroExtend 32 b - 0x09#32 < 5#32) := by
  revert b; decide

theorem isNanSeqByte_iff (b : BitVec 8) :
    isNanSeqByte b = true ↔
      (BitVec.zeroExtend 32 b - 0x30#32 < 10#32 ∨
       BitVec.zeroExtend 32 b - 0x41#32 < 26#32 ∨
       BitVec.zeroExtend 32 b - 0x61#32 < 26#32 ∨
       b = 0x5f#8) := by
  revert b; decide

theorem isAsciiHexByte_iff (b : BitVec 8) :
    isAsciiHexByte b = true ↔
      (BitVec.zeroExtend 32 b - 0x30#32 < 10#32 ∨
       BitVec.zeroExtend 32 (b ||| 0x20#8) - 0x61#32 < 6#32) := by
  revert b; decide

end

/-- Helper converting a Lean ASCII `String` into a NUL-terminated `List (BitVec 8)` for tests. -/
private def cstrBytes (s : String) : List (BitVec 8) :=
  s.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]

example :
    strtodPure muslF128Ops (cstrBytes "0") 0#32 =
      { retVal := f64PosZero, consumed := 1, errnoOut := 0#32 } := by decide

example :
    strtodPure muslF128Ops (cstrBytes "-0.0") 0#32 =
      { retVal := f64NegZero, consumed := 4, errnoOut := 0#32 } := by decide

example :
    strtodPure muslF128Ops (cstrBytes "  42xyz") 0#32 =
      { retVal := 0x4045000000000000#64, consumed := 4, errnoOut := 0#32 } := by decide

example :
    strtodPure muslF128Ops (cstrBytes "1.25e2") 0#32 =
      { retVal := 0x405f400000000000#64, consumed := 6, errnoOut := 0#32 } := by decide

example :
    strtodPure muslF128Ops (cstrBytes "1.5e8") 0#32 =
      { retVal := 0x41a1e1a300000000#64, consumed := 5, errnoOut := 0#32 } := by decide

example :
    strtodPure muslF128Ops (cstrBytes "1.5e10") 0#32 =
      { retVal := 0x420bf08eb0000000#64, consumed := 6, errnoOut := 0#32 } := by decide

example :
    strtodPure muslF128Ops (cstrBytes "0x1.8p1") 0#32 =
      { retVal := 0x4008000000000000#64, consumed := 7, errnoOut := 0#32 } := by decide

example :
    strtodPure muslF128Ops (cstrBytes "0x1p-1074") 0#32 =
      { retVal := 0x0000000000000001#64, consumed := 9, errnoOut := 0#32 } := by decide

example :
    decfloatRound muslF128Ops [10384593#32, 717069655#32, 257060992#32, 658440191#32]
      0 4 53#32 (BitVec.ofInt 32 (-1074)) 1#32 (BitVec.ofInt 32 (-112)) =
      (0x4000000000000000#64 ++ 0#64, none) := by decide +kernel

example :
    strtodPure muslF128Ops (cstrBytes "inf") 0#32 =
      { retVal := f64PosInf, consumed := 3, errnoOut := 0#32 } := by decide

example :
    strtodPure muslF128Ops (cstrBytes "-INFINITY") 0#32 =
      { retVal := f64NegInf, consumed := 9, errnoOut := 0#32 } := by decide

example :
    strtodPure muslF128Ops (cstrBytes "nan") 0#32 =
      { retVal := f64DefaultNaN, consumed := 3, errnoOut := 0#32 } := by decide

example :
    strtodPure muslF128Ops (cstrBytes "nan(abc)") 0#32 =
      { retVal := f64DefaultNaN, consumed := 8, errnoOut := 0#32 } := by decide

example :
    strtodPure muslF128Ops (cstrBytes "  abc") 0#32 =
      { retVal := f64PosZero, consumed := 0, errnoOut := 22#32 } := by decide

example :
    strtodPure muslF128Ops (cstrBytes "1e600") 0#32 =
      { retVal := f64PosInf, consumed := 5, errnoOut := 34#32 } := by decide

example :
    strtodPure muslF128Ops (cstrBytes "1e-1400") 0#32 =
      { retVal := f64PosZero, consumed := 7, errnoOut := 34#32 } := by decide

example :
    strtoldPure muslF128Ops (cstrBytes "0x1.8p1") 0#32 =
      { retVal := 0x4000800000000000#64 ++ 0#64, consumed := 7, errnoOut := 0#32 } := by decide

example :
    floatscanPure muslF128Ops (cstrBytes "0x") 1#32 1#32 =
      { retVal := f128PosZero, consumed := 1, errnoOpt := none, didResetShlim := false } := rfl

end VerifiedLibraries.Musl.Pure
