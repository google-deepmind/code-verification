/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Pure RFC 4648 Section 4 Base64 Formalization (`CaseStudies.Base64SimdX86.Spec.Base64`)

- **Role:** Trusted specification definitions (`Role::Spec`, `0` theorems; imports only `Init`).
- **Scope:** Standard Base64 alphabet (`'A'..'Z'`, `'a'..'z'`, `'0'..'9'`, `'+'`, `'/'`) with `'='`
  padding (RFC 4648 Section 4).
  - `encode`: maps every byte sequence of length `n` to an exact `encodedLen n = ((n + 2) / 3) * 4`
    byte sequence with `'='` / `"=="` padding on 2-byte and 1-byte tails.
  - `decode`: validates 4-byte quads, rejects non-multiple-of-4 lengths, non-alphabet bytes, and
    data following `'='`, and decodes final `'='` / `"=="` quads (ignoring unused low padding bits
    in the last non-`'='` sextet, matching `aklomp/base64`).
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Base64SimdX86.Base64

/-- ASCII `'='` (`0x3D`) Base64 padding byte (RFC 4648 Section 4). -/
def padByte : BitVec 8 := 0x3D#8

/-- Encode a 6-bit value (`0..63`) to its RFC 4648 Section 4 ASCII byte. -/
def encode6Bit (v : BitVec 6) : BitVec 8 :=
  let n := v.toNat
  if n < 26 then BitVec.ofNat 8 (0x41 + n)
  else if n < 52 then BitVec.ofNat 8 (0x61 + (n - 26))
  else if n < 62 then BitVec.ofNat 8 (0x30 + (n - 52))
  else if n == 62 then 0x2B#8
  else 0x2F#8

/-- Decode an RFC 4648 Section 4 ASCII byte to its 6-bit value (`none` for `'='` and all
    non-alphabet bytes). -/
def decode6Bit? (b : BitVec 8) : Option (BitVec 6) :=
  let n := b.toNat
  if 0x41 ≤ n ∧ n ≤ 0x5A then some (BitVec.ofNat 6 (n - 0x41))
  else if 0x61 ≤ n ∧ n ≤ 0x7A then some (BitVec.ofNat 6 (n - 0x61 + 26))
  else if 0x30 ≤ n ∧ n ≤ 0x39 then some (BitVec.ofNat 6 (n - 0x30 + 52))
  else if n == 0x2B then some 62#6
  else if n == 0x2F then some 63#6
  else none

/-- Exact encoded output length (`((n + 2) / 3) * 4`) for an `n`-byte input. -/
def encodedLen (n : Nat) : Nat :=
  ((n + 2) / 3) * 4

/-- Caller-allocated output buffer capacity (`(3 * n) / 4`) required by `base64_decode` for an
    `n`-byte input (covering SIMD vector writes up to `(3 * n) / 4` bytes). -/
def decodedBufCap (n : Nat) : Nat :=
  (3 * n) / 4

/-- Encode a 3-byte triplet `(b0, b1, b2)` into 4 Base64 ASCII bytes. -/
def encodeTriplet (b0 b1 b2 : BitVec 8) : List (BitVec 8) :=
  let s0 : BitVec 6 := (b0 >>> 2).truncate 6
  let s1 : BitVec 6 := (((b0 &&& 0x03#8) <<< 4) ||| (b1 >>> 4)).truncate 6
  let s2 : BitVec 6 := (((b1 &&& 0x0F#8) <<< 2) ||| (b2 >>> 6)).truncate 6
  let s3 : BitVec 6 := (b2 &&& 0x3F#8).truncate 6
  [encode6Bit s0, encode6Bit s1, encode6Bit s2, encode6Bit s3]

/-- Encode an arbitrary byte list using standard RFC 4648 Section 4 Base64 with `'='` padding. -/
def encode : List (BitVec 8) → List (BitVec 8)
  | [] => []
  | [b0] =>
    let s0 : BitVec 6 := (b0 >>> 2).truncate 6
    let s1 : BitVec 6 := ((b0 &&& 0x03#8) <<< 4).truncate 6
    [encode6Bit s0, encode6Bit s1, padByte, padByte]
  | [b0, b1] =>
    let s0 : BitVec 6 := (b0 >>> 2).truncate 6
    let s1 : BitVec 6 := (((b0 &&& 0x03#8) <<< 4) ||| (b1 >>> 4)).truncate 6
    let s2 : BitVec 6 := ((b1 &&& 0x0F#8) <<< 2).truncate 6
    [encode6Bit s0, encode6Bit s1, encode6Bit s2, padByte]
  | b0 :: b1 :: b2 :: rest =>
    encodeTriplet b0 b1 b2 ++ encode rest

/-- Pack four 6-bit Base64 values into three decoded output bytes. -/
def decodeQuadBytes (v0 v1 v2 v3 : BitVec 6) : List (BitVec 8) :=
  let w0 : BitVec 8 := v0.zeroExtend 8
  let w1 : BitVec 8 := v1.zeroExtend 8
  let w2 : BitVec 8 := v2.zeroExtend 8
  let w3 : BitVec 8 := v3.zeroExtend 8
  [(w0 <<< 2) ||| (w1 >>> 4),
   (w1 <<< 4) ||| (w2 >>> 2),
   (w2 <<< 6) ||| w3]

/-- Decode a standard RFC 4648 Section 4 Base64 byte list.
    Returns `some out` when `src` consists of zero or more valid 4-byte quads, optionally ending in
    a final `[c0, c1, '=', '=']` (1 output byte) or `[c0, c1, c2, '=']` (2 output bytes) quad, and
    `none` on any invalid byte, misplaced padding, or length not divisible by 4. Unused trailing
    bits in the last non-`'='` sextet of a padded final quad are ignored, matching `aklomp/base64`. -/
def decode : List (BitVec 8) → Option (List (BitVec 8))
  | [] => some []
  | [c0, c1, c2, c3] =>
    match decode6Bit? c0, decode6Bit? c1 with
    | some v0, some v1 =>
      let w0 : BitVec 8 := v0.zeroExtend 8
      let w1 : BitVec 8 := v1.zeroExtend 8
      if c2 == padByte then
        if c3 == padByte then
          some [(w0 <<< 2) ||| (w1 >>> 4)]
        else
          none
      else
        match decode6Bit? c2 with
        | none => none
        | some v2 =>
          let w2 : BitVec 8 := v2.zeroExtend 8
          if c3 == padByte then
            some [(w0 <<< 2) ||| (w1 >>> 4), (w1 <<< 4) ||| (w2 >>> 2)]
          else
            match decode6Bit? c3 with
            | none => none
            | some v3 => some (decodeQuadBytes v0 v1 v2 v3)
    | _, _ => none
  | c0 :: c1 :: c2 :: c3 :: rest =>
    match decode6Bit? c0, decode6Bit? c1, decode6Bit? c2, decode6Bit? c3 with
    | some v0, some v1, some v2, some v3 =>
      (decode rest).map (decodeQuadBytes v0 v1 v2 v3 ++ ·)
    | _, _, _, _ => none
  | _ => none

end CaseStudies.Base64SimdX86.Base64

end
