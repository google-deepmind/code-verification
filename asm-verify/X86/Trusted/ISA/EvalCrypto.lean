/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.EvalAvx

/-!
# x86-64 Crypto, GFNI, Entropy, Timestamp, & Cache-Flush Semantics (`X86.Trusted.ISA.EvalCrypto`)

Defines pure 128-bit cryptographic/finite-field kernels and execution evaluators for:
- `AES-NI` / `VAES` (`AESENC`, `AESENCLAST`, `AESDEC`, `AESDECLAST`, `AESIMC`, `AESKEYGENASSIST`,
  and 128/256-bit VEX `VAES*`),
- `PCLMULQDQ` / `VPCLMULQDQ` (128-bit legacy and 128/256-bit VEX carry-less multiplication),
- `SHA-NI` (`SHA1RNDS4`, `SHA1NEXTE`, `SHA1MSG1`, `SHA1MSG2`, `SHA256RNDS2`, `SHA256MSG1`,
  `SHA256MSG2`),
- `GFNI` (`GF2P8AFFINEQB`, `GF2P8AFFINEINVQB`, `GF2P8MULB`, and 128/256-bit VEX `VGF2P8*`),
- `CLFLUSH` / `CLFLUSHOPT` / `CLWB` cache-line maintenance (`evalCacheFlush`),
- Deterministic fallback evaluators and `Instr.isNondetHw` predicate for hardware-nondeterministic
  entropy and timestamp instructions (`RDRAND`, `RDSEED`, `RDTSC`, `RDTSCP`), whose full relational
  semantics live in `X86.Trusted.ISA.Semantics` (`NondetHwStep` / `Step.exec_nondet`).
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## Shared Bit-Rotation & GF(2^8) Helpers -/

/-- Rotate a 32-bit word left by `n` bits (`0 < n < 32`). -/
@[inline] def rol32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x <<< n) ||| (x >>> (32 - n))

/-- Rotate a 32-bit word right by `n` bits (`0 < n < 32`). -/
@[inline] def ror32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

/-- Multiply a byte by `x` in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1` (`0x11B`). -/
@[inline] def aesXtime (x : BitVec 8) : BitVec 8 :=
  let s := x <<< 1
  if x.getLsbD 7 then s ^^^ 0x1B#8 else s

/-- Tail-recursive Russian-peasant multiplication in `GF(2^8)` modulo `0x11B`. -/
def gf2p8MulByteAux (a b : BitVec 8) : Nat → BitVec 8 → BitVec 8
  | 0, acc => acc
  | n + 1, acc =>
    let acc' := if b.getLsbD 0 then acc ^^^ a else acc
    gf2p8MulByteAux (aesXtime a) (b >>> 1) n acc'

/-- Multiply two bytes in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1` (`0x11B`). -/
def gf2p8MulByte (a b : BitVec 8) : BitVec 8 :=
  gf2p8MulByteAux a b 8 0#8

/-- Multiplicative inverse lookup table in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1`
    (Intel SDM Vol. 2A Table 3-52; `inv(0) = 0`). -/
def gf2p8InvTable : Array UInt8 := #[
  0x00, 0x01, 0x8d, 0xf6, 0xcb, 0x52, 0x7b, 0xd1, 0xe8, 0x4f, 0x29, 0xc0, 0xb0, 0xe1, 0xe5, 0xc7,
  0x74, 0xb4, 0xaa, 0x4b, 0x99, 0x2b, 0x60, 0x5f, 0x58, 0x3f, 0xfd, 0xcc, 0xff, 0x40, 0xee, 0xb2,
  0x3a, 0x6e, 0x5a, 0xf1, 0x55, 0x4d, 0xa8, 0xc9, 0xc1, 0x0a, 0x98, 0x15, 0x30, 0x44, 0xa2, 0xc2,
  0x2c, 0x45, 0x92, 0x6c, 0xf3, 0x39, 0x66, 0x42, 0xf2, 0x35, 0x20, 0x6f, 0x77, 0xbb, 0x59, 0x19,
  0x1d, 0xfe, 0x37, 0x67, 0x2d, 0x31, 0xf5, 0x69, 0xa7, 0x64, 0xab, 0x13, 0x54, 0x25, 0xe9, 0x09,
  0xed, 0x5c, 0x05, 0xca, 0x4c, 0x24, 0x87, 0xbf, 0x18, 0x3e, 0x22, 0xf0, 0x51, 0xec, 0x61, 0x17,
  0x16, 0x5e, 0xaf, 0xd3, 0x49, 0xa6, 0x36, 0x43, 0xf4, 0x47, 0x91, 0xdf, 0x33, 0x93, 0x21, 0x3b,
  0x79, 0xb7, 0x97, 0x85, 0x10, 0xb5, 0xba, 0x3c, 0xb6, 0x70, 0xd0, 0x06, 0xa1, 0xfa, 0x81, 0x82,
  0x83, 0x7e, 0x7f, 0x80, 0x96, 0x73, 0xbe, 0x56, 0x9b, 0x9e, 0x95, 0xd9, 0xf7, 0x02, 0xb9, 0xa4,
  0xde, 0x6a, 0x32, 0x6d, 0xd8, 0x8a, 0x84, 0x72, 0x2a, 0x14, 0x9f, 0x88, 0xf9, 0xdc, 0x89, 0x9a,
  0xfb, 0x7c, 0x2e, 0xc3, 0x8f, 0xb8, 0x65, 0x48, 0x26, 0xc8, 0x12, 0x4a, 0xce, 0xe7, 0xd2, 0x62,
  0x0c, 0xe0, 0x1f, 0xef, 0x11, 0x75, 0x78, 0x71, 0xa5, 0x8e, 0x76, 0x3d, 0xbd, 0xbc, 0x86, 0x57,
  0x0b, 0x28, 0x2f, 0xa3, 0xda, 0xd4, 0xe4, 0x0f, 0xa9, 0x27, 0x53, 0x04, 0x1b, 0xfc, 0xac, 0xe6,
  0x7a, 0x07, 0xae, 0x63, 0xc5, 0xdb, 0xe2, 0xea, 0x94, 0x8b, 0xc4, 0xd5, 0x9d, 0xf8, 0x90, 0x6b,
  0xb1, 0x0d, 0xd6, 0xeb, 0xc6, 0x0e, 0xcf, 0xad, 0x08, 0x4e, 0xd7, 0xe3, 0x5d, 0x50, 0x1e, 0xb3,
  0x5b, 0x23, 0x38, 0x34, 0x68, 0x46, 0x03, 0x8c, 0xdd, 0x9c, 0x7d, 0xa0, 0xcd, 0x1a, 0x41, 0x1c
]

/-- Multiplicative inverse of a byte in `GF(2^8)` modulo `0x11B` (`0 ↦ 0`). -/
@[inline] def gf2p8InvByte (x : BitVec 8) : BitVec 8 :=
  BitVec.ofNat 8 (gf2p8InvTable[x.toNat]?.getD 0).toNat

/-! ## AES-NI / VAES Pure 128-Bit Kernels -/

/-- FIPS-197 AES Forward S-Box (256 bytes). -/
def aesSBoxTable : Array UInt8 := #[
  0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
  0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
  0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
  0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
  0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
  0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
  0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
  0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
  0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
  0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
  0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
  0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
  0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
  0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
  0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
  0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16
]

/-- FIPS-197 AES Inverse S-Box (256 bytes). -/
def aesInvSBoxTable : Array UInt8 := #[
  0x52, 0x09, 0x6a, 0xd5, 0x30, 0x36, 0xa5, 0x38, 0xbf, 0x40, 0xa3, 0x9e, 0x81, 0xf3, 0xd7, 0xfb,
  0x7c, 0xe3, 0x39, 0x82, 0x9b, 0x2f, 0xff, 0x87, 0x34, 0x8e, 0x43, 0x44, 0xc4, 0xde, 0xe9, 0xcb,
  0x54, 0x7b, 0x94, 0x32, 0xa6, 0xc2, 0x23, 0x3d, 0xee, 0x4c, 0x95, 0x0b, 0x42, 0xfa, 0xc3, 0x4e,
  0x08, 0x2e, 0xa1, 0x66, 0x28, 0xd9, 0x24, 0xb2, 0x76, 0x5b, 0xa2, 0x49, 0x6d, 0x8b, 0xd1, 0x25,
  0x72, 0xf8, 0xf6, 0x64, 0x86, 0x68, 0x98, 0x16, 0xd4, 0xa4, 0x5c, 0xcc, 0x5d, 0x65, 0xb6, 0x92,
  0x6c, 0x70, 0x48, 0x50, 0xfd, 0xed, 0xb9, 0xda, 0x5e, 0x15, 0x46, 0x57, 0xa7, 0x8d, 0x9d, 0x84,
  0x90, 0xd8, 0xab, 0x00, 0x8c, 0xbc, 0xd3, 0x0a, 0xf7, 0xe4, 0x58, 0x05, 0xb8, 0xb3, 0x45, 0x06,
  0xd0, 0x2c, 0x1e, 0x8f, 0xca, 0x3f, 0x0f, 0x02, 0xc1, 0xaf, 0xbd, 0x03, 0x01, 0x13, 0x8a, 0x6b,
  0x3a, 0x91, 0x11, 0x41, 0x4f, 0x67, 0xdc, 0xea, 0x97, 0xf2, 0xcf, 0xce, 0xf0, 0xb4, 0xe6, 0x73,
  0x96, 0xac, 0x74, 0x22, 0xe7, 0xad, 0x35, 0x85, 0xe2, 0xf9, 0x37, 0xe8, 0x1c, 0x75, 0xdf, 0x6e,
  0x47, 0xf1, 0x1a, 0x71, 0x1d, 0x29, 0xc5, 0x89, 0x6f, 0xb7, 0x62, 0x0e, 0xaa, 0x18, 0xbe, 0x1b,
  0xfc, 0x56, 0x3e, 0x4b, 0xc6, 0xd2, 0x79, 0x20, 0x9a, 0xdb, 0xc0, 0xfe, 0x78, 0xcd, 0x5a, 0xf4,
  0x1f, 0xdd, 0xa8, 0x33, 0x88, 0x07, 0xc7, 0x31, 0xb1, 0x12, 0x10, 0x59, 0x27, 0x80, 0xec, 0x5f,
  0x60, 0x51, 0x7f, 0xa9, 0x19, 0xb5, 0x4a, 0x0d, 0x2d, 0xe5, 0x7a, 0x9f, 0x93, 0xc9, 0x9c, 0xef,
  0xa0, 0xe0, 0x3b, 0x4d, 0xae, 0x2a, 0xf5, 0xb0, 0xc8, 0xeb, 0xbb, 0x3c, 0x83, 0x53, 0x99, 0x61,
  0x17, 0x2b, 0x04, 0x7e, 0xba, 0x77, 0xd6, 0x26, 0xe1, 0x69, 0x14, 0x63, 0x55, 0x21, 0x0c, 0x7d
]

/-- Apply the FIPS-197 AES Forward S-Box to a byte. -/
@[inline] def aesSbox (b : BitVec 8) : BitVec 8 :=
  BitVec.ofNat 8 (aesSBoxTable[b.toNat]?.getD 0).toNat

/-- Apply the FIPS-197 AES Inverse S-Box to a byte. -/
@[inline] def aesInvSbox (b : BitVec 8) : BitVec 8 :=
  BitVec.ofNat 8 (aesInvSBoxTable[b.toNat]?.getD 0).toNat

/-- Apply `SubBytes` across all 16 bytes of a 128-bit AES state. -/
def aesSubBytes (v : BitVec 128) : BitVec 128 :=
  packLanes 8 (fun i => aesSbox (xmmLane v 8 i)) 16 0#128

/-- Apply `InvSubBytes` across all 16 bytes of a 128-bit AES state. -/
def aesInvSubBytes (v : BitVec 128) : BitVec 128 :=
  packLanes 8 (fun i => aesInvSbox (xmmLane v 8 i)) 16 0#128

/-- Source byte index for FIPS-197 `ShiftRows` on a column-major little-endian 128-bit state. -/
@[inline] def aesShiftRowsIdx : Nat → Nat
  | 0  => 0  | 1  => 5  | 2  => 10 | 3  => 15
  | 4  => 4  | 5  => 9  | 6  => 14 | 7  => 3
  | 8  => 8  | 9  => 13 | 10 => 2  | 11 => 7
  | 12 => 12 | 13 => 1  | 14 => 6  | 15 => 11
  | i  => i

/-- Source byte index for FIPS-197 `InvShiftRows` on a column-major little-endian 128-bit state. -/
@[inline] def aesInvShiftRowsIdx : Nat → Nat
  | 0  => 0  | 1  => 13 | 2  => 10 | 3  => 7
  | 4  => 4  | 5  => 1  | 6  => 14 | 7  => 11
  | 8  => 8  | 9  => 5  | 10 => 2  | 11 => 15
  | 12 => 12 | 13 => 9  | 14 => 6  | 15 => 3
  | i  => i

/-- Apply FIPS-197 `ShiftRows` to a 128-bit AES state. -/
def aesShiftRows (v : BitVec 128) : BitVec 128 :=
  packLanes 8 (fun i => xmmLane v 8 (aesShiftRowsIdx i)) 16 0#128

/-- Apply FIPS-197 `InvShiftRows` to a 128-bit AES state. -/
def aesInvShiftRows (v : BitVec 128) : BitVec 128 :=
  packLanes 8 (fun i => xmmLane v 8 (aesInvShiftRowsIdx i)) 16 0#128

/-- Apply FIPS-197 `MixColumns` to a single 32-bit column `[s0, s1, s2, s3]` (little-endian bytes). -/
def aesMixColumn (col : BitVec 32) : BitVec 32 :=
  let s0 := col.extractLsb' 0 8
  let s1 := col.extractLsb' 8 8
  let s2 := col.extractLsb' 16 8
  let s3 := col.extractLsb' 24 8
  let r0 := gf2p8MulByte 0x02#8 s0 ^^^ gf2p8MulByte 0x03#8 s1 ^^^ s2 ^^^ s3
  let r1 := s0 ^^^ gf2p8MulByte 0x02#8 s1 ^^^ gf2p8MulByte 0x03#8 s2 ^^^ s3
  let r2 := s0 ^^^ s1 ^^^ gf2p8MulByte 0x02#8 s2 ^^^ gf2p8MulByte 0x03#8 s3
  let r3 := gf2p8MulByte 0x03#8 s0 ^^^ s1 ^^^ s2 ^^^ gf2p8MulByte 0x02#8 s3
  r3 ++ r2 ++ r1 ++ r0

/-- Apply FIPS-197 `InvMixColumns` to a single 32-bit column `[s0, s1, s2, s3]` (little-endian bytes). -/
def aesInvMixColumn (col : BitVec 32) : BitVec 32 :=
  let s0 := col.extractLsb' 0 8
  let s1 := col.extractLsb' 8 8
  let s2 := col.extractLsb' 16 8
  let s3 := col.extractLsb' 24 8
  let r0 := gf2p8MulByte 0x0e#8 s0 ^^^ gf2p8MulByte 0x0b#8 s1 ^^^ gf2p8MulByte 0x0d#8 s2 ^^^ gf2p8MulByte 0x09#8 s3
  let r1 := gf2p8MulByte 0x09#8 s0 ^^^ gf2p8MulByte 0x0e#8 s1 ^^^ gf2p8MulByte 0x0b#8 s2 ^^^ gf2p8MulByte 0x0d#8 s3
  let r2 := gf2p8MulByte 0x0d#8 s0 ^^^ gf2p8MulByte 0x09#8 s1 ^^^ gf2p8MulByte 0x0e#8 s2 ^^^ gf2p8MulByte 0x0b#8 s3
  let r3 := gf2p8MulByte 0x0b#8 s0 ^^^ gf2p8MulByte 0x0d#8 s1 ^^^ gf2p8MulByte 0x09#8 s2 ^^^ gf2p8MulByte 0x0e#8 s3
  r3 ++ r2 ++ r1 ++ r0

/-- Apply FIPS-197 `MixColumns` to all 4 columns of a 128-bit AES state. -/
def aesMixColumns (v : BitVec 128) : BitVec 128 :=
  packLanes 32 (fun c => aesMixColumn (xmmLane v 32 c)) 4 0#128

/-- Apply FIPS-197 `InvMixColumns` to all 4 columns of a 128-bit AES state. -/
def aesInvMixColumns (v : BitVec 128) : BitVec 128 :=
  packLanes 32 (fun c => aesInvMixColumn (xmmLane v 32 c)) 4 0#128

/-- One `AESENC` round: `MixColumns(SubBytes(ShiftRows(state))) XOR roundKey`. -/
def aesEnc128 (state roundKey : BitVec 128) : BitVec 128 :=
  aesMixColumns (aesSubBytes (aesShiftRows state)) ^^^ roundKey

/-- One `AESENCLAST` round: `SubBytes(ShiftRows(state)) XOR roundKey`. -/
def aesEncLast128 (state roundKey : BitVec 128) : BitVec 128 :=
  aesSubBytes (aesShiftRows state) ^^^ roundKey

/-- One `AESDEC` round: `InvMixColumns(InvSubBytes(InvShiftRows(state))) XOR roundKey`. -/
def aesDec128 (state roundKey : BitVec 128) : BitVec 128 :=
  aesInvMixColumns (aesInvSubBytes (aesInvShiftRows state)) ^^^ roundKey

/-- One `AESDECLAST` round: `InvSubBytes(InvShiftRows(state)) XOR roundKey`. -/
def aesDecLast128 (state roundKey : BitVec 128) : BitVec 128 :=
  aesInvSubBytes (aesInvShiftRows state) ^^^ roundKey

/-- Dispatch one 128-bit AES round kernel by `AesOp`. -/
def aesRound128 (op : AesOp) (state roundKey : BitVec 128) : BitVec 128 :=
  match op with
  | .enc     => aesEnc128 state roundKey
  | .encLast => aesEncLast128 state roundKey
  | .dec     => aesDec128 state roundKey
  | .decLast => aesDecLast128 state roundKey

/-- `AESIMC` 128-bit kernel: `InvMixColumns(src)`. -/
def aesImc128 (src : BitVec 128) : BitVec 128 :=
  aesInvMixColumns src

/-- Apply FIPS-197 `SubWord` to all 4 bytes of a 32-bit word. -/
def aesSubWord (w : BitVec 32) : BitVec 32 :=
  aesSbox (w.extractLsb' 24 8) ++ aesSbox (w.extractLsb' 16 8) ++
  aesSbox (w.extractLsb' 8 8)  ++ aesSbox (w.extractLsb' 0 8)

/-- `AESKEYGENASSIST` 128-bit kernel (FIPS-197 `RotWord` on a little-endian dword is `ror32 · 8`). -/
def aesKeygenAssist128 (src : BitVec 128) (imm : BitVec 8) : BitVec 128 :=
  let x1 := src.extractLsb' 32 32
  let x3 := src.extractLsb' 96 32
  let rcon : BitVec 32 := imm.zeroExtend 32
  let sw1 := aesSubWord x1
  let sw3 := aesSubWord x3
  let d0 := sw1
  let d1 := ror32 sw1 8 ^^^ rcon
  let d2 := sw3
  let d3 := ror32 sw3 8 ^^^ rcon
  d3 ++ d2 ++ d1 ++ d0

/-! ## PCLMULQDQ / VPCLMULQDQ Pure 128-Bit Kernel -/

/-- Tail-recursive carry-less multiplication of two 64-bit polynomials in `GF(2)[x]`. -/
def clmul64Aux (x : BitVec 128) (y : BitVec 64) : Nat → BitVec 128 → BitVec 128
  | 0, acc => acc
  | n + 1, acc =>
    let acc' := if y.getLsbD 0 then acc ^^^ x else acc
    clmul64Aux (x <<< 1) (y >>> 1) n acc'

/-- Carry-less 64×64 → 128-bit polynomial product (`DEST[127]` is always `0`). -/
def clmul64 (x y : BitVec 64) : BitVec 128 :=
  clmul64Aux (x.zeroExtend 128) y 64 0#128

/-- `PCLMULQDQ` 128-bit kernel selecting quadwords via `imm[0]` (for `a`) and `imm[4]` (for `b`). -/
def pclmulqdq128 (a b : BitVec 128) (imm : BitVec 8) : BitVec 128 :=
  let x := if imm.getLsbD 0 then a.extractLsb' 64 64 else a.extractLsb' 0 64
  let y := if imm.getLsbD 4 then b.extractLsb' 64 64 else b.extractLsb' 0 64
  clmul64 x y

/-! ## SHA-NI Pure 128-Bit Kernels -/

/-- SHA-1 round logic function `f_k(b, c, d)` and round constant `K_k` for `imm[1:0]`. -/
@[inline] def sha1RoundFnConst (sel : BitVec 2) (b c d : BitVec 32) : BitVec 32 × BitVec 32 :=
  match sel.toNat with
  | 0 => ((b &&& c) ^^^ ((~~~b) &&& d), 0x5A827999#32)
  | 1 => (b ^^^ c ^^^ d,                0x6ED9EBA1#32)
  | 2 => ((b &&& c) ^^^ (b &&& d) ^^^ (c &&& d), 0x8F1BBCDC#32)
  | _ => (b ^^^ c ^^^ d,                0xCA62C1D6#32)

/-- `SHA1RNDS4` 128-bit kernel: 4 SHA-1 compression rounds on `(A, B, C, D)` in `src1`
    with `(W0+E, W1, W2, W3)` in `src2` (big-endian dword order `[127:96]..[31:0]`). -/
def sha1Rnds4_128 (src1 src2 : BitVec 128) (imm : BitVec 8) : BitVec 128 :=
  let sel : BitVec 2 := imm.extractLsb' 0 2
  let a0  := src1.extractLsb' 96 32
  let b0  := src1.extractLsb' 64 32
  let c0  := src1.extractLsb' 32 32
  let d0  := src1.extractLsb' 0 32
  let w0e := src2.extractLsb' 96 32
  let w1  := src2.extractLsb' 64 32
  let w2  := src2.extractLsb' 32 32
  let w3  := src2.extractLsb' 0 32
  -- Round 0 (E_0 is already pre-added into W0E)
  let (f0, k) := sha1RoundFnConst sel b0 c0 d0
  let a1 := f0 + rol32 a0 5 + w0e + k
  let b1 := a0
  let c1 := rol32 b0 30
  let d1 := c0
  let e1 := d0
  -- Round 1
  let (f1, _) := sha1RoundFnConst sel b1 c1 d1
  let a2 := f1 + rol32 a1 5 + w1 + e1 + k
  let b2 := a1
  let c2 := rol32 b1 30
  let d2 := c1
  let e2 := d1
  -- Round 2
  let (f2, _) := sha1RoundFnConst sel b2 c2 d2
  let a3 := f2 + rol32 a2 5 + w2 + e2 + k
  let b3 := a2
  let c3 := rol32 b2 30
  let d3 := c2
  let e3 := d2
  -- Round 3
  let (f3, _) := sha1RoundFnConst sel b3 c3 d3
  let a4 := f3 + rol32 a3 5 + w3 + e3 + k
  let b4 := a3
  let c4 := rol32 b3 30
  let d4 := c3
  a4 ++ b4 ++ c4 ++ d4

/-- `SHA1NEXTE` 128-bit kernel: adds `ROL32(src1[127:96], 30)` to `src2[127:96]`, copying `[95:0]` from `src2`. -/
def sha1NextE_128 (src1 src2 : BitVec 128) : BitVec 128 :=
  let tmp := rol32 (src1.extractLsb' 96 32) 30
  let d3 := src2.extractLsb' 96 32 + tmp
  d3 ++ src2.extractLsb' 0 96

/-- `SHA1MSG1` 128-bit kernel: intermediate SHA-1 message schedule XOR across `(W0..W3, W4..W5)`. -/
def sha1Msg1_128 (src1 src2 : BitVec 128) : BitVec 128 :=
  let w0 := src1.extractLsb' 96 32
  let w1 := src1.extractLsb' 64 32
  let w2 := src1.extractLsb' 32 32
  let w3 := src1.extractLsb' 0 32
  let w4 := src2.extractLsb' 96 32
  let w5 := src2.extractLsb' 64 32
  (w2 ^^^ w0) ++ (w3 ^^^ w1) ++ (w4 ^^^ w2) ++ (w5 ^^^ w3)

/-- `SHA1MSG2` 128-bit kernel: final SHA-1 message schedule XOR and rotate-left-1 (`W16..W19`). -/
def sha1Msg2_128 (src1 src2 : BitVec 128) : BitVec 128 :=
  let w13 := src2.extractLsb' 64 32
  let w14 := src2.extractLsb' 32 32
  let w15 := src2.extractLsb' 0 32
  let w16 := rol32 (src1.extractLsb' 96 32 ^^^ w13) 1
  let w17 := rol32 (src1.extractLsb' 64 32 ^^^ w14) 1
  let w18 := rol32 (src1.extractLsb' 32 32 ^^^ w15) 1
  let w19 := rol32 (src1.extractLsb' 0 32  ^^^ w16) 1
  w16 ++ w17 ++ w18 ++ w19

/-- FIPS 180-4 SHA-256 `Ch(e, f, g)`. -/
@[inline] def sha256Ch (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

/-- FIPS 180-4 SHA-256 `Maj(a, b, c)`. -/
@[inline] def sha256Maj (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- FIPS 180-4 SHA-256 `Σ0(x)`. -/
@[inline] def sha256BigSigma0 (x : BitVec 32) : BitVec 32 :=
  ror32 x 2 ^^^ ror32 x 13 ^^^ ror32 x 22

/-- FIPS 180-4 SHA-256 `Σ1(x)`. -/
@[inline] def sha256BigSigma1 (x : BitVec 32) : BitVec 32 :=
  ror32 x 6 ^^^ ror32 x 11 ^^^ ror32 x 25

/-- FIPS 180-4 SHA-256 `σ0(x)`. -/
@[inline] def sha256SmallSigma0 (x : BitVec 32) : BitVec 32 :=
  ror32 x 7 ^^^ ror32 x 18 ^^^ (x >>> 3)

/-- FIPS 180-4 SHA-256 `σ1(x)`. -/
@[inline] def sha256SmallSigma1 (x : BitVec 32) : BitVec 32 :=
  ror32 x 17 ^^^ ror32 x 19 ^^^ (x >>> 10)

/-- `SHA256RNDS2` 128-bit kernel: 2 SHA-256 rounds using `(C,D,G,H)` from `src1`, `(A,B,E,F)` from
    `src2`, and `(WK0, WK1)` from implicit `xmm0[63:0]`, producing `(A2,B2,E2,F2)`. -/
def sha256Rnds2_128 (src1 src2 xmm0 : BitVec 128) : BitVec 128 :=
  let a0  := src2.extractLsb' 96 32
  let b0  := src2.extractLsb' 64 32
  let c0  := src1.extractLsb' 96 32
  let d0  := src1.extractLsb' 64 32
  let e0  := src2.extractLsb' 32 32
  let f0  := src2.extractLsb' 0 32
  let g0  := src1.extractLsb' 32 32
  let h0  := src1.extractLsb' 0 32
  let wk0 := xmm0.extractLsb' 0 32
  let wk1 := xmm0.extractLsb' 32 32
  -- Round 0
  let t0 := sha256Ch e0 f0 g0 + sha256BigSigma1 e0 + wk0 + h0
  let a1 := t0 + sha256Maj a0 b0 c0 + sha256BigSigma0 a0
  let b1 := a0
  let c1 := b0
  let d1 := c0
  let e1 := t0 + d0
  let f1 := e0
  let g1 := f0
  let h1 := g0
  -- Round 1
  let t1 := sha256Ch e1 f1 g1 + sha256BigSigma1 e1 + wk1 + h1
  let a2 := t1 + sha256Maj a1 b1 c1 + sha256BigSigma0 a1
  let b2 := a1
  let e2 := t1 + d1
  let f2 := e1
  a2 ++ b2 ++ e2 ++ f2

/-- `SHA256MSG1` 128-bit kernel: intermediate SHA-256 message schedule (`W3..W0` in little-endian dword order). -/
def sha256Msg1_128 (src1 src2 : BitVec 128) : BitVec 128 :=
  let w4 := src2.extractLsb' 0 32
  let w3 := src1.extractLsb' 96 32
  let w2 := src1.extractLsb' 64 32
  let w1 := src1.extractLsb' 32 32
  let w0 := src1.extractLsb' 0 32
  (w3 + sha256SmallSigma0 w4) ++
  (w2 + sha256SmallSigma0 w3) ++
  (w1 + sha256SmallSigma0 w2) ++
  (w0 + sha256SmallSigma0 w1)

/-- `SHA256MSG2` 128-bit kernel: final SHA-256 message schedule (`W19..W16` in little-endian dword order). -/
def sha256Msg2_128 (src1 src2 : BitVec 128) : BitVec 128 :=
  let w14 := src2.extractLsb' 64 32
  let w15 := src2.extractLsb' 96 32
  let w16 := src1.extractLsb' 0 32  + sha256SmallSigma1 w14
  let w17 := src1.extractLsb' 32 32 + sha256SmallSigma1 w15
  let w18 := src1.extractLsb' 64 32 + sha256SmallSigma1 w16
  let w19 := src1.extractLsb' 96 32 + sha256SmallSigma1 w17
  w19 ++ w18 ++ w17 ++ w16

/-! ## GFNI Pure 128-Bit Kernels -/

/-- Bit parity of a byte (`true` iff odd number of set bits). -/
@[inline] def gf2p8Parity (x : BitVec 8) : Bool :=
  xor (x.getLsbD 0) (xor (x.getLsbD 1) (xor (x.getLsbD 2) (xor (x.getLsbD 3)
    (xor (x.getLsbD 4) (xor (x.getLsbD 5) (xor (x.getLsbD 6) (x.getLsbD 7)))))))

/-- GFNI byte affine transformation: `ret.bit[i] = parity(mat.byte[7 - i] AND x) XOR imm.bit[i]`. -/
def gf2p8AffineByte (mat : BitVec 64) (x : BitVec 8) (imm : BitVec 8) : BitVec 8 :=
  let bit (i : Nat) : BitVec 8 :=
    let row := mat.extractLsb' ((7 - i) * 8) 8
    if xor (gf2p8Parity (row &&& x)) (imm.getLsbD i) then 1#8 <<< i else 0#8
  bit 0 ||| bit 1 ||| bit 2 ||| bit 3 ||| bit 4 ||| bit 5 ||| bit 6 ||| bit 7

/-- `GF2P8AFFINEQB` / `GF2P8AFFINEINVQB` 128-bit kernel (`src1` = byte vector `x`, `src2` = two 64-bit matrices `A`). -/
def gf2p8Affine128 (op : GfniAffineOp) (src1 src2 : BitVec 128) (imm : BitVec 8) : BitVec 128 :=
  packLanes 8 (fun idx =>
    let qw := xmmLane src2 64 (idx / 8)
    let x0 := xmmLane src1 8 idx
    let x := match op with | .affine => x0 | .affineInv => gf2p8InvByte x0
    gf2p8AffineByte qw x imm) 16 0#128

/-- `GF2P8MULB` 128-bit kernel: lane-wise `GF(2^8)` byte multiplication modulo `0x11B`. -/
def gf2p8Mul128 (src1 src2 : BitVec 128) : BitVec 128 :=
  packLanes 8 (fun i => gf2p8MulByte (xmmLane src1 8 i) (xmmLane src2 8 i)) 16 0#128

/-! ## CPUID Feature-Gate Helpers & Nondeterministic Classification -/

/-- CPUID feature gate for VEX `VAESENC`/`VAESENCLAST`/`VAESDEC`/`VAESDECLAST`:
    128-bit requires `AVX + AES`; 256-bit requires `AVX + VAES`. -/
@[inline] def vaesRoundEnabled (w : VexWidth) (cpu : CpuProfile) : Bool :=
  cpu.avxEnabled && (if w == .w256 then cpu.vaes else cpu.aes)

/-- CPUID feature gate for VEX `VPCLMULQDQ`:
    128-bit requires `AVX + PCLMULQDQ`; 256-bit requires `AVX + VPCLMULQDQ`. -/
@[inline] def vpclmulEnabled (w : VexWidth) (cpu : CpuProfile) : Bool :=
  cpu.avxEnabled && (if w == .w256 then cpu.vpclmulqdq else cpu.pclmulqdq)

/-- CPUID feature gate for `CLFLUSH` (baseline), `CLFLUSHOPT`, and `CLWB`. -/
@[inline] def cacheFlushEnabled (kind : CacheFlushKind) (cpu : CpuProfile) : Bool :=
  match kind with
  | .clflush    => true
  | .clflushopt => cpu.clflushopt
  | .clwb       => cpu.clwb

/-- True for hardware-nondeterministic instructions (`RDRAND`, `RDSEED`, `RDTSC`, `RDTSCP`,
    `CPUID`, `XGETBV`) whose enabled transitions step relationally via `NondetHwStep`
    (`Step.exec_nondet`). -/
def Instr.isNondetHw : Instr → Bool
  | .rdrand .. | .rdseed .. | .rdtsc | .rdtscp | .cpuid | .xgetbv => true
  | _ => false

/-! ## Instruction Evaluators -/

/-- Execute legacy 128-bit `AESENC` / `AESENCLAST` / `AESDEC` / `AESDECLAST` (`cpu.aes`, 16B aligned). -/
def evalAesRound {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : AesOp) (dst : XmmReg)
    (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.aes then EvalResult.fault s "#UD: AES-NI requires AES"
  else
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok rk =>
      let res := aesRound128 op (s.readXmm dst) rk
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute legacy 128-bit `AESIMC` (`cpu.aes`, 16B aligned). -/
def evalAesImc {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst : XmmReg)
    (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.aes then EvalResult.fault s "#UD: aesimc requires AES"
  else
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      EvalResult.pure ((s.writeXmm dst (aesImc128 v)).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute legacy 128-bit `AESKEYGENASSIST` (`cpu.aes`, 16B aligned). -/
def evalAesKeygenAssist {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst : XmmReg)
    (src : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.aes then EvalResult.fault s "#UD: aeskeygenassist requires AES"
  else
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let res := aesKeygenAssist128 v imm
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute VEX 128/256-bit `VAESENC` / `VAESENCLAST` / `VAESDEC` / `VAESDECLAST` (unaligned). -/
def evalVaesRound {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth) (op : AesOp)
    (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !vaesRoundEnabled w s.cpu then EvalResult.fault s "#UD: VAES round requires AVX+AES/VAES"
  else
    match readVecRm s (w == .w256) false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v2 =>
      let v1 := readVexReg w src1 s
      let res := liftLane256 (aesRound128 op) v1 v2
      EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute VEX 128-bit `VAESIMC` (`cpu.avxEnabled && cpu.aes`, unaligned, zeroes upper bits). -/
def evalVaesImc {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst : XmmReg)
    (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !(s.cpu.avxEnabled && s.cpu.aes) then EvalResult.fault s "#UD: vaesimc requires AVX+AES"
  else
    match readXmmRm128 s src insnLen false with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      EvalResult.pure ((s.writeVexXmm dst (aesImc128 v)).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute VEX 128-bit `VAESKEYGENASSIST` (`cpu.avxEnabled && cpu.aes`, unaligned, zeroes upper bits). -/
def evalVaesKeygenAssist {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst : XmmReg)
    (src : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !(s.cpu.avxEnabled && s.cpu.aes) then
    EvalResult.fault s "#UD: vaeskeygenassist requires AVX+AES"
  else
    match readXmmRm128 s src insnLen false with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let res := aesKeygenAssist128 v imm
      EvalResult.pure ((s.writeVexXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute legacy 128-bit `PCLMULQDQ` (`cpu.pclmulqdq`, 16B aligned). -/
def evalPclmulqdq {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst : XmmReg)
    (src : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.pclmulqdq then EvalResult.fault s "#UD: pclmulqdq requires PCLMULQDQ"
  else
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let res := pclmulqdq128 (s.readXmm dst) v imm
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute VEX 128/256-bit `VPCLMULQDQ` (unaligned). -/
def evalVpclmulqdq {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !vpclmulEnabled w s.cpu then EvalResult.fault s "#UD: vpclmulqdq requires AVX+PCLMULQDQ/VPCLMULQDQ"
  else
    match readVecRm s (w == .w256) false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v2 =>
      let v1 := readVexReg w src1 s
      let res := liftLane256 (fun a b => pclmulqdq128 a b imm) v1 v2
      EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute two-operand SHA-NI instructions (`SHA1NEXTE`, `SHA1MSG1`, `SHA1MSG2`, `SHA256RNDS2`,
    `SHA256MSG1`, `SHA256MSG2`; `cpu.sha`, 16B aligned per Intel SDM Table 2-21 Type 4 and
    `sail-x86`). -/
def evalShaOp {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : ShaOp) (dst : XmmReg)
    (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.sha then EvalResult.fault s "#UD: SHA-NI requires SHA"
  else
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok v2 =>
      let v1 := s.readXmm dst
      let res :=
        match op with
        | .sha1NextE   => sha1NextE_128 v1 v2
        | .sha1Msg1    => sha1Msg1_128 v1 v2
        | .sha1Msg2    => sha1Msg2_128 v1 v2
        | .sha256Rnds2 => sha256Rnds2_128 v1 v2 (s.readXmm .xmm0)
        | .sha256Msg1  => sha256Msg1_128 v1 v2
        | .sha256Msg2  => sha256Msg2_128 v1 v2
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `SHA1RNDS4` (`cpu.sha`, 16B aligned per Intel SDM Table 2-21 Type 4 and `sail-x86`). -/
def evalSha1Rnds4 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst : XmmReg)
    (src : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sha then EvalResult.fault s "#UD: sha1rnds4 requires SHA"
  else
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok v2 =>
      let res := sha1Rnds4_128 (s.readXmm dst) v2 imm
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute legacy 128-bit `GF2P8AFFINEQB` / `GF2P8AFFINEINVQB` (`cpu.gfni`, 16B aligned). -/
def evalGf2p8Affine {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : GfniAffineOp)
    (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.gfni then EvalResult.fault s "#UD: GFNI requires GFNI"
  else
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok v2 =>
      let res := gf2p8Affine128 op (s.readXmm dst) v2 imm
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute legacy 128-bit `GF2P8MULB` (`cpu.gfni`, 16B aligned). -/
def evalGf2p8Mul {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (dst : XmmReg)
    (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.gfni then EvalResult.fault s "#UD: gf2p8mulb requires GFNI"
  else
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok v2 =>
      let res := gf2p8Mul128 (s.readXmm dst) v2
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute VEX 128/256-bit `VGF2P8AFFINEQB` / `VGF2P8AFFINEINVQB` (`cpu.avxEnabled && cpu.gfni`, unaligned). -/
def evalVgf2p8Affine {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth) (op : GfniAffineOp)
    (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !(s.cpu.avxEnabled && s.cpu.gfni) then EvalResult.fault s "#UD: VGF2P8AFFINE requires AVX+GFNI"
  else
    match readVecRm s (w == .w256) false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v2 =>
      let v1 := readVexReg w src1 s
      let res := liftLane256 (fun a b => gf2p8Affine128 op a b imm) v1 v2
      EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute VEX 128/256-bit `VGF2P8MULB` (`cpu.avxEnabled && cpu.gfni`, unaligned). -/
def evalVgf2p8Mul {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : VexWidth)
    (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !(s.cpu.avxEnabled && s.cpu.gfni) then EvalResult.fault s "#UD: vgf2p8mulb requires AVX+GFNI"
  else
    match readVecRm s (w == .w256) false src2 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v2 =>
      let v1 := readVexReg w src1 s
      let res := liftLane256 gf2p8Mul128 v1 v2
      EvalResult.pure ((writeVexWidth w dst res s).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Deterministic fallback evaluator for `RDRAND`: faults `#UD` when `cpu.rdrand = false`,
    otherwise takes the architecturally valid retry (`CF = 0`, destination zeroed) transition.
    Enabled small-step execution uses `NondetHwStep` (`Step.exec_nondet`). -/
def evalRdrand {OsExt VmExt : Type} (sz : OpSize) (dst : Reg64) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.rdrand then EvalResult.fault s "#UD: rdrand requires RDRAND"
  else
    let flags : RFlags :=
      { cf := false, pf := false, af := false, zf := false, sf := false, of := false,
        df := s.rflags.df }
    EvalResult.pure
      (((s.writeRegSize sz dst 0#64).setRFlags flags).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Deterministic fallback evaluator for `RDSEED`: faults `#UD` when `cpu.rdseed = false`,
    otherwise takes the architecturally valid retry (`CF = 0`, destination zeroed) transition.
    Enabled small-step execution uses `NondetHwStep` (`Step.exec_nondet`). -/
def evalRdseed {OsExt VmExt : Type} (sz : OpSize) (dst : Reg64) (insnLen : Nat)
    (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !s.cpu.rdseed then EvalResult.fault s "#UD: rdseed requires RDSEED"
  else
    let flags : RFlags :=
      { cf := false, pf := false, af := false, zf := false, sf := false, of := false,
        df := s.rflags.df }
    EvalResult.pure
      (((s.writeRegSize sz dst 0#64).setRFlags flags).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Deterministic fallback evaluator for `RDTSC` (`RAX := 0, RDX := 0`).
    Small-step execution uses `NondetHwStep` (`Step.exec_nondet`). -/
def evalRdtsc {OsExt VmExt : Type} (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  EvalResult.pure
    (((s.writeReg32 .rax 0#32).writeReg32 .rdx 0#32).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Deterministic fallback evaluator for `RDTSCP`: faults `#UD` when `cpu.rdtscp = false`,
    otherwise writes `RAX := 0, RDX := 0, RCX := 0`.
    Enabled small-step execution uses `NondetHwStep` (`Step.exec_nondet`). -/
def evalRdtscp {OsExt VmExt : Type} (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.rdtscp then EvalResult.fault s "#UD: rdtscp requires RDTSCP"
  else
    EvalResult.pure
      ((((s.writeReg32 .rax 0#32).writeReg32 .rdx 0#32).writeReg32 .rcx 0#32).setRip
        (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `CLFLUSH`, `CLFLUSHOPT`, or `CLWB`: enforces CPUID feature gate (`CLFLUSHOPT`/`CLWB`)
    and 1-byte read-permission check (`#PF` on unmapped/unreadable address), then advances `RIP`. -/
def evalCacheFlush {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (kind : CacheFlushKind)
    (addr : MemAddr) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  if !cacheFlushEnabled kind s.cpu then
    match kind with
    | .clflush    => EvalResult.pure (s.setRip (s.rip + BitVec.ofNat 64 insnLen))
    | .clflushopt => EvalResult.fault s "#UD: clflushopt requires CLFLUSHOPT"
    | .clwb       => EvalResult.fault s "#UD: clwb requires CLWB"
  else
    let ea := evalAddr s addr insnLen
    if !s.mem.canRead ea 1 then
      EvalResult.fault s "#PF: unreadable memory (cache flush)"
    else
      EvalResult.pure (s.setRip (s.rip + BitVec.ofNat 64 insnLen))

end X86
