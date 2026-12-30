/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Arm64
public import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs
meta import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref
meta import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math

/-!
# Shared Pure Models & Constants for ARMv8 Hardware SHA-256 (`CryptoSha256.Armv8.Defs`)

Pure `BitVec 32` / `BitVec 128` functional model matching `sha2::sha256::aarch64_sha2::compress`
(`sha2` `0.11.0`) and `cpufeatures` `sha2_hwcap` (`AT_HWCAP` bit 6 = `HWCAP_SHA2`), together with
the 16 quad-round `K32` 128-bit vector constants.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs

open Arm64
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs
  (bytesToU128LE u128OfU32sLE u128ToBytesLE)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref (sha256K)

/-! ## 1. `cpufeatures` `sha2_hwcap` Feature Byte (`HWCAP_SHA2 = 1 << 6`) -/

/-- `cpufeatures` `sha2_hwcap` flag byte (`1` iff `(hwcap >>> 6) & 1 != 0`, else `0`). -/
@[expose] def sha2HwcapDetectByte (hwcap : BitVec 64) : BitVec 8 :=
  ((hwcap.truncate 32).extractLsb' 6 1).zeroExtend 8

theorem sha2HwcapDetectByte_mem (hwcap : BitVec 64) :
    sha2HwcapDetectByte hwcap = 0#8 ∨ sha2HwcapDetectByte hwcap = 1#8 := by
  unfold sha2HwcapDetectByte
  have h : (hwcap.truncate 32).extractLsb' 6 1 = 0#1 ∨
      (hwcap.truncate 32).extractLsb' 6 1 = 1#1 := by
    generalize (hwcap.truncate 32).extractLsb' 6 1 = b
    revert b; decide
  rcases h with h0 | h1
  · exact Or.inl (by rw [h0]; rfl)
  · exact Or.inr (by rw [h1]; rfl)

/-! ## 2. 128-Bit SIMD Helper Operations (`ADD.4S`, `REV32.16B`, `SHA256SU0`, `SHA256SU1`) -/

/-- Reverse the 4 bytes of a 32-bit word (`REV32` per 32-bit lane). -/
@[expose] def revBytes32 (w : BitVec 32) : BitVec 32 :=
  (w.extractLsb' 0 8) ++ (w.extractLsb' 8 8) ++ (w.extractLsb' 16 8) ++ (w.extractLsb' 24 8)

/-- `REV32 Vd.16B, Vn.16B`: reverse bytes within each of the four 32-bit lanes. -/
@[expose] def simdRev32 (v : BitVec 128) : BitVec 128 :=
  revBytes32 (v.extractLsb' 96 32) ++ revBytes32 (v.extractLsb' 64 32) ++
    revBytes32 (v.extractLsb' 32 32) ++ revBytes32 (v.extractLsb' 0 32)

/-- `ADD Vd.4S, Vn.4S, Vm.4S`: lane-wise 32-bit addition across four 32-bit lanes. -/
@[expose] def simdAdd4S (x y : BitVec 128) : BitVec 128 :=
  (x.extractLsb' 96 32 + y.extractLsb' 96 32) ++
    (x.extractLsb' 64 32 + y.extractLsb' 64 32) ++
    (x.extractLsb' 32 32 + y.extractLsb' 32 32) ++
    (x.extractLsb' 0 32 + y.extractLsb' 0 32)

/-- Pure `BitVec 128` body of `SHA256SU0 Vd.4S, Vn.4S` (`evalCryptoSha2Reg 2#5 vd vn = .ok ...`). -/
@[expose] def sha256Su0 (vd vn : BitVec 128) : BitVec 128 :=
  let t : BitVec 128 := (vn.extractLsb' 0 32) ++ (vd.extractLsb' 32 96)
  (List.range 4).foldl (fun acc e =>
    let elt := t.extractLsb' (e * 32) 32
    let s0 := elt.rotateRight 7 ^^^ elt.rotateRight 18 ^^^ (elt >>> 3)
    let out := s0 + vd.extractLsb' (e * 32) 32
    acc ||| (out.zeroExtend 128 <<< (e * 32))) 0#128

@[simp] theorem evalCryptoSha2Reg_su0 (vd vn : BitVec 128) :
    evalCryptoSha2Reg 2#5 vd vn = .ok (sha256Su0 vd vn) := rfl

/-- Pure `BitVec 128` body of `SHA256SU1 Vd.4S, Vn.4S, Vm.4S` (`evalCryptoSha3Reg 6#3 vd vn vm = .ok ...`). -/
@[expose] def sha256Su1 (vd vn vm : BitVec 128) : BitVec 128 :=
  let t0 : BitVec 128 := (vm.extractLsb' 0 32) ++ (vn.extractLsb' 32 96)
  let sigma1 (elt : BitVec 32) : BitVec 32 :=
    elt.rotateRight 17 ^^^ elt.rotateRight 19 ^^^ (elt >>> 10)
  let r0 := sigma1 (vm.extractLsb' 64 32) + vd.extractLsb' 0 32 + t0.extractLsb' 0 32
  let r1 := sigma1 (vm.extractLsb' 96 32) + vd.extractLsb' 32 32 + t0.extractLsb' 32 32
  let r2 := sigma1 r0 + vd.extractLsb' 64 32 + t0.extractLsb' 64 32
  let r3 := sigma1 r1 + vd.extractLsb' 96 32 + t0.extractLsb' 96 32
  r3 ++ r2 ++ r1 ++ r0

@[simp] theorem evalCryptoSha3Reg_su1 (vd vn vm : BitVec 128) :
    evalCryptoSha3Reg 6#3 vd vn vm = .ok (sha256Su1 vd vn vm) := rfl

@[simp] theorem evalCryptoSha3Reg_h (vd vn vm : BitVec 128) :
    evalCryptoSha3Reg 4#3 vd vn vm = .ok (sha256Hash vd vn vm true) := rfl

@[simp] theorem evalCryptoSha3Reg_h2 (vd vn vm : BitVec 128) :
    evalCryptoSha3Reg 5#3 vd vn vm = .ok (sha256Hash vn vd vm false) := rfl

/-- Combined 4-round update `(SHA256H(abcd, efgh, wk), SHA256H2(efgh, abcd, wk))`. -/
@[expose] def sha256QuadStep (abcd efgh wk : BitVec 128) : BitVec 128 × BitVec 128 :=
  (sha256Hash abcd efgh wk true, sha256Hash abcd efgh wk false)

/-- Combined 4-word schedule update `SHA256SU1(SHA256SU0(s0, s1), s2, s3)`. -/
@[expose] def sha256SchedStep (s0 s1 s2 s3 : BitVec 128) : BitVec 128 :=
  sha256Su1 (sha256Su0 s0 s1) s2 s3

/-! ## 3. 128-Bit Quad-Round Constants `K32[4*q .. 4*q+4]` & Single-Block Compression -/

/-- The `q`-th 128-bit round-constant vector `K32[4*q .. 4*q+4]` (`q ∈ 0..15`). -/
@[expose] def sha256KQuad (q : Nat) : BitVec 128 :=
  u128OfU32sLE (sha256K.getD (4 * q) 0#32) (sha256K.getD (4 * q + 1) 0#32)
    (sha256K.getD (4 * q + 2) 0#32) (sha256K.getD (4 * q + 3) 0#32)

/-- 16-byte little-endian `.rodata.cst16` encoding of `sha256KQuad q`. -/
@[expose] def sha256KQuadBytes (q : Nat) : List (BitVec 8) :=
  u128ToBytesLE (sha256KQuad q)

/-- Exact ARMv8 `aarch64_sha2::compress` single-block transition on `(abcd, efgh)` and 64-byte `blk`. -/
@[expose] def armv8Sha256Block128 (abcd0 efgh0 : BitVec 128) (blk : List (BitVec 8)) :
    BitVec 128 × BitVec 128 :=
  let s0_0 := simdRev32 (bytesToU128LE (blk.take 16))
  let s1_0 := simdRev32 (bytesToU128LE ((blk.drop 16).take 16))
  let s2_0 := simdRev32 (bytesToU128LE ((blk.drop 32).take 16))
  let s3_0 := simdRev32 (bytesToU128LE ((blk.drop 48).take 16))
  -- Quad-rounds 0..3 (rounds 0..15)
  let (abcd1, efgh1) := sha256QuadStep abcd0 efgh0 (simdAdd4S s0_0 (sha256KQuad 0))
  let (abcd2, efgh2) := sha256QuadStep abcd1 efgh1 (simdAdd4S s1_0 (sha256KQuad 1))
  let (abcd3, efgh3) := sha256QuadStep abcd2 efgh2 (simdAdd4S s2_0 (sha256KQuad 2))
  let (abcd4, efgh4) := sha256QuadStep abcd3 efgh3 (simdAdd4S s3_0 (sha256KQuad 3))
  -- Quad-rounds 4..7 (rounds 16..31)
  let s0_1 := sha256SchedStep s0_0 s1_0 s2_0 s3_0
  let (abcd5, efgh5) := sha256QuadStep abcd4 efgh4 (simdAdd4S s0_1 (sha256KQuad 4))
  let s1_1 := sha256SchedStep s1_0 s2_0 s3_0 s0_1
  let (abcd6, efgh6) := sha256QuadStep abcd5 efgh5 (simdAdd4S s1_1 (sha256KQuad 5))
  let s2_1 := sha256SchedStep s2_0 s3_0 s0_1 s1_1
  let (abcd7, efgh7) := sha256QuadStep abcd6 efgh6 (simdAdd4S s2_1 (sha256KQuad 6))
  let s3_1 := sha256SchedStep s3_0 s0_1 s1_1 s2_1
  let (abcd8, efgh8) := sha256QuadStep abcd7 efgh7 (simdAdd4S s3_1 (sha256KQuad 7))
  -- Quad-rounds 8..11 (rounds 32..47)
  let s0_2 := sha256SchedStep s0_1 s1_1 s2_1 s3_1
  let (abcd9, efgh9) := sha256QuadStep abcd8 efgh8 (simdAdd4S s0_2 (sha256KQuad 8))
  let s1_2 := sha256SchedStep s1_1 s2_1 s3_1 s0_2
  let (abcd10, efgh10) := sha256QuadStep abcd9 efgh9 (simdAdd4S s1_2 (sha256KQuad 9))
  let s2_2 := sha256SchedStep s2_1 s3_1 s0_2 s1_2
  let (abcd11, efgh11) := sha256QuadStep abcd10 efgh10 (simdAdd4S s2_2 (sha256KQuad 10))
  let s3_2 := sha256SchedStep s3_1 s0_2 s1_2 s2_2
  let (abcd12, efgh12) := sha256QuadStep abcd11 efgh11 (simdAdd4S s3_2 (sha256KQuad 11))
  -- Quad-rounds 12..15 (rounds 48..63)
  let s0_3 := sha256SchedStep s0_2 s1_2 s2_2 s3_2
  let (abcd13, efgh13) := sha256QuadStep abcd12 efgh12 (simdAdd4S s0_3 (sha256KQuad 12))
  let s1_3 := sha256SchedStep s1_2 s2_2 s3_2 s0_3
  let (abcd14, efgh14) := sha256QuadStep abcd13 efgh13 (simdAdd4S s1_3 (sha256KQuad 13))
  let s2_3 := sha256SchedStep s2_2 s3_2 s0_3 s1_3
  let (abcd15, efgh15) := sha256QuadStep abcd14 efgh14 (simdAdd4S s2_3 (sha256KQuad 14))
  let s3_3 := sha256SchedStep s3_2 s0_3 s1_3 s2_3
  let (abcd16, efgh16) := sha256QuadStep abcd15 efgh15 (simdAdd4S s3_3 (sha256KQuad 15))
  (simdAdd4S abcd16 abcd0, simdAdd4S efgh16 efgh0)

/-- Pack `ShaState` (`8 × u32`) into `(abcd, efgh)` 128-bit little-endian register pair. -/
@[expose] def packSha256State128 (st : CryptoGames.HMAC.ShaState) : BitVec 128 × BitVec 128 :=
  let ws := st.toList
  (u128OfU32sLE (ws.getD 0 0#32) (ws.getD 1 0#32) (ws.getD 2 0#32) (ws.getD 3 0#32),
   u128OfU32sLE (ws.getD 4 0#32) (ws.getD 5 0#32) (ws.getD 6 0#32) (ws.getD 7 0#32))

/-- 32-byte little-endian byte encoding of the 8 `u32` chaining words in `ShaState`. -/
@[expose] def shaStateBytes (st : CryptoGames.HMAC.ShaState) : List (BitVec 8) :=
  st.toList.flatMap Arm64.leBytes32

-- Compile-time consistency check against `Sha256Math.sha256CompressState` on FIPS 180-4 `"abc"` padded block:
#guard
  let iv := CryptoGames.HMAC.sha256IV
  let blk := CryptoGames.HMAC.sha256Pad [0x61#8, 0x62#8, 0x63#8]
  let (abcd0, efgh0) := packSha256State128 iv
  let (abcd1, efgh1) := armv8Sha256Block128 abcd0 efgh0 blk
  u128ToBytesLE abcd1 ++ u128ToBytesLE efgh1 ==
    shaStateBytes (Sha256Math.sha256CompressState iv blk)

end LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Armv8.Defs
