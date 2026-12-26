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
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Ref -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs
meta import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Ref
meta import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math

/-!
# Shared Pure Models & Constants for ARMv8 Hardware SHA-512 (`CryptoSha512.Armv8.Defs`)

Pure `BitVec 64` / `BitVec 128` functional model matching `sha2::sha512::aarch64_sha3::compress`
(`sha2` `0.11.0`) and `cpufeatures` `sha3_hwcap` (`AT_HWCAP` mask `0x220000 = HWCAP_SHA3 | HWCAP_SHA512`),
together with the `K64` 128-bit vector constants (`K64[0..16]` in `.rodata.cst16` and `K64[16..80]`
in `.rodata`).
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs

open Arm64
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs
  (bytesToU128LE u128ToBytesLE)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Ref
  (sha512K sha512CompressState)

/-! ## 1. `cpufeatures` `sha3_hwcap` Feature Byte (`0x220000 = HWCAP_SHA3 | HWCAP_SHA512`) -/

/-- `cpufeatures` `sha3_hwcap` flag byte (`1` iff `(hwcap &&& ((1 <<< 17) ||| (1 <<< 21))) != 0`, else `0`). -/
@[expose] def sha3HwcapDetectByte (hwcap : BitVec 64) : BitVec 8 :=
  if (hwcap &&& ((1#64 <<< 17) ||| (1#64 <<< 21))) != 0#64 then 1#8 else 0#8

theorem sha3HwcapDetectByte_mem (hwcap : BitVec 64) :
    sha3HwcapDetectByte hwcap = 0#8 ∨ sha3HwcapDetectByte hwcap = 1#8 := by
  unfold sha3HwcapDetectByte
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-! ## 2. 128-Bit 2-Lane `u64` SIMD Helpers (`ADD.2D`, `EXT #8`, `REV64.16B`, `SHA512*`) -/

/-- Pack two 64-bit words `(lo, hi)` into a 128-bit vector (`lo` in bits `0..63`, `hi` in `64..127`). -/
@[expose] def u128OfU64sLE (lo hi : BitVec 64) : BitVec 128 :=
  hi ++ lo

/-- `REV64 Vd.16B, Vn.16B`: reverse the 8 bytes inside each 64-bit lane. -/
@[expose] def simdRev64 (v : BitVec 128) : BitVec 128 :=
  Arm64.rev64 (v.extractLsb' 64 64) ++ Arm64.rev64 (v.extractLsb' 0 64)

/-- `ADD Vd.2D, Vn.2D, Vm.2D`: lane-wise 64-bit addition across two 64-bit lanes. -/
@[expose] def simdAdd2D (x y : BitVec 128) : BitVec 128 :=
  (x.extractLsb' 64 64 + y.extractLsb' 64 64) ++ (x.extractLsb' 0 64 + y.extractLsb' 0 64)

/-- `EXT Vd.16B, Vn.16B, Vm.16B, #8` (`vextq_u64(vn, vm, 1)`): `(vm[63:0] : vn[127:64])`. -/
@[expose] def simdExt8 (vn vm : BitVec 128) : BitVec 128 :=
  (vm.extractLsb' 0 64) ++ (vn.extractLsb' 64 64)

/-- `SHA512SU0 Vd.2D, Vn.2D`. -/
abbrev sha512Su0 (vd vn : BitVec 128) : BitVec 128 :=
  evalCryptoSha512Reg2 vd vn

/-- `SHA512SU1 Vd.2D, Vn.2D, Vm.2D`. -/
abbrev sha512Su1 (vd vn vm : BitVec 128) : BitVec 128 :=
  evalCryptoSha512Reg3 2#2 vd vn vm

/-- `SHA512H Qd, Qn, Vm.2D`. -/
abbrev sha512H (vd vn vm : BitVec 128) : BitVec 128 :=
  evalCryptoSha512Reg3 0#2 vd vn vm

/-- `SHA512H2 Qd, Qn, Vm.2D`. -/
abbrev sha512H2 (vd vn vm : BitVec 128) : BitVec 128 :=
  evalCryptoSha512Reg3 1#2 vd vn vm

/-- Two-round SHA-512 state update matching `aarch64_sha3.rs`:
    `initial_sum = s + rk; sum = ext8(initial_sum, initial_sum) + gh;
     intermed = sha512h(sum, ext8(ef, gh), ext8(cd, ef));
     gh' = sha512h2(intermed, cd, ab); cd' = cd + intermed`,
    followed by rotating `(ab, cd', ef, gh') -> (gh', ab, cd', ef)`. -/
@[expose] def sha512DoubleRound (ab cd ef gh wk : BitVec 128) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let sum := simdAdd2D (simdExt8 wk wk) gh
  let intermed := sha512H sum (simdExt8 ef gh) (simdExt8 cd ef)
  let gh' := sha512H2 intermed cd ab
  let cd' := simdAdd2D cd intermed
  (gh', ab, cd', ef)

/-- Schedule update for two 64-bit words `vsha512su1q_u64(vsha512su0q_u64(s0, s1), s7, ext8(s4, s5))`. -/
@[expose] def sha512SchedStep (s0 s1 s4 s5 s7 : BitVec 128) : BitVec 128 :=
  sha512Su1 (sha512Su0 s0 s1) s7 (simdExt8 s4 s5)

/-! ## 3. `K64` Pair Constants & Single-Block Compression (`aarch64_sha3::compress`) -/

/-- The `p`-th 128-bit round-constant pair `K64[2*p .. 2*p+2]` (`p ∈ 0..39`). -/
@[expose] def sha512KPair (p : Nat) : BitVec 128 :=
  u128OfU64sLE (sha512K.getD (2 * p) 0#64) (sha512K.getD (2 * p + 1) 0#64)

/-- 16-byte little-endian encoding of `sha512KPair p`. -/
@[expose] def sha512KPairBytes (p : Nat) : List (BitVec 8) :=
  u128ToBytesLE (sha512KPair p)

/-- The 512-byte `.rodata` tail `K64[16..80]` (`p = 8..39`, `32 × 16 = 512` bytes). -/
@[expose] def sha512KRestBytes : List (BitVec 8) :=
  (List.range 32).flatMap fun i => sha512KPairBytes (i + 8)

/-- One 16-round outer iteration (`iter ∈ 0..3`, rounds `16*(iter+1) .. 16*(iter+2)-1`) of the
    4-iteration inner loop in `aarch64_sha3::compress`. -/
@[expose] def armv8Sha512InnerIter (iter : Nat)
    (st : (BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128) ×
          Vector (BitVec 128) 8) :
    (BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128) × Vector (BitVec 128) 8 :=
  let ((ab0, cd0, ef0, gh0), s) := st
  let base := 8 * (iter + 1)
  let s0 := sha512SchedStep s[0] s[1] s[4] s[5] s[7]
  let (ab1, cd1, ef1, gh1) := sha512DoubleRound ab0 cd0 ef0 gh0 (simdAdd2D s0 (sha512KPair (base + 0)))
  let s1 := sha512SchedStep s[1] s[2] s[5] s[6] s0
  let (ab2, cd2, ef2, gh2) := sha512DoubleRound ab1 cd1 ef1 gh1 (simdAdd2D s1 (sha512KPair (base + 1)))
  let s2 := sha512SchedStep s[2] s[3] s[6] s[7] s1
  let (ab3, cd3, ef3, gh3) := sha512DoubleRound ab2 cd2 ef2 gh2 (simdAdd2D s2 (sha512KPair (base + 2)))
  let s3 := sha512SchedStep s[3] s[4] s[7] s0 s2
  let (ab4, cd4, ef4, gh4) := sha512DoubleRound ab3 cd3 ef3 gh3 (simdAdd2D s3 (sha512KPair (base + 3)))
  let s4 := sha512SchedStep s[4] s[5] s0 s1 s3
  let (ab5, cd5, ef5, gh5) := sha512DoubleRound ab4 cd4 ef4 gh4 (simdAdd2D s4 (sha512KPair (base + 4)))
  let s5 := sha512SchedStep s[5] s[6] s1 s2 s4
  let (ab6, cd6, ef6, gh6) := sha512DoubleRound ab5 cd5 ef5 gh5 (simdAdd2D s5 (sha512KPair (base + 5)))
  let s6 := sha512SchedStep s[6] s[7] s2 s3 s5
  let (ab7, cd7, ef7, gh7) := sha512DoubleRound ab6 cd6 ef6 gh6 (simdAdd2D s6 (sha512KPair (base + 6)))
  let s7 := sha512SchedStep s[7] s0 s3 s4 s6
  let (ab8, cd8, ef8, gh8) := sha512DoubleRound ab7 cd7 ef7 gh7 (simdAdd2D s7 (sha512KPair (base + 7)))
  ((ab8, cd8, ef8, gh8), #v[s0, s1, s2, s3, s4, s5, s6, s7])

/-- Exact ARMv8 `aarch64_sha3::compress` single-block transition on `(ab, cd, ef, gh)` and 128-byte `blk`. -/
@[expose] def armv8Sha512Block128 (ab0 cd0 ef0 gh0 : BitVec 128) (blk : List (BitVec 8)) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let sInit : Vector (BitVec 128) 8 :=
    Vector.ofFn fun i : Fin 8 => simdRev64 (bytesToU128LE ((blk.drop (16 * i.val)).take 16))
  let (ab1, cd1, ef1, gh1) := sha512DoubleRound ab0 cd0 ef0 gh0 (simdAdd2D sInit[0] (sha512KPair 0))
  let (ab2, cd2, ef2, gh2) := sha512DoubleRound ab1 cd1 ef1 gh1 (simdAdd2D sInit[1] (sha512KPair 1))
  let (ab3, cd3, ef3, gh3) := sha512DoubleRound ab2 cd2 ef2 gh2 (simdAdd2D sInit[2] (sha512KPair 2))
  let (ab4, cd4, ef4, gh4) := sha512DoubleRound ab3 cd3 ef3 gh3 (simdAdd2D sInit[3] (sha512KPair 3))
  let (ab5, cd5, ef5, gh5) := sha512DoubleRound ab4 cd4 ef4 gh4 (simdAdd2D sInit[4] (sha512KPair 4))
  let (ab6, cd6, ef6, gh6) := sha512DoubleRound ab5 cd5 ef5 gh5 (simdAdd2D sInit[5] (sha512KPair 5))
  let (ab7, cd7, ef7, gh7) := sha512DoubleRound ab6 cd6 ef6 gh6 (simdAdd2D sInit[6] (sha512KPair 6))
  let (ab8, cd8, ef8, gh8) := sha512DoubleRound ab7 cd7 ef7 gh7 (simdAdd2D sInit[7] (sha512KPair 7))
  let st1 := armv8Sha512InnerIter 0 ((ab8, cd8, ef8, gh8), sInit)
  let st2 := armv8Sha512InnerIter 1 st1
  let st3 := armv8Sha512InnerIter 2 st2
  let ((abF, cdF, efF, ghF), _) := armv8Sha512InnerIter 3 st3
  (simdAdd2D abF ab0, simdAdd2D cdF cd0, simdAdd2D efF ef0, simdAdd2D ghF gh0)

/-- Pack `Sha512State` (`8 × u64`) into `(ab, cd, ef, gh)` 128-bit little-endian register quadruple. -/
@[expose] def packSha512State128 (st : CryptoVerification.E2E.Sha512State) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let ws := st.toList
  (u128OfU64sLE (ws.getD 0 0#64) (ws.getD 1 0#64),
   u128OfU64sLE (ws.getD 2 0#64) (ws.getD 3 0#64),
   u128OfU64sLE (ws.getD 4 0#64) (ws.getD 5 0#64),
   u128OfU64sLE (ws.getD 6 0#64) (ws.getD 7 0#64))

-- Compile-time consistency check against `Sha512Ref.sha512CompressState` on FIPS 180-4 `"abc"` padded block:
#guard
  let iv := Sha512Math.sha512IV
  let blk := Sha512Math.sha512Pad [0x61#8, 0x62#8, 0x63#8]
  let (ab0, cd0, ef0, gh0) := packSha512State128 iv
  let (ab1, cd1, ef1, gh1) := armv8Sha512Block128 ab0 cd0 ef0 gh0 blk
  u128ToBytesLE ab1 ++ u128ToBytesLE cd1 ++ u128ToBytesLE ef1 ++ u128ToBytesLE gh1 ==
    CryptoVerification.E2E.sha512StateBytesLE (sha512CompressState iv blk)

end LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs
