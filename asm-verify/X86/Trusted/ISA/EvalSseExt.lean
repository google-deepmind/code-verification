/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.EvalSse

/-!
# x86-64 Extended SSE2 / SSSE3 / SSE4.1 / SSE4.2 Integer & String Semantics (`X86.Trusted.ISA.EvalSseExt`)

Defines pure 128-bit lane-level kernels (reusable by wider vector extensions) and architectural
instruction evaluators for:
- Extended packed integer ops (`SsePackedIntExtOp`: SSE2 multiply/pack/saturating/sad/avgw/min/max,
  SSSE3 `PSHUFB`/`PMADDUBSW`/`PSIGN*`/`PABS*`/`PHADD*`/`PHSUB*`/`PMULHRSW`,
  SSE4.1 `PMULLD`/`PMULDQ`/`PMIN*`/`PMAX*`/`PCMPEQQ`/`PACKUSDW`, SSE4.2 `PCMPGTQ`);
- `PALIGNR`, `PBLENDW`/`BLENDPS`/`BLENDPD`, `PBLENDVB`/`BLENDVPS`/`BLENDVPD`, `PTEST`;
- `PMOVZX*`/`PMOVSX*`, `PINSR{B,D,Q}`, `PEXTR{B,W,D,Q}`, `INSERTPS`, `EXTRACTPS`;
- SSE4.2 `CRC32` (Castagnoli polynomial `0x11EDC6F41`) and `PCMP{E,I}STR{I,M}`.
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## CPUID Feature Gate for `SsePackedIntExtOp` -/

/-- Whether `op` is enabled under CPU feature profile `cpu`. -/
def SsePackedIntExtOp.isEnabled (op : SsePackedIntExtOp) (cpu : CpuProfile) : Bool :=
  match op with
  | .pmuludq | .pmullw | .pmulhw | .pmulhuw
  | .packuswb | .packsswb | .packssdw
  | .pmaddwd | .psadbw | .pavgw | .pminsw | .pmaxsw
  | .paddsb | .paddsw | .paddusb | .paddusw
  | .psubsb | .psubsw | .psubusb | .psubusw => true
  | .pshufb | .pmaddubsw
  | .psignb | .psignw | .psignd
  | .pabsb | .pabsw | .pabsd
  | .phaddw | .phaddd | .phaddsw
  | .phsubw | .phsubd | .phsubsw
  | .pmulhrsw => cpu.ssse3
  | .pmulld | .pmuldq
  | .pminsb | .pminsd | .pminuw | .pminud
  | .pmaxsb | .pmaxsd | .pmaxuw | .pmaxud
  | .pcmpeqq | .packusdw => cpu.sse4_1
  | .pcmpgtq => cpu.sse4_2

/-! ## Saturation & Pure 128-Bit Packed Integer Kernels -/

/-- Signed saturation to `[-128, 127]` as `BitVec 8`. -/
@[inline] def satS8 (x : Int) : BitVec 8 :=
  BitVec.ofInt 8 (if x > 127 then 127 else if x < -128 then -128 else x)

/-- Unsigned saturation to `[0, 255]` as `BitVec 8`. -/
@[inline] def satU8 (x : Int) : BitVec 8 :=
  BitVec.ofNat 8 (if x > 255 then 255 else if x < 0 then 0 else x.toNat)

/-- Signed saturation to `[-32768, 32767]` as `BitVec 16`. -/
@[inline] def satS16 (x : Int) : BitVec 16 :=
  BitVec.ofInt 16 (if x > 32767 then 32767 else if x < -32768 then -32768 else x)

/-- Unsigned saturation to `[0, 65535]` as `BitVec 16`. -/
@[inline] def satU16 (x : Int) : BitVec 16 :=
  BitVec.ofNat 16 (if x > 65535 then 65535 else if x < 0 then 0 else x.toNat)

/-- Sum of absolute differences of 8 unsigned bytes at byte offset `base` (`0` or `8`). -/
def psadbwHalf (a b : BitVec 128) (base : Nat) : BitVec 64 :=
  let sum : Nat := (List.range 8).foldl (fun acc i =>
    let va := (xmmLane a 8 (base + i)).toNat
    let vb := (xmmLane b 8 (base + i)).toNat
    acc + (if va ≥ vb then va - vb else vb - va)) 0
  BitVec.ofNat 64 sum

/-- Pure 128-bit `PSIGN` lane operation (`control < 0 → -x`, `control == 0 → 0`, `control > 0 → x`). -/
@[inline] def psignLane {w : Nat} (val ctrl : BitVec w) : BitVec w :=
  if ctrl.msb then -val
  else if ctrl == BitVec.ofNat w 0 then BitVec.ofNat w 0
  else val

/-- Pure 128-bit `PABS` lane operation (unsigned magnitude; wraps `INT_MIN` to itself). -/
@[inline] def pabsLane {w : Nat} (val : BitVec w) : BitVec w :=
  if val.msb then -val else val

/-- Pure 128-bit evaluation of `SsePackedIntExtOp` on `(a, b : BitVec 128)` (`a` = first source/dst,
    `b` = second source). Reusable directly for 128-bit lanes of wider VEX/EVEX instructions. -/
def computePackedIntExt (op : SsePackedIntExtOp) (a b : BitVec 128) : BitVec 128 :=
  match op with
  -- SSE2 baseline
  | .pmuludq =>
    packLanes 64 (fun i =>
      let la := (xmmLane a 32 (2 * i)).toNat
      let lb := (xmmLane b 32 (2 * i)).toNat
      BitVec.ofNat 64 (la * lb)) 2 0#128
  | .pmullw =>
    packLanes 16 (fun i => xmmLane a 16 i * xmmLane b 16 i) 8 0#128
  | .pmulhw =>
    packLanes 16 (fun i =>
      let prod : BitVec 32 := BitVec.ofInt 32 ((xmmLane a 16 i).toInt * (xmmLane b 16 i).toInt)
      prod.extractLsb' 16 16) 8 0#128
  | .pmulhuw =>
    packLanes 16 (fun i =>
      let prod : Nat := (xmmLane a 16 i).toNat * (xmmLane b 16 i).toNat
      BitVec.ofNat 16 (prod >>> 16)) 8 0#128
  | .packuswb =>
    packLanes 8 (fun i =>
      let srcWord := if i < 8 then xmmLane a 16 i else xmmLane b 16 (i - 8)
      satU8 srcWord.toInt) 16 0#128
  | .packsswb =>
    packLanes 8 (fun i =>
      let srcWord := if i < 8 then xmmLane a 16 i else xmmLane b 16 (i - 8)
      satS8 srcWord.toInt) 16 0#128
  | .packssdw =>
    packLanes 16 (fun i =>
      let srcDword := if i < 4 then xmmLane a 32 i else xmmLane b 32 (i - 4)
      satS16 srcDword.toInt) 8 0#128
  | .pmaddwd =>
    packLanes 32 (fun i =>
      let p0 := (xmmLane a 16 (2 * i)).toInt * (xmmLane b 16 (2 * i)).toInt
      let p1 := (xmmLane a 16 (2 * i + 1)).toInt * (xmmLane b 16 (2 * i + 1)).toInt
      BitVec.ofInt 32 (p0 + p1)) 4 0#128
  | .psadbw =>
    (psadbwHalf a b 8) ++ (psadbwHalf a b 0)
  | .pavgw =>
    packLanes 16 (fun i =>
      let la := (xmmLane a 16 i).toNat
      let lb := (xmmLane b 16 i).toNat
      BitVec.ofNat 16 ((la + lb + 1) >>> 1)) 8 0#128
  | .pminsw =>
    packLanes 16 (fun i =>
      let la := xmmLane a 16 i
      let lb := xmmLane b 16 i
      if la.slt lb then la else lb) 8 0#128
  | .pmaxsw =>
    packLanes 16 (fun i =>
      let la := xmmLane a 16 i
      let lb := xmmLane b 16 i
      if lb.slt la then la else lb) 8 0#128
  | .paddsb =>
    packLanes 8 (fun i => satS8 ((xmmLane a 8 i).toInt + (xmmLane b 8 i).toInt)) 16 0#128
  | .paddsw =>
    packLanes 16 (fun i => satS16 ((xmmLane a 16 i).toInt + (xmmLane b 16 i).toInt)) 8 0#128
  | .paddusb =>
    packLanes 8 (fun i =>
      BitVec.ofNat 8 (Nat.min 255 ((xmmLane a 8 i).toNat + (xmmLane b 8 i).toNat))) 16 0#128
  | .paddusw =>
    packLanes 16 (fun i =>
      BitVec.ofNat 16 (Nat.min 65535 ((xmmLane a 16 i).toNat + (xmmLane b 16 i).toNat))) 8 0#128
  | .psubsb =>
    packLanes 8 (fun i => satS8 ((xmmLane a 8 i).toInt - (xmmLane b 8 i).toInt)) 16 0#128
  | .psubsw =>
    packLanes 16 (fun i => satS16 ((xmmLane a 16 i).toInt - (xmmLane b 16 i).toInt)) 8 0#128
  | .psubusb =>
    packLanes 8 (fun i =>
      BitVec.ofNat 8 ((xmmLane a 8 i).toNat - (xmmLane b 8 i).toNat)) 16 0#128
  | .psubusw =>
    packLanes 16 (fun i =>
      BitVec.ofNat 16 ((xmmLane a 16 i).toNat - (xmmLane b 16 i).toNat)) 8 0#128
  -- SSSE3
  | .pshufb =>
    packLanes 8 (fun i =>
      let ctrl := xmmLane b 8 i
      if ctrl.msb then 0#8
      else xmmLane a 8 (ctrl &&& 0x0F#8).toNat) 16 0#128
  | .pmaddubsw =>
    packLanes 16 (fun i =>
      let p0 : Int := Int.ofNat (xmmLane a 8 (2 * i)).toNat * (xmmLane b 8 (2 * i)).toInt
      let p1 : Int := Int.ofNat (xmmLane a 8 (2 * i + 1)).toNat * (xmmLane b 8 (2 * i + 1)).toInt
      satS16 (p0 + p1)) 8 0#128
  | .psignb =>
    packLanes 8 (fun i => psignLane (xmmLane a 8 i) (xmmLane b 8 i)) 16 0#128
  | .psignw =>
    packLanes 16 (fun i => psignLane (xmmLane a 16 i) (xmmLane b 16 i)) 8 0#128
  | .psignd =>
    packLanes 32 (fun i => psignLane (xmmLane a 32 i) (xmmLane b 32 i)) 4 0#128
  | .pabsb =>
    packLanes 8 (fun i => pabsLane (xmmLane b 8 i)) 16 0#128
  | .pabsw =>
    packLanes 16 (fun i => pabsLane (xmmLane b 16 i)) 8 0#128
  | .pabsd =>
    packLanes 32 (fun i => pabsLane (xmmLane b 32 i)) 4 0#128
  | .phaddw =>
    packLanes 16 (fun i =>
      if i < 4 then xmmLane a 16 (2 * i) + xmmLane a 16 (2 * i + 1)
      else xmmLane b 16 (2 * (i - 4)) + xmmLane b 16 (2 * (i - 4) + 1)) 8 0#128
  | .phaddd =>
    packLanes 32 (fun i =>
      if i < 2 then xmmLane a 32 (2 * i) + xmmLane a 32 (2 * i + 1)
      else xmmLane b 32 (2 * (i - 2)) + xmmLane b 32 (2 * (i - 2) + 1)) 4 0#128
  | .phaddsw =>
    packLanes 16 (fun i =>
      if i < 4 then satS16 ((xmmLane a 16 (2 * i)).toInt + (xmmLane a 16 (2 * i + 1)).toInt)
      else satS16 ((xmmLane b 16 (2 * (i - 4))).toInt + (xmmLane b 16 (2 * (i - 4) + 1)).toInt)) 8 0#128
  | .phsubw =>
    packLanes 16 (fun i =>
      if i < 4 then xmmLane a 16 (2 * i) - xmmLane a 16 (2 * i + 1)
      else xmmLane b 16 (2 * (i - 4)) - xmmLane b 16 (2 * (i - 4) + 1)) 8 0#128
  | .phsubd =>
    packLanes 32 (fun i =>
      if i < 2 then xmmLane a 32 (2 * i) - xmmLane a 32 (2 * i + 1)
      else xmmLane b 32 (2 * (i - 2)) - xmmLane b 32 (2 * (i - 2) + 1)) 4 0#128
  | .phsubsw =>
    packLanes 16 (fun i =>
      if i < 4 then satS16 ((xmmLane a 16 (2 * i)).toInt - (xmmLane a 16 (2 * i + 1)).toInt)
      else satS16 ((xmmLane b 16 (2 * (i - 4))).toInt - (xmmLane b 16 (2 * (i - 4) + 1)).toInt)) 8 0#128
  | .pmulhrsw =>
    packLanes 16 (fun i =>
      let prod : BitVec 32 := BitVec.ofInt 32 ((xmmLane a 16 i).toInt * (xmmLane b 16 i).toInt)
      let scaled : BitVec 32 := prod.sshiftRight 14 + 1#32
      scaled.extractLsb' 1 16) 8 0#128
  -- SSE4.1
  | .pmulld =>
    packLanes 32 (fun i => xmmLane a 32 i * xmmLane b 32 i) 4 0#128
  | .pmuldq =>
    packLanes 64 (fun i =>
      let la := (xmmLane a 32 (2 * i)).toInt
      let lb := (xmmLane b 32 (2 * i)).toInt
      BitVec.ofInt 64 (la * lb)) 2 0#128
  | .pminsb =>
    packLanes 8 (fun i =>
      let la := xmmLane a 8 i
      let lb := xmmLane b 8 i
      if la.slt lb then la else lb) 16 0#128
  | .pminsd =>
    packLanes 32 (fun i =>
      let la := xmmLane a 32 i
      let lb := xmmLane b 32 i
      if la.slt lb then la else lb) 4 0#128
  | .pminuw =>
    packLanes 16 (fun i =>
      let la := xmmLane a 16 i
      let lb := xmmLane b 16 i
      if la ≤ lb then la else lb) 8 0#128
  | .pminud =>
    packLanes 32 (fun i =>
      let la := xmmLane a 32 i
      let lb := xmmLane b 32 i
      if la ≤ lb then la else lb) 4 0#128
  | .pmaxsb =>
    packLanes 8 (fun i =>
      let la := xmmLane a 8 i
      let lb := xmmLane b 8 i
      if lb.slt la then la else lb) 16 0#128
  | .pmaxsd =>
    packLanes 32 (fun i =>
      let la := xmmLane a 32 i
      let lb := xmmLane b 32 i
      if lb.slt la then la else lb) 4 0#128
  | .pmaxuw =>
    packLanes 16 (fun i =>
      let la := xmmLane a 16 i
      let lb := xmmLane b 16 i
      if la ≥ lb then la else lb) 8 0#128
  | .pmaxud =>
    packLanes 32 (fun i =>
      let la := xmmLane a 32 i
      let lb := xmmLane b 32 i
      if la ≥ lb then la else lb) 4 0#128
  | .pcmpeqq =>
    packLanes 64 (fun i =>
      if xmmLane a 64 i == xmmLane b 64 i then 0xffffffffffffffff#64 else 0#64) 2 0#128
  | .packusdw =>
    packLanes 16 (fun i =>
      let srcDword := if i < 4 then xmmLane a 32 i else xmmLane b 32 (i - 4)
      satU16 srcDword.toInt) 8 0#128
  -- SSE4.2
  | .pcmpgtq =>
    packLanes 64 (fun i =>
      if (xmmLane b 64 i).slt (xmmLane a 64 i) then 0xffffffffffffffff#64 else 0#64) 2 0#128

/-- Pure 128-bit `PALIGNR`: concatenate `(a : hi, b : lo)`, shift right by `imm * 8` bits, take low 128 bits. -/
def computePalignr128 (a b : BitVec 128) (imm : BitVec 8) : BitVec 128 :=
  let concat : BitVec 256 := a ++ b
  (concat >>> (imm.toNat * 8)).extractLsb' 0 128

/-- Pure 128-bit immediate blend (`PBLENDW`/`BLENDPS`/`BLENDPD`). -/
def computeBlendImm128 (op : SseBlendImmOp) (a b : BitVec 128) (imm : BitVec 8) : BitVec 128 :=
  match op with
  | .pblendw =>
    packLanes 16 (fun i => if imm.getLsbD i then xmmLane b 16 i else xmmLane a 16 i) 8 0#128
  | .blendps =>
    packLanes 32 (fun i => if imm.getLsbD i then xmmLane b 32 i else xmmLane a 32 i) 4 0#128
  | .blendpd =>
    packLanes 64 (fun i => if imm.getLsbD i then xmmLane b 64 i else xmmLane a 64 i) 2 0#128

/-- Pure 128-bit variable blend (`PBLENDVB`/`BLENDVPS`/`BLENDVPD`) controlled by lane MSBs of `mask`. -/
def computeBlendVar128 (op : SseBlendVarOp) (a b mask : BitVec 128) : BitVec 128 :=
  match op with
  | .pblendvb =>
    packLanes 8 (fun i => if (xmmLane mask 8 i).msb then xmmLane b 8 i else xmmLane a 8 i) 16 0#128
  | .blendvps =>
    packLanes 32 (fun i => if (xmmLane mask 32 i).msb then xmmLane b 32 i else xmmLane a 32 i) 4 0#128
  | .blendvpd =>
    packLanes 64 (fun i => if (xmmLane mask 64 i).msb then xmmLane b 64 i else xmmLane a 64 i) 2 0#128

/-- Pure 128-bit packed zero- or sign-extension (`PMOVZX*`/`PMOVSX*`). -/
def computePmovExt128 (op : SsePmovExtOp) (src : BitVec 128) : BitVec 128 :=
  match op with
  | .zxBW => packLanes 16 (fun i => (xmmLane src 8 i).zeroExtend 16) 8 0#128
  | .zxBD => packLanes 32 (fun i => (xmmLane src 8 i).zeroExtend 32) 4 0#128
  | .zxBQ => packLanes 64 (fun i => (xmmLane src 8 i).zeroExtend 64) 2 0#128
  | .zxWD => packLanes 32 (fun i => (xmmLane src 16 i).zeroExtend 32) 4 0#128
  | .zxWQ => packLanes 64 (fun i => (xmmLane src 16 i).zeroExtend 64) 2 0#128
  | .zxDQ => packLanes 64 (fun i => (xmmLane src 32 i).zeroExtend 64) 2 0#128
  | .sxBW => packLanes 16 (fun i => (xmmLane src 8 i).signExtend 16) 8 0#128
  | .sxBD => packLanes 32 (fun i => (xmmLane src 8 i).signExtend 32) 4 0#128
  | .sxBQ => packLanes 64 (fun i => (xmmLane src 8 i).signExtend 64) 2 0#128
  | .sxWD => packLanes 32 (fun i => (xmmLane src 16 i).signExtend 32) 4 0#128
  | .sxWQ => packLanes 64 (fun i => (xmmLane src 16 i).signExtend 64) 2 0#128
  | .sxDQ => packLanes 64 (fun i => (xmmLane src 32 i).signExtend 64) 2 0#128

/-! ## CRC32C Kernel (Polynomial `0x11EDC6F41`, Reflected `0x82F63B78`) -/

/-- Advance a reflected 32-bit CRC32C accumulator by one input bit (polynomial `0x11EDC6F41`). -/
@[inline] def crc32cStepBit (crc : BitVec 32) (bit : Bool) : BitVec 32 :=
  let xorPoly := crc.getLsbD 0 != bit
  let shifted := crc >>> 1
  if xorPoly then shifted ^^^ 0x82F63B78#32 else shifted

/-- Accumulate `nBits` (`8`, `16`, `32`, or `64`) of `src` (LSB-first) into `crc`. -/
def crc32cBits (crc : BitVec 32) (src : BitVec 64) (nBits : Nat) : BitVec 32 :=
  (List.range nBits).foldl (fun acc i => crc32cStepBit acc (src.getLsbD i)) crc

/-! ## SSE4.2 `PCMP{E,I}STR{I,M}` Kernel (Intel SDM Vol. 2B §4.1) -/

/-- Compute implicit string length (index of first zero lane, or `numElems` if none). -/
def pcmpStrImplicitLen (v : BitVec 128) (isWord : Bool) : Nat :=
  let numElems := if isWord then 8 else 16
  let w := if isWord then 16 else 8
  let zeroW := BitVec.ofNat w 0
  let rec go (i : Nat) : Nat :=
    if h : i < numElems then
      if xmmLane v w i == zeroW then i else go (i + 1)
    else numElems
  termination_by numElems - i
  go 0

/-- Compute saturated explicit string length `min |raw| numElems` from signed 32- or 64-bit input. -/
def pcmpStrExplicitLen (raw : BitVec 64) (len64 isWord : Bool) : Nat :=
  let numElems := if isWord then 8 else 16
  let signedVal : Int := if len64 then raw.toInt else (raw.truncate 32).toInt
  Nat.min signedVal.natAbs numElems

/-- Pairwise element comparison `BoolRes[j, i]` (with `a` = `xmm1`, `b` = `xmm2/m128`) and
    valid/invalid override per Intel SDM Vol. 2B Tables 4-2 and 4-7. -/
def pcmpStrElemCmp (a b : BitVec 128) (len1 len2 : Nat)
    (isWord isSigned : Bool) (aggMode : Nat) (j i : Nat) : Bool :=
  let aValid := i < len1
  let bValid := j < len2
  if aValid && bValid then
    let w := if isWord then 16 else 8
    let va := xmmLane a w i
    let vb := xmmLane b w j
    if aggMode == 1 then
      -- Ranges: even i -> b[j] >= a[i], odd i -> b[j] <= a[i]
      if i % 2 == 0 then
        if isSigned then !vb.slt va else vb ≥ va
      else
        if isSigned then !va.slt vb else vb ≤ va
    else
      vb == va
  else
    match aggMode with
    | 0 | 1 => false
    | 2     => !aValid && !bValid
    | _     => !aValid

/-- Compute 16-bit intermediate mask `IntRes2` (bits `[15:8] = 0` when `isWord = true`) per
    Intel SDM Vol. 2B Tables 4-3 and 4-4. -/
def computePcmpStrIntRes2 (a b : BitVec 128) (len1 len2 : Nat) (imm : BitVec 8) : BitVec 16 :=
  let isWord := imm.getLsbD 0
  let isSigned := imm.getLsbD 1
  let aggMode := ((imm >>> 2) &&& 3#8).toNat
  let negPol := imm.getLsbD 4
  let maskPol := imm.getLsbD 5
  let numElems := if isWord then 8 else 16
  let intRes1Bit (j : Nat) : Bool :=
    match aggMode with
    | 0 => -- Equal any
      (List.range numElems).any fun i =>
        pcmpStrElemCmp a b len1 len2 isWord isSigned 0 j i
    | 1 => -- Ranges (pairs i = 0, 2, 4, ...)
      (List.range (numElems / 2)).any fun p =>
        let i := 2 * p
        pcmpStrElemCmp a b len1 len2 isWord isSigned 1 j i &&
        pcmpStrElemCmp a b len1 len2 isWord isSigned 1 j (i + 1)
    | 2 => -- Equal each
      pcmpStrElemCmp a b len1 len2 isWord isSigned 2 j j
    | _ => -- Equal ordered
      (List.range (numElems - j)).all fun i =>
        pcmpStrElemCmp a b len1 len2 isWord isSigned 3 (j + i) i
  (List.range numElems).foldl (fun acc j =>
    let r1 := intRes1Bit j
    let r2 :=
      if !negPol then r1
      else if !maskPol then !r1
      else if j < len2 then !r1 else r1
    if r2 then acc ||| (1#16 <<< j) else acc) 0#16

/-- Index of least-significant (`useMsb = false`) or most-significant (`useMsb = true`) set bit in
    `intRes2[numElems-1:0]`, or `numElems` if `intRes2 == 0`. -/
def pcmpStrIndex (intRes2 : BitVec 16) (numElems : Nat) (useMsb : Bool) : Nat :=
  if useMsb then
    (List.range numElems).foldl (fun acc j => if intRes2.getLsbD j then j else acc) numElems
  else
    let rec go (j : Nat) : Nat :=
      if h : j < numElems then
        if intRes2.getLsbD j then j else go (j + 1)
      else numElems
    termination_by numElems - j
    go 0

/-- Expand `IntRes2` into a 128-bit `XMM0` result for `PCMP{E,I}STRM` per Table 4-6. -/
def pcmpStrMaskResult (intRes2 : BitVec 16) (isWord expand : Bool) : BitVec 128 :=
  if !expand then
    intRes2.zeroExtend 128
  else if isWord then
    packLanes 16 (fun j => if intRes2.getLsbD j then 0xffff#16 else 0#16) 8 0#128
  else
    packLanes 8 (fun j => if intRes2.getLsbD j then 0xff#8 else 0#8) 16 0#128

/-! ## Instruction Evaluators -/

/-- Execute extended packed integer SSE2/SSSE3/SSE4.1/SSE4.2 instruction (`xmm, xmm/m128`, 16B aligned). -/
def evalSsePackedIntExt {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SsePackedIntExtOp)
    (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !op.isEnabled s.cpu then
    EvalResult.fault s "#UD: SSE packed integer extension not enabled in CpuProfile"
  else
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let res := computePackedIntExt op (s.readXmm dst) b
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `PALIGNR xmm1, xmm2/m128, imm8` (`SSSE3`, 16B aligned). -/
def evalPalignr {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.ssse3 then
    EvalResult.fault s "#UD: palignr requires SSSE3"
  else
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let res := computePalignr128 (s.readXmm dst) b imm
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `PBLENDW`/`BLENDPS`/`BLENDPD` (`SSE4.1`, 16B aligned). -/
def evalSseBlendImm {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SseBlendImmOp)
    (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sse4_1 then
    EvalResult.fault s "#UD: blend imm requires SSE4.1"
  else
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let res := computeBlendImm128 op (s.readXmm dst) b imm
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `PBLENDVB`/`BLENDVPS`/`BLENDVPD` (`SSE4.1`, implicit `XMM0` mask, 16B aligned). -/
def evalSseBlendVar {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SseBlendVarOp)
    (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sse4_1 then
    EvalResult.fault s "#UD: blend var requires SSE4.1"
  else
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let res := computeBlendVar128 op (s.readXmm dst) b (s.readXmm .xmm0)
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `PTEST xmm1, xmm2/m128` (`SSE4.1`, 16B aligned):
    `ZF := (dst &&& src == 0)`, `CF := ((~~~dst) &&& src == 0)`, `OF = SF = AF = PF = 0`, `DF` preserved. -/
def evalPtest {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sse4_1 then
    EvalResult.fault s "#UD: ptest requires SSE4.1"
  else
    match readXmmRm128 s src insnLen true with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := s.readXmm dst
      let flags : RFlags :=
        { cf := ((~~~a) &&& b) == 0#128
          pf := false
          af := false
          zf := (a &&& b) == 0#128
          sf := false
          of := false
          df := s.rflags.df }
      EvalResult.pure ((s.setRFlags flags).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Read the exact 2-, 4-, or 8-byte unaligned memory operand (or full XMM) for `PMOVZX*`/`PMOVSX*`. -/
def readPmovExtSrc {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (s : CpuState OsExt VmExt)
    (op : SsePmovExtOp) (src : XmmRm) (insnLen : Nat) : Except String (BitVec 128) :=
  match src with
  | .xmm r => .ok (s.readXmm r)
  | .mem addr =>
    let sz : OpSize :=
      match op.memBytes with
      | 2 => .W16
      | 4 => .D32
      | _ => .Q64
    match readOpSize s.mem sz (evalAddr s addr insnLen) with
    | some v => .ok (v.zeroExtend 128)
    | none   => .error "#PF: unreadable memory"

/-- Execute `PMOVZX*`/`PMOVSX*` (`SSE4.1`, 2/4/8-byte unaligned memory read). -/
def evalSsePmovExt {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (op : SsePmovExtOp)
    (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sse4_1 then
    EvalResult.fault s "#UD: pmovzx/pmovsx requires SSE4.1"
  else
    match readPmovExtSrc s op src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let res := computePmovExt128 op v
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `PINSRB`/`PINSRD`/`PINSRQ` (`SSE4.1`, 1/4/8-byte unaligned memory read). -/
def evalPinsr {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : SseElemWidth)
    (dst : XmmReg) (src : RmOperand) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sse4_1 then
    EvalResult.fault s "#UD: pinsr requires SSE4.1"
  else
    let opSz : OpSize :=
      match w with
      | .b8  => .B8
      | .d32 => .D32
      | .q64 => .Q64
    match readRmOperand s opSz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let old := s.readXmm dst
      let res :=
        match w with
        | .b8 =>
          let shift := (imm &&& 0x0F#8).toNat * 8
          let mask : BitVec 128 := 0xff#128 <<< shift
          (old &&& (~~~mask)) ||| (((v &&& 0xff#64).zeroExtend 128) <<< shift)
        | .d32 =>
          let shift := (imm &&& 3#8).toNat * 32
          let mask : BitVec 128 := 0xffffffff#128 <<< shift
          (old &&& (~~~mask)) ||| (((v &&& 0xffffffff#64).zeroExtend 128) <<< shift)
        | .q64 =>
          let shift := (imm &&& 1#8).toNat * 64
          let mask : BitVec 128 := 0xffffffffffffffff#128 <<< shift
          (old &&& (~~~mask)) ||| ((v.zeroExtend 128) <<< shift)
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Write an extracted lane into a GPR (zero-extended to 64 bits) or unaligned memory of width `sz`. -/
def writePextrDst {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (s : CpuState OsExt VmExt)
    (sz : OpSize) (dst : RmOperand) (val64 : BitVec 64) (insnLen : Nat) :
    Except String (CpuState OsExt VmExt) :=
  match dst with
  | .reg r    => .ok (s.writeReg64 r val64)
  | .reg8 r   => .ok (s.writeReg64 r.toReg64 val64)
  | .mem addr =>
    match writeOpSize s.mem sz (evalAddr s addr insnLen) val64 with
    | some m' => .ok (s.setMem m')
    | none    => .error "#PF: unwritable memory"

/-- Execute `PEXTRB`/`PEXTRD`/`PEXTRQ` (`SSE4.1`). -/
def evalPextr {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (w : SseElemWidth)
    (dst : RmOperand) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sse4_1 then
    EvalResult.fault s "#UD: pextr requires SSE4.1"
  else
    let sv := s.readXmm src
    let (sz, val64) : OpSize × BitVec 64 :=
      match w with
      | .b8  => (.B8,  (xmmLane sv 8  (imm &&& 0x0F#8).toNat).zeroExtend 64)
      | .d32 => (.D32, (xmmLane sv 32 (imm &&& 3#8).toNat).zeroExtend 64)
      | .q64 => (.Q64, xmmLane sv 64  (imm &&& 1#8).toNat)
    match writePextrDst s sz dst val64 insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok s'     => EvalResult.pure (s'.setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute SSE4.1 `PEXTRW r/m16, xmm, imm8` (`66 0F 3A 15 /r ib`). -/
def evalPextrw41 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (dst : RmOperand) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sse4_1 then
    EvalResult.fault s "#UD: pextrw (SSE4.1) requires SSE4.1"
  else
    let lane := xmmLane (s.readXmm src) 16 (imm &&& 7#8).toNat
    match writePextrDst s .W16 dst (lane.zeroExtend 64) insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok s'     => EvalResult.pure (s'.setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `INSERTPS xmm1, xmm2/m32, imm8` (`SSE4.1`, 4-byte unaligned memory read). -/
def evalInsertps {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sse4_1 then
    EvalResult.fault s "#UD: insertps requires SSE4.1"
  else
    let tmpRes : Except String (BitVec 32) :=
      match src with
      | .xmm r =>
        let countS := ((imm >>> 6) &&& 3#8).toNat
        .ok (xmmLane (s.readXmm r) 32 countS)
      | .mem addr =>
        match readOpSize s.mem .D32 (evalAddr s addr insnLen) with
        | some v => .ok (v.truncate 32)
        | none   => .error "#PF: unreadable memory"
    match tmpRes with
    | .error msg => EvalResult.fault s msg
    | .ok tmp =>
      let countD := ((imm >>> 4) &&& 3#8).toNat
      let old := s.readXmm dst
      let res := packLanes 32 (fun i =>
        if imm.getLsbD i then 0#32
        else if i == countD then tmp
        else xmmLane old 32 i) 4 0#128
      EvalResult.pure ((s.writeXmm dst res).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `EXTRACTPS r/m32, xmm, imm8` (`SSE4.1`, 4-byte unaligned memory store or zero-extended 64-bit reg). -/
def evalExtractps {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (dst : RmOperand) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sse4_1 then
    EvalResult.fault s "#UD: extractps requires SSE4.1"
  else
    let lane := xmmLane (s.readXmm src) 32 (imm &&& 3#8).toNat
    match writePextrDst s .D32 dst (lane.zeroExtend 64) insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok s'     => EvalResult.pure (s'.setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `CRC32 r32/r64, r/m8/16/32/64` (`SSE4.2`, polynomial `0x11EDC6F41`). -/
def evalCrc32 {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (_dstSz srcSz : OpSize)
    (dst : Reg64) (src : RmOperand) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sse4_2 then
    EvalResult.fault s "#UD: crc32 requires SSE4.2"
  else
    match readRmOperand s srcSz src insnLen with
    | .error msg => EvalResult.fault s msg
    | .ok v =>
      let initCrc := s.readReg32 dst
      let outCrc := crc32cBits initCrc v srcSz.bits
      EvalResult.pure ((s.writeReg32 dst outCrc).setRip (s.rip + BitVec.ofNat 64 insnLen))

/-- Execute `PCMPESTRI`/`PCMPESTRM`/`PCMPISTRI`/`PCMPISTRM` (`SSE4.2`, 16B unaligned memory read). -/
def evalPcmpStr {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (kind : PcmpStrKind)
    (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : CpuState OsExt VmExt) :
    EvalResult OsExt VmExt :=
  if !s.cpu.sse4_2 then
    EvalResult.fault s "#UD: pcmp*str* requires SSE4.2"
  else
    match readXmmRm128 s src insnLen false with
    | .error msg => EvalResult.fault s msg
    | .ok b =>
      let a := s.readXmm dst
      let isWord := imm.getLsbD 0
      let numElems := if isWord then 8 else 16
      let (len1, len2) : Nat × Nat :=
        match kind with
        | .estri len64 | .estrm len64 =>
          (pcmpStrExplicitLen (s.readReg64 .rax) len64 isWord,
           pcmpStrExplicitLen (s.readReg64 .rdx) len64 isWord)
        | .istri | .istrm =>
          (pcmpStrImplicitLen a isWord, pcmpStrImplicitLen b isWord)
      let intRes2 := computePcmpStrIntRes2 a b len1 len2 imm
      let flags : RFlags :=
        { cf := intRes2 != 0#16
          pf := false
          af := false
          zf := len2 < numElems
          sf := len1 < numElems
          of := intRes2.getLsbD 0
          df := s.rflags.df }
      let s1 := s.setRFlags flags
      let s2 :=
        match kind with
        | .estri _ | .istri =>
          let idx := pcmpStrIndex intRes2 numElems (imm.getLsbD 6)
          s1.writeReg32 .rcx (BitVec.ofNat 32 idx)
        | .estrm _ | .istrm =>
          let mask := pcmpStrMaskResult intRes2 isWord (imm.getLsbD 6)
          s1.writeXmm .xmm0 mask
      EvalResult.pure (s2.setRip (s.rip + BitVec.ofNat 64 insnLen))

end X86
