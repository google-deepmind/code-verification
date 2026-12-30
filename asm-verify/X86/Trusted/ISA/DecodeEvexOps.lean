/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.DecodeEvex

/-!
# x86-64 EVEX Map `0F38` / `0F3A` & Top-Level `0x62` Dispatcher (`X86.Trusted.ISA.DecodeEvexOps`)

Decodes EVEX opcode maps `0F38` (`mm = 2`) and `0F3A` (`mm = 3`) covering AVX-512
`F`/`BW`/`VL`/`DQ`/`CD`/`VBMI`/`VBMI2`/`IFMA`/`BITALG`/`VPOPCNTDQ`/`VNNI`, plus EVEX
128/256/512-bit `VAES`, `VPCLMULQDQ`, and `GFNI`, and exposes `decodeEvexInstr` for `Decode.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## EVEX Opcode Map `0F38` (`mm = 2`) Dispatch -/

/-- Decode EVEX opcode map `0F38` (`EVEX.mm = 10b`) instructions. -/
def decodeEvex0F38 (pfx : Prefixes) (e : EvexPrefix) (op : BitVec 8) (c : Cursor) :
    Option (Instr × Nat) :=
  let elemDQ : SseElemSize := if e.w then .q64 else .d32
  let elemBW : SseElemSize := if e.w then .w16 else .b8
  let fullDQ : EvexTuple := .full (if e.w then 8 else 4)
  match e.pp.toNat, op.toNat with
  -- pp = 1 (66)
  | 1, 0x00 => decodeEvexBin pfx e .fullMem .vpshufb c
  | 1, 0x04 => decodeEvexBin pfx e .fullMem .vpmaddubsw c
  | 1, 0x0B => decodeEvexBin pfx e .fullMem .vpmulhrsw c
  | 1, 0x10 => if e.w then decodeEvexBin pfx e .fullMem (.vvarShift .srl .w16) c else none
  | 1, 0x11 => if e.w then decodeEvexBin pfx e .fullMem (.vvarShift .sra .w16) c else none
  | 1, 0x12 => if e.w then decodeEvexBin pfx e .fullMem (.vvarShift .sll .w16) c else none
  | 1, 0x14 => decodeEvexBin pfx e fullDQ (.vvarShift .ror elemDQ) c
  | 1, 0x15 => decodeEvexBin pfx e fullDQ (.vvarShift .rol elemDQ) c
  | 1, 0x1C => decodeEvexUnary pfx e .fullMem (.vpabs .b8) false c
  | 1, 0x1D => decodeEvexUnary pfx e .fullMem (.vpabs .w16) false c
  | 1, 0x1E => if !e.w then decodeEvexUnary pfx e (.full 4) (.vpabs .d32) false c else none
  | 1, 0x1F => if e.w then decodeEvexUnary pfx e (.full 8) (.vpabs .q64) false c else none
  -- VPMOVSX* (Half / Quarter / Eighth Mem)
  | 1, 0x20 => decodeEvexUnary pfx e .halfMem (.vpmovExt .sxBW) false c
  | 1, 0x21 => decodeEvexUnary pfx e .quarterMem (.vpmovExt .sxBD) false c
  | 1, 0x22 => decodeEvexUnary pfx e .eighthMem (.vpmovExt .sxBQ) false c
  | 1, 0x23 => decodeEvexUnary pfx e .halfMem (.vpmovExt .sxWD) false c
  | 1, 0x24 => decodeEvexUnary pfx e .quarterMem (.vpmovExt .sxWQ) false c
  | 1, 0x25 => if !e.w then decodeEvexUnary pfx e .halfMem (.vpmovExt .sxDQ) false c else none
  -- VPTESTMB/W (26), VPTESTMD/Q (27)
  | 1, 0x26 => decodeEvexCmp pfx e .fullMem (fun _ => .vptestm elemBW) false c
  | 1, 0x27 => decodeEvexCmp pfx e fullDQ (fun _ => .vptestm elemDQ) false c
  | 1, 0x28 => if e.w then decodeEvexBin pfx e (.full 8) .vpmuldq c else none
  | 1, 0x29 => if e.w then decodeEvexCmp pfx e (.full 8) (fun _ => .vpcmpeq .q64) false c else none
  | 1, 0x2B => if !e.w then decodeEvexBin pfx e (.full 4) .vpackusdw c else none
  -- VPMOVZX* (Half / Quarter / Eighth Mem)
  | 1, 0x30 => decodeEvexUnary pfx e .halfMem (.vpmovExt .zxBW) false c
  | 1, 0x31 => decodeEvexUnary pfx e .quarterMem (.vpmovExt .zxBD) false c
  | 1, 0x32 => decodeEvexUnary pfx e .eighthMem (.vpmovExt .zxBQ) false c
  | 1, 0x33 => decodeEvexUnary pfx e .halfMem (.vpmovExt .zxWD) false c
  | 1, 0x34 => decodeEvexUnary pfx e .quarterMem (.vpmovExt .zxWQ) false c
  | 1, 0x35 => if !e.w then decodeEvexUnary pfx e .halfMem (.vpmovExt .zxDQ) false c else none
  -- VPERMD (W0) / VPERMQ (W1): 256/512-bit ONLY
  | 1, 0x36 =>
    if e.ll == 0#2 then none
    else decodeEvexBin pfx e fullDQ (.vperm elemDQ) c
  | 1, 0x37 => if e.w then decodeEvexCmp pfx e (.full 8) (fun _ => .vpcmpgt .q64) false c else none
  | 1, 0x38 => decodeEvexBin pfx e .fullMem (.vpmins .b8) c
  | 1, 0x39 => decodeEvexBin pfx e fullDQ (.vpmins elemDQ) c
  | 1, 0x3A => decodeEvexBin pfx e .fullMem (.vpminu .w16) c
  | 1, 0x3B => decodeEvexBin pfx e fullDQ (.vpminu elemDQ) c
  | 1, 0x3C => decodeEvexBin pfx e .fullMem (.vpmaxs .b8) c
  | 1, 0x3D => decodeEvexBin pfx e fullDQ (.vpmaxs elemDQ) c
  | 1, 0x3E => decodeEvexBin pfx e .fullMem (.vpmaxu .w16) c
  | 1, 0x3F => decodeEvexBin pfx e fullDQ (.vpmaxu elemDQ) c
  | 1, 0x40 => decodeEvexBin pfx e fullDQ (if e.w then .vpmullq else .vpmulld) c
  -- CD: VPLZCNTD (W0) / VPLZCNTQ (W1)
  | 1, 0x44 => decodeEvexUnary pfx e fullDQ (.vplzcnt elemDQ) false c
  -- Variable shifts (D/Q)
  | 1, 0x45 => decodeEvexBin pfx e fullDQ (.vvarShift .srl elemDQ) c
  | 1, 0x46 => decodeEvexBin pfx e fullDQ (.vvarShift .sra elemDQ) c
  | 1, 0x47 => decodeEvexBin pfx e fullDQ (.vvarShift .sll elemDQ) c
  -- VNNI: VPDPBUSD (50), VPDPBUSDS (51), VPDPWSSD (52), VPDPWSSDS (53)
  | 1, 0x50 => if !e.w then decodeEvexTernary pfx e (.full 4) (.vpdpbusd false) false c else none
  | 1, 0x51 => if !e.w then decodeEvexTernary pfx e (.full 4) (.vpdpbusd true) false c else none
  | 1, 0x52 => if !e.w then decodeEvexTernary pfx e (.full 4) (.vpdpwssd false) false c else none
  | 1, 0x53 => if !e.w then decodeEvexTernary pfx e (.full 4) (.vpdpwssd true) false c else none
  -- BITALG: VPOPCNTB/W (54); VPOPCNTDQ: VPOPCNTD/Q (55)
  | 1, 0x54 => decodeEvexUnary pfx e .fullMem (.vpopcnt elemBW) false c
  | 1, 0x55 => decodeEvexUnary pfx e fullDQ (.vpopcnt elemDQ) false c
  -- Broadcasts from vector/memory
  | 1, 0x58 =>
    if e.w || !e.vvvvIsZero || !evexMaskValid e then none
    else do
      let (m, c1) ← decodeEvexRm pfx e (.tuple1Scalar 4) c
      pure (.evexBroadcast (.vpbroadcast .d32) e.width (e.regZmm m) (e.rmZmm m) e.toEvexMask, c1.pos)
  | 1, 0x59 =>
    if !e.vvvvIsZero || !evexMaskValid e then none
    else do
      let tup : EvexTuple := if e.w then .tuple1Scalar 8 else .tuple2 4
      let bop : EvexBroadcastOp := if e.w then .vpbroadcast .q64 else .vbroadcasti32x2
      let (m, c1) ← decodeEvexRm pfx e tup c
      pure (.evexBroadcast bop e.width (e.regZmm m) (e.rmZmm m) e.toEvexMask, c1.pos)
  | 1, 0x5A =>
    -- VBROADCASTI32X4 (W0, Tuple4 4 = 16) / VBROADCASTI64X2 (W1, Tuple2 8 = 16): 256/512, mem only
    if e.ll == 0#2 || !e.vvvvIsZero || !evexMaskValid e then none
    else do
      let tup : EvexTuple := if e.w then .tuple2 8 else .tuple4 4
      let bop : EvexBroadcastOp := if e.w then .vbroadcasti64x2 else .vbroadcasti32x4
      let (m, c1) ← decodeEvexRm pfx e tup c
      if m.isReg then none
      else pure (.evexBroadcast bop e.width (e.regZmm m) (e.rmZmm m) e.toEvexMask, c1.pos)
  | 1, 0x5B =>
    -- VBROADCASTI32X8 (W0, Tuple8 4 = 32) / VBROADCASTI64X4 (W1, Tuple4 8 = 32): 512 only, mem only
    if e.ll != 2#2 || !e.vvvvIsZero || !evexMaskValid e then none
    else do
      let tup : EvexTuple := if e.w then .tuple4 8 else .tuple8 4
      let bop : EvexBroadcastOp := if e.w then .vbroadcasti64x4 else .vbroadcasti32x8
      let (m, c1) ← decodeEvexRm pfx e tup c
      if m.isReg then none
      else pure (.evexBroadcast bop e.width (e.regZmm m) (e.rmZmm m) e.toEvexMask, c1.pos)
  -- VBMI2: VPEXPANDB/W (62), VPCOMPRESSB/W (63) (Tuple1 Scalar 1/2)
  | 1, 0x62 =>
    if !e.vvvvIsZero || !evexMaskValid e then none
    else do
      let (m, c1) ← decodeEvexRm pfx e (.tuple1Scalar elemBW.bytes) c
      pure (.evexCompressExpand false elemBW e.width (.reg (e.regZmm m)) (e.rmZmm m) e.toEvexMask, c1.pos)
  | 1, 0x63 =>
    if !e.vvvvIsZero || !evexMaskValid e then none
    else do
      let (m, c1) ← decodeEvexRm pfx e (.tuple1Scalar elemBW.bytes) c
      if !m.isReg && e.z then none
      else pure (.evexCompressExpand true elemBW e.width (e.rmZmm m) (.reg (e.regZmm m)) e.toEvexMask, c1.pos)
  -- VPBLENDMD/Q (64), VPBLENDMB/W (66)
  | 1, 0x64 => decodeEvexBin pfx e fullDQ (.vpblendm elemDQ) c
  | 1, 0x66 => decodeEvexBin pfx e .fullMem (.vpblendm elemBW) c
  -- VBMI2 variable concatenate-shifts: VPSHLDVW/D/Q (70/71), VPSHRDVW/D/Q (72/73)
  | 1, 0x70 => if e.w then decodeEvexTernary pfx e .fullMem (.vpshldv .w16) false c else none
  | 1, 0x71 => decodeEvexTernary pfx e fullDQ (.vpshldv elemDQ) false c
  | 1, 0x72 => if e.w then decodeEvexTernary pfx e .fullMem (.vpshrdv .w16) false c else none
  | 1, 0x73 => decodeEvexTernary pfx e fullDQ (.vpshrdv elemDQ) false c
  -- VPERMI2B/W (75), VPERMI2D/Q (76)
  | 1, 0x75 => decodeEvexTernary pfx e .fullMem (.vpermi2 elemBW) false c
  | 1, 0x76 => decodeEvexTernary pfx e fullDQ (.vpermi2 elemDQ) false c
  -- VPBROADCASTB (78), VPBROADCASTW (79) from xmm/mem
  | 1, 0x78 =>
    if e.w || !e.vvvvIsZero || !evexMaskValid e then none
    else do
      let (m, c1) ← decodeEvexRm pfx e (.tuple1Scalar 1) c
      pure (.evexBroadcast (.vpbroadcast .b8) e.width (e.regZmm m) (e.rmZmm m) e.toEvexMask, c1.pos)
  | 1, 0x79 =>
    if e.w || !e.vvvvIsZero || !evexMaskValid e then none
    else do
      let (m, c1) ← decodeEvexRm pfx e (.tuple1Scalar 2) c
      pure (.evexBroadcast (.vpbroadcast .w16) e.width (e.regZmm m) (e.rmZmm m) e.toEvexMask, c1.pos)
  -- VPBROADCASTB/W/D/Q from GPR (7A/7B/7C): reg only (`mod == 11`)
  | 1, 0x7A | 1, 0x7B | 1, 0x7C =>
    if !e.vvvvIsZero || !evexMaskValid e || e.bcst then none
    else if (op.toNat == 0x7A || op.toNat == 0x7B) && e.w then none
    else do
      let (m, c1) ← decodeEvexModRM (e.toModRmPrefixes pfx) 1 c
      if !m.isReg then none
      else
        let sz : SseElemSize :=
          match op.toNat with
          | 0x7A => .b8
          | 0x7B => .w16
          | _    => if e.w then .q64 else .d32
        pure (.evexBroadcastGpr sz e.width (e.regZmm m) (Reg64.ofRexBit e.b m.rmBits) e.toEvexMask, c1.pos)
  -- VPERMT2B/W (7D), VPERMT2D/Q (7E)
  | 1, 0x7D => decodeEvexTernary pfx e .fullMem (.vpermt2 elemBW) false c
  | 1, 0x7E => decodeEvexTernary pfx e fullDQ (.vpermt2 elemDQ) false c
  -- F: VPEXPANDD/Q (89), VPCOMPRESSD/Q (8B) (Tuple1 Scalar 4/8)
  | 1, 0x89 =>
    if !e.vvvvIsZero || !evexMaskValid e then none
    else do
      let (m, c1) ← decodeEvexRm pfx e (.tuple1Scalar elemDQ.bytes) c
      pure (.evexCompressExpand false elemDQ e.width (.reg (e.regZmm m)) (e.rmZmm m) e.toEvexMask, c1.pos)
  | 1, 0x8B =>
    if !e.vvvvIsZero || !evexMaskValid e then none
    else do
      let (m, c1) ← decodeEvexRm pfx e (.tuple1Scalar elemDQ.bytes) c
      if !m.isReg && e.z then none
      else pure (.evexCompressExpand true elemDQ e.width (e.rmZmm m) (.reg (e.regZmm m)) e.toEvexMask, c1.pos)
  -- VPERMB (VBMI, W0) / VPERMW (BW, W1)
  | 1, 0x8D => decodeEvexBin pfx e .fullMem (.vperm elemBW) c
  -- BITALG: VPSHUFBITQMB (W0, Full Mem)
  | 1, 0x8F => if !e.w then decodeEvexCmp pfx e .fullMem (fun _ => .vpshufbitqmb) false c else none
  -- IFMA: VPMADD52LUQ (B4, W1) / VPMADD52HUQ (B5, W1)
  | 1, 0xB4 => if e.w then decodeEvexTernary pfx e (.full 8) (.vpmadd52 false) false c else none
  | 1, 0xB5 => if e.w then decodeEvexTernary pfx e (.full 8) (.vpmadd52 true) false c else none
  -- GFNI: VGF2P8MULB (CF, W0, Full Mem, {k1}{z})
  | 1, 0xCF => if !e.w then decodeEvexBin pfx e .fullMem .vgf2p8mulb c else none
  -- VAES: VAESENC (DC), VAESENCLAST (DD), VAESDEC (DE), VAESDECLAST (DF) (WIG, Full Mem, no mask)
  | 1, 0xDC => decodeEvexBinNoMask pfx e .fullMem (.vaes .enc) c
  | 1, 0xDD => decodeEvexBinNoMask pfx e .fullMem (.vaes .encLast) c
  | 1, 0xDE => decodeEvexBinNoMask pfx e .fullMem (.vaes .dec) c
  | 1, 0xDF => decodeEvexBinNoMask pfx e .fullMem (.vaes .decLast) c
  -- pp = 2 (F3)
  | 2, 0x26 => decodeEvexCmp pfx e .fullMem (fun _ => .vptestnm elemBW) false c
  | 2, 0x27 => decodeEvexCmp pfx e fullDQ (fun _ => .vptestnm elemDQ) false c
  -- VPMOVM2B/W (28), VPMOVM2D/Q (38): reg-only `zmm, k` (no mask, vvvv = 0)
  | 2, 0x28 | 2, 0x38 =>
    if !e.vvvvIsZero || !evexNoMaskValid e || e.bcst then none
    else do
      let (m, c1) ← decodeEvexModRM (e.toModRmPrefixes pfx) 1 c
      if !m.isReg then none
      else
        let sz : SseElemSize := if op.toNat == 0x28 then elemBW else elemDQ
        pure (.evexVecMaskCvt false sz e.width (KMaskReg.ofBits3 m.rmBits) (e.regZmm m), c1.pos)
  -- VPMOVB2M/W2M (29), VPMOVD2M/Q2M (39): reg-only `k, zmm` (no mask, vvvv = 0, R = 1, R' = 1 on wire)
  | 2, 0x29 | 2, 0x39 =>
    if !e.vvvvIsZero || !evexNoMaskValid e || e.bcst || e.r || e.r' then none
    else do
      let (m, c1) ← decodeEvexModRM (e.toModRmPrefixes pfx) 1 c
      match e.rmZmm m with
      | .reg zr =>
        let sz : SseElemSize := if op.toNat == 0x29 then elemBW else elemDQ
        pure (.evexVecMaskCvt true sz e.width (KMaskReg.ofBits3 m.regBits) zr, c1.pos)
      | .mem _ => none
  | _, _ => none

/-! ## EVEX Opcode Map `0F3A` (`mm = 3`) Dispatch -/

/-- Decode EVEX opcode map `0F3A` (`EVEX.mm = 11b`) instructions. -/
def decodeEvex0F3A (pfx : Prefixes) (e : EvexPrefix) (op : BitVec 8) (c : Cursor) :
    Option (Instr × Nat) :=
  let elemDQ : SseElemSize := if e.w then .q64 else .d32
  let elemBW : SseElemSize := if e.w then .w16 else .b8
  let fullDQ : EvexTuple := .full (if e.w then 8 else 4)
  match e.pp.toNat, op.toNat with
  -- pp = 1 (66)
  -- VPERMQ imm8 (W1, 256/512 only)
  | 1, 0x00 =>
    if !e.w || e.ll == 0#2 then none
    else decodeEvexUnary pfx e (.full 8) .vpermqImm true c
  -- VALIGND (W0) / VALIGNQ (W1)
  | 1, 0x03 => decodeEvexBinImm pfx e fullDQ (.valign e.w) c
  -- VPALIGNR (WIG, Full Mem)
  | 1, 0x0F => decodeEvexBinImm pfx e .fullMem .vpalignr c
  -- VPCMPUD/Q (1E), VPCMPD/Q (1F)
  | 1, 0x1E => decodeEvexCmp pfx e fullDQ (fun imm => .vpcmp elemDQ true imm) true c
  | 1, 0x1F => decodeEvexCmp pfx e fullDQ (fun imm => .vpcmp elemDQ false imm) true c
  -- VPTERNLOGD (W0) / VPTERNLOGQ (W1)
  | 1, 0x25 => decodeEvexTernary pfx e fullDQ (.vpternlog e.w) true c
  -- VINSERTI32X4 (38, W0, Tuple4 4) / VINSERTI64X2 (38, W1, Tuple2 8): 256/512
  | 1, 0x38 =>
    if e.ll == 0#2 || !evexMaskValid e then none
    else do
      let tup : EvexTuple := if e.w then .tuple2 8 else .tuple4 4
      let lop : EvexLaneXferOp := if e.w then .i64x2 else .i32x4
      let (m, c1) ← decodeEvexRm pfx e tup c
      let (imm, c2) ← c1.readU8
      pure (.evexLaneXfer false lop e.width (.reg (e.regZmm m)) e.vvvvZmm (e.rmZmm m) imm e.toEvexMask, c2.pos)
  -- VEXTRACTI32X4 (39, W0, Tuple4 4) / VEXTRACTI64X2 (39, W1, Tuple2 8): 256/512
  | 1, 0x39 =>
    if e.ll == 0#2 || !e.vvvvIsZero || !evexMaskValid e then none
    else do
      let tup : EvexTuple := if e.w then .tuple2 8 else .tuple4 4
      let lop : EvexLaneXferOp := if e.w then .i64x2 else .i32x4
      let (m, c1) ← decodeEvexRm pfx e tup c
      if !m.isReg && e.z then none
      else do
        let (imm, c2) ← c1.readU8
        pure (.evexLaneXfer true lop e.width (e.rmZmm m) (e.regZmm m) (.reg .zmm0) imm e.toEvexMask, c2.pos)
  -- VINSERTI32X8 (3A, W0, Tuple8 4) / VINSERTI64X4 (3A, W1, Tuple4 8): 512 only
  | 1, 0x3A =>
    if e.ll != 2#2 || !evexMaskValid e then none
    else do
      let tup : EvexTuple := if e.w then .tuple4 8 else .tuple8 4
      let lop : EvexLaneXferOp := if e.w then .i64x4 else .i32x8
      let (m, c1) ← decodeEvexRm pfx e tup c
      let (imm, c2) ← c1.readU8
      pure (.evexLaneXfer false lop e.width (.reg (e.regZmm m)) e.vvvvZmm (e.rmZmm m) imm e.toEvexMask, c2.pos)
  -- VEXTRACTI32X8 (3B, W0, Tuple8 4) / VEXTRACTI64X4 (3B, W1, Tuple4 8): 512 only
  | 1, 0x3B =>
    if e.ll != 2#2 || !e.vvvvIsZero || !evexMaskValid e then none
    else do
      let tup : EvexTuple := if e.w then .tuple4 8 else .tuple8 4
      let lop : EvexLaneXferOp := if e.w then .i64x4 else .i32x8
      let (m, c1) ← decodeEvexRm pfx e tup c
      if !m.isReg && e.z then none
      else do
        let (imm, c2) ← c1.readU8
        pure (.evexLaneXfer true lop e.width (e.rmZmm m) (e.regZmm m) (.reg .zmm0) imm e.toEvexMask, c2.pos)
  -- VPCMPUB/W (3E), VPCMPB/W (3F)
  | 1, 0x3E => decodeEvexCmp pfx e .fullMem (fun imm => .vpcmp elemBW true imm) true c
  | 1, 0x3F => decodeEvexCmp pfx e .fullMem (fun imm => .vpcmp elemBW false imm) true c
  -- VSHUFI32X4 (W0) / VSHUFI64X2 (W1): 256/512 only
  | 1, 0x43 =>
    if e.ll == 0#2 then none
    else decodeEvexBinImm pfx e fullDQ (.vshufi e.w) c
  -- VPCLMULQDQ (WIG, Full Mem, no mask)
  | 1, 0x44 =>
    if !evexNoMaskValid e then none
    else do
      let (m, c1) ← decodeEvexRm pfx e .fullMem c
      let (imm, c2) ← c1.readU8
      pure (.evexBinImm .vpclmulqdq e.width (e.regZmm m) e.vvvvZmm (e.rmZmm m) imm e.toEvexMask, c2.pos)
  -- VBMI2 immediate concatenate-shifts: VPSHLDW/D/Q (70/71), VPSHRDW/D/Q (72/73)
  | 1, 0x70 => if e.w then decodeEvexBinImm pfx e .fullMem (.vpshld .w16) c else none
  | 1, 0x71 => decodeEvexBinImm pfx e fullDQ (.vpshld elemDQ) c
  | 1, 0x72 => if e.w then decodeEvexBinImm pfx e .fullMem (.vpshrd .w16) c else none
  | 1, 0x73 => decodeEvexBinImm pfx e fullDQ (.vpshrd elemDQ) c
  -- GFNI: VGF2P8AFFINEQB (CE, W1, Full 64-bit) / VGF2P8AFFINEINVQB (CF, W1, Full 64-bit)
  | 1, 0xCE => if e.w then decodeEvexBinImm pfx e (.full 8) (.vgf2p8affine .affine) c else none
  | 1, 0xCF => if e.w then decodeEvexBinImm pfx e (.full 8) (.vgf2p8affine .affineInv) c else none
  | _, _ => none

/-! ## Top-Level EVEX (`0x62`) Instruction Dispatcher -/

/-- Decode a 4-byte EVEX (`0x62`) instruction, enforcing Intel SDM Vol. 2A §2.6 prefix legality
    (rejecting any preceding `LOCK`/`66`/`F2`/`F3`/`REX` or ambiguous rep/seg prefixes). -/
def decodeEvexInstr (pfx : Prefixes) (c : Cursor) : Option (Instr × Nat) := do
  if !pfx.allowsVex then none
  let (e, c1) ← decodeEvexPrefix c
  let (op, c2) ← c1.readU8
  match e.mm.toNat with
  | 1 => decodeEvex0F pfx e op c2
  | 2 => decodeEvex0F38 pfx e op c2
  | 3 => decodeEvex0F3A pfx e op c2
  | _ => none

end X86
