/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.DecodePrefix

/-!
# x86-64 VEX Vector (`AVX` / `AVX2` / `F16C` / `FMA3`) Decoder (`X86.Trusted.ISA.DecodeAvx`)

Unified decoder (`decodeVexVectorInstr`) for 2-byte (`0xC5`) and 3-byte (`0xC4`) VEX-encoded
128-bit and 256-bit SIMD instructions across opcode maps `0F` (`mmmmm = 1`), `0F 38`
(`mmmmm = 2`), and `0F 3A` (`mmmmm = 3`):
- `VZEROUPPER` / `VZEROALL`,
- VEX vector moves, scalar/half moves, bitwise logic, packed tests, and sign-mask extracts,
- AVX/AVX2 packed integer arithmetic, shuffles, shifts (immediate, 128-bit register count, and
  per-lane variable shifts), `VPALIGNR`, blends, `VPMOVSX`/`VPMOVZX`, `VPINSR`/`VPEXTR`,
- Broadcasts, 128-bit lane inserts/extracts, cross-lane permutes, FP lane shuffles/unpacks,
  and conditional masked loads/stores (`VMASKMOV*`, `VPMASKMOV*`),
- VEX scalar and packed IEEE-754 arithmetic, 5-bit `VCMP*`, `VUCOMI*`/`VCOMI*`, conversions,
  `VROUND*`, `F16C` (`VCVTPH2PS`/`VCVTPS2PH`), and all `FMA3` (`132`/`213`/`231`) opcodes.

Strictly enforces Intel SDM `VEX.vvvv = 1111b` (uninverted `0#4`), `VEX.L`, `VEX.W`, and
register-only vs. memory-only operand constraints.
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-- Helper: decode ModR/M and invoke `mk dst src` for a 2-operand unary VEX instruction
    (requires unused `VEX.vvvv = 0#4`). -/
def decodeVexUnary (vpfx : Prefixes) (vex : VexPrefix) (c : Cursor)
    (mk : XmmReg → XmmRm → Instr) : Option (Instr × Nat) := do
  if vex.vvvv != 0#4 then none
  else
    let (m, c1) ← decodeModRM vpfx c
    pure (mk (m.xmmReg vpfx) (m.xmmRm vpfx), c1.pos)

/-- Helper: decode ModR/M and invoke `mk dst src1 src2` for a 3-operand RVM VEX instruction. -/
def decodeVexRvm (vpfx : Prefixes) (vex : VexPrefix) (c : Cursor)
    (mk : XmmReg → XmmReg → XmmRm → Instr) : Option (Instr × Nat) := do
  let (m, c1) ← decodeModRM vpfx c
  pure (mk (m.xmmReg vpfx) vex.vvvvXmm (m.xmmRm vpfx), c1.pos)

/-- Helper: decode ModR/M + `imm8` and invoke `mk dst src1 src2 imm` for an RVMI VEX instruction. -/
def decodeVexRvmi (vpfx : Prefixes) (vex : VexPrefix) (c : Cursor)
    (mk : XmmReg → XmmReg → XmmRm → BitVec 8 → Instr) : Option (Instr × Nat) := do
  let (m, c1) ← decodeModRM vpfx c
  let (imm, c2) ← c1.readU8
  pure (mk (m.xmmReg vpfx) vex.vvvvXmm (m.xmmRm vpfx) imm, c2.pos)

/-- Helper: decode ModR/M + `imm8` for a 2-operand RMI VEX instruction (`VEX.vvvv = 0#4`). -/
def decodeVexRmi (vpfx : Prefixes) (vex : VexPrefix) (c : Cursor)
    (mk : XmmReg → XmmRm → BitVec 8 → Instr) : Option (Instr × Nat) := do
  if vex.vvvv != 0#4 then none
  else
    let (m, c1) ← decodeModRM vpfx c
    let (imm, c2) ← c1.readU8
    pure (mk (m.xmmReg vpfx) (m.xmmRm vpfx) imm, c2.pos)

/-- Helper: decode a VEX `0F` packed/scalar FP binary arithmetic opcode (`0x58/59/5C/5D/5E/5F`). -/
def decodeVexFpArith0F (vpfx : Prefixes) (vex : VexPrefix) (op : SsePackedFpOp) (c : Cursor) :
    Option (Instr × Nat) :=
  match vex.pp.toNat with
  | 0 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedFp vex.width op .ps d s1 s2)
  | 1 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedFp vex.width op .pd d s1 s2)
  | 2 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexScalarFp op false d s1 s2)
  | _ => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexScalarFp op true d s1 s2)

/-- Decode a VEX vector instruction in map `0F` (`mmmmm = 1`). -/
def decodeVexMap0F (vpfx : Prefixes) (vex : VexPrefix) (op : BitVec 8) (c : Cursor) :
    Option (Instr × Nat) :=
  let w := vex.width
  let pp := vex.pp.toNat
  let noVvvv := vex.vvvv == 0#4
  match op.toNat with
  -- VMOVUPS / VMOVUPD / VMOVSS / VMOVSD (load or reg-reg)
  | 0x10 =>
    match pp with
    | 0 => decodeVexUnary vpfx vex c (fun d s => .vexMoveLoad w .vmovups d s)
    | 1 => decodeVexUnary vpfx vex c (fun d s => .vexMoveLoad w .vmovupd d s)
    | 2 | 3 => do
      let (m, c1) ← decodeModRM vpfx c
      let isSd := pp == 3
      match m.mem with
      | some addr =>
        if noVvvv then pure (.vexMovScalarLoad isSd (m.xmmReg vpfx) addr, c1.pos) else none
      | none =>
        let rmReg := XmmReg.ofRexBit vpfx.rexB m.rmBits
        pure (.vexMovScalarReg isSd (m.xmmReg vpfx) vex.vvvvXmm rmReg, c1.pos)
    | _ => none
  -- VMOVUPS / VMOVUPD / VMOVSS / VMOVSD (store or reg-reg)
  | 0x11 => do
    let (m, c1) ← decodeModRM vpfx c
    let reg := m.xmmReg vpfx
    match pp with
    | 0 | 1 =>
      if !noVvvv then none
      else
        let kind : VexMoveKind := if pp == 0 then .vmovups else .vmovupd
        match m.mem with
        | some addr => pure (.vexMoveStore w kind addr reg, c1.pos)
        | none      => pure (.vexMoveLoad w kind (XmmReg.ofRexBit vpfx.rexB m.rmBits) (.xmm reg), c1.pos)
    | 2 | 3 =>
      let isSd := pp == 3
      match m.mem with
      | some addr =>
        if noVvvv then pure (.vexMovScalarStore isSd addr reg, c1.pos) else none
      | none =>
        let rmReg := XmmReg.ofRexBit vpfx.rexB m.rmBits
        pure (.vexMovScalarReg isSd rmReg vex.vvvvXmm reg, c1.pos)
    | _ => none
  -- VMOVLPS load / VMOVHLPS / VMOVLPD load / VMOVSLDUP / VMOVDDUP
  | 0x12 => do
    let (m, c1) ← decodeModRM vpfx c
    let dst := m.xmmReg vpfx
    match pp with
    | 0 =>
      if vex.l then none
      else match m.mem with
        | some addr => pure (.vexHalfMemLoad .movlpsLoad dst vex.vvvvXmm addr, c1.pos)
        | none      => pure (.vexFpLane .w128 .movhlps dst vex.vvvvXmm (m.xmmRm vpfx), c1.pos)
    | 1 =>
      if vex.l then none
      else match m.mem with
        | some addr => pure (.vexHalfMemLoad .movlpdLoad dst vex.vvvvXmm addr, c1.pos)
        | none      => none
    | 2 =>
      if noVvvv then pure (.vexFpLane w .movsldup dst .xmm0 (m.xmmRm vpfx), c1.pos) else none
    | 3 =>
      if noVvvv then pure (.vexFpLane w .movddup dst .xmm0 (m.xmmRm vpfx), c1.pos) else none
    | _ => none
  -- VMOVLPS / VMOVLPD store (128-bit memory only)
  | 0x13 => do
    if vex.l || !noVvvv then none
    else
      let (m, c1) ← decodeModRM vpfx c
      match pp, m.mem with
      | 0, some addr => pure (.vexHalfMemStore .movlpsStore addr (m.xmmReg vpfx), c1.pos)
      | 1, some addr => pure (.vexHalfMemStore .movlpdStore addr (m.xmmReg vpfx), c1.pos)
      | _, _         => none
  -- VUNPCKLPS / VUNPCKLPD
  | 0x14 =>
    match pp with
    | 0 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFpLane w .unpcklps d s1 s2)
    | 1 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFpLane w .unpcklpd d s1 s2)
    | _ => none
  -- VUNPCKHPS / VUNPCKHPD
  | 0x15 =>
    match pp with
    | 0 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFpLane w .unpckhps d s1 s2)
    | 1 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFpLane w .unpckhpd d s1 s2)
    | _ => none
  -- VMOVHPS load / VMOVLHPS / VMOVHPD load / VMOVSHDUP
  | 0x16 => do
    let (m, c1) ← decodeModRM vpfx c
    let dst := m.xmmReg vpfx
    match pp with
    | 0 =>
      if vex.l then none
      else match m.mem with
        | some addr => pure (.vexHalfMemLoad .movhpsLoad dst vex.vvvvXmm addr, c1.pos)
        | none      => pure (.vexFpLane .w128 .movlhps dst vex.vvvvXmm (m.xmmRm vpfx), c1.pos)
    | 1 =>
      if vex.l then none
      else match m.mem with
        | some addr => pure (.vexHalfMemLoad .movhpdLoad dst vex.vvvvXmm addr, c1.pos)
        | none      => none
    | 2 =>
      if noVvvv then pure (.vexFpLane w .movshdup dst .xmm0 (m.xmmRm vpfx), c1.pos) else none
    | _ => none
  -- VMOVHPS / VMOVHPD store (128-bit memory only)
  | 0x17 => do
    if vex.l || !noVvvv then none
    else
      let (m, c1) ← decodeModRM vpfx c
      match pp, m.mem with
      | 0, some addr => pure (.vexHalfMemStore .movhpsStore addr (m.xmmReg vpfx), c1.pos)
      | 1, some addr => pure (.vexHalfMemStore .movhpdStore addr (m.xmmReg vpfx), c1.pos)
      | _, _         => none
  -- VMOVAPS / VMOVAPD load
  | 0x28 =>
    match pp with
    | 0 => decodeVexUnary vpfx vex c (fun d s => .vexMoveLoad w .vmovaps d s)
    | 1 => decodeVexUnary vpfx vex c (fun d s => .vexMoveLoad w .vmovapd d s)
    | _ => none
  -- VMOVAPS / VMOVAPD store or reg-reg
  | 0x29 =>
    if !noVvvv || (pp != 0 && pp != 1) then none
    else do
      let (m, c1) ← decodeModRM vpfx c
      let reg := m.xmmReg vpfx
      let kind : VexMoveKind := if pp == 0 then .vmovaps else .vmovapd
      match m.mem with
      | some addr => pure (.vexMoveStore w kind addr reg, c1.pos)
      | none      => pure (.vexMoveLoad w kind (XmmReg.ofRexBit vpfx.rexB m.rmBits) (.xmm reg), c1.pos)
  -- VCVTSI2SS / VCVTSI2SD (VEX.LIG, W selects 32/64-bit integer source)
  | 0x2A =>
    if pp == 2 || pp == 3 then do
      let (m, c1) ← decodeModRM vpfx c
      let srcSz : OpSize := if vex.w then .Q64 else .D32
      pure (.vexCvtGpToFp (pp == 3) srcSz (m.xmmReg vpfx) vex.vvvvXmm (m.rmOp vpfx false), c1.pos)
    else none
  -- VMOVNTPS / VMOVNTPD (memory store only)
  | 0x2B =>
    if !noVvvv || (pp != 0 && pp != 1) then none
    else do
      let (m, c1) ← decodeModRM vpfx c
      match m.mem with
      | some addr =>
        let kind : VexMoveKind := if pp == 0 then .vmovntps else .vmovntpd
        pure (.vexMoveStore w kind addr (m.xmmReg vpfx), c1.pos)
      | none => none
  -- VCVTTSS2SI / VCVTTSD2SI (VEX.L=0 required per Intel SDM Vol. 2A Footnote 1, vvvv = 0, W selects 32/64-bit GP dst)
  | 0x2C =>
    if !vex.l && noVvvv && (pp == 2 || pp == 3) then do
      let (m, c1) ← decodeModRM vpfx c
      let dstSz : OpSize := if vex.w then .Q64 else .D32
      pure (.vexCvtFpToGp (pp == 3) true dstSz (m.reg64 vpfx) (m.xmmRm vpfx), c1.pos)
    else none
  -- VCVTSS2SI / VCVTSD2SI (VEX.L=0 required per Intel SDM Vol. 2A Footnote 1, vvvv = 0, W selects 32/64-bit GP dst)
  | 0x2D =>
    if !vex.l && noVvvv && (pp == 2 || pp == 3) then do
      let (m, c1) ← decodeModRM vpfx c
      let dstSz : OpSize := if vex.w then .Q64 else .D32
      pure (.vexCvtFpToGp (pp == 3) false dstSz (m.reg64 vpfx) (m.xmmRm vpfx), c1.pos)
    else none
  -- VUCOMISS / VUCOMISD (VEX.LIG, vvvv = 0)
  | 0x2E =>
    if pp == 0 || pp == 1 then
      decodeVexUnary vpfx vex c (fun d s => .vexUcomi (pp == 1) false d s)
    else none
  -- VCOMISS / VCOMISD (VEX.LIG, vvvv = 0)
  | 0x2F =>
    if pp == 0 || pp == 1 then
      decodeVexUnary vpfx vex c (fun d s => .vexUcomi (pp == 1) true d s)
    else none
  -- VMOVMSKPS / VMOVMSKPD (reg-only, vvvv = 0)
  | 0x50 =>
    if noVvvv && (pp == 0 || pp == 1) then do
      let (m, c1) ← decodeModRM vpfx c
      if !m.isReg then none
      else
        let kind : VexMovmskKind := if pp == 0 then .vmovmskps else .vmovmskpd
        pure (.vexMovmsk w kind (m.reg64 vpfx) (XmmReg.ofRexBit vpfx.rexB m.rmBits), c1.pos)
    else none
  -- VSQRTPS / VSQRTPD (unary, vvvv = 0) / VSQRTSS / VSQRTSD (3-op RVM, VEX.LIG)
  | 0x51 =>
    match pp with
    | 0 => decodeVexUnary vpfx vex c (fun d s => .vexPackedFp w .sqrt .ps d .xmm0 s)
    | 1 => decodeVexUnary vpfx vex c (fun d s => .vexPackedFp w .sqrt .pd d .xmm0 s)
    | 2 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexScalarFp .sqrt false d s1 s2)
    | _ => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexScalarFp .sqrt true d s1 s2)
  -- VANDPS/PD, VANDNPS/PD, VORPS/PD, VXORPS/PD
  | 0x54 =>
    match pp with
    | 0 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexBitwise w .andps false d s1 s2)
    | 1 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexBitwise w .andpd false d s1 s2)
    | _ => none
  | 0x55 =>
    match pp with
    | 0 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexBitwise w .andnps false d s1 s2)
    | 1 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexBitwise w .andnpd false d s1 s2)
    | _ => none
  | 0x56 =>
    match pp with
    | 0 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexBitwise w .orps false d s1 s2)
    | 1 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexBitwise w .orpd false d s1 s2)
    | _ => none
  | 0x57 =>
    match pp with
    | 0 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexBitwise w .xorps false d s1 s2)
    | 1 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexBitwise w .xorpd false d s1 s2)
    | _ => none
  -- VADD/VMUL/VSUB/VMIN/VDIV/VMAX (PS/PD/SS/SD)
  | 0x58 => decodeVexFpArith0F vpfx vex .add c
  | 0x59 => decodeVexFpArith0F vpfx vex .mul c
  | 0x5A =>
    match pp with
    | 0 => decodeVexUnary vpfx vex c (fun d s => .vexCvt w .cvtps2pd d s)
    | 1 => decodeVexUnary vpfx vex c (fun d s => .vexCvt w .cvtpd2ps d s)
    | 2 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexScalarCvt .cvtss2sd d s1 s2)
    | _ => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexScalarCvt .cvtsd2ss d s1 s2)
  | 0x5B =>
    match pp with
    | 0 => decodeVexUnary vpfx vex c (fun d s => .vexCvt w .cvtdq2ps d s)
    | 1 => decodeVexUnary vpfx vex c (fun d s => .vexCvt w .cvtps2dq d s)
    | 2 => decodeVexUnary vpfx vex c (fun d s => .vexCvt w .cvttps2dq d s)
    | _ => none
  | 0x5C => decodeVexFpArith0F vpfx vex .sub c
  | 0x5D => decodeVexFpArith0F vpfx vex .min c
  | 0x5E => decodeVexFpArith0F vpfx vex .div c
  | 0x5F => decodeVexFpArith0F vpfx vex .max c
  -- Packed integer unpack, pack, and compare (`66`)
  | 0x60 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.punpckl .b8) d s1 s2) else none
  | 0x61 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.punpckl .w16) d s1 s2) else none
  | 0x62 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.punpckl .d32) d s1 s2) else none
  | 0x63 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .packsswb d s1 s2) else none
  | 0x64 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.pcmpgt .b8) d s1 s2) else none
  | 0x65 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.pcmpgt .w16) d s1 s2) else none
  | 0x66 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.pcmpgt .d32) d s1 s2) else none
  | 0x67 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .packuswb d s1 s2) else none
  | 0x68 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.punpckh .b8) d s1 s2) else none
  | 0x69 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.punpckh .w16) d s1 s2) else none
  | 0x6A => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.punpckh .d32) d s1 s2) else none
  | 0x6B => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .packssdw d s1 s2) else none
  | 0x6C => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.punpckl .q64) d s1 s2) else none
  | 0x6D => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.punpckh .q64) d s1 s2) else none
  -- VMOVD / VMOVQ (GP/mem -> XMM, 128-bit only, vvvv = 0)
  | 0x6E =>
    if pp == 1 && !vex.l && noVvvv then do
      let (m, c1) ← decodeModRM vpfx c
      if vex.w then
        pure (.vexMovqToXmm (m.xmmReg vpfx) (m.rmOp vpfx false), c1.pos)
      else
        pure (.vexMovdToXmm (m.xmmReg vpfx) (m.rmOp vpfx false), c1.pos)
    else none
  -- VMOVDQA / VMOVDQU load
  | 0x6F =>
    match pp with
    | 1 => decodeVexUnary vpfx vex c (fun d s => .vexMoveLoad w .vmovdqa d s)
    | 2 => decodeVexUnary vpfx vex c (fun d s => .vexMoveLoad w .vmovdqu d s)
    | _ => none
  -- VPSHUFD / VPSHUFLW / VPSHUFHW (vvvv = 0)
  | 0x70 =>
    let op? : Option SseShuffleOp :=
      match pp with
      | 1 => some .pshufd
      | 3 => some .pshuflw
      | 2 => some .pshufhw
      | _ => none
    match op? with
    | none => none
    | some sop => decodeVexRmi vpfx vex c (fun d s imm => .vexShuffle w sop d s imm)
  -- Packed integer immediate shifts (`66 0F 71/72/73`, mod == 3; dst = VEX.vvvv, src = ModRM:r/m)
  | 0x71 =>
    if pp == 1 then do
      let (m, c1) ← decodeModRM vpfx c
      if !m.isReg then none
      else
        let sop ← match m.regBits.toNat with
          | 2 => some (SseShiftOp.psrl .w16)
          | 4 => some (SseShiftOp.psra .w16)
          | 6 => some (SseShiftOp.psll .w16)
          | _ => none
        let (imm, c2) ← c1.readU8
        pure (.vexShiftImm w sop vex.vvvvXmm (XmmReg.ofRexBit vpfx.rexB m.rmBits) imm, c2.pos)
    else none
  | 0x72 =>
    if pp == 1 then do
      let (m, c1) ← decodeModRM vpfx c
      if !m.isReg then none
      else
        let sop ← match m.regBits.toNat with
          | 2 => some (SseShiftOp.psrl .d32)
          | 4 => some (SseShiftOp.psra .d32)
          | 6 => some (SseShiftOp.psll .d32)
          | _ => none
        let (imm, c2) ← c1.readU8
        pure (.vexShiftImm w sop vex.vvvvXmm (XmmReg.ofRexBit vpfx.rexB m.rmBits) imm, c2.pos)
    else none
  | 0x73 =>
    if pp == 1 then do
      let (m, c1) ← decodeModRM vpfx c
      if !m.isReg then none
      else
        let sop ← match m.regBits.toNat with
          | 2 => some (SseShiftOp.psrl .q64)
          | 3 => some SseShiftOp.psrldq
          | 6 => some (SseShiftOp.psll .q64)
          | 7 => some SseShiftOp.pslldq
          | _ => none
        let (imm, c2) ← c1.readU8
        pure (.vexShiftImm w sop vex.vvvvXmm (XmmReg.ofRexBit vpfx.rexB m.rmBits) imm, c2.pos)
    else none
  -- VPCMPEQB / VPCMPEQW / VPCMPEQD
  | 0x74 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.pcmpeq .b8) d s1 s2) else none
  | 0x75 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.pcmpeq .w16) d s1 s2) else none
  | 0x76 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.pcmpeq .d32) d s1 s2) else none
  -- VZEROUPPER (L=0) / VZEROALL (L=1): VEX.{128,256}.0F.WIG 77 (no ModRM, vvvv = 0)
  | 0x77 =>
    if pp == 0 && noVvvv then
      pure (if vex.l then .vzeroall else .vzeroupper, c.pos)
    else none
  -- VMOVD/VMOVQ (XMM -> GP/mem) or VMOVQ (xmm/m64 -> xmm), 128-bit only, vvvv = 0
  | 0x7E =>
    if vex.l || !noVvvv then none
    else match pp with
      | 1 => do
        let (m, c1) ← decodeModRM vpfx c
        if vex.w then
          pure (.vexMovqFromXmm (m.rmOp vpfx false) (m.xmmReg vpfx), c1.pos)
        else
          pure (.vexMovdFromXmm (m.rmOp vpfx false) (m.xmmReg vpfx), c1.pos)
      | 2 => do
        let (m, c1) ← decodeModRM vpfx c
        pure (.vexMovqXmm (m.xmmReg vpfx) (m.xmmRm vpfx), c1.pos)
      | _ => none
  -- VMOVDQA / VMOVDQU store or reg-reg
  | 0x7F =>
    if !noVvvv || (pp != 1 && pp != 2) then none
    else do
      let (m, c1) ← decodeModRM vpfx c
      let reg := m.xmmReg vpfx
      let kind : VexMoveKind := if pp == 1 then .vmovdqa else .vmovdqu
      match m.mem with
      | some addr => pure (.vexMoveStore w kind addr reg, c1.pos)
      | none      => pure (.vexMoveLoad w kind (XmmReg.ofRexBit vpfx.rexB m.rmBits) (.xmm reg), c1.pos)
  -- VCMPPS / VCMPPD / VCMPSS / VCMPSD (5-bit predicate imm8)
  | 0xC2 =>
    match pp with
    | 0 => decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexPackedFpCmp w .ps d s1 s2 imm)
    | 1 => decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexPackedFpCmp w .pd d s1 s2 imm)
    | 2 => decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexScalarFpCmp false d s1 s2 imm)
    | _ => decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexScalarFpCmp true d s1 s2 imm)
  -- VPINSRW (VEX.128.66.0F.W0 C4 /r ib; W1 ignored in 64-bit mode)
  | 0xC4 =>
    if pp == 1 && !vex.l then do
      let (m, c1) ← decodeModRM vpfx c
      let (imm, c2) ← c1.readU8
      pure (.vexPinsr .w16 (m.xmmReg vpfx) vex.vvvvXmm (m.rmOp vpfx false) imm, c2.pos)
    else none
  -- VPEXTRW (VEX.128.66.0F.W0 C5 /r ib; mod == 3, vvvv = 0, W1 ignored in 64-bit mode)
  | 0xC5 =>
    if pp == 1 && !vex.l && noVvvv then do
      let (m, c1) ← decodeModRM vpfx c
      if !m.isReg then none
      else
        let (imm, c2) ← c1.readU8
        pure (.vexPextr .w16 (.reg (m.reg64 vpfx)) (XmmReg.ofRexBit vpfx.rexB m.rmBits) imm, c2.pos)
    else none
  -- VSHUFPS / VSHUFPD
  | 0xC6 =>
    match pp with
    | 0 => decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexShufFp w false d s1 s2 imm)
    | 1 => decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexShufFp w true d s1 s2 imm)
    | _ => none
  -- Packed integer register shifts, arithmetic, logic, MOVQ store, PMOVMSKB
  | 0xD1 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexShiftReg w (.psrl .w16) d s1 s2) else none
  | 0xD2 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexShiftReg w (.psrl .d32) d s1 s2) else none
  | 0xD3 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexShiftReg w (.psrl .q64) d s1 s2) else none
  | 0xD4 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.padd .q64) d s1 s2) else none
  | 0xD5 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmullw d s1 s2) else none
  -- VMOVQ xmm/m64, xmm (`66 0F D6`, 128-bit only, vvvv = 0)
  | 0xD6 =>
    if pp == 1 && !vex.l && noVvvv then do
      let (m, c1) ← decodeModRM vpfx c
      let reg := m.xmmReg vpfx
      match m.mem with
      | some addr => pure (.vexMovqStore addr reg, c1.pos)
      | none      => pure (.vexMovqXmm (XmmReg.ofRexBit vpfx.rexB m.rmBits) (.xmm reg), c1.pos)
    else none
  -- VPMOVMSKB (reg-only, vvvv = 0)
  | 0xD7 =>
    if pp == 1 && noVvvv then do
      let (m, c1) ← decodeModRM vpfx c
      if !m.isReg then none
      else pure (.vexMovmsk w .vpmovmskb (m.reg64 vpfx) (XmmReg.ofRexBit vpfx.rexB m.rmBits), c1.pos)
    else none
  | 0xD8 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .psubusb d s1 s2) else none
  | 0xD9 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .psubusw d s1 s2) else none
  | 0xDA => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w .pminub d s1 s2) else none
  | 0xDB => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexBitwise w .pand true d s1 s2) else none
  | 0xDC => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .paddusb d s1 s2) else none
  | 0xDD => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .paddusw d s1 s2) else none
  | 0xDE => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w .pmaxub d s1 s2) else none
  | 0xDF => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexBitwise w .pandn true d s1 s2) else none
  | 0xE0 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w .pavgb d s1 s2) else none
  | 0xE1 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexShiftReg w (.psra .w16) d s1 s2) else none
  | 0xE2 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexShiftReg w (.psra .d32) d s1 s2) else none
  | 0xE3 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pavgw d s1 s2) else none
  | 0xE4 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmulhuw d s1 s2) else none
  | 0xE5 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmulhw d s1 s2) else none
  -- VCVTTPD2DQ (66) / VCVTDQ2PD (F3) / VCVTPD2DQ (F2)
  | 0xE6 =>
    match pp with
    | 1 => decodeVexUnary vpfx vex c (fun d s => .vexCvt w .cvttpd2dq d s)
    | 2 => decodeVexUnary vpfx vex c (fun d s => .vexCvt w .cvtdq2pd d s)
    | 3 => decodeVexUnary vpfx vex c (fun d s => .vexCvt w .cvtpd2dq d s)
    | _ => none
  -- VMOVNTDQ (memory store only, vvvv = 0)
  | 0xE7 =>
    if pp == 1 && noVvvv then do
      let (m, c1) ← decodeModRM vpfx c
      match m.mem with
      | some addr => pure (.vexMoveStore w .vmovntdq addr (m.xmmReg vpfx), c1.pos)
      | none      => none
    else none
  | 0xE8 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .psubsb d s1 s2) else none
  | 0xE9 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .psubsw d s1 s2) else none
  | 0xEA => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pminsw d s1 s2) else none
  | 0xEB => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexBitwise w .por true d s1 s2) else none
  | 0xEC => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .paddsb d s1 s2) else none
  | 0xED => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .paddsw d s1 s2) else none
  | 0xEE => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmaxsw d s1 s2) else none
  | 0xEF => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexBitwise w .pxor true d s1 s2) else none
  -- VLDDQU (F2 0F F0, memory load only, vvvv = 0)
  | 0xF0 =>
    if pp == 3 && noVvvv then do
      let (m, c1) ← decodeModRM vpfx c
      match m.mem with
      | some addr => pure (.vexMoveLoad w .vlddqu (m.xmmReg vpfx) (.mem addr), c1.pos)
      | none      => none
    else none
  | 0xF1 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexShiftReg w (.psll .w16) d s1 s2) else none
  | 0xF2 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexShiftReg w (.psll .d32) d s1 s2) else none
  | 0xF3 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexShiftReg w (.psll .q64) d s1 s2) else none
  | 0xF4 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmuludq d s1 s2) else none
  | 0xF5 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmaddwd d s1 s2) else none
  | 0xF6 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .psadbw d s1 s2) else none
  | 0xF8 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.psub .b8) d s1 s2) else none
  | 0xF9 => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.psub .w16) d s1 s2) else none
  | 0xFA => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.psub .d32) d s1 s2) else none
  | 0xFB => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.psub .q64) d s1 s2) else none
  | 0xFC => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.padd .b8) d s1 s2) else none
  | 0xFD => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.padd .w16) d s1 s2) else none
  | 0xFE => if pp == 1 then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedInt w (.padd .d32) d s1 s2) else none
  | _    => none

/-- Decode a VEX vector instruction in map `0F 38` (`mmmmm = 2`). All modeled vector instructions
    in this map require mandatory `pp = 1` (`66`). -/
def decodeVexMap0F38 (vpfx : Prefixes) (vex : VexPrefix) (op : BitVec 8) (c : Cursor) :
    Option (Instr × Nat) :=
  if vex.pp.toNat != 1 then none
  else
    let w := vex.width
    let noVvvv := vex.vvvv == 0#4
    let fmaPackedShape : FmaShape :=
      match vex.l, vex.w with
      | false, false => .ps128
      | false, true  => .pd128
      | true,  false => .ps256
      | true,  true  => .pd256
    let fmaScalarShape : FmaShape := if vex.w then .sd else .ss
    match op.toNat with
    -- SSSE3-lifted packed integer ops
    | 0x00 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pshufb d s1 s2)
    | 0x01 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .phaddw d s1 s2)
    | 0x02 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .phaddd d s1 s2)
    | 0x03 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .phaddsw d s1 s2)
    | 0x04 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmaddubsw d s1 s2)
    | 0x05 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .phsubw d s1 s2)
    | 0x06 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .phsubd d s1 s2)
    | 0x07 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .phsubsw d s1 s2)
    | 0x08 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .psignb d s1 s2)
    | 0x09 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .psignw d s1 s2)
    | 0x0A => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .psignd d s1 s2)
    | 0x0B => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmulhrsw d s1 s2)
    -- VPERMILPS / VPERMILPD (variable, W0)
    | 0x0C => if !vex.w then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPerm w .vpermilpsVar d s1 s2 0#8) else none
    | 0x0D => if !vex.w then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPerm w .vpermilpdVar d s1 s2 0#8) else none
    -- VTESTPS / VTESTPD (W0, vvvv = 0)
    | 0x0E => if !vex.w then decodeVexUnary vpfx vex c (fun d s => .vexTest w .vtestps d s) else none
    | 0x0F => if !vex.w then decodeVexUnary vpfx vex c (fun d s => .vexTest w .vtestpd d s) else none
    -- F16C: VCVTPH2PS (W0, vvvv = 0)
    | 0x13 => if !vex.w then decodeVexUnary vpfx vex c (fun d s => .vcvtph2ps w d s) else none
    -- AVX2: VPERMPS (L=1, W0)
    | 0x16 => if vex.l && !vex.w then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPerm .w256 .vpermps d s1 s2 0#8) else none
    -- VPTEST (WIG, vvvv = 0)
    | 0x17 => decodeVexUnary vpfx vex c (fun d s => .vexTest w .vptest d s)
    -- VBROADCASTSS / VBROADCASTSD / VBROADCASTF128 (W0, vvvv = 0)
    | 0x18 => if !vex.w then decodeVexUnary vpfx vex c (fun d s => .vexBroadcast w .vbroadcastss d s) else none
    | 0x19 => if vex.l && !vex.w then decodeVexUnary vpfx vex c (fun d s => .vexBroadcast .w256 .vbroadcastsd d s) else none
    | 0x1A =>
      if vex.l && !vex.w && noVvvv then do
        let (m, c1) ← decodeModRM vpfx c
        match m.mem with
        | some addr => pure (.vexBroadcast .w256 .vbroadcastf128 (m.xmmReg vpfx) (.mem addr), c1.pos)
        | none      => none
      else none
    -- VPABSB / VPABSW / VPABSD (unary, vvvv = 0)
    | 0x1C => decodeVexUnary vpfx vex c (fun d s => .vexPackedIntExt w .pabsb d .xmm0 s)
    | 0x1D => decodeVexUnary vpfx vex c (fun d s => .vexPackedIntExt w .pabsw d .xmm0 s)
    | 0x1E => decodeVexUnary vpfx vex c (fun d s => .vexPackedIntExt w .pabsd d .xmm0 s)
    -- VPMOVSX* (unary, vvvv = 0)
    | 0x20 => decodeVexUnary vpfx vex c (fun d s => .vexPmovExt w .sxBW d s)
    | 0x21 => decodeVexUnary vpfx vex c (fun d s => .vexPmovExt w .sxBD d s)
    | 0x22 => decodeVexUnary vpfx vex c (fun d s => .vexPmovExt w .sxBQ d s)
    | 0x23 => decodeVexUnary vpfx vex c (fun d s => .vexPmovExt w .sxWD d s)
    | 0x24 => decodeVexUnary vpfx vex c (fun d s => .vexPmovExt w .sxWQ d s)
    | 0x25 => decodeVexUnary vpfx vex c (fun d s => .vexPmovExt w .sxDQ d s)
    -- VPMULDQ / VPCMPEQQ / VMOVNTDQA / VPACKUSDW
    | 0x28 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmuldq d s1 s2)
    | 0x29 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pcmpeqq d s1 s2)
    | 0x2A =>
      if noVvvv then do
        let (m, c1) ← decodeModRM vpfx c
        match m.mem with
        | some addr => pure (.vexMoveLoad w .vmovntdqa (m.xmmReg vpfx) (.mem addr), c1.pos)
        | none      => none
      else none
    | 0x2B => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .packusdw d s1 s2)
    -- VMASKMOVPS / VMASKMOVPD load & store (W0, memory only)
    | 0x2C =>
      if !vex.w then do
        let (m, c1) ← decodeModRM vpfx c
        match m.mem with
        | some addr => pure (.vexMaskmovLoad w .ps (m.xmmReg vpfx) vex.vvvvXmm addr, c1.pos)
        | none      => none
      else none
    | 0x2D =>
      if !vex.w then do
        let (m, c1) ← decodeModRM vpfx c
        match m.mem with
        | some addr => pure (.vexMaskmovLoad w .pd (m.xmmReg vpfx) vex.vvvvXmm addr, c1.pos)
        | none      => none
      else none
    | 0x2E =>
      if !vex.w then do
        let (m, c1) ← decodeModRM vpfx c
        match m.mem with
        | some addr => pure (.vexMaskmovStore w .ps addr vex.vvvvXmm (m.xmmReg vpfx), c1.pos)
        | none      => none
      else none
    | 0x2F =>
      if !vex.w then do
        let (m, c1) ← decodeModRM vpfx c
        match m.mem with
        | some addr => pure (.vexMaskmovStore w .pd addr vex.vvvvXmm (m.xmmReg vpfx), c1.pos)
        | none      => none
      else none
    -- VPMOVZX* (unary, vvvv = 0)
    | 0x30 => decodeVexUnary vpfx vex c (fun d s => .vexPmovExt w .zxBW d s)
    | 0x31 => decodeVexUnary vpfx vex c (fun d s => .vexPmovExt w .zxBD d s)
    | 0x32 => decodeVexUnary vpfx vex c (fun d s => .vexPmovExt w .zxBQ d s)
    | 0x33 => decodeVexUnary vpfx vex c (fun d s => .vexPmovExt w .zxWD d s)
    | 0x34 => decodeVexUnary vpfx vex c (fun d s => .vexPmovExt w .zxWQ d s)
    | 0x35 => decodeVexUnary vpfx vex c (fun d s => .vexPmovExt w .zxDQ d s)
    -- AVX2: VPERMD (L=1, W0)
    | 0x36 => if vex.l && !vex.w then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPerm .w256 .vpermd d s1 s2 0#8) else none
    -- VPCMPGTQ / VPMIN* / VPMAX* / VPMULLD
    | 0x37 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pcmpgtq d s1 s2)
    | 0x38 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pminsb d s1 s2)
    | 0x39 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pminsd d s1 s2)
    | 0x3A => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pminuw d s1 s2)
    | 0x3B => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pminud d s1 s2)
    | 0x3C => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmaxsb d s1 s2)
    | 0x3D => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmaxsd d s1 s2)
    | 0x3E => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmaxuw d s1 s2)
    | 0x3F => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmaxud d s1 s2)
    | 0x40 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexPackedIntExt w .pmulld d s1 s2)
    -- AVX2 variable shifts: VPSRLVD/Q (45), VPSRAVD (46, W0), VPSLLVD/Q (47)
    | 0x45 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexVarShift w (if vex.w then .vpsrlvq else .vpsrlvd) d s1 s2)
    | 0x46 => if !vex.w then decodeVexRvm vpfx vex c (fun d s1 s2 => .vexVarShift w .vpsravd d s1 s2) else none
    | 0x47 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexVarShift w (if vex.w then .vpsllvq else .vpsllvd) d s1 s2)
    -- AVX2 integer broadcasts: VPBROADCASTD (58), VPBROADCASTQ (59), VBROADCASTI128 (5A), VPBROADCASTB (78), VPBROADCASTW (79)
    | 0x58 => if !vex.w then decodeVexUnary vpfx vex c (fun d s => .vexBroadcast w .vpbroadcastd d s) else none
    | 0x59 => if !vex.w then decodeVexUnary vpfx vex c (fun d s => .vexBroadcast w .vpbroadcastq d s) else none
    | 0x5A =>
      if vex.l && !vex.w && noVvvv then do
        let (m, c1) ← decodeModRM vpfx c
        match m.mem with
        | some addr => pure (.vexBroadcast .w256 .vbroadcasti128 (m.xmmReg vpfx) (.mem addr), c1.pos)
        | none      => none
      else none
    | 0x78 => if !vex.w then decodeVexUnary vpfx vex c (fun d s => .vexBroadcast w .vpbroadcastb d s) else none
    | 0x79 => if !vex.w then decodeVexUnary vpfx vex c (fun d s => .vexBroadcast w .vpbroadcastw d s) else none
    -- AVX2 integer masked load/store: VPMASKMOVD/Q (8C load, 8E store, memory only)
    | 0x8C => do
      let (m, c1) ← decodeModRM vpfx c
      match m.mem with
      | some addr => pure (.vexMaskmovLoad w (if vex.w then .q else .d) (m.xmmReg vpfx) vex.vvvvXmm addr, c1.pos)
      | none      => none
    | 0x8E => do
      let (m, c1) ← decodeModRM vpfx c
      match m.mem with
      | some addr => pure (.vexMaskmovStore w (if vex.w then .q else .d) addr vex.vvvvXmm (m.xmmReg vpfx), c1.pos)
      | none      => none
    -- FMA3 (`0x96..0xBF`): 132 (9x), 213 (Ax), 231 (Bx)
    | 0x96 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmaddsub .o132 fmaPackedShape d s1 s2)
    | 0xA6 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmaddsub .o213 fmaPackedShape d s1 s2)
    | 0xB6 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmaddsub .o231 fmaPackedShape d s1 s2)
    | 0x97 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmsubadd .o132 fmaPackedShape d s1 s2)
    | 0xA7 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmsubadd .o213 fmaPackedShape d s1 s2)
    | 0xB7 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmsubadd .o231 fmaPackedShape d s1 s2)
    | 0x98 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmadd .o132 fmaPackedShape d s1 s2)
    | 0xA8 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmadd .o213 fmaPackedShape d s1 s2)
    | 0xB8 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmadd .o231 fmaPackedShape d s1 s2)
    | 0x99 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmadd .o132 fmaScalarShape d s1 s2)
    | 0xA9 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmadd .o213 fmaScalarShape d s1 s2)
    | 0xB9 => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmadd .o231 fmaScalarShape d s1 s2)
    | 0x9A => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmsub .o132 fmaPackedShape d s1 s2)
    | 0xAA => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmsub .o213 fmaPackedShape d s1 s2)
    | 0xBA => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmsub .o231 fmaPackedShape d s1 s2)
    | 0x9B => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmsub .o132 fmaScalarShape d s1 s2)
    | 0xAB => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmsub .o213 fmaScalarShape d s1 s2)
    | 0xBB => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fmsub .o231 fmaScalarShape d s1 s2)
    | 0x9C => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fnmadd .o132 fmaPackedShape d s1 s2)
    | 0xAC => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fnmadd .o213 fmaPackedShape d s1 s2)
    | 0xBC => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fnmadd .o231 fmaPackedShape d s1 s2)
    | 0x9D => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fnmadd .o132 fmaScalarShape d s1 s2)
    | 0xAD => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fnmadd .o213 fmaScalarShape d s1 s2)
    | 0xBD => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fnmadd .o231 fmaScalarShape d s1 s2)
    | 0x9E => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fnmsub .o132 fmaPackedShape d s1 s2)
    | 0xAE => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fnmsub .o213 fmaPackedShape d s1 s2)
    | 0xBE => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fnmsub .o231 fmaPackedShape d s1 s2)
    | 0x9F => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fnmsub .o132 fmaScalarShape d s1 s2)
    | 0xAF => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fnmsub .o213 fmaScalarShape d s1 s2)
    | 0xBF => decodeVexRvm vpfx vex c (fun d s1 s2 => .vexFma .fnmsub .o231 fmaScalarShape d s1 s2)
    -- GFNI: VGF2P8MULB (VEX.{128,256}.66.0F38.W0 CF /r)
    | 0xCF => if !vex.w then decodeVexRvm vpfx vex c (fun d s1 s2 => .vgf2p8Mul w d s1 s2) else none
    -- AES-NI / VAES: VAESIMC (L=0, vvvv=0), VAESENC/ENCLAST/DEC/DECLAST (L=0/1, WIG)
    | 0xDB => if !vex.l then decodeVexUnary vpfx vex c (fun d s => .vaesImc d s) else none
    | 0xDC => decodeVexRvm vpfx vex c (fun d s1 s2 => .vaesRound w .enc d s1 s2)
    | 0xDD => decodeVexRvm vpfx vex c (fun d s1 s2 => .vaesRound w .encLast d s1 s2)
    | 0xDE => decodeVexRvm vpfx vex c (fun d s1 s2 => .vaesRound w .dec d s1 s2)
    | 0xDF => decodeVexRvm vpfx vex c (fun d s1 s2 => .vaesRound w .decLast d s1 s2)
    | _    => none

/-- Decode a VEX vector instruction in map `0F 3A` (`mmmmm = 3`). All modeled vector instructions
    in this map require mandatory `pp = 1` (`66`) and take a trailing `imm8`. -/
def decodeVexMap0F3A (vpfx : Prefixes) (vex : VexPrefix) (op : BitVec 8) (c : Cursor) :
    Option (Instr × Nat) :=
  if vex.pp.toNat != 1 then none
  else
    let w := vex.width
    let noVvvv := vex.vvvv == 0#4
    match op.toNat with
    -- AVX2: VPERMQ (00, L=1, W1, vvvv=0), VPERMPD (01, L=1, W1, vvvv=0), VPBLENDD (02, W0)
    | 0x00 =>
      if vex.l && vex.w then
        decodeVexRmi vpfx vex c (fun d s imm => .vexPerm .w256 .vpermq d .xmm0 s imm)
      else none
    | 0x01 =>
      if vex.l && vex.w then
        decodeVexRmi vpfx vex c (fun d s imm => .vexPerm .w256 .vpermpd d .xmm0 s imm)
      else none
    | 0x02 =>
      if !vex.w then decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexBlendImm w .vpblendd d s1 s2 imm)
      else none
    -- VPERMILPS / VPERMILPD immediate (W0, vvvv = 0)
    | 0x04 =>
      if !vex.w then decodeVexRmi vpfx vex c (fun d s imm => .vexPerm w .vpermilpsImm d .xmm0 s imm)
      else none
    | 0x05 =>
      if !vex.w then decodeVexRmi vpfx vex c (fun d s imm => .vexPerm w .vpermilpdImm d .xmm0 s imm)
      else none
    -- VPERM2F128 (L=1, W0)
    | 0x06 =>
      if vex.l && !vex.w then
        decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexPerm2x128 false d s1 s2 imm)
      else none
    -- VROUNDPS / VROUNDPD (vvvv = 0) / VROUNDSS / VROUNDSD (VEX.LIG, 3-op RVMI)
    | 0x08 => decodeVexRmi vpfx vex c (fun d s imm => .vexRound w .roundps d .xmm0 s imm)
    | 0x09 => decodeVexRmi vpfx vex c (fun d s imm => .vexRound w .roundpd d .xmm0 s imm)
    | 0x0A => decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexRound .w128 .roundss d s1 s2 imm)
    | 0x0B => decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexRound .w128 .roundsd d s1 s2 imm)
    -- VBLENDPS / VBLENDPD / VPBLENDW / VPALIGNR
    | 0x0C => decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexBlendImm w .vblendps d s1 s2 imm)
    | 0x0D => decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexBlendImm w .vblendpd d s1 s2 imm)
    | 0x0E => decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexBlendImm w .vpblendw d s1 s2 imm)
    | 0x0F => decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexPalignr w d s1 s2 imm)
    -- VPEXTRB / VPEXTRW / VPEXTRD / VPEXTRQ / VEXTRACTPS (L=0, vvvv = 0)
    | 0x14 =>
      if !vex.l && noVvvv then do
        let (m, c1) ← decodeModRM vpfx c
        let (imm, c2) ← c1.readU8
        pure (.vexPextr .b8 (m.rmOp vpfx false) (m.xmmReg vpfx) imm, c2.pos)
      else none
    | 0x15 =>
      if !vex.l && noVvvv then do
        let (m, c1) ← decodeModRM vpfx c
        let (imm, c2) ← c1.readU8
        pure (.vexPextr .w16 (m.rmOp vpfx false) (m.xmmReg vpfx) imm, c2.pos)
      else none
    | 0x16 =>
      if !vex.l && noVvvv then do
        let (m, c1) ← decodeModRM vpfx c
        let (imm, c2) ← c1.readU8
        let ew : SseElemSize := if vex.w then .q64 else .d32
        pure (.vexPextr ew (m.rmOp vpfx false) (m.xmmReg vpfx) imm, c2.pos)
      else none
    | 0x17 =>
      if !vex.l && noVvvv then do
        let (m, c1) ← decodeModRM vpfx c
        let (imm, c2) ← c1.readU8
        pure (.vexExtractps (m.rmOp vpfx false) (m.xmmReg vpfx) imm, c2.pos)
      else none
    -- VINSERTF128 (L=1, W0) / VEXTRACTF128 (L=1, W0, vvvv=0)
    | 0x18 =>
      if vex.l && !vex.w then
        decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexInsert128 false d s1 s2 imm)
      else none
    | 0x19 =>
      if vex.l && !vex.w && noVvvv then do
        let (m, c1) ← decodeModRM vpfx c
        let (imm, c2) ← c1.readU8
        pure (.vexExtract128 false (m.xmmRm vpfx) (m.xmmReg vpfx) imm, c2.pos)
      else none
    -- F16C: VCVTPS2PH (W0, vvvv=0; dst = ModRM:r/m, src = ModRM:reg)
    | 0x1D =>
      if !vex.w && noVvvv then do
        let (m, c1) ← decodeModRM vpfx c
        let (imm, c2) ← c1.readU8
        pure (.vcvtps2ph w (m.xmmRm vpfx) (m.xmmReg vpfx) imm, c2.pos)
      else none
    -- VPINSRB / VINSERTPS / VPINSRD / VPINSRQ (L=0)
    | 0x20 =>
      if !vex.l then do
        let (m, c1) ← decodeModRM vpfx c
        let (imm, c2) ← c1.readU8
        pure (.vexPinsr .b8 (m.xmmReg vpfx) vex.vvvvXmm (m.rmOp vpfx false) imm, c2.pos)
      else none
    | 0x21 =>
      if !vex.l then
        decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexInsertps d s1 s2 imm)
      else none
    | 0x22 =>
      if !vex.l then do
        let (m, c1) ← decodeModRM vpfx c
        let (imm, c2) ← c1.readU8
        let ew : SseElemSize := if vex.w then .q64 else .d32
        pure (.vexPinsr ew (m.xmmReg vpfx) vex.vvvvXmm (m.rmOp vpfx false) imm, c2.pos)
      else none
    -- AVX2: VINSERTI128 (38, L=1, W0), VEXTRACTI128 (39, L=1, W0, vvvv=0), VPERM2I128 (46, L=1, W0)
    | 0x38 =>
      if vex.l && !vex.w then
        decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexInsert128 true d s1 s2 imm)
      else none
    | 0x39 =>
      if vex.l && !vex.w && noVvvv then do
        let (m, c1) ← decodeModRM vpfx c
        let (imm, c2) ← c1.readU8
        pure (.vexExtract128 true (m.xmmRm vpfx) (m.xmmReg vpfx) imm, c2.pos)
      else none
    -- VPCLMULQDQ (VEX.{128,256}.66.0F3A.WIG 44 /r ib)
    | 0x44 => decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vpclmulqdq w d s1 s2 imm)
    | 0x46 =>
      if vex.l && !vex.w then
        decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vexPerm2x128 true d s1 s2 imm)
      else none
    -- VBLENDVPS (4A) / VBLENDVPD (4B) / VPBLENDVB (4C): W0, 4th operand mask in imm8[7:4]
    | 0x4A =>
      if !vex.w then
        decodeVexRvmi vpfx vex c (fun d s1 s2 imm =>
          .vexBlendVar w .vblendvps d s1 s2 (XmmReg.ofBits4 (imm.extractLsb' 4 4)))
      else none
    | 0x4B =>
      if !vex.w then
        decodeVexRvmi vpfx vex c (fun d s1 s2 imm =>
          .vexBlendVar w .vblendvpd d s1 s2 (XmmReg.ofBits4 (imm.extractLsb' 4 4)))
      else none
    | 0x4C =>
      if !vex.w then
        decodeVexRvmi vpfx vex c (fun d s1 s2 imm =>
          .vexBlendVar w .vpblendvb d s1 s2 (XmmReg.ofBits4 (imm.extractLsb' 4 4)))
      else none
    -- GFNI: VGF2P8AFFINEQB (CE, W1), VGF2P8AFFINEINVQB (CF, W1)
    | 0xCE =>
      if vex.w then decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vgf2p8Affine w .affine d s1 s2 imm)
      else none
    | 0xCF =>
      if vex.w then decodeVexRvmi vpfx vex c (fun d s1 s2 imm => .vgf2p8Affine w .affineInv d s1 s2 imm)
      else none
    -- AES-NI: VAESKEYGENASSIST (VEX.128.66.0F3A.WIG DF /r ib, L=0, vvvv=0)
    | 0xDF =>
      if !vex.l then decodeVexRmi vpfx vex c (fun d s imm => .vaesKeygenAssist d s imm)
      else none
    | _ => none

/-- Unified decoder for 2-byte (`0xC5`) and 3-byte (`0xC4`) VEX vector instructions across maps
    `0F` (`1`), `0F 38` (`2`), and `0F 3A` (`3`). -/
def decodeVexVectorInstr (pfx : Prefixes) (vex : VexPrefix) (op : BitVec 8) (c : Cursor) :
    Option (Instr × Nat) :=
  let vpfx := vex.toModRmPrefixes pfx
  match vex.mmmmm.toNat with
  | 1 => decodeVexMap0F vpfx vex op c
  | 2 => decodeVexMap0F38 vpfx vex op c
  | 3 => decodeVexMap0F3A vpfx vex op c
  | _ => none

end X86
