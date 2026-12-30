/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.DecodePrefix

/-!
# x86-64 EVEX (`0x62`) Prefix, Compressed `disp8*N` ModR/M, & Map `0F` Decoder (`X86.Trusted.ISA.DecodeEvex`)

Implements 4-byte `EVEX` (`0x62` + `p0`/`p1`/`p2`) prefix decoding (`EvexPrefix`, `decodeEvexPrefix`),
exact Intel SDM Vol. 2A Table 2-34/2-35 compressed `disp8*N` scaling on `mod = 01` (`EvexTuple`,
`decodeEvexModRM`), architectural `#UD` validation (`EVEX.z` with `k0` or memory/mask destinations,
`EVEX.b` broadcast restrictions, unused `EVEX.V'vvvv`), and EVEX opcode map `0F` (`mm = 1`) dispatch.
Maps `0F38` (`mm = 2`) and `0F3A` (`mm = 3`) plus top-level `decodeEvexInstr` live in
`X86.Trusted.ISA.DecodeEvexOps`.
-/

set_option autoImplicit false

@[expose] public section

namespace X86

/-! ## EVEX Prefix & Compressed `disp8*N` Tuple Types -/

/-- Decoded 4-byte `EVEX` (`0x62`) prefix fields with `R`/`X`/`B`/`R'`/`vvvv`/`V'` already
    uninverted from their 1's-complement wire encoding. -/
structure EvexPrefix where
  r    : Bool
  x    : Bool
  b    : Bool
  r'   : Bool
  mm   : BitVec 2
  w    : Bool
  vvvv : BitVec 4
  pp   : BitVec 2
  z    : Bool
  ll   : BitVec 2
  bcst : Bool
  v'   : Bool
  aaa  : BitVec 3
  deriving DecidableEq, Repr, Inhabited

namespace EvexPrefix

/-- Vector width encoded in `EVEX.L'L` (`00` = 128, `01` = 256, `10` = 512). -/
@[inline] def width (e : EvexPrefix) : VecWidth :=
  match e.ll.toNat with
  | 0 => .w128
  | 1 => .w256
  | _ => .w512

/-- Embedded opmask register (`k0..k7`). -/
@[inline] def maskReg (e : EvexPrefix) : KMaskReg :=
  KMaskReg.ofBits3 e.aaa

/-- Construct `EvexMask` from `(aaa, z, b)`. -/
@[inline] def toEvexMask (e : EvexPrefix) : EvexMask :=
  { mask := e.maskReg, zeroing := e.z, broadcast := e.bcst }

/-- 5-bit `ZmmReg` encoded in `EVEX.V'vvvv`. -/
@[inline] def vvvvZmm (e : EvexPrefix) : ZmmReg :=
  ZmmReg.ofNatMod ((if e.v' then 16 else 0) + e.vvvv.toNat)

/-- Whether unused `EVEX.V'vvvv` is architecturally zero (wire `V' = 1`, `vvvv = 1111b`). -/
@[inline] def vvvvIsZero (e : EvexPrefix) : Bool :=
  !e.v' && e.vvvv == 0#4

/-- 5-bit `ZmmReg` encoded in `(EVEX.R', EVEX.R, ModRM.reg)`. -/
@[inline] def regZmm (e : EvexPrefix) (m : DecodedModRM) : ZmmReg :=
  ZmmReg.ofNatMod ((if e.r' then 16 else 0) + (if e.r then 8 else 0) + m.regBits.toNat)

/-- 5-bit `ZmmReg` or memory operand encoded in `(EVEX.X, EVEX.B, ModRM.rm)` (`EVEX.X` extends
    bit 4 of register `r/m` when `mod = 11` per Intel SDM Vol. 2A Table 2-32). -/
@[inline] def rmZmm (e : EvexPrefix) (m : DecodedModRM) : ZmmRm :=
  match m.mem with
  | some addr => .mem addr
  | none =>
    .reg (ZmmReg.ofNatMod ((if e.x then 16 else 0) + (if e.b then 8 else 0) + m.rmBits.toNat))

/-- 4-bit GPR or memory operand encoded in `(EVEX.B, ModRM.rm)` (for `VMOVD`/`VMOVQ`). -/
@[inline] def rmGpr (e : EvexPrefix) (m : DecodedModRM) : RmOperand :=
  match m.mem with
  | some addr => .mem addr
  | none      => .reg (Reg64.ofRexBit e.b m.rmBits)

/-- Construct a `Prefixes` view carrying `seg`/`has67` and `EVEX.{W,R,X,B}` for ModR/M + SIB. -/
@[inline] def toModRmPrefixes (pfx : Prefixes) (e : EvexPrefix) : Prefixes :=
  let rexByte : BitVec 8 :=
    0x40#8 |||
    (if e.w then 0x08#8 else 0#8) |||
    (if e.r then 0x04#8 else 0#8) |||
    (if e.x then 0x02#8 else 0#8) |||
    (if e.b then 0x01#8 else 0#8)
  { seg := pfx.seg, has67 := pfx.has67, rex := some rexByte }

end EvexPrefix

/-- Parse and validate the 3 payload bytes (`p0`, `p1`, `p2`) following an `0x62` EVEX lead byte.
    Enforces Intel SDM Vol. 2A §2.6.1 fixed bit invariants: `p0[3:2] = 00b`, `p0[1:0] ∈ {1,2,3}`,
    `p1[2] = 1b`, and `p2[6:5] ∈ {0,1,2}` (`L'L = 11b` fails closed with `none`). -/
def decodeEvexPrefix (c : Cursor) : Option (EvexPrefix × Cursor) := do
  let (p0, c1) ← c.readU8
  let (p1, c2) ← c1.readU8
  let (p2, c3) ← c2.readU8
  let mm := p0.extractLsb' 0 2
  let ll := p2.extractLsb' 5 2
  if p0.extractLsb' 2 2 != 0#2 || mm == 0#2 || !p1.getLsbD 2 || ll == 3#2 then
    none
  else
    let e : EvexPrefix :=
      { r    := !p0.getLsbD 7
        x    := !p0.getLsbD 6
        b    := !p0.getLsbD 5
        r'   := !p0.getLsbD 4
        mm   := mm
        w    := p1.getLsbD 7
        vvvv := ~~~(p1.extractLsb' 3 4)
        pp   := p1.extractLsb' 0 2
        z    := p2.getLsbD 7
        ll   := ll
        bcst := p2.getLsbD 4
        v'   := !p2.getLsbD 3
        aaa  := p2.extractLsb' 0 3 }
    pure (e, c3)

/-- Intel SDM Vol. 2A Table 2-34/2-35 EVEX compressed `disp8*N` tuple types. -/
inductive EvexTuple where
  | full         (elemBytes : Nat) -- Full vector (`VL`) or broadcast scalar (`4`/`8`) when `EVEX.b = 1`
  | fullMem                        -- Full vector (`VL`), no broadcast
  | halfMem                        -- `VL / 2` (`8`, `16`, `32`)
  | quarterMem                     -- `VL / 4` (`4`, `8`, `16`)
  | eighthMem                      -- `VL / 8` (`2`, `4`, `8`)
  | tuple1Scalar (elemBytes : Nat) -- `1`, `2`, `4`, or `8`
  | tuple2       (elemBytes : Nat) -- `2 * elemBytes` (`8` or `16`)
  | tuple4       (elemBytes : Nat) -- `4 * elemBytes` (`16` or `32`)
  | tuple8       (elemBytes : Nat) -- `8 * elemBytes` (`32`)
  | mem128                         -- Always `16` (`VPSLL`/`VPSRL`/`VPSRA` reg-count `xmm/m128`)
  deriving DecidableEq, Repr

namespace EvexTuple

/-- Whether this tuple type permits embedded memory broadcast (`EVEX.b = 1`). -/
@[inline] def allowsBroadcast : EvexTuple → Bool
  | .full _ => true
  | _       => false

/-- Compressed `disp8` scaling factor `N` for `(w, bcst)` per SDM Table 2-34/2-35. -/
@[inline] def disp8Scale (w : VecWidth) (bcst : Bool) : EvexTuple → Nat
  | .full elemBytes         => if bcst then elemBytes else w.bytes
  | .fullMem                => w.bytes
  | .halfMem                => w.bytes / 2
  | .quarterMem             => w.bytes / 4
  | .eighthMem              => w.bytes / 8
  | .tuple1Scalar elemBytes => elemBytes
  | .tuple2 elemBytes       => 2 * elemBytes
  | .tuple4 elemBytes       => 4 * elemBytes
  | .tuple8 elemBytes       => 8 * elemBytes
  | .mem128                 => 16

end EvexTuple

/-- Decode an EVEX `ModR/M` + optional `SIB` + displacement, applying compressed `disp8*N`
    scaling ONLY when `mod == 01` (`disp32` on `mod == 10` is never scaled). -/
def decodeEvexModRM (p : Prefixes) (disp8Scale : Nat) (c : Cursor) :
    Option (DecodedModRM × Cursor) := do
  let (modrm, c1) ← c.readU8
  let modBits : BitVec 2 := modrm.extractLsb' 6 2
  let regBits : BitVec 3 := modrm.extractLsb' 3 3
  let rmBits  : BitVec 3 := modrm.extractLsb' 0 3
  let scaleDisp8 (d : BitVec 64) : BitVec 64 := d * BitVec.ofNat 64 disp8Scale
  if modBits == 3#2 then
    pure ({ modBits, regBits, rmBits, mem := Option.none }, c1)
  else if rmBits == 4#3 then
    let (sib, c2) ← c1.readU8
    let scale := Scale.ofBits2 (sib.extractLsb' 6 2)
    let idxBits := sib.extractLsb' 3 3
    let baseBits := sib.extractLsb' 0 3
    let index : Option (Reg64 × Scale) :=
      if idxBits == 4#3 && !p.rexX then Option.none
      else some (Reg64.ofRexBit p.rexX idxBits, scale)
    if modBits == 0#2 && baseBits == 5#3 then
      let (disp, c3) ← c2.readS32As64
      let addr : MemAddr :=
        { seg := p.seg, base := Option.none, index, disp, ripRel := false, addr32 := p.has67 }
      pure ({ modBits, regBits, rmBits, mem := some addr }, c3)
    else
      let base := some (Reg64.ofRexBit p.rexB baseBits)
      let (disp, c3) ←
        if modBits == 0#2 then pure (0#64, c2)
        else if modBits == 1#2 then
          let (d8, c3') ← c2.readS8As64
          pure (scaleDisp8 d8, c3')
        else c2.readS32As64
      let addr : MemAddr :=
        { seg := p.seg, base, index, disp, ripRel := false, addr32 := p.has67 }
      pure ({ modBits, regBits, rmBits, mem := some addr }, c3)
  else if modBits == 0#2 && rmBits == 5#3 then
    let (disp, c2) ← c1.readS32As64
    let addr : MemAddr :=
      { seg := p.seg, base := Option.none, index := Option.none, disp,
        ripRel := true, addr32 := p.has67 }
    pure ({ modBits, regBits, rmBits, mem := some addr }, c2)
  else
    let base := some (Reg64.ofRexBit p.rexB rmBits)
    let (disp, c2) ←
      if modBits == 0#2 then pure (0#64, c1)
      else if modBits == 1#2 then
        let (d8, c2') ← c1.readS8As64
        pure (scaleDisp8 d8, c2')
      else c1.readS32As64
    let addr : MemAddr :=
      { seg := p.seg, base, index := Option.none, disp, ripRel := false, addr32 := p.has67 }
    pure ({ modBits, regBits, rmBits, mem := some addr }, c2)

/-! ## Shared EVEX Validation & Operand Combinators -/

/-- Validate EVEX `{k1}{z}` writemask legality (`z = 1` with `k0` is `#UD`). -/
@[inline] def evexMaskValid (e : EvexPrefix) : Bool :=
  !(e.z && e.aaa == 0#3)

/-- Validate EVEX unmasked encoding (`aaa = 0` and `z = 0`). -/
@[inline] def evexNoMaskValid (e : EvexPrefix) : Bool :=
  e.aaa == 0#3 && !e.z

/-- Validate `EVEX.b` against tuple type and ModR/M (`b = 1` only on memory operands of `Full` ops). -/
@[inline] def evexBcstValid (e : EvexPrefix) (t : EvexTuple) (m : DecodedModRM) : Bool :=
  if e.bcst then t.allowsBroadcast && !m.isReg else true

/-- Decode ModR/M for an EVEX instruction with tuple `t`, enforcing `EVEX.b` legality. -/
def decodeEvexRm (pfx : Prefixes) (e : EvexPrefix) (t : EvexTuple) (c : Cursor) :
    Option (DecodedModRM × Cursor) := do
  if e.bcst && !t.allowsBroadcast then none
  let epfx := e.toModRmPrefixes pfx
  let (m, c1) ← decodeEvexModRM epfx (t.disp8Scale e.width e.bcst) c
  if !evexBcstValid e t m then none
  pure (m, c1)

/-- Decode a 2-source EVEX binary op (`ModRM:reg`, `EVEX.V'vvvv`, `ModRM:r/m`) with `{k1}{z}`. -/
def decodeEvexBin (pfx : Prefixes) (e : EvexPrefix) (t : EvexTuple) (op : EvexBinOp) (c : Cursor) :
    Option (Instr × Nat) := do
  if !evexMaskValid e then none
  let (m, c1) ← decodeEvexRm pfx e t c
  pure (.evexBin op e.width (e.regZmm m) e.vvvvZmm (e.rmZmm m) e.toEvexMask, c1.pos)

/-- Decode an unmasked 2-source EVEX binary op (`EVEX.aaa = 0`, `EVEX.z = 0`). -/
def decodeEvexBinNoMask (pfx : Prefixes) (e : EvexPrefix) (t : EvexTuple) (op : EvexBinOp)
    (c : Cursor) : Option (Instr × Nat) := do
  if !evexNoMaskValid e then none
  let (m, c1) ← decodeEvexRm pfx e t c
  pure (.evexBin op e.width (e.regZmm m) e.vvvvZmm (e.rmZmm m) e.toEvexMask, c1.pos)

/-- Decode a 2-source EVEX binary+imm8 op with `{k1}{z}`. -/
def decodeEvexBinImm (pfx : Prefixes) (e : EvexPrefix) (t : EvexTuple) (op : EvexBinImmOp)
    (c : Cursor) : Option (Instr × Nat) := do
  if !evexMaskValid e then none
  let (m, c1) ← decodeEvexRm pfx e t c
  let (imm, c2) ← c1.readU8
  pure (.evexBinImm op e.width (e.regZmm m) e.vvvvZmm (e.rmZmm m) imm e.toEvexMask, c2.pos)

/-- Decode a 3-source EVEX ternary op (`dst = ModRM:reg`, `src1 = V'vvvv`, `src2 = r/m`), optionally
    reading a trailing `imm8`. -/
def decodeEvexTernary (pfx : Prefixes) (e : EvexPrefix) (t : EvexTuple) (op : EvexTernaryOp)
    (hasImm : Bool) (c : Cursor) : Option (Instr × Nat) := do
  if !evexMaskValid e then none
  let (m, c1) ← decodeEvexRm pfx e t c
  let (imm, c2) ← if hasImm then c1.readU8 else pure (0#8, c1)
  pure (.evexTernary op e.width (e.regZmm m) e.vvvvZmm (e.rmZmm m) imm e.toEvexMask, c2.pos)

/-- Decode a 1-source EVEX unary op (`dst = ModRM:reg`, `src = r/m`, `V'vvvv = 0`), optionally
    reading a trailing `imm8`. -/
def decodeEvexUnary (pfx : Prefixes) (e : EvexPrefix) (t : EvexTuple) (op : EvexUnaryOp)
    (hasImm : Bool) (c : Cursor) : Option (Instr × Nat) := do
  if !evexMaskValid e || !e.vvvvIsZero then none
  let (m, c1) ← decodeEvexRm pfx e t c
  let (imm, c2) ← if hasImm then c1.readU8 else pure (0#8, c1)
  pure (.evexUnary op e.width (e.regZmm m) (e.rmZmm m) imm e.toEvexMask, c2.pos)

/-- Decode an EVEX compare/test-to-mask op (`k1{k2}, src1 = V'vvvv, src2 = r/m`; `EVEX.z = 0`,
    `EVEX.R = 1` / `EVEX.R' = 1` on wire, i.e. `e.r = false ∧ e.r' = false` per SDM Table 2-41). -/
def decodeEvexCmp (pfx : Prefixes) (e : EvexPrefix) (t : EvexTuple)
    (mkKind : BitVec 8 → EvexCmpKind) (hasImm : Bool) (c : Cursor) : Option (Instr × Nat) := do
  if e.z || e.r || e.r' then none
  let (m, c1) ← decodeEvexRm pfx e t c
  let (imm, c2) ← if hasImm then c1.readU8 else pure (0#8, c1)
  let dst := KMaskReg.ofBits3 m.regBits
  pure (.evexCmpMask (mkKind imm) e.width dst e.vvvvZmm (e.rmZmm m) e.toEvexMask, c2.pos)

/-- Decode EVEX `VMOVDQU{8,16,32,64}` / `VMOVDQA{32,64}` load (`6F`) or store/reg-reg (`7F`). -/
def decodeEvexMove (pfx : Prefixes) (e : EvexPrefix) (kind : EvexMoveKind) (isStoreOp : Bool)
    (c : Cursor) : Option (Instr × Nat) := do
  if !e.vvvvIsZero || !evexMaskValid e then none
  let (m, c1) ← decodeEvexRm pfx e .fullMem c
  if isStoreOp then
    -- Opcode 7F: `ModRM:r/m (w), ModRM:reg (r)`. Zeroing-masking is #UD on memory store.
    if !m.isReg && e.z then none
    else pure (.evexMove kind e.width (e.rmZmm m) (.reg (e.regZmm m)) e.toEvexMask, c1.pos)
  else
    pure (.evexMove kind e.width (.reg (e.regZmm m)) (e.rmZmm m) e.toEvexMask, c1.pos)

/-- Decode EVEX immediate shift/rotate (`0F 71/72/73 /reg ib`), where `dst = EVEX.V'vvvv`,
    `src = ModRM:r/m`, and `ModRM.reg` selects the sub-operation. -/
def decodeEvexShiftImm (pfx : Prefixes) (e : EvexPrefix) (opByte : Nat) (c : Cursor) :
    Option (Instr × Nat) := do
  let (modrm, _) ← c.readU8
  let regExt := (modrm.extractLsb' 3 3).toNat
  match opByte, regExt with
  -- 0F 71 (/2 VPSRLW, /4 VPSRAW, /6 VPSLLW): WIG, Full Mem, {k1}{z}
  | 0x71, 2 | 0x71, 4 | 0x71, 6 =>
    if !evexMaskValid e then none
    else
      let (m, c1) ← decodeEvexRm pfx e .fullMem c
      let (imm, c2) ← c1.readU8
      let sop : SseShiftOp :=
        if regExt == 2 then .psrl .w16 else if regExt == 4 then .psra .w16 else .psll .w16
      pure (.evexUnary (.vshiftImm sop) e.width e.vvvvZmm (e.rmZmm m) imm e.toEvexMask, c2.pos)
  -- 0F 72: /0 VPRORD/Q, /1 VPROLD/Q, /2 VPSRLD (W0), /4 VPSRAD/Q, /6 VPSLLD (W0)
  | 0x72, 0 | 0x72, 1 | 0x72, 2 | 0x72, 4 | 0x72, 6 =>
    if !evexMaskValid e then none
    else if (regExt == 2 || regExt == 6) && e.w then none
    else
      let elemBytes := if e.w then 8 else 4
      let (m, c1) ← decodeEvexRm pfx e (.full elemBytes) c
      let (imm, c2) ← c1.readU8
      let uop : EvexUnaryOp :=
        match regExt with
        | 0 => .vrotImm false e.w
        | 1 => .vrotImm true e.w
        | 2 => .vshiftImm (.psrl .d32)
        | 4 => .vshiftImm (.psra (if e.w then .q64 else .d32))
        | _ => .vshiftImm (.psll .d32)
      pure (.evexUnary uop e.width e.vvvvZmm (e.rmZmm m) imm e.toEvexMask, c2.pos)
  -- 0F 73: /2 VPSRLQ (W1, Full), /6 VPSLLQ (W1, Full), /3 VPSRLDQ (WIG, no mask), /7 VPSLLDQ (WIG, no mask)
  | 0x73, 2 | 0x73, 6 =>
    if !e.w || !evexMaskValid e then none
    else
      let (m, c1) ← decodeEvexRm pfx e (.full 8) c
      let (imm, c2) ← c1.readU8
      let sop : SseShiftOp := if regExt == 2 then .psrl .q64 else .psll .q64
      pure (.evexUnary (.vshiftImm sop) e.width e.vvvvZmm (e.rmZmm m) imm e.toEvexMask, c2.pos)
  | 0x73, 3 | 0x73, 7 =>
    if !evexNoMaskValid e then none
    else
      let (m, c1) ← decodeEvexRm pfx e .fullMem c
      let (imm, c2) ← c1.readU8
      let sop : SseShiftOp := if regExt == 3 then .psrldq else .pslldq
      pure (.evexUnary (.vshiftImm sop) e.width e.vvvvZmm (e.rmZmm m) imm e.toEvexMask, c2.pos)
  | _, _ => none

/-! ## EVEX Opcode Map `0F` (`mm = 1`) Dispatch -/

/-- Decode EVEX opcode map `0F` (`EVEX.mm = 01b`) instructions. -/
def decodeEvex0F (pfx : Prefixes) (e : EvexPrefix) (op : BitVec 8) (c : Cursor) :
    Option (Instr × Nat) :=
  match e.pp.toNat, op.toNat with
  -- pp = 1 (66)
  | 1, 0x60 => decodeEvexBin pfx e .fullMem (.vpunpckl .b8) c
  | 1, 0x61 => decodeEvexBin pfx e .fullMem (.vpunpckl .w16) c
  | 1, 0x62 => if !e.w then decodeEvexBin pfx e (.full 4) (.vpunpckl .d32) c else none
  | 1, 0x63 => decodeEvexBin pfx e .fullMem .vpacksswb c
  | 1, 0x64 => decodeEvexCmp pfx e .fullMem (fun _ => .vpcmpgt .b8) false c
  | 1, 0x65 => decodeEvexCmp pfx e .fullMem (fun _ => .vpcmpgt .w16) false c
  | 1, 0x66 => if !e.w then decodeEvexCmp pfx e (.full 4) (fun _ => .vpcmpgt .d32) false c else none
  | 1, 0x67 => decodeEvexBin pfx e .fullMem .vpackuswb c
  | 1, 0x68 => decodeEvexBin pfx e .fullMem (.vpunpckh .b8) c
  | 1, 0x69 => decodeEvexBin pfx e .fullMem (.vpunpckh .w16) c
  | 1, 0x6A => if !e.w then decodeEvexBin pfx e (.full 4) (.vpunpckh .d32) c else none
  | 1, 0x6B => if !e.w then decodeEvexBin pfx e (.full 4) .vpackssdw c else none
  | 1, 0x6C => if e.w then decodeEvexBin pfx e (.full 8) (.vpunpckl .q64) c else none
  | 1, 0x6D => if e.w then decodeEvexBin pfx e (.full 8) (.vpunpckh .q64) c else none
  -- EVEX.128.66.0F.W{0/1} 6E /r: VMOVD / VMOVQ xmm1, r/m32/64 (AVX512F, no VL, no mask, Tuple1 Scalar)
  | 1, 0x6E =>
    if e.ll != 0#2 || !e.vvvvIsZero || !evexNoMaskValid e then none
    else do
      let (m, c1) ← decodeEvexRm pfx e (.tuple1Scalar (if e.w then 8 else 4)) c
      pure (.evexMovGpr true e.w (e.regZmm m) (e.rmGpr m), c1.pos)
  -- EVEX.VL.66.0F.W{0/1} 6F /r: VMOVDQA32 / VMOVDQA64 load/reg-reg
  | 1, 0x6F => decodeEvexMove pfx e (.vmovdqa (if e.w then .q64 else .d32)) false c
  -- EVEX.VL.66.0F.W0 70 /r ib: VPSHUFD
  | 1, 0x70 => if !e.w then decodeEvexUnary pfx e (.full 4) (.vpshuf .pshufd) true c else none
  -- EVEX immediate shifts & rotates (71/72/73)
  | 1, 0x71 | 1, 0x72 | 1, 0x73 => decodeEvexShiftImm pfx e op.toNat c
  | 1, 0x74 => decodeEvexCmp pfx e .fullMem (fun _ => .vpcmpeq .b8) false c
  | 1, 0x75 => decodeEvexCmp pfx e .fullMem (fun _ => .vpcmpeq .w16) false c
  | 1, 0x76 => if !e.w then decodeEvexCmp pfx e (.full 4) (fun _ => .vpcmpeq .d32) false c else none
  -- EVEX.128.66.0F.W{0/1} 7E /r: VMOVD / VMOVQ r/m32/64, xmm1 (AVX512F, no VL, no mask, Tuple1 Scalar)
  | 1, 0x7E =>
    if e.ll != 0#2 || !e.vvvvIsZero || !evexNoMaskValid e then none
    else do
      let (m, c1) ← decodeEvexRm pfx e (.tuple1Scalar (if e.w then 8 else 4)) c
      pure (.evexMovGpr false e.w (e.regZmm m) (e.rmGpr m), c1.pos)
  -- EVEX.VL.66.0F.W{0/1} 7F /r: VMOVDQA32 / VMOVDQA64 store/reg-reg
  | 1, 0x7F => decodeEvexMove pfx e (.vmovdqa (if e.w then .q64 else .d32)) true c
  -- Register-count shifts (Mem128)
  | 1, 0xD1 => decodeEvexBin pfx e .mem128 (.vshiftReg (.psrl .w16)) c
  | 1, 0xD2 => if !e.w then decodeEvexBin pfx e .mem128 (.vshiftReg (.psrl .d32)) c else none
  | 1, 0xD3 => if e.w then decodeEvexBin pfx e .mem128 (.vshiftReg (.psrl .q64)) c else none
  | 1, 0xD4 => if e.w then decodeEvexBin pfx e (.full 8) (.vpadd .q64) c else none
  | 1, 0xD5 => decodeEvexBin pfx e .fullMem .vpmullw c
  -- EVEX.128.66.0F.W1 D6 /r: VMOVQ xmm2/m64, xmm1 (AVX512F, no VL, no mask, Tuple1 Scalar 8)
  | 1, 0xD6 =>
    if e.ll != 0#2 || !e.w || !e.vvvvIsZero || !evexNoMaskValid e then none
    else do
      let (m, c1) ← decodeEvexRm pfx e (.tuple1Scalar 8) c
      pure (.evexMovq (e.rmZmm m) (.reg (e.regZmm m)), c1.pos)
  | 1, 0xD8 => decodeEvexBin pfx e .fullMem (.vpsubus .b8) c
  | 1, 0xD9 => decodeEvexBin pfx e .fullMem (.vpsubus .w16) c
  | 1, 0xDA => decodeEvexBin pfx e .fullMem (.vpminu .b8) c
  | 1, 0xDB => decodeEvexBin pfx e (.full (if e.w then 8 else 4)) (.vpand e.w) c
  | 1, 0xDC => decodeEvexBin pfx e .fullMem (.vpaddus .b8) c
  | 1, 0xDD => decodeEvexBin pfx e .fullMem (.vpaddus .w16) c
  | 1, 0xDE => decodeEvexBin pfx e .fullMem (.vpmaxu .b8) c
  | 1, 0xDF => decodeEvexBin pfx e (.full (if e.w then 8 else 4)) (.vpandn e.w) c
  | 1, 0xE0 => decodeEvexBin pfx e .fullMem (.vpavg .b8) c
  | 1, 0xE1 => decodeEvexBin pfx e .mem128 (.vshiftReg (.psra .w16)) c
  | 1, 0xE2 => decodeEvexBin pfx e .mem128 (.vshiftReg (.psra (if e.w then .q64 else .d32))) c
  | 1, 0xE3 => decodeEvexBin pfx e .fullMem (.vpavg .w16) c
  | 1, 0xE4 => decodeEvexBin pfx e .fullMem .vpmulhuw c
  | 1, 0xE5 => decodeEvexBin pfx e .fullMem .vpmulhw c
  | 1, 0xE8 => decodeEvexBin pfx e .fullMem (.vpsubs .b8) c
  | 1, 0xE9 => decodeEvexBin pfx e .fullMem (.vpsubs .w16) c
  | 1, 0xEA => decodeEvexBin pfx e .fullMem (.vpmins .w16) c
  | 1, 0xEB => decodeEvexBin pfx e (.full (if e.w then 8 else 4)) (.vpor e.w) c
  | 1, 0xEC => decodeEvexBin pfx e .fullMem (.vpadds .b8) c
  | 1, 0xED => decodeEvexBin pfx e .fullMem (.vpadds .w16) c
  | 1, 0xEE => decodeEvexBin pfx e .fullMem (.vpmaxs .w16) c
  | 1, 0xEF => decodeEvexBin pfx e (.full (if e.w then 8 else 4)) (.vpxor e.w) c
  | 1, 0xF1 => decodeEvexBin pfx e .mem128 (.vshiftReg (.psll .w16)) c
  | 1, 0xF2 => if !e.w then decodeEvexBin pfx e .mem128 (.vshiftReg (.psll .d32)) c else none
  | 1, 0xF3 => if e.w then decodeEvexBin pfx e .mem128 (.vshiftReg (.psll .q64)) c else none
  | 1, 0xF4 => if e.w then decodeEvexBin pfx e (.full 8) .vpmuludq c else none
  | 1, 0xF5 => decodeEvexBin pfx e .fullMem .vpmaddwd c
  | 1, 0xF6 => decodeEvexBinNoMask pfx e .fullMem .vpsadbw c
  | 1, 0xF8 => decodeEvexBin pfx e .fullMem (.vpsub .b8) c
  | 1, 0xF9 => decodeEvexBin pfx e .fullMem (.vpsub .w16) c
  | 1, 0xFA => if !e.w then decodeEvexBin pfx e (.full 4) (.vpsub .d32) c else none
  | 1, 0xFB => if e.w then decodeEvexBin pfx e (.full 8) (.vpsub .q64) c else none
  | 1, 0xFC => decodeEvexBin pfx e .fullMem (.vpadd .b8) c
  | 1, 0xFD => decodeEvexBin pfx e .fullMem (.vpadd .w16) c
  | 1, 0xFE => if !e.w then decodeEvexBin pfx e (.full 4) (.vpadd .d32) c else none
  -- pp = 2 (F3)
  | 2, 0x6F => decodeEvexMove pfx e (.vmovdqu (if e.w then .q64 else .d32)) false c
  | 2, 0x70 => decodeEvexUnary pfx e .fullMem (.vpshuf .pshufhw) true c
  -- EVEX.128.F3.0F.W1 7E /r: VMOVQ xmm1, xmm2/m64 (AVX512F, no VL, no mask, Tuple1 Scalar 8)
  | 2, 0x7E =>
    if e.ll != 0#2 || !e.w || !e.vvvvIsZero || !evexNoMaskValid e then none
    else do
      let (m, c1) ← decodeEvexRm pfx e (.tuple1Scalar 8) c
      pure (.evexMovq (.reg (e.regZmm m)) (e.rmZmm m), c1.pos)
  | 2, 0x7F => decodeEvexMove pfx e (.vmovdqu (if e.w then .q64 else .d32)) true c
  -- pp = 3 (F2)
  | 3, 0x6F => decodeEvexMove pfx e (.vmovdqu (if e.w then .w16 else .b8)) false c
  | 3, 0x70 => decodeEvexUnary pfx e .fullMem (.vpshuf .pshuflw) true c
  | 3, 0x7F => decodeEvexMove pfx e (.vmovdqu (if e.w then .w16 else .b8)) true c
  | _, _ => none

end X86
