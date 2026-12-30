/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.Syntax

/-!
# x86-64 Byte Cursor, Prefix Parser, and ModR/M + SIB Decoder

Provides the bounded 15-byte instruction cursor (`Cursor`), legacy and `REX` prefix parsing
(`Prefixes`, `parsePrefixes`), and x86-64 ModR/M + SIB + displacement decoding
(`DecodedModRM`, `decodeModRM`).
-/

@[expose] public section

namespace X86

/-- Architectural maximum byte length of an x86-64 instruction (`15` bytes). -/
def maxInstrLen : Nat := 15

/-- Streaming cursor over an instruction byte buffer, tracking remaining bytes and consumed count. -/
structure Cursor where
  rem : List (BitVec 8)
  pos : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Cursor

/-- Create a cursor at offset `0` of `bytes`. -/
@[inline] def init (bytes : List (BitVec 8)) : Cursor :=
  { rem := bytes, pos := 0 }

/-- Read 1 byte if available and total consumed length does not exceed `15`. -/
def readU8 (c : Cursor) : Option (BitVec 8 × Cursor) :=
  if c.pos + 1 ≤ maxInstrLen then
    match c.rem with
    | b0 :: rest => some (b0, { rem := rest, pos := c.pos + 1 })
    | []         => none
  else
    none

/-- Read a 16-bit little-endian unsigned value if available within the 15-byte limit. -/
def readU16 (c : Cursor) : Option (BitVec 16 × Cursor) :=
  if c.pos + 2 ≤ maxInstrLen then
    match c.rem with
    | b0 :: b1 :: rest =>
      some (b1 ++ b0, { rem := rest, pos := c.pos + 2 })
    | _ => none
  else
    none

/-- Read a 32-bit little-endian unsigned value if available within the 15-byte limit. -/
def readU32 (c : Cursor) : Option (BitVec 32 × Cursor) :=
  if c.pos + 4 ≤ maxInstrLen then
    match c.rem with
    | b0 :: b1 :: b2 :: b3 :: rest =>
      some (b3 ++ b2 ++ b1 ++ b0, { rem := rest, pos := c.pos + 4 })
    | _ => none
  else
    none

/-- Read a 64-bit little-endian unsigned value if available within the 15-byte limit. -/
def readU64 (c : Cursor) : Option (BitVec 64 × Cursor) :=
  if c.pos + 8 ≤ maxInstrLen then
    match c.rem with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      let lo : BitVec 32 := b3 ++ b2 ++ b1 ++ b0
      let hi : BitVec 32 := b7 ++ b6 ++ b5 ++ b4
      some (hi ++ lo, { rem := rest, pos := c.pos + 8 })
    | _ => none
  else
    none

/-- Read an 8-bit signed value and sign-extend to 64 bits. -/
def readS8As64 (c : Cursor) : Option (BitVec 64 × Cursor) :=
  match c.readU8 with
  | some (b, c') => some (b.signExtend 64, c')
  | none         => none

/-- Read a 16-bit little-endian signed value and sign-extend to 64 bits. -/
def readS16As64 (c : Cursor) : Option (BitVec 64 × Cursor) :=
  match c.readU16 with
  | some (w, c') => some (w.signExtend 64, c')
  | none         => none

/-- Read a 32-bit little-endian signed value and sign-extend to 64 bits. -/
def readS32As64 (c : Cursor) : Option (BitVec 64 × Cursor) :=
  match c.readU32 with
  | some (d, c') => some (d.signExtend 64, c')
  | none         => none

/-- Read an immediate operand for a general-purpose instruction of size `sz`:
    1 byte for `.B8`, 2 bytes for `.W16`, and sign-extended 4 bytes (`imm32`) for `.D32`/`.Q64`. -/
def readGpImm (sz : OpSize) (c : Cursor) : Option (BitVec 64 × Cursor) :=
  match sz with
  | .B8  =>
    match c.readU8 with
    | some (b, c') => some (b.zeroExtend 64, c')
    | none         => none
  | .W16 =>
    match c.readU16 with
    | some (w, c') => some (w.zeroExtend 64, c')
    | none         => none
  | .D32 | .Q64 => c.readS32As64

end Cursor

/-- Effective mandatory SSE prefix group (where `F3`/`F2` take precedence over `66`). -/
inductive SsePfx where
  | none
  | p66
  | pF3
  | pF2
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Decoded legacy and `REX` prefixes preceding an x86-64 opcode. -/
structure Prefixes where
  hasLock      : Bool := false
  has66        : Bool := false
  has67        : Bool := false
  repPrefix    : RepPrefix := .none
  ambiguousRep : Bool := false
  seg          : SegReg := .none
  ambiguousSeg : Bool := false
  rex          : Option (BitVec 8) := Option.none
  sawRex       : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace Prefixes

/-- Whether an active `REX` prefix immediately precedes the opcode. -/
@[inline] def hasRex (p : Prefixes) : Bool := p.rex.isSome

/-- `REX.W` (64-bit operand size override, bit 3). -/
@[inline] def rexW (p : Prefixes) : Bool :=
  match p.rex with | some b => (b &&& 0x08#8) != 0#8 | none => false

/-- `REX.R` (extension of `ModRM.reg`, bit 2). -/
@[inline] def rexR (p : Prefixes) : Bool :=
  match p.rex with | some b => (b &&& 0x04#8) != 0#8 | none => false

/-- `REX.X` (extension of `SIB.index`, bit 1). -/
@[inline] def rexX (p : Prefixes) : Bool :=
  match p.rex with | some b => (b &&& 0x02#8) != 0#8 | none => false

/-- `REX.B` (extension of `ModRM.rm`, `SIB.base`, or opcode reg, bit 0). -/
@[inline] def rexB (p : Prefixes) : Bool :=
  match p.rex with | some b => (b &&& 0x01#8) != 0#8 | none => false

/-- Standard 64-bit-mode general-purpose operand size (`REX.W` -> 64, `66` -> 16, default 32). -/
@[inline] def gpOpSize (p : Prefixes) : OpSize :=
  if p.rexW then .Q64 else if p.has66 then .W16 else .D32

/-- 64-bit-mode default-64 operand size (`PUSH`/`POP`: `66` without `REX.W` -> 16, else 64). -/
@[inline] def stackOpSize (p : Prefixes) : OpSize :=
  if p.has66 && !p.rexW then .W16 else .Q64

/-- Effective mandatory prefix for SSE/SSE2 instructions (`F3`/`F2` override `66`). -/
@[inline] def ssePfx (p : Prefixes) : SsePfx :=
  match p.repPrefix with
  | .rep   => .pF3
  | .repne => .pF2
  | .none  => if p.has66 then .p66 else .none

/-- Whether the parsed legacy prefixes may legally precede a VEX prefix (`0xC4`/`0xC5`).
    Per Intel SDM Vol. 2A §2.3.2–§2.3.4, any preceding `LOCK`, `66`, `F2`, `F3`, or `REX` prefix
    causes `#UD` on VEX-encoded instructions. -/
@[inline] def allowsVex (p : Prefixes) : Bool :=
  !p.hasLock && !p.has66 && p.repPrefix == .none && !p.sawRex &&
    !p.ambiguousRep && !p.ambiguousSeg

end Prefixes

/-- Consume legacy prefixes and `REX` (`0x40..0x4F`) bytes up to `maxInstrLen`.
    A legacy prefix occurring after a `REX` byte invalidates the earlier `REX`, and only
    the last `REX` byte immediately preceding the opcode takes effect. -/
def parsePrefixesAux : Nat → Prefixes → Cursor → Prefixes × Cursor
  | 0, pfx, c => (pfx, c)
  | fuel + 1, pfx, c =>
    if c.pos ≥ maxInstrLen then (pfx, c)
    else
      match c.rem with
      | [] => (pfx, c)
      | b :: rest =>
        let c' : Cursor := { rem := rest, pos := c.pos + 1 }
        if b == 0xF0#8 then
          parsePrefixesAux fuel { pfx with hasLock := true, rex := Option.none } c'
        else if b == 0xF2#8 then
          -- Combining both Group-1 repeat prefixes F2 and F3 on the same instruction is
          -- reserved/undefined in Intel SDM Vol. 2A §2.1.1 and AMD APM Vol. 3 §1.2.1.
          parsePrefixesAux fuel
            { pfx with
                repPrefix := .repne,
                ambiguousRep := pfx.ambiguousRep || (pfx.repPrefix == .rep),
                rex := Option.none } c'
        else if b == 0xF3#8 then
          parsePrefixesAux fuel
            { pfx with
                repPrefix := .rep,
                ambiguousRep := pfx.ambiguousRep || (pfx.repPrefix == .repne),
                rex := Option.none } c'
        else if b == 0x66#8 then
          parsePrefixesAux fuel { pfx with has66 := true, rex := Option.none } c'
        else if b == 0x67#8 then
          parsePrefixesAux fuel { pfx with has67 := true, rex := Option.none } c'
        else if b == 0x64#8 then
          parsePrefixesAux fuel { pfx with seg := .fs, rex := Option.none } c'
        else if b == 0x65#8 then
          parsePrefixesAux fuel { pfx with seg := .gs, rex := Option.none } c'
        else if b == 0x2E#8 || b == 0x3E#8 || b == 0x26#8 || b == 0x36#8 then
          -- Intel cancels an earlier FS/GS (64/65) override when a legacy null segment prefix
          -- CS/DS/ES/SS (2E/3E/26/36) follows, whereas AMD ignores legacy 2E/3E/26/36 in 64-bit
          -- mode and keeps FS/GS. Mark `ambiguousSeg` so `decode` fails closed on this
          -- Intel-vs-AMD silicon divergence (single 2E/3E/26/36 and 64/65 after 2E/3E/26/36
          -- remain accepted since Intel and AMD agree on them).
          parsePrefixesAux fuel
            { pfx with ambiguousSeg := pfx.ambiguousSeg || (pfx.seg != .none), rex := Option.none } c'
        else if (b &&& 0xF0#8) == 0x40#8 then
          parsePrefixesAux fuel { pfx with rex := some b, sawRex := true } c'
        else
          (pfx, c)

/-- Parse all leading legacy and `REX` prefixes from cursor `c`. -/
def parsePrefixes (c : Cursor) : Prefixes × Cursor :=
  parsePrefixesAux maxInstrLen {} c

/-- Decoded `ModR/M` byte together with optional SIB + displacement memory address. -/
structure DecodedModRM where
  modBits : BitVec 2
  regBits : BitVec 3
  rmBits  : BitVec 3
  mem     : Option MemAddr
  deriving DecidableEq, Repr, Inhabited

namespace DecodedModRM

/-- Whether the `r/m` operand is a register (`mod == 0b11`). -/
@[inline] def isReg (m : DecodedModRM) : Bool := m.mem.isNone

/-- Decode the `ModRM.reg` field as a 64-bit register (`REX.R` + `regBits`). -/
@[inline] def reg64 (m : DecodedModRM) (p : Prefixes) : Reg64 :=
  Reg64.ofRexBit p.rexR m.regBits

/-- Decode the `ModRM.reg` field as an 8-bit register (`hasRex`, `REX.R`, `regBits`). -/
@[inline] def reg8 (m : DecodedModRM) (p : Prefixes) : Reg8 :=
  Reg8.ofBits p.hasRex p.rexR m.regBits

/-- Decode the `ModRM.reg` field as an XMM register (`REX.R` + `regBits`). -/
@[inline] def xmmReg (m : DecodedModRM) (p : Prefixes) : XmmReg :=
  XmmReg.ofRexBit p.rexR m.regBits

/-- Decode the `ModRM.rm` operand as a general-purpose register or memory operand. -/
@[inline] def rmOp (m : DecodedModRM) (p : Prefixes) (isByte : Bool) : RmOperand :=
  match m.mem with
  | some addr => .mem addr
  | none =>
    if isByte then .reg8 (Reg8.ofBits p.hasRex p.rexB m.rmBits)
    else .reg (Reg64.ofRexBit p.rexB m.rmBits)

/-- Decode the `ModRM.rm` operand as an XMM register or memory operand. -/
@[inline] def xmmRm (m : DecodedModRM) (p : Prefixes) : XmmRm :=
  match m.mem with
  | some addr => .mem addr
  | none      => .xmm (XmmReg.ofRexBit p.rexB m.rmBits)

end DecodedModRM

/-- Decode a `ModR/M` byte and any trailing `SIB` and `disp8`/`disp32` bytes. -/
def decodeModRM (p : Prefixes) (c : Cursor) : Option (DecodedModRM × Cursor) := do
  let (modrm, c1) ← c.readU8
  let modBits : BitVec 2 := modrm.extractLsb' 6 2
  let regBits : BitVec 3 := modrm.extractLsb' 3 3
  let rmBits  : BitVec 3 := modrm.extractLsb' 0 3
  if modBits == 3#2 then
    pure ({ modBits, regBits, rmBits, mem := Option.none }, c1)
  else if rmBits == 4#3 then
    -- SIB byte follows (regardless of REX.B)
    let (sib, c2) ← c1.readU8
    let scale := Scale.ofBits2 (sib.extractLsb' 6 2)
    let idxBits := sib.extractLsb' 3 3
    let baseBits := sib.extractLsb' 0 3
    let index : Option (Reg64 × Scale) :=
      if idxBits == 4#3 && !p.rexX then Option.none
      else some (Reg64.ofRexBit p.rexX idxBits, scale)
    if modBits == 0#2 && baseBits == 5#3 then
      -- No base register (regardless of REX.B), followed by disp32
      let (disp, c3) ← c2.readS32As64
      let addr : MemAddr :=
        { seg := p.seg, base := Option.none, index, disp, ripRel := false, addr32 := p.has67 }
      pure ({ modBits, regBits, rmBits, mem := some addr }, c3)
    else
      let base := some (Reg64.ofRexBit p.rexB baseBits)
      let (disp, c3) ←
        if modBits == 0#2 then pure (0#64, c2)
        else if modBits == 1#2 then c2.readS8As64
        else c2.readS32As64
      let addr : MemAddr :=
        { seg := p.seg, base, index, disp, ripRel := false, addr32 := p.has67 }
      pure ({ modBits, regBits, rmBits, mem := some addr }, c3)
  else if modBits == 0#2 && rmBits == 5#3 then
    -- RIP-relative addressing (regardless of REX.B)
    let (disp, c2) ← c1.readS32As64
    let addr : MemAddr :=
      { seg := p.seg, base := Option.none, index := Option.none, disp,
        ripRel := true, addr32 := p.has67 }
    pure ({ modBits, regBits, rmBits, mem := some addr }, c2)
  else
    let base := some (Reg64.ofRexBit p.rexB rmBits)
    let (disp, c2) ←
      if modBits == 0#2 then pure (0#64, c1)
      else if modBits == 1#2 then c1.readS8As64
      else c1.readS32As64
    let addr : MemAddr :=
      { seg := p.seg, base, index := Option.none, disp, ripRel := false, addr32 := p.has67 }
    pure ({ modBits, regBits, rmBits, mem := some addr }, c2)

/-! ## VEX (`0xC4` / `0xC5`) Prefix Decoding -/

/-- Decoded `VEX` (`0xC4` / `0xC5`) prefix fields with `R`/`X`/`B`/`vvvv` already uninverted
    from their 1's-complement wire encoding. -/
structure VexPrefix where
  r     : Bool
  x     : Bool
  b     : Bool
  mmmmm : BitVec 5
  w     : Bool
  vvvv  : BitVec 4
  l     : Bool
  pp    : BitVec 2
  deriving DecidableEq, Repr, Inhabited

namespace VexPrefix

/-- General-purpose register specifier encoded in `VEX.vvvv` (`0..15`). -/
@[inline] def vvvvReg (v : VexPrefix) : Reg64 :=
  Reg64.ofBits4 v.vvvv

/-- XMM/YMM vector register specifier encoded in `VEX.vvvv` (`0..15`). -/
@[inline] def vvvvXmm (v : VexPrefix) : XmmReg :=
  XmmReg.ofBits4 v.vvvv

/-- Vector width encoded in `VEX.L` (`0` = 128-bit, `1` = 256-bit). -/
@[inline] def width (v : VexPrefix) : VexWidth :=
  if v.l then .w256 else .w128

/-- Construct a `Prefixes` view carrying leading `seg`/`has67` together with `VEX.{W,R,X,B}`
    for ModR/M + SIB decoding. -/
@[inline] def toModRmPrefixes (pfx : Prefixes) (v : VexPrefix) : Prefixes :=
  let rexByte : BitVec 8 :=
    0x40#8 |||
    (if v.w then 0x08#8 else 0#8) |||
    (if v.r then 0x04#8 else 0#8) |||
    (if v.x then 0x02#8 else 0#8) |||
    (if v.b then 0x01#8 else 0#8)
  { seg := pfx.seg, has67 := pfx.has67, rex := some rexByte }

end VexPrefix

/-- Parse the two payload bytes following a `0xC4` 3-byte VEX lead byte. -/
def decodeVex3 (c : Cursor) : Option (VexPrefix × Cursor) := do
  let (b1, c1) ← c.readU8
  let (b2, c2) ← c1.readU8
  let vex : VexPrefix :=
    { r     := !b1.getLsbD 7
      x     := !b1.getLsbD 6
      b     := !b1.getLsbD 5
      mmmmm := b1.extractLsb' 0 5
      w     := b2.getLsbD 7
      vvvv  := ~~~(b2.extractLsb' 3 4)
      l     := b2.getLsbD 2
      pp    := b2.extractLsb' 0 2 }
  pure (vex, c2)

/-- Parse the single payload byte following a `0xC5` 2-byte VEX lead byte
    (implicitly `X = 0`, `B = 0`, `W = 0`, `mmmmm = 1` (`0F`)). -/
def decodeVex2 (c : Cursor) : Option (VexPrefix × Cursor) := do
  let (b1, c1) ← c.readU8
  let vex : VexPrefix :=
    { r     := !b1.getLsbD 7
      x     := false
      b     := false
      mmmmm := 1#5
      w     := false
      vvvv  := ~~~(b1.extractLsb' 3 4)
      l     := b1.getLsbD 2
      pp    := b1.extractLsb' 0 2 }
  pure (vex, c1)

end X86
