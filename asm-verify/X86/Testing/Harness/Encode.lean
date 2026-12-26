/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.Syntax
public import X86.Trusted.ISA.Decode

/-!
# x86-64 Canonical AST-to-Byte Encoder (`X86.Testing.Harness.Encode`)

- **Layer / Role**: Untrusted `X86/Testing/Harness/` ISA validation suite (`Role::Test`).
  This module is **not** part of the `X86/` Trusted Computing Base: no spec, theorem statement,
  or proof obligation depends on it.
- **Purpose & Key Exports**: Encodes `X86.Instr` AST instructions into canonical little-endian
  x86-64 machine-code byte sequences (`Option (List (BitVec 8))`) via `X86.encode`, inverting
  the trusted `X86.decode` across general-purpose data movement, ALU, unary, shift/rotate,
  multiply/divide, bit-test/bit-scan, control flow, string, `LOCK` atomic, and SSE/SSE2
  instructions. Also provides `X86.encodeProg` and hex formatting helpers.
-/

@[expose] public section

namespace X86

/-! ## Immediate & Little-Endian Encoding Helpers -/

/-- Encode a 16-bit value as 2 little-endian bytes. -/
@[inline] def le16 (v : BitVec 16) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8]

/-- Encode a 32-bit value as 4 little-endian bytes. -/
@[inline] def le32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

/-- Encode a 64-bit value as 8 little-endian bytes. -/
@[inline] def le64 (v : BitVec 64) : List (BitVec 8) :=
  le32 (v.extractLsb' 0 32) ++ le32 (v.extractLsb' 32 32)

/-- Whether `v` equals its sign-extended low 8 bits. -/
@[inline] def fitsS8 (v : BitVec 64) : Bool :=
  (v.truncate 8).signExtend 64 == v

/-- Whether `v` equals its sign-extended low 16 bits. -/
@[inline] def fitsS16 (v : BitVec 64) : Bool :=
  (v.truncate 16).signExtend 64 == v

/-- Whether `v` equals its sign-extended low 32 bits. -/
@[inline] def fitsS32 (v : BitVec 64) : Bool :=
  (v.truncate 32).signExtend 64 == v

/-- Whether `v` equals its zero-extended low 8 bits. -/
@[inline] def fitsU8 (v : BitVec 64) : Bool :=
  (v.truncate 8).zeroExtend 64 == v

/-- Whether `v` equals its zero-extended low 16 bits. -/
@[inline] def fitsU16 (v : BitVec 64) : Bool :=
  (v.truncate 16).zeroExtend 64 == v

/-- Whether `v` equals its zero-extended low 32 bits. -/
@[inline] def fitsU32 (v : BitVec 64) : Bool :=
  (v.truncate 32).zeroExtend 64 == v

/-- Encode a GP immediate matching `Cursor.readGpImm`:
    `B8` zero-extended u8, `W16` zero-extended u16, `D32`/`Q64` sign-extended s32. -/
def encodeGpImm (sz : OpSize) (v : BitVec 64) : Option (List (BitVec 8)) :=
  match sz with
  | .B8  => if fitsU8 v then some [v.truncate 8] else none
  | .W16 => if fitsU16 v then some (le16 (v.truncate 16)) else none
  | .D32 | .Q64 => if fitsS32 v then some (le32 (v.truncate 32)) else none

/-! ## Field Encoders -/

/-- Encode a 2-bit SIB scale field. -/
@[inline] def Scale.toBits2 : Scale → BitVec 2
  | .s1 => 0#2
  | .s2 => 1#2
  | .s4 => 2#2
  | .s8 => 3#2

/-- Encode a 3-bit ALU operation selector (`0..7`). -/
@[inline] def AluOp.toBits3 : AluOp → BitVec 3
  | .add => 0#3 | .or  => 1#3 | .adc => 2#3 | .sbb => 3#3
  | .and => 4#3 | .sub => 5#3 | .xor => 6#3 | .cmp => 7#3

/-- Encode a 3-bit Group 2 shift/rotate selector (`/0../5, /7`). -/
@[inline] def ShiftOp.toBits3 : ShiftOp → BitVec 3
  | .rol => 0#3 | .ror => 1#3 | .rcl => 2#3 | .rcr => 3#3
  | .shl => 4#3 | .shr => 5#3 | .sar => 7#3

/-- Split a 64-bit register into `(rexBit, low3)`. -/
@[inline] def Reg64.splitBits (r : Reg64) : Bool × BitVec 3 :=
  let n := r.toNat
  (n ≥ 8, BitVec.ofNat 3 (n % 8))

/-- Split an XMM register into `(rexBit, low3)`. -/
@[inline] def XmmReg.splitBits (r : XmmReg) : Bool × BitVec 3 :=
  let n := r.toNat
  (n ≥ 8, BitVec.ofNat 3 (n % 8))

/-- REX requirement and bit encoding for an 8-bit register:
    - `forbidRex`: `true` for legacy high-byte registers `ah..bh`
    - `needRex`: `true` for `spl..dil` and `r8b..r15b`
    - `rexBit`: `true` for `r8b..r15b`
    - `low3`: 3-bit field (`0..7`). -/
structure Reg8Enc where
  forbidRex : Bool
  needRex   : Bool
  rexBit    : Bool
  low3      : BitVec 3

/-- Compute canonical encoding metadata for a `Reg8`. -/
def Reg8.enc : Reg8 → Reg8Enc
  | .al   => ⟨false, false, false, 0#3⟩
  | .cl   => ⟨false, false, false, 1#3⟩
  | .dl   => ⟨false, false, false, 2#3⟩
  | .bl   => ⟨false, false, false, 3#3⟩
  | .ah   => ⟨true,  false, false, 4#3⟩
  | .ch   => ⟨true,  false, false, 5#3⟩
  | .dh   => ⟨true,  false, false, 6#3⟩
  | .bh   => ⟨true,  false, false, 7#3⟩
  | .spl  => ⟨false, true,  false, 4#3⟩
  | .bpl  => ⟨false, true,  false, 5#3⟩
  | .sil  => ⟨false, true,  false, 6#3⟩
  | .dil  => ⟨false, true,  false, 7#3⟩
  | .r8b  => ⟨false, true,  true,  0#3⟩
  | .r9b  => ⟨false, true,  true,  1#3⟩
  | .r10b => ⟨false, true,  true,  2#3⟩
  | .r11b => ⟨false, true,  true,  3#3⟩
  | .r12b => ⟨false, true,  true,  4#3⟩
  | .r13b => ⟨false, true,  true,  5#3⟩
  | .r14b => ⟨false, true,  true,  6#3⟩
  | .r15b => ⟨false, true,  true,  7#3⟩

/-! ## Prefix & ModR/M + SIB Assembly -/

/-- Parameters for assembling canonical prefix bytes. -/
structure PfxSpec where
  seg       : SegReg := .none
  addr32    : Bool := false
  hasLock   : Bool := false
  rep       : RepPrefix := .none
  has66     : Bool := false
  rexW      : Bool := false
  rexR      : Bool := false
  rexX      : Bool := false
  rexB      : Bool := false
  forceRex  : Bool := false
  forbidRex : Bool := false

/-- Assemble canonical prefix bytes (`[seg, 67, F0, F2/F3, 66, REX]`), returning `none` if
    a `REX` prefix is both required and forbidden (e.g., `ah..bh` combined with `r8..r15`). -/
def emitPrefixes (p : PfxSpec) : Option (List (BitVec 8)) :=
  let needRex := p.forceRex || p.rexW || p.rexR || p.rexX || p.rexB
  if needRex && p.forbidRex then
    none
  else
    let segBs : List (BitVec 8) :=
      match p.seg with | .none => [] | .fs => [0x64#8] | .gs => [0x65#8]
    let a32Bs : List (BitVec 8) := if p.addr32 then [0x67#8] else []
    let lockBs : List (BitVec 8) := if p.hasLock then [0xF0#8] else []
    let repBs : List (BitVec 8) :=
      match p.rep with | .none => [] | .rep => [0xF3#8] | .repne => [0xF2#8]
    let p66Bs : List (BitVec 8) := if p.has66 then [0x66#8] else []
    let rexBs : List (BitVec 8) :=
      if needRex then
        let b : BitVec 8 :=
          0x40#8 |||
          (if p.rexW then 0x08#8 else 0#8) |||
          (if p.rexR then 0x04#8 else 0#8) |||
          (if p.rexX then 0x02#8 else 0#8) |||
          (if p.rexB then 0x01#8 else 0#8)
        [b]
      else []
    some (segBs ++ a32Bs ++ lockBs ++ repBs ++ p66Bs ++ rexBs)

/-- Enforce the architectural x86-64 `1..15` byte instruction length limit. -/
@[inline] def checkLen (bs : List (BitVec 8)) : Option (List (BitVec 8)) :=
  if 1 ≤ bs.length && bs.length ≤ maxInstrLen then some bs else none

/-- Combine prefix, opcode, ModR/M/SIB/disp, and immediate bytes, enforcing `1 ≤ len ≤ 15`. -/
def assemble (p : PfxSpec) (opcodes modrm imm : List (BitVec 8)) : Option (List (BitVec 8)) := do
  let pfx ← emitPrefixes p
  checkLen (pfx ++ opcodes ++ modrm ++ imm)

/-- Assemble a 3-byte VEX (`0xC4`) instruction with optional leading segment/`67` prefixes,
    enforcing `1 ≤ len ≤ 15`. -/
def assembleVex3 (seg : SegReg) (addr32 : Bool)
    (r x b : Bool) (mmmmm : BitVec 5) (w : Bool) (vvvv : BitVec 4) (l : Bool) (pp : BitVec 2)
    (op : BitVec 8) (modrm imm : List (BitVec 8)) : Option (List (BitVec 8)) :=
  let segBs : List (BitVec 8) :=
    match seg with | .none => [] | .fs => [0x64#8] | .gs => [0x65#8]
  let a32Bs : List (BitVec 8) := if addr32 then [0x67#8] else []
  let b1 : BitVec 8 :=
    (if !r then 0x80#8 else 0#8) |||
    (if !x then 0x40#8 else 0#8) |||
    (if !b then 0x20#8 else 0#8) |||
    mmmmm.zeroExtend 8
  let vvvvInv : BitVec 4 := ~~~vvvv
  let b2 : BitVec 8 :=
    (if w then 0x80#8 else 0#8) |||
    ((vvvvInv.zeroExtend 8) <<< 3) |||
    (if l then 0x04#8 else 0#8) |||
    pp.zeroExtend 8
  checkLen (segBs ++ a32Bs ++ [0xC4#8, b1, b2, op] ++ modrm ++ imm)

/-- Assemble a 2-byte VEX (`0xC5`) instruction (implicit map `0F`, `X = 0`, `B = 0`, `W = 0`)
    with optional leading segment/`67` prefixes, enforcing `1 ≤ len ≤ 15`. -/
def assembleVex2 (seg : SegReg) (addr32 : Bool)
    (r : Bool) (vvvv : BitVec 4) (l : Bool) (pp : BitVec 2)
    (op : BitVec 8) (modrm imm : List (BitVec 8)) : Option (List (BitVec 8)) :=
  let segBs : List (BitVec 8) :=
    match seg with | .none => [] | .fs => [0x64#8] | .gs => [0x65#8]
  let a32Bs : List (BitVec 8) := if addr32 then [0x67#8] else []
  let vvvvInv : BitVec 4 := ~~~vvvv
  let b1 : BitVec 8 :=
    (if !r then 0x80#8 else 0#8) |||
    ((vvvvInv.zeroExtend 8) <<< 3) |||
    (if l then 0x04#8 else 0#8) |||
    pp.zeroExtend 8
  checkLen (segBs ++ a32Bs ++ [0xC5#8, b1, op] ++ modrm ++ imm)

/-- Encoded ModR/M + SIB + displacement together with required prefix attributes. -/
structure ModRMOut where
  seg       : SegReg := .none
  addr32    : Bool := false
  rexX      : Bool := false
  rexB      : Bool := false
  forceRex  : Bool := false
  forbidRex : Bool := false
  bytes     : List (BitVec 8)

/-- Build one ModR/M byte from `(mod, reg, rm)`. -/
@[inline] def mkModRM (modBits : BitVec 2) (regBits rmBits : BitVec 3) : BitVec 8 :=
  modBits ++ regBits ++ rmBits

/-- Build one SIB byte from `(scale, index, base)`. -/
@[inline] def mkSIB (sc : Scale) (idxBits baseBits : BitVec 3) : BitVec 8 :=
  sc.toBits2 ++ idxBits ++ baseBits

/-- Encode a `MemAddr` with a 3-bit `regBits` field into ModR/M (+ optional SIB + disp). -/
def encodeMemModRM (regBits : BitVec 3) (addr : MemAddr) : Option ModRMOut :=
  if !fitsS32 addr.disp then
    none
  else if addr.ripRel then
    if addr.base.isSome || addr.index.isSome then none
    else
      let modrm := mkModRM 0#2 regBits 5#3
      some { seg := addr.seg, addr32 := addr.addr32,
             bytes := modrm :: le32 (addr.disp.truncate 32) }
  else
    match addr.index with
    | none =>
      match addr.base with
      | none =>
        -- SIB `[disp32]` with no base and no index: mod=0, rm=4, sib=0x25
        let modrm := mkModRM 0#2 regBits 4#3
        let sib := mkSIB .s1 4#3 5#3
        some { seg := addr.seg, addr32 := addr.addr32,
               bytes := modrm :: sib :: le32 (addr.disp.truncate 32) }
      | some baseReg =>
        let (rexB, b3) := baseReg.splitBits
        let (modBits, dispBs) : BitVec 2 × List (BitVec 8) :=
          if addr.disp == 0#64 && b3 != 5#3 then (0#2, [])
          else if fitsS8 addr.disp then (1#2, [addr.disp.truncate 8])
          else (2#2, le32 (addr.disp.truncate 32))
        if b3 == 4#3 then
          -- `rsp`/`r12` base requires a SIB byte with index = none (4#3, rexX = false).
          let modrm := mkModRM modBits regBits 4#3
          let sib := mkSIB .s1 4#3 4#3
          some { seg := addr.seg, addr32 := addr.addr32, rexB := rexB,
                 bytes := modrm :: sib :: dispBs }
        else
          let modrm := mkModRM modBits regBits b3
          some { seg := addr.seg, addr32 := addr.addr32, rexB := rexB,
                 bytes := modrm :: dispBs }
    | some (idxReg, sc) =>
      -- `rsp` (encoding 4 without REX.X) cannot be a SIB index register.
      if idxReg == .rsp then none
      else
        let (rexX, idx3) := idxReg.splitBits
        match addr.base with
        | none =>
          let modrm := mkModRM 0#2 regBits 4#3
          let sib := mkSIB sc idx3 5#3
          some { seg := addr.seg, addr32 := addr.addr32, rexX := rexX,
                 bytes := modrm :: sib :: le32 (addr.disp.truncate 32) }
        | some baseReg =>
          let (rexB, b3) := baseReg.splitBits
          let (modBits, dispBs) : BitVec 2 × List (BitVec 8) :=
            if addr.disp == 0#64 && b3 != 5#3 then (0#2, [])
            else if fitsS8 addr.disp then (1#2, [addr.disp.truncate 8])
            else (2#2, le32 (addr.disp.truncate 32))
          let modrm := mkModRM modBits regBits 4#3
          let sib := mkSIB sc idx3 b3
          some { seg := addr.seg, addr32 := addr.addr32, rexX := rexX, rexB := rexB,
                 bytes := modrm :: sib :: dispBs }

/-- Encode a GP `RmOperand` (enforcing `.reg8` iff `isByte = true`) with a 3-bit `regBits` field. -/
def encodeGpRm (isByte : Bool) (regBits : BitVec 3) (rm : RmOperand) : Option ModRMOut :=
  match rm with
  | .mem addr => encodeMemModRM regBits addr
  | .reg r =>
    if isByte then none
    else
      let (rexB, b3) := r.splitBits
      some { rexB := rexB, bytes := [mkModRM 3#2 regBits b3] }
  | .reg8 r =>
    if !isByte then none
    else
      let e := r.enc
      some { rexB := e.rexBit, forceRex := e.needRex, forbidRex := e.forbidRex,
             bytes := [mkModRM 3#2 regBits e.low3] }

/-- Encode an `XmmRm` operand with a 3-bit `regBits` field. -/
def encodeXmmRm (regBits : BitVec 3) (rm : XmmRm) : Option ModRMOut :=
  match rm with
  | .mem addr => encodeMemModRM regBits addr
  | .xmm r =>
    let (rexB, b3) := r.splitBits
    some { rexB := rexB, bytes := [mkModRM 3#2 regBits b3] }

/-- Compute `(has66, rexW)` for standard GP operand sizes (`W16`, `D32`, `Q64`). -/
def gpSizePfx : OpSize → Option (Bool × Bool)
  | .W16 => some (true, false)
  | .D32 => some (false, false)
  | .Q64 => some (false, true)
  | .B8  => none

/-- Compute `has66` for default-64 stack operand sizes (`W16`, `Q64`). -/
def stackSizeHas66 : OpSize → Option Bool
  | .W16 => some true
  | .Q64 => some false
  | _    => none

/-- Build a `PfxSpec` from a `ModRMOut` plus instruction-level prefix flags. -/
def mkPfx (m : ModRMOut) (has66 rexW rexR : Bool := false)
    (hasLock : Bool := false) (repPfx : RepPrefix := .none)
    (forceRex forbidRex : Bool := false) : PfxSpec :=
  { seg := m.seg
    addr32 := m.addr32
    hasLock := hasLock
    rep := repPfx
    has66 := has66
    rexW := rexW
    rexR := rexR
    rexX := m.rexX
    rexB := m.rexB
    forceRex := m.forceRex || forceRex
    forbidRex := m.forbidRex || forbidRex }

/-! ## SSE/SSE2 Helper Encoders -/

/-- Encode `xmm, xmm/m` SSE instruction with mandatory prefix `sp` and opcode `0F op2`. -/
def encodeXmmRegRm (sp : SsePfx) (op2 : BitVec 8) (dst : XmmReg) (src : XmmRm)
    (imm : List (BitVec 8) := []) : Option (List (BitVec 8)) := do
  let (rexR, r3) := dst.splitBits
  let m ← encodeXmmRm r3 src
  let (has66, repPfx) : Bool × RepPrefix :=
    match sp with
    | .none => (false, .none)
    | .p66  => (true,  .none)
    | .pF3  => (false, .rep)
    | .pF2  => (false, .repne)
  assemble (mkPfx m (has66 := has66) (rexR := rexR) (repPfx := repPfx)) [0x0F#8, op2] m.bytes imm

/-- Encode `xmm/m, xmm` SSE store instruction with mandatory prefix `sp` and opcode `0F op2`. -/
def encodeXmmRmReg (sp : SsePfx) (op2 : BitVec 8) (dst : XmmRm) (src : XmmReg) :
    Option (List (BitVec 8)) := do
  let (rexR, r3) := src.splitBits
  let m ← encodeXmmRm r3 dst
  let (has66, repPfx) : Bool × RepPrefix :=
    match sp with
    | .none => (false, .none)
    | .p66  => (true,  .none)
    | .pF3  => (false, .rep)
    | .pF2  => (false, .repne)
  assemble (mkPfx m (has66 := has66) (rexR := rexR) (repPfx := repPfx)) [0x0F#8, op2] m.bytes []

/-- Mandatory prefix and second opcode byte for `SseBitOp`. -/
def sseBitOpCode : SseBitOp → SsePfx × BitVec 8
  | .andps  => (.none, 0x54#8)
  | .andpd  => (.p66,  0x54#8)
  | .pand   => (.p66,  0xDB#8)
  | .andnps => (.none, 0x55#8)
  | .andnpd => (.p66,  0x55#8)
  | .pandn  => (.p66,  0xDF#8)
  | .orps   => (.none, 0x56#8)
  | .orpd   => (.p66,  0x56#8)
  | .por    => (.p66,  0xEB#8)
  | .xorps  => (.none, 0x57#8)
  | .xorpd  => (.p66,  0x57#8)
  | .pxor   => (.p66,  0xEF#8)

/-- Second opcode byte (`66 0F xx`) for `SsePackedIntOp`. -/
def ssePackedIntOpCode : SsePackedIntOp → Option (BitVec 8)
  | .padd .b8     => some 0xFC#8
  | .padd .w16    => some 0xFD#8
  | .padd .d32    => some 0xFE#8
  | .padd .q64    => some 0xD4#8
  | .psub .b8     => some 0xF8#8
  | .psub .w16    => some 0xF9#8
  | .psub .d32    => some 0xFA#8
  | .psub .q64    => some 0xFB#8
  | .pcmpeq .b8   => some 0x74#8
  | .pcmpeq .w16  => some 0x75#8
  | .pcmpeq .d32  => some 0x76#8
  | .pcmpeq .q64  => none
  | .pcmpgt .b8   => some 0x64#8
  | .pcmpgt .w16  => some 0x65#8
  | .pcmpgt .d32  => some 0x66#8
  | .pcmpgt .q64  => none
  | .punpckl .b8  => some 0x60#8
  | .punpckl .w16 => some 0x61#8
  | .punpckl .d32 => some 0x62#8
  | .punpckl .q64 => some 0x6C#8
  | .punpckh .b8  => some 0x68#8
  | .punpckh .w16 => some 0x69#8
  | .punpckh .d32 => some 0x6A#8
  | .punpckh .q64 => some 0x6D#8
  | .pminub       => some 0xDA#8
  | .pmaxub       => some 0xDE#8
  | .pavgb        => some 0xE0#8

/-- Encode `xmm, xmm/m` SSE instruction with mandatory prefix `sp`, opcode sequence `opcodes`,
    optional `REX.W`, and optional immediate bytes. -/
def encodeXmmRegRmMap (sp : SsePfx) (opcodes : List (BitVec 8)) (dst : XmmReg) (src : XmmRm)
    (rexW : Bool := false) (imm : List (BitVec 8) := []) : Option (List (BitVec 8)) := do
  let (rexR, r3) := dst.splitBits
  let m ← encodeXmmRm r3 src
  let (has66, repPfx) : Bool × RepPrefix :=
    match sp with
    | .none => (false, .none)
    | .p66  => (true,  .none)
    | .pF3  => (false, .rep)
    | .pF2  => (false, .repne)
  assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR) (repPfx := repPfx))
    opcodes m.bytes imm

/-- Opcode byte sequence (`0F op2` or `0F 38 op3`) for `SsePackedIntExtOp` (all mandatory `66`). -/
def ssePackedIntExtOpCodes : SsePackedIntExtOp → List (BitVec 8)
  -- SSE2 (`66 0F xx`)
  | .packsswb  => [0x0F#8, 0x63#8]
  | .packuswb  => [0x0F#8, 0x67#8]
  | .packssdw  => [0x0F#8, 0x6B#8]
  | .pmullw    => [0x0F#8, 0xD5#8]
  | .psubusb   => [0x0F#8, 0xD8#8]
  | .psubusw   => [0x0F#8, 0xD9#8]
  | .paddusb   => [0x0F#8, 0xDC#8]
  | .paddusw   => [0x0F#8, 0xDD#8]
  | .pavgw     => [0x0F#8, 0xE3#8]
  | .pmulhuw   => [0x0F#8, 0xE4#8]
  | .pmulhw    => [0x0F#8, 0xE5#8]
  | .psubsb    => [0x0F#8, 0xE8#8]
  | .psubsw    => [0x0F#8, 0xE9#8]
  | .pminsw    => [0x0F#8, 0xEA#8]
  | .paddsb    => [0x0F#8, 0xEC#8]
  | .paddsw    => [0x0F#8, 0xED#8]
  | .pmaxsw    => [0x0F#8, 0xEE#8]
  | .pmuludq   => [0x0F#8, 0xF4#8]
  | .pmaddwd   => [0x0F#8, 0xF5#8]
  | .psadbw    => [0x0F#8, 0xF6#8]
  -- SSSE3 (`66 0F 38 xx`)
  | .pshufb    => [0x0F#8, 0x38#8, 0x00#8]
  | .phaddw    => [0x0F#8, 0x38#8, 0x01#8]
  | .phaddd    => [0x0F#8, 0x38#8, 0x02#8]
  | .phaddsw   => [0x0F#8, 0x38#8, 0x03#8]
  | .pmaddubsw => [0x0F#8, 0x38#8, 0x04#8]
  | .phsubw    => [0x0F#8, 0x38#8, 0x05#8]
  | .phsubd    => [0x0F#8, 0x38#8, 0x06#8]
  | .phsubsw   => [0x0F#8, 0x38#8, 0x07#8]
  | .psignb    => [0x0F#8, 0x38#8, 0x08#8]
  | .psignw    => [0x0F#8, 0x38#8, 0x09#8]
  | .psignd    => [0x0F#8, 0x38#8, 0x0A#8]
  | .pmulhrsw  => [0x0F#8, 0x38#8, 0x0B#8]
  | .pabsb     => [0x0F#8, 0x38#8, 0x1C#8]
  | .pabsw     => [0x0F#8, 0x38#8, 0x1D#8]
  | .pabsd     => [0x0F#8, 0x38#8, 0x1E#8]
  -- SSE4.1 (`66 0F 38 xx`)
  | .pmuldq    => [0x0F#8, 0x38#8, 0x28#8]
  | .pcmpeqq   => [0x0F#8, 0x38#8, 0x29#8]
  | .packusdw  => [0x0F#8, 0x38#8, 0x2B#8]
  | .pminsb    => [0x0F#8, 0x38#8, 0x38#8]
  | .pminsd    => [0x0F#8, 0x38#8, 0x39#8]
  | .pminuw    => [0x0F#8, 0x38#8, 0x3A#8]
  | .pminud    => [0x0F#8, 0x38#8, 0x3B#8]
  | .pmaxsb    => [0x0F#8, 0x38#8, 0x3C#8]
  | .pmaxsd    => [0x0F#8, 0x38#8, 0x3D#8]
  | .pmaxuw    => [0x0F#8, 0x38#8, 0x3E#8]
  | .pmaxud    => [0x0F#8, 0x38#8, 0x3F#8]
  | .pmulld    => [0x0F#8, 0x38#8, 0x40#8]
  -- SSE4.2 (`66 0F 38 xx`)
  | .pcmpgtq   => [0x0F#8, 0x38#8, 0x37#8]

/-- Second opcode byte (`0F xx`) for `SsePackedFpOp`. -/
def ssePackedFpOpCode : SsePackedFpOp → BitVec 8
  | .sqrt => 0x51#8
  | .add  => 0x58#8
  | .mul  => 0x59#8
  | .sub  => 0x5C#8
  | .min  => 0x5D#8
  | .div  => 0x5E#8
  | .max  => 0x5F#8

/-- Second opcode byte (`F3`/`F2 0F xx`) for `SseFpBinOp`. -/
def sseFpBinOpCode : SseFpBinOp → BitVec 8
  | .add => 0x58#8
  | .sub => 0x5C#8
  | .mul => 0x59#8
  | .div => 0x5E#8
  | .min => 0x5D#8
  | .max => 0x5F#8

/-! ## VEX (`AVX`/`AVX2`/`F16C`/`FMA3`) Helper Encoders -/

/-- Encode a VEX instruction with `ModRM.reg = XmmReg` and `ModRM.rm = XmmRm`. -/
def encodeVexXmm (mmmmm : BitVec 5) (pp : BitVec 2) (l w : Bool)
    (reg : XmmReg) (vvvv : BitVec 4) (rm : XmmRm) (op : BitVec 8)
    (imm : List (BitVec 8) := []) : Option (List (BitVec 8)) := do
  let (rexR, r3) := reg.splitBits
  let m ← encodeXmmRm r3 rm
  assembleVex3 m.seg m.addr32 rexR m.rexX m.rexB mmmmm w vvvv l pp op m.bytes imm

/-- Encode a VEX instruction with `ModRM.reg = XmmReg` and `ModRM.rm = RmOperand` (non-byte). -/
def encodeVexXmmGpRm (mmmmm : BitVec 5) (pp : BitVec 2) (l w : Bool)
    (reg : XmmReg) (vvvv : BitVec 4) (rm : RmOperand) (op : BitVec 8)
    (imm : List (BitVec 8) := []) : Option (List (BitVec 8)) := do
  let (rexR, r3) := reg.splitBits
  let m ← encodeGpRm false r3 rm
  assembleVex3 m.seg m.addr32 rexR m.rexX m.rexB mmmmm w vvvv l pp op m.bytes imm

/-- Encode a VEX instruction with `ModRM.reg = Reg64` and `ModRM.rm = XmmRm`. -/
def encodeVexGpXmmRm (mmmmm : BitVec 5) (pp : BitVec 2) (l w : Bool)
    (reg : Reg64) (vvvv : BitVec 4) (rm : XmmRm) (op : BitVec 8)
    (imm : List (BitVec 8) := []) : Option (List (BitVec 8)) := do
  let (rexR, r3) := reg.splitBits
  let m ← encodeXmmRm r3 rm
  assembleVex3 m.seg m.addr32 rexR m.rexX m.rexB mmmmm w vvvv l pp op m.bytes imm

/-- Opcode byte (`0F 38 xx`) for `SsePmovExtOp` (shared by SSE4.1 and VEX `VPMOVSX`/`VPMOVZX`). -/
def ssePmovExtOpCode : SsePmovExtOp → BitVec 8
  | .sxBW => 0x20#8 | .sxBD => 0x21#8 | .sxBQ => 0x22#8
  | .sxWD => 0x23#8 | .sxWQ => 0x24#8 | .sxDQ => 0x25#8
  | .zxBW => 0x30#8 | .zxBD => 0x31#8 | .zxBQ => 0x32#8
  | .zxWD => 0x33#8 | .zxWQ => 0x34#8 | .zxDQ => 0x35#8

/-! ## AVX-512 Opmask (VEX) & 4-Byte EVEX (`0x62`) Helper Encoders -/

/-- Encode `(pp, W)` for VEX opmask instructions (`KMOV{W,B,Q,D}` `90`/`91`, `KAND*`/`KOR*`/
    `KXNOR*`/`KXOR*`/`KADD*`, `KNOT*`, `KORTEST*`, `KTEST*`). -/
@[inline] def opmaskSizeEnc : OpSize → BitVec 2 × Bool
  | .W16 => (0#2, false)
  | .B8  => (1#2, false)
  | .Q64 => (0#2, true)
  | .D32 => (1#2, true)

/-- Encode `(pp, W)` for GPR-transfer `KMOV{W,B,D,Q}` (`92`/`93`). -/
@[inline] def opmaskGprSizeEnc : OpSize → BitVec 2 × Bool
  | .W16 => (0#2, false)
  | .B8  => (1#2, false)
  | .D32 => (3#2, false)
  | .Q64 => (3#2, true)

/-- Split a 5-bit ZMM register into `(bit4, bit3, low3)`. -/
@[inline] def ZmmReg.splitBits (r : ZmmReg) : Bool × Bool × BitVec 3 :=
  let n := r.toNat
  (n ≥ 16, (n / 8) % 2 == 1, BitVec.ofNat 3 (n % 8))

/-- Split a 5-bit ZMM register into `(v', vvvv)` for `EVEX.V'vvvv`. -/
@[inline] def ZmmReg.splitVvvv (r : ZmmReg) : Bool × BitVec 4 :=
  let n := r.toNat
  (n ≥ 16, BitVec.ofNat 4 (n % 16))

/-- Encode `VecWidth` as `EVEX.L'L` (`00` = 128, `01` = 256, `10` = 512). -/
@[inline] def VecWidth.toLl : VecWidth → BitVec 2
  | .w128 => 0#2
  | .w256 => 1#2
  | .w512 => 2#2

/-- Assemble a 4-byte EVEX (`0x62`) instruction with optional leading segment/`67` prefixes,
    enforcing `1 ≤ len ≤ 15` and SDM fixed-bit invariants (`mm ∈ {1,2,3}`, `ll ∈ {0,1,2}`). -/
def assembleEvex (seg : SegReg) (addr32 : Bool)
    (r x b r' : Bool) (mm : BitVec 2) (w : Bool) (vvvv : BitVec 4) (pp : BitVec 2)
    (z : Bool) (ll : BitVec 2) (bcst v' : Bool) (aaa : BitVec 3)
    (op : BitVec 8) (modrm imm : List (BitVec 8)) : Option (List (BitVec 8)) :=
  if mm == 0#2 || ll == 3#2 then none
  else
    let segBs : List (BitVec 8) :=
      match seg with | .none => [] | .fs => [0x64#8] | .gs => [0x65#8]
    let a32Bs : List (BitVec 8) := if addr32 then [0x67#8] else []
    let p0 : BitVec 8 :=
      (if !r then 0x80#8 else 0#8) |||
      (if !x then 0x40#8 else 0#8) |||
      (if !b then 0x20#8 else 0#8) |||
      (if !r' then 0x10#8 else 0#8) |||
      mm.zeroExtend 8
    let vvvvInv : BitVec 4 := ~~~vvvv
    let p1 : BitVec 8 :=
      (if w then 0x80#8 else 0#8) |||
      ((vvvvInv.zeroExtend 8) <<< 3) |||
      0x04#8 |||
      pp.zeroExtend 8
    let p2 : BitVec 8 :=
      (if z then 0x80#8 else 0#8) |||
      ((ll.zeroExtend 8) <<< 5) |||
      (if bcst then 0x10#8 else 0#8) |||
      (if !v' then 0x08#8 else 0#8) |||
      aaa.zeroExtend 8
    checkLen (segBs ++ a32Bs ++ [0x62#8, p0, p1, p2, op] ++ modrm ++ imm)

/-- Attempt to encode `disp` as an EVEX compressed `disp8*N` byte (`mod = 01`). -/
@[inline] def encodeEvexDisp8 (scale : Nat) (disp : BitVec 64) : Option (BitVec 8) :=
  if scale == 0 then none
  else
    let q := disp.toInt / Int.ofNat scale
    let d8 := BitVec.ofInt 8 q
    if d8.signExtend 64 * BitVec.ofNat 64 scale == disp then some d8 else none

/-- Encode a `MemAddr` with EVEX compressed `disp8*N` scaling on `mod = 01`. -/
def encodeEvexMemModRM (disp8Scale : Nat) (regBits : BitVec 3) (addr : MemAddr) : Option ModRMOut :=
  if !fitsS32 addr.disp then
    none
  else if addr.ripRel then
    if addr.base.isSome || addr.index.isSome then none
    else
      let modrm := mkModRM 0#2 regBits 5#3
      some { seg := addr.seg, addr32 := addr.addr32,
             bytes := modrm :: le32 (addr.disp.truncate 32) }
  else
    let encodeDisp (b3 : BitVec 3) : BitVec 2 × List (BitVec 8) :=
      if addr.disp == 0#64 && b3 != 5#3 then (0#2, [])
      else match encodeEvexDisp8 disp8Scale addr.disp with
      | some d8 => (1#2, [d8])
      | none    => (2#2, le32 (addr.disp.truncate 32))
    match addr.index with
    | none =>
      match addr.base with
      | none =>
        let modrm := mkModRM 0#2 regBits 4#3
        let sib := mkSIB .s1 4#3 5#3
        some { seg := addr.seg, addr32 := addr.addr32,
               bytes := modrm :: sib :: le32 (addr.disp.truncate 32) }
      | some baseReg =>
        let (rexB, b3) := baseReg.splitBits
        let (modBits, dispBs) := encodeDisp b3
        if b3 == 4#3 then
          let modrm := mkModRM modBits regBits 4#3
          let sib := mkSIB .s1 4#3 4#3
          some { seg := addr.seg, addr32 := addr.addr32, rexB := rexB,
                 bytes := modrm :: sib :: dispBs }
        else
          let modrm := mkModRM modBits regBits b3
          some { seg := addr.seg, addr32 := addr.addr32, rexB := rexB,
                 bytes := modrm :: dispBs }
    | some (idxReg, sc) =>
      if idxReg == .rsp then none
      else
        let (rexX, idx3) := idxReg.splitBits
        match addr.base with
        | none =>
          let modrm := mkModRM 0#2 regBits 4#3
          let sib := mkSIB sc idx3 5#3
          some { seg := addr.seg, addr32 := addr.addr32, rexX := rexX,
                 bytes := modrm :: sib :: le32 (addr.disp.truncate 32) }
        | some baseReg =>
          let (rexB, b3) := baseReg.splitBits
          let (modBits, dispBs) := encodeDisp b3
          let modrm := mkModRM modBits regBits 4#3
          let sib := mkSIB sc idx3 b3
          some { seg := addr.seg, addr32 := addr.addr32, rexX := rexX, rexB := rexB,
                 bytes := modrm :: sib :: dispBs }

/-- Encode a `ZmmRm` operand for EVEX (`EVEX.X` holds bit 4 and `EVEX.B` holds bit 3 of reg `r/m`). -/
def encodeEvexZmmRm (disp8Scale : Nat) (regBits : BitVec 3) (rm : ZmmRm) : Option ModRMOut :=
  match rm with
  | .mem addr => encodeEvexMemModRM disp8Scale regBits addr
  | .reg r =>
    let (bit4, bit3, low3) := r.splitBits
    some { rexX := bit4, rexB := bit3, bytes := [mkModRM 3#2 regBits low3] }

/-- Encode a general EVEX instruction with `ModRM.reg = reg`, `EVEX.V'vvvv = vvvvReg`, `ModRM.rm = rm`,
    validating `{k1}{z}` and `{1toN}` broadcast rules against `tup` and `allowMask`. -/
def encodeEvexZmm (mm pp : BitVec 2) (wBit : Bool) (w : VecWidth) (tup : EvexTuple)
    (reg : ZmmReg) (vvvvReg : ZmmReg) (rm : ZmmRm) (mask : EvexMask)
    (op : BitVec 8) (imm : List (BitVec 8) := []) (allowMask : Bool := true) :
    Option (List (BitVec 8)) := do
  if allowMask then
    if mask.zeroing && mask.mask == .k0 then none
  else
    if mask.mask != .k0 || mask.zeroing then none
  if mask.broadcast then
    if !tup.allowsBroadcast then none
    match rm with
    | .reg _ => none
    | .mem _ => pure ()
  let (r', r, r3) := reg.splitBits
  let (v', vvvv) := vvvvReg.splitVvvv
  let scale := tup.disp8Scale w mask.broadcast
  let m ← encodeEvexZmmRm scale r3 rm
  assembleEvex m.seg m.addr32 r m.rexX m.rexB r' mm wBit vvvv pp
    mask.zeroing w.toLl mask.broadcast v' mask.mask.toBitVec3 op m.bytes imm

/-- Encode an EVEX instruction whose `ModRM.reg` is a 3-bit opcode extension (`r = r' = false`)
    and whose `EVEX.V'vvvv` carries a 5-bit `ZmmReg` (used by `0F 71/72/73` immediate shifts/rotates). -/
def encodeEvexExtZmm (mm pp : BitVec 2) (wBit : Bool) (w : VecWidth) (tup : EvexTuple)
    (regExt : BitVec 3) (vvvvReg : ZmmReg) (rm : ZmmRm) (mask : EvexMask)
    (op : BitVec 8) (imm : List (BitVec 8) := []) (allowMask : Bool := true) :
    Option (List (BitVec 8)) := do
  if allowMask then
    if mask.zeroing && mask.mask == .k0 then none
  else
    if mask.mask != .k0 || mask.zeroing then none
  if mask.broadcast then
    if !tup.allowsBroadcast then none
    match rm with
    | .reg _ => none
    | .mem _ => pure ()
  let (v', vvvv) := vvvvReg.splitVvvv
  let scale := tup.disp8Scale w mask.broadcast
  let m ← encodeEvexZmmRm scale regExt rm
  assembleEvex m.seg m.addr32 false m.rexX m.rexB false mm wBit vvvv pp
    mask.zeroing w.toLl mask.broadcast v' mask.mask.toBitVec3 op m.bytes imm

/-- Tuple type for EVEX `VPMOVSX*` / `VPMOVZX*`. -/
def evexPmovExtTuple : SsePmovExtOp → EvexTuple
  | .sxBW | .zxBW | .sxWD | .zxWD | .sxDQ | .zxDQ => .halfMem
  | .sxBD | .zxBD | .sxWQ | .zxWQ                 => .quarterMem
  | .sxBQ | .zxBQ                                 => .eighthMem

/-! ## Top-Level Canonical Encoder (`X86.encode`) -/

/-- Encode an `X86.Instr` into a canonical little-endian x86-64 byte sequence (`1..15` bytes),
    returning `none` for unencodable operand combinations or out-of-range immediates. -/
def encode (inst : Instr) : Option (List (BitVec 8)) :=
  match inst with
  -- Data movement
  | .mov .B8 dst (.reg8 src) => do
    let e := src.enc
    let m ← encodeGpRm true e.low3 dst
    assemble (mkPfx m (rexR := e.rexBit) (forceRex := e.needRex) (forbidRex := e.forbidRex))
      [0x88#8] m.bytes []
  | .mov .B8 (.reg8 dst) (.mem addr) => do
    let e := dst.enc
    let m ← encodeMemModRM e.low3 addr
    assemble (mkPfx m (rexR := e.rexBit) (forceRex := e.needRex) (forbidRex := e.forbidRex))
      [0x8A#8] m.bytes []
  | .mov .B8 dst (.imm v) => do
    let immBs ← encodeGpImm .B8 v
    let m ← encodeGpRm true 0#3 dst
    assemble (mkPfx m) [0xC6#8] m.bytes immBs
  | .mov sz dst (.reg src) => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := src.splitBits
    let m ← encodeGpRm false r3 dst
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x89#8] m.bytes []
  | .mov sz (.reg dst) (.mem addr) => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := dst.splitBits
    let m ← encodeMemModRM r3 addr
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x8B#8] m.bytes []
  | .mov .D32 (.reg dst) (.imm v) =>
    if fitsS32 v then do
      let m ← encodeGpRm false 0#3 (.reg dst)
      assemble (mkPfx m) [0xC7#8] m.bytes (le32 (v.truncate 32))
    else if fitsU32 v then do
      let (rexB, b3) := dst.splitBits
      assemble { rexB := rexB } [0xB8#8 + b3.zeroExtend 8] [] (le32 (v.truncate 32))
    else none
  | .mov sz dst (.imm v) => do
    let (has66, rexW) ← gpSizePfx sz
    let immBs ← encodeGpImm sz v
    let m ← encodeGpRm false 0#3 dst
    assemble (mkPfx m (has66 := has66) (rexW := rexW)) [0xC7#8] m.bytes immBs
  | .mov _ _ _ => none

  | .movabs dst imm => do
    let (rexB, b3) := dst.splitBits
    assemble { rexW := true, rexB := rexB } [0xB8#8 + b3.zeroExtend 8] [] (le64 imm)

  | .movzx dstSz .B8 dst src => do
    let (has66, rexW) ← gpSizePfx dstSz
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm true r3 src
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, 0xB6#8] m.bytes []
  | .movzx dstSz .W16 dst src => do
    let (has66, rexW) ← gpSizePfx dstSz
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, 0xB7#8] m.bytes []
  | .movzx _ _ _ _ => none

  | .movsx dstSz .B8 dst src => do
    let (has66, rexW) ← gpSizePfx dstSz
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm true r3 src
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, 0xBE#8] m.bytes []
  | .movsx dstSz .W16 dst src => do
    let (has66, rexW) ← gpSizePfx dstSz
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, 0xBF#8] m.bytes []
  | .movsx _ _ _ _ => none

  | .movsxd dstSz dst src => do
    let (has66, rexW) ← gpSizePfx dstSz
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x63#8] m.bytes []

  | .lea sz dst addr => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := dst.splitBits
    let m ← encodeMemModRM r3 addr
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x8D#8] m.bytes []

  | .xchg .B8 (.reg8 dst) (.reg8 src) => do
    let e := src.enc
    let m ← encodeGpRm true e.low3 (.reg8 dst)
    assemble (mkPfx m (rexR := e.rexBit) (forceRex := e.needRex) (forbidRex := e.forbidRex))
      [0x86#8] m.bytes []
  | .xchg sz (.reg dst) (.reg src) => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := src.splitBits
    let m ← encodeGpRm false r3 (.reg dst)
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x87#8] m.bytes []
  | .xchg _ _ _ => none

  | .cmovcc cc sz dst src => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    let op2 : BitVec 8 := 0x40#8 + BitVec.ofNat 8 cc.toNat
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, op2] m.bytes []

  | .setcc cc dst => do
    let m ← encodeGpRm true 0#3 dst
    let op2 : BitVec 8 := 0x90#8 + BitVec.ofNat 8 cc.toNat
    assemble (mkPfx m) [0x0F#8, op2] m.bytes []

  | .push sz (.reg r) => do
    let has66 ← stackSizeHas66 sz
    let (rexB, b3) := r.splitBits
    assemble { has66 := has66, rexB := rexB } [0x50#8 + b3.zeroExtend 8] [] []
  | .push sz (.mem addr) => do
    let has66 ← stackSizeHas66 sz
    let m ← encodeMemModRM 6#3 addr
    assemble (mkPfx m (has66 := has66)) [0xFF#8] m.bytes []
  | .push sz (.imm v) => do
    let has66 ← stackSizeHas66 sz
    if fitsS8 v then
      assemble { has66 := has66 } [0x6A#8] [] [v.truncate 8]
    else if sz == .W16 then
      if fitsS16 v then assemble { has66 := true } [0x68#8] [] (le16 (v.truncate 16))
      else none
    else
      if fitsS32 v then assemble { has66 := false } [0x68#8] [] (le32 (v.truncate 32))
      else none
  | .push _ _ => none

  | .pop sz (.reg r) => do
    let has66 ← stackSizeHas66 sz
    let (rexB, b3) := r.splitBits
    assemble { has66 := has66, rexB := rexB } [0x58#8 + b3.zeroExtend 8] [] []
  | .pop sz (.mem addr) => do
    let has66 ← stackSizeHas66 sz
    let m ← encodeMemModRM 0#3 addr
    assemble (mkPfx m (has66 := has66)) [0x8F#8] m.bytes []
  | .pop _ _ => none

  | .pushf sz => do
    let has66 ← stackSizeHas66 sz
    assemble { has66 := has66 } [0x9C#8] [] []
  | .popf sz => do
    let has66 ← stackSizeHas66 sz
    assemble { has66 := has66 } [0x9D#8] [] []
  | .sahf => some [0x9E#8]
  | .lahf => some [0x9F#8]

  | .signExt op =>
    match op with
    | .cbw  => some [0x66#8, 0x98#8]
    | .cwde => some [0x98#8]
    | .cdqe => some [0x48#8, 0x98#8]
    | .cwd  => some [0x66#8, 0x99#8]
    | .cdq  => some [0x99#8]
    | .cqo  => some [0x48#8, 0x99#8]

  | .bswap .D32 dst => do
    let (rexB, b3) := dst.splitBits
    assemble { rexB := rexB } [0x0F#8, 0xC8#8 + b3.zeroExtend 8] [] []
  | .bswap .Q64 dst => do
    let (rexB, b3) := dst.splitBits
    assemble { rexW := true, rexB := rexB } [0x0F#8, 0xC8#8 + b3.zeroExtend 8] [] []
  | .bswap _ _ => none

  | .movbeLoad sz dst addr => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := dst.splitBits
    let m ← encodeMemModRM r3 addr
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR))
      [0x0F#8, 0x38#8, 0xF0#8] m.bytes []
  | .movbeStore sz addr src => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := src.splitBits
    let m ← encodeMemModRM r3 addr
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR))
      [0x0F#8, 0x38#8, 0xF1#8] m.bytes []

  -- ALU & arithmetic
  | .alu op .B8 dst (.reg8 src) => do
    let e := src.enc
    let m ← encodeGpRm true e.low3 dst
    let opc : BitVec 8 := (op.toBits3.zeroExtend 8) <<< 3
    assemble (mkPfx m (rexR := e.rexBit) (forceRex := e.needRex) (forbidRex := e.forbidRex))
      [opc] m.bytes []
  | .alu op .B8 (.reg8 dst) (.mem addr) => do
    let e := dst.enc
    let m ← encodeMemModRM e.low3 addr
    let opc : BitVec 8 := ((op.toBits3.zeroExtend 8) <<< 3) ||| 0x02#8
    assemble (mkPfx m (rexR := e.rexBit) (forceRex := e.needRex) (forbidRex := e.forbidRex))
      [opc] m.bytes []
  | .alu op .B8 dst (.imm v) => do
    let immBs ← encodeGpImm .B8 v
    let m ← encodeGpRm true op.toBits3 dst
    assemble (mkPfx m) [0x80#8] m.bytes immBs
  | .alu op sz dst (.reg src) => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := src.splitBits
    let m ← encodeGpRm false r3 dst
    let opc : BitVec 8 := ((op.toBits3.zeroExtend 8) <<< 3) ||| 0x01#8
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [opc] m.bytes []
  | .alu op sz (.reg dst) (.mem addr) => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := dst.splitBits
    let m ← encodeMemModRM r3 addr
    let opc : BitVec 8 := ((op.toBits3.zeroExtend 8) <<< 3) ||| 0x03#8
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [opc] m.bytes []
  | .alu op sz dst (.imm v) => do
    let (has66, rexW) ← gpSizePfx sz
    let m ← encodeGpRm false op.toBits3 dst
    if fitsS8 v then
      assemble (mkPfx m (has66 := has66) (rexW := rexW)) [0x83#8] m.bytes [v.truncate 8]
    else do
      let immBs ← encodeGpImm sz v
      assemble (mkPfx m (has66 := has66) (rexW := rexW)) [0x81#8] m.bytes immBs
  | .alu _ _ _ _ => none

  | .test .B8 lhs (.reg8 rhs) => do
    let e := rhs.enc
    let m ← encodeGpRm true e.low3 lhs
    assemble (mkPfx m (rexR := e.rexBit) (forceRex := e.needRex) (forbidRex := e.forbidRex))
      [0x84#8] m.bytes []
  | .test .B8 lhs (.imm v) => do
    let immBs ← encodeGpImm .B8 v
    let m ← encodeGpRm true 0#3 lhs
    assemble (mkPfx m) [0xF6#8] m.bytes immBs
  | .test sz lhs (.reg rhs) => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := rhs.splitBits
    let m ← encodeGpRm false r3 lhs
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x85#8] m.bytes []
  | .test sz lhs (.imm v) => do
    let (has66, rexW) ← gpSizePfx sz
    let immBs ← encodeGpImm sz v
    let m ← encodeGpRm false 0#3 lhs
    assemble (mkPfx m (has66 := has66) (rexW := rexW)) [0xF7#8] m.bytes immBs
  | .test _ _ _ => none

  | .unary op .B8 dst => do
    let (opc, ext) : BitVec 8 × BitVec 3 :=
      match op with
      | .not => (0xF6#8, 2#3)
      | .neg => (0xF6#8, 3#3)
      | .inc => (0xFE#8, 0#3)
      | .dec => (0xFE#8, 1#3)
    let m ← encodeGpRm true ext dst
    assemble (mkPfx m) [opc] m.bytes []
  | .unary op sz dst => do
    let (has66, rexW) ← gpSizePfx sz
    let (opc, ext) : BitVec 8 × BitVec 3 :=
      match op with
      | .not => (0xF7#8, 2#3)
      | .neg => (0xF7#8, 3#3)
      | .inc => (0xFF#8, 0#3)
      | .dec => (0xFF#8, 1#3)
    let m ← encodeGpRm false ext dst
    assemble (mkPfx m (has66 := has66) (rexW := rexW)) [opc] m.bytes []

  | .imul2 sz dst src => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, 0xAF#8] m.bytes []

  | .imul3 sz dst src imm => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    if fitsS8 imm then
      assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR))
        [0x6B#8] m.bytes [imm.truncate 8]
    else do
      let immBs ← encodeGpImm sz imm
      assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x69#8] m.bytes immBs

  | .mulDiv op .B8 src => do
    let ext : BitVec 3 :=
      match op with | .mul => 4#3 | .imul1 => 5#3 | .div => 6#3 | .idiv => 7#3
    let m ← encodeGpRm true ext src
    assemble (mkPfx m) [0xF6#8] m.bytes []
  | .mulDiv op sz src => do
    let (has66, rexW) ← gpSizePfx sz
    let ext : BitVec 3 :=
      match op with | .mul => 4#3 | .imul1 => 5#3 | .div => 6#3 | .idiv => 7#3
    let m ← encodeGpRm false ext src
    assemble (mkPfx m (has66 := has66) (rexW := rexW)) [0xF7#8] m.bytes []

  | .shift op .B8 dst cnt => do
    let m ← encodeGpRm true op.toBits3 dst
    match cnt with
    | .one   => assemble (mkPfx m) [0xD0#8] m.bytes []
    | .cl    => assemble (mkPfx m) [0xD2#8] m.bytes []
    | .imm n => assemble (mkPfx m) [0xC0#8] m.bytes [n]
  | .shift op sz dst cnt => do
    let (has66, rexW) ← gpSizePfx sz
    let m ← encodeGpRm false op.toBits3 dst
    match cnt with
    | .one   => assemble (mkPfx m (has66 := has66) (rexW := rexW)) [0xD1#8] m.bytes []
    | .cl    => assemble (mkPfx m (has66 := has66) (rexW := rexW)) [0xD3#8] m.bytes []
    | .imm n => assemble (mkPfx m (has66 := has66) (rexW := rexW)) [0xC1#8] m.bytes [n]

  | .shld sz dst src cnt => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := src.splitBits
    let m ← encodeGpRm false r3 dst
    match cnt with
    | .cl    => assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, 0xA5#8] m.bytes []
    | .imm n => assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, 0xA4#8] m.bytes [n]
    | .one   => none

  | .shrd sz dst src cnt => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := src.splitBits
    let m ← encodeGpRm false r3 dst
    match cnt with
    | .cl    => assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, 0xAD#8] m.bytes []
    | .imm n => assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, 0xAC#8] m.bytes [n]
    | .one   => none

  | .bitTest op sz dst (.reg bitReg) => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := bitReg.splitBits
    let m ← encodeGpRm false r3 dst
    let op2 : BitVec 8 :=
      match op with | .bt => 0xA3#8 | .bts => 0xAB#8 | .btr => 0xB3#8 | .btc => 0xBB#8
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, op2] m.bytes []
  | .bitTest op sz dst (.imm v) => do
    let (has66, rexW) ← gpSizePfx sz
    if !fitsU8 v then none
    else do
      let ext : BitVec 3 :=
        match op with | .bt => 4#3 | .bts => 5#3 | .btr => 6#3 | .btc => 7#3
      let m ← encodeGpRm false ext dst
      assemble (mkPfx m (has66 := has66) (rexW := rexW)) [0x0F#8, 0xBA#8] m.bytes [v.truncate 8]
  | .bitTest _ _ _ _ => none

  | .bsf sz dst src => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, 0xBC#8] m.bytes []

  | .bsr sz dst src => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, 0xBD#8] m.bytes []

  | .tzcnt sz dst src => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR) (repPfx := .rep))
      [0x0F#8, 0xBC#8] m.bytes []

  | .lzcnt sz dst src => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR) (repPfx := .rep))
      [0x0F#8, 0xBD#8] m.bytes []

  | .popcnt sz dst src => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR) (repPfx := .rep))
      [0x0F#8, 0xB8#8] m.bytes []

  | .andn sz dst src1 src2 =>
    match sz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 src2
      assembleVex3 m.seg m.addr32 rexR m.rexX m.rexB 2#5 (sz == .Q64) src1.toBitVec4 false 0#2
        0xF2#8 m.bytes []
    | _ => none

  | .bextr sz dst src1 src2 =>
    match sz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 src1
      assembleVex3 m.seg m.addr32 rexR m.rexX m.rexB 2#5 (sz == .Q64) src2.toBitVec4 false 0#2
        0xF7#8 m.bytes []
    | _ => none

  | .blsi sz dst src =>
    match sz with
    | .D32 | .Q64 => do
      let m ← encodeGpRm false 3#3 src
      assembleVex3 m.seg m.addr32 false m.rexX m.rexB 2#5 (sz == .Q64) dst.toBitVec4 false 0#2
        0xF3#8 m.bytes []
    | _ => none

  | .blsmsk sz dst src =>
    match sz with
    | .D32 | .Q64 => do
      let m ← encodeGpRm false 2#3 src
      assembleVex3 m.seg m.addr32 false m.rexX m.rexB 2#5 (sz == .Q64) dst.toBitVec4 false 0#2
        0xF3#8 m.bytes []
    | _ => none

  | .blsr sz dst src =>
    match sz with
    | .D32 | .Q64 => do
      let m ← encodeGpRm false 1#3 src
      assembleVex3 m.seg m.addr32 false m.rexX m.rexB 2#5 (sz == .Q64) dst.toBitVec4 false 0#2
        0xF3#8 m.bytes []
    | _ => none

  | .bzhi sz dst src1 src2 =>
    match sz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 src1
      assembleVex3 m.seg m.addr32 rexR m.rexX m.rexB 2#5 (sz == .Q64) src2.toBitVec4 false 0#2
        0xF5#8 m.bytes []
    | _ => none

  | .mulx sz dstHi dstLo src =>
    match sz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dstHi.splitBits
      let m ← encodeGpRm false r3 src
      assembleVex3 m.seg m.addr32 rexR m.rexX m.rexB 2#5 (sz == .Q64) dstLo.toBitVec4 false 3#2
        0xF6#8 m.bytes []
    | _ => none

  | .pdep sz dst src mask =>
    match sz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 mask
      assembleVex3 m.seg m.addr32 rexR m.rexX m.rexB 2#5 (sz == .Q64) src.toBitVec4 false 3#2
        0xF5#8 m.bytes []
    | _ => none

  | .pext sz dst src mask =>
    match sz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 mask
      assembleVex3 m.seg m.addr32 rexR m.rexX m.rexB 2#5 (sz == .Q64) src.toBitVec4 false 2#2
        0xF5#8 m.bytes []
    | _ => none

  | .rorx sz dst src imm =>
    match sz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 src
      assembleVex3 m.seg m.addr32 rexR m.rexX m.rexB 3#5 (sz == .Q64) 0#4 false 3#2
        0xF0#8 m.bytes [imm]
    | _ => none

  | .shlx sz dst src cnt =>
    match sz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 src
      assembleVex3 m.seg m.addr32 rexR m.rexX m.rexB 2#5 (sz == .Q64) cnt.toBitVec4 false 1#2
        0xF7#8 m.bytes []
    | _ => none

  | .shrx sz dst src cnt =>
    match sz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 src
      assembleVex3 m.seg m.addr32 rexR m.rexX m.rexB 2#5 (sz == .Q64) cnt.toBitVec4 false 3#2
        0xF7#8 m.bytes []
    | _ => none

  | .sarx sz dst src cnt =>
    match sz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 src
      assembleVex3 m.seg m.addr32 rexR m.rexX m.rexB 2#5 (sz == .Q64) cnt.toBitVec4 false 2#2
        0xF7#8 m.bytes []
    | _ => none

  | .adcx sz dst src =>
    match sz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 src
      assemble (mkPfx m (has66 := true) (rexW := sz == .Q64) (rexR := rexR))
        [0x0F#8, 0x38#8, 0xF6#8] m.bytes []
    | _ => none

  | .adox sz dst src =>
    match sz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 src
      assemble (mkPfx m (repPfx := .rep) (rexW := sz == .Q64) (rexR := rexR))
        [0x0F#8, 0x38#8, 0xF6#8] m.bytes []
    | _ => none

  | .cmpxchg .B8 dst (.reg8 src) => do
    let e := src.enc
    let m ← encodeGpRm true e.low3 dst
    assemble (mkPfx m (rexR := e.rexBit) (forceRex := e.needRex) (forbidRex := e.forbidRex))
      [0x0F#8, 0xB0#8] m.bytes []
  | .cmpxchg sz dst (.reg src) => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := src.splitBits
    let m ← encodeGpRm false r3 dst
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, 0xB1#8] m.bytes []
  | .cmpxchg _ _ _ => none

  | .cmpxchg16b addr => do
    let m ← encodeMemModRM 1#3 addr
    assemble (mkPfx m (rexW := true)) [0x0F#8, 0xC7#8] m.bytes []

  | .xadd .B8 dst (.reg8 src) => do
    let e := src.enc
    let m ← encodeGpRm true e.low3 dst
    assemble (mkPfx m (rexR := e.rexBit) (forceRex := e.needRex) (forbidRex := e.forbidRex))
      [0x0F#8, 0xC0#8] m.bytes []
  | .xadd sz dst (.reg src) => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := src.splitBits
    let m ← encodeGpRm false r3 dst
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x0F#8, 0xC1#8] m.bytes []
  | .xadd _ _ _ => none

  -- Control flow & system
  | .jmpRel disp =>
    if fitsS8 disp then some [0xEB#8, disp.truncate 8]
    else if fitsS32 disp then some (0xE9#8 :: le32 (disp.truncate 32))
    else none

  | .jmpInd target => do
    let m ← encodeGpRm false 4#3 target
    assemble (mkPfx m) [0xFF#8] m.bytes []

  | .jccRel cc disp =>
    if fitsS8 disp then
      some [0x70#8 + BitVec.ofNat 8 cc.toNat, disp.truncate 8]
    else if fitsS32 disp then
      some ([0x0F#8, 0x80#8 + BitVec.ofNat 8 cc.toNat] ++ le32 (disp.truncate 32))
    else none

  | .callRel disp =>
    if fitsS32 disp then some (0xE8#8 :: le32 (disp.truncate 32))
    else none

  | .callInd target => do
    let m ← encodeGpRm false 2#3 target
    assemble (mkPfx m) [0xFF#8] m.bytes []

  | .ret imm16 =>
    if imm16 == 0#16 then some [0xC3#8]
    else some (0xC2#8 :: le16 imm16)

  | .syscall => some [0x0F#8, 0x05#8]
  | .cpuid   => some [0x0F#8, 0xA2#8]
  | .xgetbv  => some [0x0F#8, 0x01#8, 0xD0#8]
  | .hlt     => some [0xF4#8]
  | .ud2     => some [0x0F#8, 0x0B#8]
  | .int3    => some [0xCC#8]
  | .nop     => some [0x90#8]
  | .pause   => some [0xF3#8, 0x90#8]
  | .cld     => some [0xFC#8]
  | .std     => some [0xFD#8]

  | .fence .lfence => some [0x0F#8, 0xAE#8, 0xE8#8]
  | .fence .mfence => some [0x0F#8, 0xAE#8, 0xF0#8]
  | .fence .sfence => some [0x0F#8, 0xAE#8, 0xF8#8]

  | .prefetch hint addr =>
    if hint.toNat ≤ 3 then do
      let m ← encodeMemModRM (hint.truncate 3) addr
      assemble (mkPfx m) [0x0F#8, 0x18#8] m.bytes []
    else none

  | .prefetchw addr => do
    let m ← encodeMemModRM 1#3 addr
    assemble (mkPfx m) [0x0F#8, 0x0D#8] m.bytes []

  -- String operations
  | .movs .B8 pfx => assemble { rep := pfx } [0xA4#8] [] []
  | .movs sz pfx => do
    let (has66, rexW) ← gpSizePfx sz
    assemble { rep := pfx, has66 := has66, rexW := rexW } [0xA5#8] [] []

  | .stos .B8 pfx => assemble { rep := pfx } [0xAA#8] [] []
  | .stos sz pfx => do
    let (has66, rexW) ← gpSizePfx sz
    assemble { rep := pfx, has66 := has66, rexW := rexW } [0xAB#8] [] []

  | .lods .B8 pfx => assemble { rep := pfx } [0xAC#8] [] []
  | .lods sz pfx => do
    let (has66, rexW) ← gpSizePfx sz
    assemble { rep := pfx, has66 := has66, rexW := rexW } [0xAD#8] [] []

  | .scas .B8 pfx => assemble { rep := pfx } [0xAE#8] [] []
  | .scas sz pfx => do
    let (has66, rexW) ← gpSizePfx sz
    assemble { rep := pfx, has66 := has66, rexW := rexW } [0xAF#8] [] []

  | .cmps .B8 pfx => assemble { rep := pfx } [0xA6#8] [] []
  | .cmps sz pfx => do
    let (has66, rexW) ← gpSizePfx sz
    assemble { rep := pfx, has66 := has66, rexW := rexW } [0xA7#8] [] []

  -- Atomic / LOCK-prefixed memory operations
  | .lockAlu op .B8 addr (.reg8 src) =>
    if op == .cmp then none
    else do
      let e := src.enc
      let m ← encodeMemModRM e.low3 addr
      let opc : BitVec 8 := (op.toBits3.zeroExtend 8) <<< 3
      assemble (mkPfx m (rexR := e.rexBit) (hasLock := true)
        (forceRex := e.needRex) (forbidRex := e.forbidRex)) [opc] m.bytes []
  | .lockAlu op .B8 addr (.imm v) =>
    if op == .cmp then none
    else do
      let immBs ← encodeGpImm .B8 v
      let m ← encodeMemModRM op.toBits3 addr
      assemble (mkPfx m (hasLock := true)) [0x80#8] m.bytes immBs
  | .lockAlu op sz addr (.reg src) =>
    if op == .cmp then none
    else do
      let (has66, rexW) ← gpSizePfx sz
      let (rexR, r3) := src.splitBits
      let m ← encodeMemModRM r3 addr
      let opc : BitVec 8 := ((op.toBits3.zeroExtend 8) <<< 3) ||| 0x01#8
      assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR) (hasLock := true))
        [opc] m.bytes []
  | .lockAlu op sz addr (.imm v) =>
    if op == .cmp then none
    else do
      let (has66, rexW) ← gpSizePfx sz
      let m ← encodeMemModRM op.toBits3 addr
      if fitsS8 v then
        assemble (mkPfx m (has66 := has66) (rexW := rexW) (hasLock := true))
          [0x83#8] m.bytes [v.truncate 8]
      else do
        let immBs ← encodeGpImm sz v
        assemble (mkPfx m (has66 := has66) (rexW := rexW) (hasLock := true))
          [0x81#8] m.bytes immBs
  | .lockAlu _ _ _ _ => none

  | .lockIncDec op .B8 addr => do
    let (opc, ext) : BitVec 8 × BitVec 3 :=
      match op with
      | .not => (0xF6#8, 2#3)
      | .neg => (0xF6#8, 3#3)
      | .inc => (0xFE#8, 0#3)
      | .dec => (0xFE#8, 1#3)
    let m ← encodeMemModRM ext addr
    assemble (mkPfx m (hasLock := true)) [opc] m.bytes []
  | .lockIncDec op sz addr => do
    let (has66, rexW) ← gpSizePfx sz
    let (opc, ext) : BitVec 8 × BitVec 3 :=
      match op with
      | .not => (0xF7#8, 2#3)
      | .neg => (0xF7#8, 3#3)
      | .inc => (0xFF#8, 0#3)
      | .dec => (0xFF#8, 1#3)
    let m ← encodeMemModRM ext addr
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (hasLock := true)) [opc] m.bytes []

  | .lockCmpxchg .B8 addr (.reg8 src) => do
    let e := src.enc
    let m ← encodeMemModRM e.low3 addr
    assemble (mkPfx m (rexR := e.rexBit) (hasLock := true)
      (forceRex := e.needRex) (forbidRex := e.forbidRex)) [0x0F#8, 0xB0#8] m.bytes []
  | .lockCmpxchg sz addr (.reg src) => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := src.splitBits
    let m ← encodeMemModRM r3 addr
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR) (hasLock := true))
      [0x0F#8, 0xB1#8] m.bytes []
  | .lockCmpxchg _ _ _ => none

  | .lockCmpxchg16b addr => do
    let m ← encodeMemModRM 1#3 addr
    assemble (mkPfx m (rexW := true) (hasLock := true)) [0x0F#8, 0xC7#8] m.bytes []

  | .lockXadd .B8 addr (.reg8 src) => do
    let e := src.enc
    let m ← encodeMemModRM e.low3 addr
    assemble (mkPfx m (rexR := e.rexBit) (hasLock := true)
      (forceRex := e.needRex) (forbidRex := e.forbidRex)) [0x0F#8, 0xC0#8] m.bytes []
  | .lockXadd sz addr (.reg src) => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := src.splitBits
    let m ← encodeMemModRM r3 addr
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR) (hasLock := true))
      [0x0F#8, 0xC1#8] m.bytes []
  | .lockXadd _ _ _ => none

  | .xchgMem .B8 addr (.reg8 src) => do
    let e := src.enc
    let m ← encodeMemModRM e.low3 addr
    assemble (mkPfx m (rexR := e.rexBit) (forceRex := e.needRex) (forbidRex := e.forbidRex))
      [0x86#8] m.bytes []
  | .xchgMem sz addr (.reg src) => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexR, r3) := src.splitBits
    let m ← encodeMemModRM r3 addr
    assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR)) [0x87#8] m.bytes []
  | .xchgMem _ _ _ => none

  | .lockBitTest op sz addr (.reg bitReg) =>
    if op == .bt then none
    else do
      let (has66, rexW) ← gpSizePfx sz
      let (rexR, r3) := bitReg.splitBits
      let m ← encodeMemModRM r3 addr
      let op2 : BitVec 8 :=
        match op with | .bts => 0xAB#8 | .btr => 0xB3#8 | .btc => 0xBB#8 | .bt => 0xA3#8
      assemble (mkPfx m (has66 := has66) (rexW := rexW) (rexR := rexR) (hasLock := true))
        [0x0F#8, op2] m.bytes []
  | .lockBitTest op sz addr (.imm v) =>
    if op == .bt || !fitsU8 v then none
    else do
      let (has66, rexW) ← gpSizePfx sz
      let ext : BitVec 3 :=
        match op with | .bts => 5#3 | .btr => 6#3 | .btc => 7#3 | .bt => 4#3
      let m ← encodeMemModRM ext addr
      assemble (mkPfx m (has66 := has66) (rexW := rexW) (hasLock := true))
        [0x0F#8, 0xBA#8] m.bytes [v.truncate 8]
  | .lockBitTest _ _ _ _ => none

  -- SSE / SSE2
  | .sseMove128 kind (.xmm dst) src =>
    match kind with
    | .movups => encodeXmmRegRm .none 0x10#8 dst src
    | .movaps => encodeXmmRegRm .none 0x28#8 dst src
    | .movdqa => encodeXmmRegRm .p66  0x6F#8 dst src
    | .movdqu => encodeXmmRegRm .pF3  0x6F#8 dst src
  | .sseMove128 kind (.mem addr) (.xmm src) =>
    match kind with
    | .movups => encodeXmmRmReg .none 0x11#8 (.mem addr) src
    | .movaps => encodeXmmRmReg .none 0x29#8 (.mem addr) src
    | .movdqa => encodeXmmRmReg .p66  0x7F#8 (.mem addr) src
    | .movdqu => encodeXmmRmReg .pF3  0x7F#8 (.mem addr) src
  | .sseMove128 _ (.mem _) (.mem _) => none

  | .movss (.xmm dst) src => encodeXmmRegRm .pF3 0x10#8 dst src
  | .movss (.mem addr) (.xmm src) => encodeXmmRmReg .pF3 0x11#8 (.mem addr) src
  | .movss (.mem _) (.mem _) => none

  | .movsd (.xmm dst) src => encodeXmmRegRm .pF2 0x10#8 dst src
  | .movsd (.mem addr) (.xmm src) => encodeXmmRmReg .pF2 0x11#8 (.mem addr) src
  | .movsd (.mem _) (.mem _) => none

  | .movdToXmm dst src => do
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    assemble (mkPfx m (has66 := true) (rexR := rexR)) [0x0F#8, 0x6E#8] m.bytes []

  | .movdFromXmm dst src => do
    let (rexR, r3) := src.splitBits
    let m ← encodeGpRm false r3 dst
    assemble (mkPfx m (has66 := true) (rexR := rexR)) [0x0F#8, 0x7E#8] m.bytes []

  | .movqToXmm dst src => do
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    assemble (mkPfx m (has66 := true) (rexW := true) (rexR := rexR)) [0x0F#8, 0x6E#8] m.bytes []

  | .movqFromXmm dst src => do
    let (rexR, r3) := src.splitBits
    let m ← encodeGpRm false r3 dst
    assemble (mkPfx m (has66 := true) (rexW := true) (rexR := rexR)) [0x0F#8, 0x7E#8] m.bytes []

  | .movqXmm (.xmm dst) src => encodeXmmRegRm .pF3 0x7E#8 dst src
  | .movqXmm (.mem addr) (.xmm src) => encodeXmmRmReg .p66 0xD6#8 (.mem addr) src
  | .movqXmm (.mem _) (.mem _) => none

  | .sseBitwise op dst src =>
    let (sp, op2) := sseBitOpCode op
    encodeXmmRegRm sp op2 dst src

  | .ssePackedInt op dst src => do
    let op2 ← ssePackedIntOpCode op
    encodeXmmRegRm .p66 op2 dst src

  | .pmovmskb dst src => do
    let (rexR, r3) := dst.splitBits
    let (rexB, b3) := src.splitBits
    assemble { has66 := true, rexR := rexR, rexB := rexB }
      [0x0F#8, 0xD7#8] [mkModRM 3#2 r3 b3] []

  | .sseShuffle op dst src imm =>
    let sp : SsePfx :=
      match op with | .pshufd => .p66 | .pshuflw => .pF2 | .pshufhw => .pF3
    encodeXmmRegRm sp 0x70#8 dst src [imm]

  | .sseShiftImm op dst imm => do
    let (op2, ext) : BitVec 8 × BitVec 3 ←
      match op with
      | .psrl .w16 => some (0x71#8, 2#3)
      | .psra .w16 => some (0x71#8, 4#3)
      | .psll .w16 => some (0x71#8, 6#3)
      | .psrl .d32 => some (0x72#8, 2#3)
      | .psra .d32 => some (0x72#8, 4#3)
      | .psll .d32 => some (0x72#8, 6#3)
      | .psrl .q64 => some (0x73#8, 2#3)
      | .psrldq    => some (0x73#8, 3#3)
      | .psll .q64 => some (0x73#8, 6#3)
      | .pslldq    => some (0x73#8, 7#3)
      | _          => none
    let (rexB, b3) := dst.splitBits
    assemble { has66 := true, rexB := rexB } [0x0F#8, op2] [mkModRM 3#2 ext b3] [imm]

  | .sseShiftReg op dst src => do
    let op2 ←
      match op with
      | .psrl .w16 => some 0xD1#8
      | .psrl .d32 => some 0xD2#8
      | .psrl .q64 => some 0xD3#8
      | .psra .w16 => some 0xE1#8
      | .psra .d32 => some 0xE2#8
      | .psll .w16 => some 0xF1#8
      | .psll .d32 => some 0xF2#8
      | .psll .q64 => some 0xF3#8
      | _          => none
    encodeXmmRegRm .p66 op2 dst src

  | .pextrw dst src imm => do
    let (rexR, r3) := dst.splitBits
    let (rexB, b3) := src.splitBits
    assemble { has66 := true, rexR := rexR, rexB := rexB }
      [0x0F#8, 0xC5#8] [mkModRM 3#2 r3 b3] [imm]

  | .pinsrw dst src imm => do
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    assemble (mkPfx m (has66 := true) (rexR := rexR)) [0x0F#8, 0xC4#8] m.bytes [imm]

  | .sseFpBin op w dst src =>
    let sp : SsePfx := match w with | .f32 => .pF3 | .f64 => .pF2
    encodeXmmRegRm sp (sseFpBinOpCode op) dst src

  | .sseFpSqrt w dst src =>
    let sp : SsePfx := match w with | .f32 => .pF3 | .f64 => .pF2
    encodeXmmRegRm sp 0x51#8 dst src

  | .sseFpCmp ordered w lhs rhs =>
    let sp : SsePfx := match w with | .f32 => .none | .f64 => .p66
    let op2 : BitVec 8 := if ordered then 0x2F#8 else 0x2E#8
    encodeXmmRegRm sp op2 lhs rhs

  | .cvtsi2s w srcSz dst src =>
    match srcSz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 src
      let repPfx : RepPrefix := match w with | .f32 => .rep | .f64 => .repne
      assemble (mkPfx m (rexW := srcSz == .Q64) (rexR := rexR) (repPfx := repPfx))
        [0x0F#8, 0x2A#8] m.bytes []
    | _ => none

  | .cvtts2si w dstSz dst src =>
    match dstSz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeXmmRm r3 src
      let repPfx : RepPrefix := match w with | .f32 => .rep | .f64 => .repne
      assemble (mkPfx m (rexW := dstSz == .Q64) (rexR := rexR) (repPfx := repPfx))
        [0x0F#8, 0x2C#8] m.bytes []
    | _ => none

  | .cvts2si w dstSz dst src =>
    match dstSz with
    | .D32 | .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeXmmRm r3 src
      let repPfx : RepPrefix := match w with | .f32 => .rep | .f64 => .repne
      assemble (mkPfx m (rexW := dstSz == .Q64) (rexR := rexR) (repPfx := repPfx))
        [0x0F#8, 0x2D#8] m.bytes []
    | _ => none

  | .cvtss2sd dst src => encodeXmmRegRm .pF3 0x5A#8 dst src
  | .cvtsd2ss dst src => encodeXmmRegRm .pF2 0x5A#8 dst src

  | .stmxcsr dst => do
    let m ← encodeMemModRM 3#3 dst
    assemble (mkPfx m) [0x0F#8, 0xAE#8] m.bytes []

  | .ldmxcsr src => do
    let m ← encodeMemModRM 2#3 src
    assemble (mkPfx m) [0x0F#8, 0xAE#8] m.bytes []

  -- SSE1–SSE4.2 extended packed integer, packed FP, shuffles, blends, extracts, non-temporal, CRC32, & PCMP*STR*
  | .ssePackedIntExt op dst src =>
    encodeXmmRegRmMap .p66 (ssePackedIntExtOpCodes op) dst src

  | .ssePackedFp op w dst src =>
    let sp : SsePfx := match w with | .ps => .none | .pd => .p66
    encodeXmmRegRm sp (ssePackedFpOpCode op) dst src

  | .ssePackedFpCmp w dst src imm =>
    let sp : SsePfx := match w with | .ps => .none | .pd => .p66
    encodeXmmRegRm sp 0xC2#8 dst src [imm]

  | .sseCvt op dst src =>
    match op with
    | .cvtps2pd  => encodeXmmRegRm .none 0x5A#8 dst src
    | .cvtpd2ps  => encodeXmmRegRm .p66  0x5A#8 dst src
    | .cvtdq2ps  => encodeXmmRegRm .none 0x5B#8 dst src
    | .cvtps2dq  => encodeXmmRegRm .p66  0x5B#8 dst src
    | .cvttps2dq => encodeXmmRegRm .pF3  0x5B#8 dst src
    | .cvtdq2pd  => encodeXmmRegRm .pF3  0xE6#8 dst src
    | .cvtpd2dq  => encodeXmmRegRm .pF2  0xE6#8 dst src
    | .cvttpd2dq => encodeXmmRegRm .p66  0xE6#8 dst src

  | .sseRound kind dst src imm =>
    let op3 : BitVec 8 :=
      match kind with
      | .roundps => 0x08#8
      | .roundpd => 0x09#8
      | .roundss => 0x0A#8
      | .roundsd => 0x0B#8
    encodeXmmRegRmMap .p66 [0x0F#8, 0x3A#8, op3] dst src (imm := [imm])

  | .sseShufFp isPd dst src imm =>
    let sp : SsePfx := if isPd then .p66 else .none
    encodeXmmRegRm sp 0xC6#8 dst src [imm]

  | .sseFpLane op dst src =>
    match op with
    | .movhlps  =>
      match src with
      | .xmm r => encodeXmmRegRm .none 0x12#8 dst (.xmm r)
      | .mem _ => none
    | .movlhps  =>
      match src with
      | .xmm r => encodeXmmRegRm .none 0x16#8 dst (.xmm r)
      | .mem _ => none
    | .unpcklps => encodeXmmRegRm .none 0x14#8 dst src
    | .unpcklpd => encodeXmmRegRm .p66  0x14#8 dst src
    | .unpckhps => encodeXmmRegRm .none 0x15#8 dst src
    | .unpckhpd => encodeXmmRegRm .p66  0x15#8 dst src
    | .movshdup => encodeXmmRegRm .pF3  0x16#8 dst src
    | .movsldup => encodeXmmRegRm .pF3  0x12#8 dst src
    | .movddup  => encodeXmmRegRm .pF2  0x12#8 dst src

  | .sseMovmskFp isPd dst src =>
    let (rexR, r3) := dst.splitBits
    let (rexB, b3) := src.splitBits
    assemble { has66 := isPd, rexR := rexR, rexB := rexB }
      [0x0F#8, 0x50#8] [mkModRM 3#2 r3 b3] []

  | .sseHalfMem op reg addr =>
    match op with
    | .movlpsLoad  => encodeXmmRegRm .none 0x12#8 reg (.mem addr)
    | .movlpdLoad  => encodeXmmRegRm .p66  0x12#8 reg (.mem addr)
    | .movlpsStore => encodeXmmRmReg .none 0x13#8 (.mem addr) reg
    | .movlpdStore => encodeXmmRmReg .p66  0x13#8 (.mem addr) reg
    | .movhpsLoad  => encodeXmmRegRm .none 0x16#8 reg (.mem addr)
    | .movhpdLoad  => encodeXmmRegRm .p66  0x16#8 reg (.mem addr)
    | .movhpsStore => encodeXmmRmReg .none 0x17#8 (.mem addr) reg
    | .movhpdStore => encodeXmmRmReg .p66  0x17#8 (.mem addr) reg

  | .lddqu dst addr =>
    encodeXmmRegRm .pF2 0xF0#8 dst (.mem addr)

  | .palignr dst src imm =>
    encodeXmmRegRmMap .p66 [0x0F#8, 0x3A#8, 0x0F#8] dst src (imm := [imm])

  | .sseBlendImm op dst src imm =>
    let op3 : BitVec 8 :=
      match op with
      | .blendps => 0x0C#8
      | .blendpd => 0x0D#8
      | .pblendw => 0x0E#8
    encodeXmmRegRmMap .p66 [0x0F#8, 0x3A#8, op3] dst src (imm := [imm])

  | .sseBlendVar op dst src =>
    let op3 : BitVec 8 :=
      match op with
      | .pblendvb => 0x10#8
      | .blendvps => 0x14#8
      | .blendvpd => 0x15#8
    encodeXmmRegRmMap .p66 [0x0F#8, 0x38#8, op3] dst src

  | .ptest dst src =>
    encodeXmmRegRmMap .p66 [0x0F#8, 0x38#8, 0x17#8] dst src

  | .ssePmovExt op dst src =>
    let op3 : BitVec 8 :=
      match op with
      | .sxBW => 0x20#8 | .sxBD => 0x21#8 | .sxBQ => 0x22#8
      | .sxWD => 0x23#8 | .sxWQ => 0x24#8 | .sxDQ => 0x25#8
      | .zxBW => 0x30#8 | .zxBD => 0x31#8 | .zxBQ => 0x32#8
      | .zxWD => 0x33#8 | .zxWQ => 0x34#8 | .zxDQ => 0x35#8
    encodeXmmRegRmMap .p66 [0x0F#8, 0x38#8, op3] dst src

  | .pinsr w dst src imm => do
    let (rexR, r3) := dst.splitBits
    let m ← encodeGpRm false r3 src
    let (op3, rexW) : BitVec 8 × Bool :=
      match w with
      | .b8  => (0x20#8, false)
      | .d32 => (0x22#8, false)
      | .q64 => (0x22#8, true)
    assemble (mkPfx m (has66 := true) (rexW := rexW) (rexR := rexR))
      [0x0F#8, 0x3A#8, op3] m.bytes [imm]

  | .pextr w dst src imm => do
    let (rexR, r3) := src.splitBits
    let m ← encodeGpRm false r3 dst
    let (op3, rexW) : BitVec 8 × Bool :=
      match w with
      | .b8  => (0x14#8, false)
      | .d32 => (0x16#8, false)
      | .q64 => (0x16#8, true)
    assemble (mkPfx m (has66 := true) (rexW := rexW) (rexR := rexR))
      [0x0F#8, 0x3A#8, op3] m.bytes [imm]

  | .pextrw41 dst src imm => do
    let (rexR, r3) := src.splitBits
    let m ← encodeGpRm false r3 dst
    assemble (mkPfx m (has66 := true) (rexR := rexR))
      [0x0F#8, 0x3A#8, 0x15#8] m.bytes [imm]

  | .insertps dst src imm =>
    encodeXmmRegRmMap .p66 [0x0F#8, 0x3A#8, 0x21#8] dst src (imm := [imm])

  | .extractps dst src imm => do
    let (rexR, r3) := src.splitBits
    let m ← encodeGpRm false r3 dst
    assemble (mkPfx m (has66 := true) (rexR := rexR))
      [0x0F#8, 0x3A#8, 0x17#8] m.bytes [imm]

  | .movnti sz addr src =>
    match sz with
    | .D32 | .Q64 => do
      let (rexR, r3) := src.splitBits
      let m ← encodeMemModRM r3 addr
      assemble (mkPfx m (rexW := sz == .Q64) (rexR := rexR)) [0x0F#8, 0xC3#8] m.bytes []
    | _ => none

  | .movnt128 kind addr src =>
    match kind with
    | .ntps => encodeXmmRmReg .none 0x2B#8 (.mem addr) src
    | .ntpd => encodeXmmRmReg .p66  0x2B#8 (.mem addr) src
    | .ntdq => encodeXmmRmReg .p66  0xE7#8 (.mem addr) src

  | .movntdqa dst addr =>
    encodeXmmRegRmMap .p66 [0x0F#8, 0x38#8, 0x2A#8] dst (.mem addr)

  | .crc32 dstSz srcSz dst src =>
    match dstSz, srcSz with
    | .D32, .B8 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm true r3 src
      assemble (mkPfx m (rexR := rexR) (repPfx := .repne)) [0x0F#8, 0x38#8, 0xF0#8] m.bytes []
    | .Q64, .B8 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm true r3 src
      assemble (mkPfx m (rexW := true) (rexR := rexR) (repPfx := .repne))
        [0x0F#8, 0x38#8, 0xF0#8] m.bytes []
    | .D32, .W16 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 src
      assemble (mkPfx m (has66 := true) (rexR := rexR) (repPfx := .repne))
        [0x0F#8, 0x38#8, 0xF1#8] m.bytes []
    | .D32, .D32 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 src
      assemble (mkPfx m (rexR := rexR) (repPfx := .repne)) [0x0F#8, 0x38#8, 0xF1#8] m.bytes []
    | .Q64, .Q64 => do
      let (rexR, r3) := dst.splitBits
      let m ← encodeGpRm false r3 src
      assemble (mkPfx m (rexW := true) (rexR := rexR) (repPfx := .repne))
        [0x0F#8, 0x38#8, 0xF1#8] m.bytes []
    | _, _ => none

  | .pcmpStr kind dst src imm =>
    let (op3, rexW) : BitVec 8 × Bool :=
      match kind with
      | .estrm len64 => (0x60#8, len64)
      | .estri len64 => (0x61#8, len64)
      | .istrm       => (0x62#8, false)
      | .istri       => (0x63#8, false)
    encodeXmmRegRmMap .p66 [0x0F#8, 0x3A#8, op3] dst src (rexW := rexW) (imm := [imm])

  -- AVX / AVX2 / F16C / FMA3 (128/256-bit VEX)
  | .vzeroupper =>
    assembleVex3 .none false false false false 1#5 false 0#4 false 0#2 0x77#8 [] []

  | .vzeroall =>
    assembleVex3 .none false false false false 1#5 false 0#4 true 0#2 0x77#8 [] []

  | .vexMoveLoad w kind dst src =>
    match kind with
    | .vmovups   => encodeVexXmm 1#5 0#2 w.is256 false dst 0#4 src 0x10#8
    | .vmovupd   => encodeVexXmm 1#5 1#2 w.is256 false dst 0#4 src 0x10#8
    | .vmovaps   => encodeVexXmm 1#5 0#2 w.is256 false dst 0#4 src 0x28#8
    | .vmovapd   => encodeVexXmm 1#5 1#2 w.is256 false dst 0#4 src 0x28#8
    | .vmovdqa   => encodeVexXmm 1#5 1#2 w.is256 false dst 0#4 src 0x6F#8
    | .vmovdqu   => encodeVexXmm 1#5 2#2 w.is256 false dst 0#4 src 0x6F#8
    | .vlddqu    =>
      match src with
      | .mem addr => encodeVexXmm 1#5 3#2 w.is256 false dst 0#4 (.mem addr) 0xF0#8
      | .xmm _    => none
    | .vmovntdqa =>
      match src with
      | .mem addr => encodeVexXmm 2#5 1#2 w.is256 false dst 0#4 (.mem addr) 0x2A#8
      | .xmm _    => none
    | .vmovntdq | .vmovntps | .vmovntpd => none

  | .vexMoveStore w kind addr src =>
    match kind with
    | .vmovups  => encodeVexXmm 1#5 0#2 w.is256 false src 0#4 (.mem addr) 0x11#8
    | .vmovupd  => encodeVexXmm 1#5 1#2 w.is256 false src 0#4 (.mem addr) 0x11#8
    | .vmovaps  => encodeVexXmm 1#5 0#2 w.is256 false src 0#4 (.mem addr) 0x29#8
    | .vmovapd  => encodeVexXmm 1#5 1#2 w.is256 false src 0#4 (.mem addr) 0x29#8
    | .vmovdqa  => encodeVexXmm 1#5 1#2 w.is256 false src 0#4 (.mem addr) 0x7F#8
    | .vmovdqu  => encodeVexXmm 1#5 2#2 w.is256 false src 0#4 (.mem addr) 0x7F#8
    | .vmovntps => encodeVexXmm 1#5 0#2 w.is256 false src 0#4 (.mem addr) 0x2B#8
    | .vmovntpd => encodeVexXmm 1#5 1#2 w.is256 false src 0#4 (.mem addr) 0x2B#8
    | .vmovntdq => encodeVexXmm 1#5 1#2 w.is256 false src 0#4 (.mem addr) 0xE7#8
    | .vlddqu | .vmovntdqa => none

  | .vexMovdToXmm dst src =>
    encodeVexXmmGpRm 1#5 1#2 false false dst 0#4 src 0x6E#8

  | .vexMovdFromXmm dst src =>
    encodeVexXmmGpRm 1#5 1#2 false false src 0#4 dst 0x7E#8

  | .vexMovqToXmm dst src =>
    encodeVexXmmGpRm 1#5 1#2 false true dst 0#4 src 0x6E#8

  | .vexMovqFromXmm dst src =>
    encodeVexXmmGpRm 1#5 1#2 false true src 0#4 dst 0x7E#8

  | .vexMovqXmm dst src =>
    encodeVexXmm 1#5 2#2 false false dst 0#4 src 0x7E#8

  | .vexMovqStore addr src =>
    encodeVexXmm 1#5 1#2 false false src 0#4 (.mem addr) 0xD6#8

  | .vexMovScalarLoad isSd dst addr =>
    encodeVexXmm 1#5 (if isSd then 3#2 else 2#2) false false dst 0#4 (.mem addr) 0x10#8

  | .vexMovScalarStore isSd addr src =>
    encodeVexXmm 1#5 (if isSd then 3#2 else 2#2) false false src 0#4 (.mem addr) 0x11#8

  | .vexMovScalarReg isSd dst src1 src2 =>
    encodeVexXmm 1#5 (if isSd then 3#2 else 2#2) false false dst src1.toBitVec4 (.xmm src2) 0x10#8

  | .vexHalfMemLoad op dst src1 addr =>
    match op with
    | .movlpsLoad => encodeVexXmm 1#5 0#2 false false dst src1.toBitVec4 (.mem addr) 0x12#8
    | .movlpdLoad => encodeVexXmm 1#5 1#2 false false dst src1.toBitVec4 (.mem addr) 0x12#8
    | .movhpsLoad => encodeVexXmm 1#5 0#2 false false dst src1.toBitVec4 (.mem addr) 0x16#8
    | .movhpdLoad => encodeVexXmm 1#5 1#2 false false dst src1.toBitVec4 (.mem addr) 0x16#8
    | _ => none

  | .vexHalfMemStore op addr src =>
    match op with
    | .movlpsStore => encodeVexXmm 1#5 0#2 false false src 0#4 (.mem addr) 0x13#8
    | .movlpdStore => encodeVexXmm 1#5 1#2 false false src 0#4 (.mem addr) 0x13#8
    | .movhpsStore => encodeVexXmm 1#5 0#2 false false src 0#4 (.mem addr) 0x17#8
    | .movhpdStore => encodeVexXmm 1#5 1#2 false false src 0#4 (.mem addr) 0x17#8
    | _ => none

  | .vexBitwise w op isInt dst src1 src2 =>
    match isInt, op with
    | false, .andps  => encodeVexXmm 1#5 0#2 w.is256 false dst src1.toBitVec4 src2 0x54#8
    | false, .andpd  => encodeVexXmm 1#5 1#2 w.is256 false dst src1.toBitVec4 src2 0x54#8
    | false, .andnps => encodeVexXmm 1#5 0#2 w.is256 false dst src1.toBitVec4 src2 0x55#8
    | false, .andnpd => encodeVexXmm 1#5 1#2 w.is256 false dst src1.toBitVec4 src2 0x55#8
    | false, .orps   => encodeVexXmm 1#5 0#2 w.is256 false dst src1.toBitVec4 src2 0x56#8
    | false, .orpd   => encodeVexXmm 1#5 1#2 w.is256 false dst src1.toBitVec4 src2 0x56#8
    | false, .xorps  => encodeVexXmm 1#5 0#2 w.is256 false dst src1.toBitVec4 src2 0x57#8
    | false, .xorpd  => encodeVexXmm 1#5 1#2 w.is256 false dst src1.toBitVec4 src2 0x57#8
    | true,  .pand   => encodeVexXmm 1#5 1#2 w.is256 false dst src1.toBitVec4 src2 0xDB#8
    | true,  .pandn  => encodeVexXmm 1#5 1#2 w.is256 false dst src1.toBitVec4 src2 0xDF#8
    | true,  .por    => encodeVexXmm 1#5 1#2 w.is256 false dst src1.toBitVec4 src2 0xEB#8
    | true,  .pxor   => encodeVexXmm 1#5 1#2 w.is256 false dst src1.toBitVec4 src2 0xEF#8
    | _, _ => none

  | .vexTest w kind dst src =>
    let op : BitVec 8 :=
      match kind with
      | .vtestps => 0x0E#8
      | .vtestpd => 0x0F#8
      | .vptest  => 0x17#8
    encodeVexXmm 2#5 1#2 w.is256 false dst 0#4 src op

  | .vexMovmsk w kind dst src =>
    let (pp, op) : BitVec 2 × BitVec 8 :=
      match kind with
      | .vmovmskps => (0#2, 0x50#8)
      | .vmovmskpd => (1#2, 0x50#8)
      | .vpmovmskb => (1#2, 0xD7#8)
    encodeVexGpXmmRm 1#5 pp w.is256 false dst 0#4 (.xmm src) op

  | .vexPackedInt w op dst src1 src2 => do
    let op2 ← ssePackedIntOpCode op
    encodeVexXmm 1#5 1#2 w.is256 false dst src1.toBitVec4 src2 op2

  | .vexPackedIntExt w op dst src1 src2 =>
    match op with
    | .pabsb =>
      if src1 == .xmm0 then encodeVexXmm 2#5 1#2 w.is256 false dst 0#4 src2 0x1C#8 else none
    | .pabsw =>
      if src1 == .xmm0 then encodeVexXmm 2#5 1#2 w.is256 false dst 0#4 src2 0x1D#8 else none
    | .pabsd =>
      if src1 == .xmm0 then encodeVexXmm 2#5 1#2 w.is256 false dst 0#4 src2 0x1E#8 else none
    | _ =>
      match ssePackedIntExtOpCodes op with
      | [0x0F#8, op2]         => encodeVexXmm 1#5 1#2 w.is256 false dst src1.toBitVec4 src2 op2
      | [0x0F#8, 0x38#8, op3] => encodeVexXmm 2#5 1#2 w.is256 false dst src1.toBitVec4 src2 op3
      | _ => none

  | .vexShuffle w op dst src imm =>
    let pp : BitVec 2 :=
      match op with
      | .pshufd  => 1#2
      | .pshufhw => 2#2
      | .pshuflw => 3#2
    encodeVexXmm 1#5 pp w.is256 false dst 0#4 src 0x70#8 [imm]

  | .vexShiftImm w op dst src imm => do
    let (op2, regBits) : BitVec 8 × BitVec 3 ←
      match op with
      | .psrl .w16 => some (0x71#8, 2#3)
      | .psra .w16 => some (0x71#8, 4#3)
      | .psll .w16 => some (0x71#8, 6#3)
      | .psrl .d32 => some (0x72#8, 2#3)
      | .psra .d32 => some (0x72#8, 4#3)
      | .psll .d32 => some (0x72#8, 6#3)
      | .psrl .q64 => some (0x73#8, 2#3)
      | .psrldq    => some (0x73#8, 3#3)
      | .psll .q64 => some (0x73#8, 6#3)
      | .pslldq    => some (0x73#8, 7#3)
      | _ => none
    let (rexB, b3) := src.splitBits
    assembleVex3 .none false false false rexB 1#5 false dst.toBitVec4 w.is256 1#2
      op2 [mkModRM 3#2 regBits b3] [imm]

  | .vexShiftReg w op dst src1 src2 => do
    let op2 : BitVec 8 ←
      match op with
      | .psrl .w16 => some 0xD1#8
      | .psrl .d32 => some 0xD2#8
      | .psrl .q64 => some 0xD3#8
      | .psra .w16 => some 0xE1#8
      | .psra .d32 => some 0xE2#8
      | .psll .w16 => some 0xF1#8
      | .psll .d32 => some 0xF2#8
      | .psll .q64 => some 0xF3#8
      | _ => none
    encodeVexXmm 1#5 1#2 w.is256 false dst src1.toBitVec4 src2 op2

  | .vexVarShift w op dst src1 src2 =>
    let (vexW, op3) : Bool × BitVec 8 :=
      match op with
      | .vpsrlvd => (false, 0x45#8)
      | .vpsrlvq => (true,  0x45#8)
      | .vpsravd => (false, 0x46#8)
      | .vpsllvd => (false, 0x47#8)
      | .vpsllvq => (true,  0x47#8)
    encodeVexXmm 2#5 1#2 w.is256 vexW dst src1.toBitVec4 src2 op3

  | .vexPalignr w dst src1 src2 imm =>
    encodeVexXmm 3#5 1#2 w.is256 false dst src1.toBitVec4 src2 0x0F#8 [imm]

  | .vexBlendImm w op dst src1 src2 imm =>
    let op3 : BitVec 8 :=
      match op with
      | .vpblendd => 0x02#8
      | .vblendps => 0x0C#8
      | .vblendpd => 0x0D#8
      | .vpblendw => 0x0E#8
    encodeVexXmm 3#5 1#2 w.is256 false dst src1.toBitVec4 src2 op3 [imm]

  | .vexBlendVar w op dst src1 src2 mask =>
    let op3 : BitVec 8 :=
      match op with
      | .vblendvps => 0x4A#8
      | .vblendvpd => 0x4B#8
      | .vpblendvb => 0x4C#8
    let imm : BitVec 8 := (mask.toBitVec4.zeroExtend 8) <<< 4
    encodeVexXmm 3#5 1#2 w.is256 false dst src1.toBitVec4 src2 op3 [imm]

  | .vexPmovExt w op dst src =>
    encodeVexXmm 2#5 1#2 w.is256 false dst 0#4 src (ssePmovExtOpCode op)

  | .vexPinsr ew dst src1 src2 imm =>
    match ew with
    | .b8  => encodeVexXmmGpRm 3#5 1#2 false false dst src1.toBitVec4 src2 0x20#8 [imm]
    | .w16 => encodeVexXmmGpRm 1#5 1#2 false false dst src1.toBitVec4 src2 0xC4#8 [imm]
    | .d32 => encodeVexXmmGpRm 3#5 1#2 false false dst src1.toBitVec4 src2 0x22#8 [imm]
    | .q64 => encodeVexXmmGpRm 3#5 1#2 false true  dst src1.toBitVec4 src2 0x22#8 [imm]

  | .vexPextr ew dst src imm =>
    match ew with
    | .b8  => encodeVexXmmGpRm 3#5 1#2 false false src 0#4 dst 0x14#8 [imm]
    | .w16 => encodeVexXmmGpRm 3#5 1#2 false false src 0#4 dst 0x15#8 [imm]
    | .d32 => encodeVexXmmGpRm 3#5 1#2 false false src 0#4 dst 0x16#8 [imm]
    | .q64 => encodeVexXmmGpRm 3#5 1#2 false true  src 0#4 dst 0x16#8 [imm]

  | .vexInsertps dst src1 src2 imm =>
    encodeVexXmm 3#5 1#2 false false dst src1.toBitVec4 src2 0x21#8 [imm]

  | .vexExtractps dst src imm =>
    encodeVexXmmGpRm 3#5 1#2 false false src 0#4 dst 0x17#8 [imm]

  | .vexBroadcast w op dst src =>
    match op with
    | .vbroadcastss   => encodeVexXmm 2#5 1#2 w.is256 false dst 0#4 src 0x18#8
    | .vbroadcastsd   =>
      if w == .w256 then encodeVexXmm 2#5 1#2 true false dst 0#4 src 0x19#8 else none
    | .vbroadcastf128 =>
      if w == .w256 then
        match src with
        | .mem addr => encodeVexXmm 2#5 1#2 true false dst 0#4 (.mem addr) 0x1A#8
        | .xmm _    => none
      else none
    | .vpbroadcastd   => encodeVexXmm 2#5 1#2 w.is256 false dst 0#4 src 0x58#8
    | .vpbroadcastq   => encodeVexXmm 2#5 1#2 w.is256 false dst 0#4 src 0x59#8
    | .vbroadcasti128 =>
      if w == .w256 then
        match src with
        | .mem addr => encodeVexXmm 2#5 1#2 true false dst 0#4 (.mem addr) 0x5A#8
        | .xmm _    => none
      else none
    | .vpbroadcastb   => encodeVexXmm 2#5 1#2 w.is256 false dst 0#4 src 0x78#8
    | .vpbroadcastw   => encodeVexXmm 2#5 1#2 w.is256 false dst 0#4 src 0x79#8

  | .vexInsert128 isInt dst src1 src2 imm =>
    encodeVexXmm 3#5 1#2 true false dst src1.toBitVec4 src2 (if isInt then 0x38#8 else 0x18#8) [imm]

  | .vexExtract128 isInt dst src imm =>
    encodeVexXmm 3#5 1#2 true false src 0#4 dst (if isInt then 0x39#8 else 0x19#8) [imm]

  | .vexPerm2x128 isInt dst src1 src2 imm =>
    encodeVexXmm 3#5 1#2 true false dst src1.toBitVec4 src2 (if isInt then 0x46#8 else 0x06#8) [imm]

  | .vexPerm w op dst src1 src2 imm =>
    match op with
    | .vpermilpsVar =>
      if imm == 0#8 then encodeVexXmm 2#5 1#2 w.is256 false dst src1.toBitVec4 src2 0x0C#8 else none
    | .vpermilpdVar =>
      if imm == 0#8 then encodeVexXmm 2#5 1#2 w.is256 false dst src1.toBitVec4 src2 0x0D#8 else none
    | .vpermps =>
      if w == .w256 && imm == 0#8 then
        encodeVexXmm 2#5 1#2 true false dst src1.toBitVec4 src2 0x16#8
      else none
    | .vpermd =>
      if w == .w256 && imm == 0#8 then
        encodeVexXmm 2#5 1#2 true false dst src1.toBitVec4 src2 0x36#8
      else none
    | .vpermq =>
      if w == .w256 && src1 == .xmm0 then
        encodeVexXmm 3#5 1#2 true true dst 0#4 src2 0x00#8 [imm]
      else none
    | .vpermpd =>
      if w == .w256 && src1 == .xmm0 then
        encodeVexXmm 3#5 1#2 true true dst 0#4 src2 0x01#8 [imm]
      else none
    | .vpermilpsImm =>
      if src1 == .xmm0 then encodeVexXmm 3#5 1#2 w.is256 false dst 0#4 src2 0x04#8 [imm] else none
    | .vpermilpdImm =>
      if src1 == .xmm0 then encodeVexXmm 3#5 1#2 w.is256 false dst 0#4 src2 0x05#8 [imm] else none

  | .vexShufFp w isPd dst src1 src2 imm =>
    encodeVexXmm 1#5 (if isPd then 1#2 else 0#2) w.is256 false dst src1.toBitVec4 src2 0xC6#8 [imm]

  | .vexFpLane w op dst src1 src2 =>
    match op with
    | .movhlps =>
      if w == .w128 then
        match src2 with
        | .xmm _ => encodeVexXmm 1#5 0#2 false false dst src1.toBitVec4 src2 0x12#8
        | .mem _ => none
      else none
    | .movlhps =>
      if w == .w128 then
        match src2 with
        | .xmm _ => encodeVexXmm 1#5 0#2 false false dst src1.toBitVec4 src2 0x16#8
        | .mem _ => none
      else none
    | .unpcklps => encodeVexXmm 1#5 0#2 w.is256 false dst src1.toBitVec4 src2 0x14#8
    | .unpcklpd => encodeVexXmm 1#5 1#2 w.is256 false dst src1.toBitVec4 src2 0x14#8
    | .unpckhps => encodeVexXmm 1#5 0#2 w.is256 false dst src1.toBitVec4 src2 0x15#8
    | .unpckhpd => encodeVexXmm 1#5 1#2 w.is256 false dst src1.toBitVec4 src2 0x15#8
    | .movsldup =>
      if src1 == .xmm0 then encodeVexXmm 1#5 2#2 w.is256 false dst 0#4 src2 0x12#8 else none
    | .movddup  =>
      if src1 == .xmm0 then encodeVexXmm 1#5 3#2 w.is256 false dst 0#4 src2 0x12#8 else none
    | .movshdup =>
      if src1 == .xmm0 then encodeVexXmm 1#5 2#2 w.is256 false dst 0#4 src2 0x16#8 else none

  | .vexMaskmovLoad w kind dst mask addr =>
    let (vexW, op3) : Bool × BitVec 8 :=
      match kind with
      | .ps => (false, 0x2C#8)
      | .pd => (false, 0x2D#8)
      | .d  => (false, 0x8C#8)
      | .q  => (true,  0x8C#8)
    encodeVexXmm 2#5 1#2 w.is256 vexW dst mask.toBitVec4 (.mem addr) op3

  | .vexMaskmovStore w kind addr mask src =>
    let (vexW, op3) : Bool × BitVec 8 :=
      match kind with
      | .ps => (false, 0x2E#8)
      | .pd => (false, 0x2F#8)
      | .d  => (false, 0x8E#8)
      | .q  => (true,  0x8E#8)
    encodeVexXmm 2#5 1#2 w.is256 vexW src mask.toBitVec4 (.mem addr) op3

  | .vexScalarFp op isSd dst src1 src2 =>
    encodeVexXmm 1#5 (if isSd then 3#2 else 2#2) false false dst src1.toBitVec4 src2
      (ssePackedFpOpCode op)

  | .vexScalarFpCmp isSd dst src1 src2 imm =>
    encodeVexXmm 1#5 (if isSd then 3#2 else 2#2) false false dst src1.toBitVec4 src2 0xC2#8 [imm]

  | .vexUcomi isSd isComi dst src =>
    encodeVexXmm 1#5 (if isSd then 1#2 else 0#2) false false dst 0#4 src
      (if isComi then 0x2F#8 else 0x2E#8)

  | .vexScalarCvt op dst src1 src2 =>
    let pp : BitVec 2 := match op with | .cvtss2sd => 2#2 | .cvtsd2ss => 3#2
    encodeVexXmm 1#5 pp false false dst src1.toBitVec4 src2 0x5A#8

  | .vexCvtFpToGp isSd trunc dstSz dst src =>
    match dstSz with
    | .D32 | .Q64 =>
      encodeVexGpXmmRm 1#5 (if isSd then 3#2 else 2#2) false (dstSz == .Q64) dst 0#4 src
        (if trunc then 0x2C#8 else 0x2D#8)
    | _ => none

  | .vexCvtGpToFp isSd srcSz dst src1 src2 =>
    match srcSz with
    | .D32 | .Q64 =>
      encodeVexXmmGpRm 1#5 (if isSd then 3#2 else 2#2) false (srcSz == .Q64) dst src1.toBitVec4
        src2 0x2A#8
    | _ => none

  | .vexPackedFp w op fpW dst src1 src2 =>
    let pp : BitVec 2 := match fpW with | .ps => 0#2 | .pd => 1#2
    match op with
    | .sqrt =>
      if src1 == .xmm0 then encodeVexXmm 1#5 pp w.is256 false dst 0#4 src2 0x51#8 else none
    | _ =>
      encodeVexXmm 1#5 pp w.is256 false dst src1.toBitVec4 src2 (ssePackedFpOpCode op)

  | .vexPackedFpCmp w fpW dst src1 src2 imm =>
    let pp : BitVec 2 := match fpW with | .ps => 0#2 | .pd => 1#2
    encodeVexXmm 1#5 pp w.is256 false dst src1.toBitVec4 src2 0xC2#8 [imm]

  | .vexCvt w op dst src =>
    let (pp, op2) : BitVec 2 × BitVec 8 :=
      match op with
      | .cvtps2pd  => (0#2, 0x5A#8)
      | .cvtpd2ps  => (1#2, 0x5A#8)
      | .cvtdq2ps  => (0#2, 0x5B#8)
      | .cvtps2dq  => (1#2, 0x5B#8)
      | .cvttps2dq => (2#2, 0x5B#8)
      | .cvttpd2dq => (1#2, 0xE6#8)
      | .cvtdq2pd  => (2#2, 0xE6#8)
      | .cvtpd2dq  => (3#2, 0xE6#8)
    encodeVexXmm 1#5 pp w.is256 false dst 0#4 src op2

  | .vexRound w kind dst src1 src2 imm =>
    match kind with
    | .roundps =>
      if src1 == .xmm0 then encodeVexXmm 3#5 1#2 w.is256 false dst 0#4 src2 0x08#8 [imm] else none
    | .roundpd =>
      if src1 == .xmm0 then encodeVexXmm 3#5 1#2 w.is256 false dst 0#4 src2 0x09#8 [imm] else none
    | .roundss =>
      if w == .w128 then
        encodeVexXmm 3#5 1#2 false false dst src1.toBitVec4 src2 0x0A#8 [imm]
      else none
    | .roundsd =>
      if w == .w128 then
        encodeVexXmm 3#5 1#2 false false dst src1.toBitVec4 src2 0x0B#8 [imm]
      else none

  | .vcvtph2ps w dst src =>
    encodeVexXmm 2#5 1#2 w.is256 false dst 0#4 src 0x13#8

  | .vcvtps2ph w dst src imm =>
    encodeVexXmm 3#5 1#2 w.is256 false src 0#4 dst 0x1D#8 [imm]

  | .vexFma kind order shape dst src1 src2 => do
    let isScalar := shape == .ss || shape == .sd
    let l := shape == .ps256 || shape == .pd256
    let vexW := shape == .sd || shape == .pd128 || shape == .pd256
    let hi : BitVec 8 :=
      match order with
      | .o132 => 0x90#8
      | .o213 => 0xA0#8
      | .o231 => 0xB0#8
    let lo : BitVec 8 ←
      match kind, isScalar with
      | .fmaddsub, false => some 0x06#8
      | .fmsubadd, false => some 0x07#8
      | .fmadd,    false => some 0x08#8
      | .fmadd,    true  => some 0x09#8
      | .fmsub,    false => some 0x0A#8
      | .fmsub,    true  => some 0x0B#8
      | .fnmadd,   false => some 0x0C#8
      | .fnmadd,   true  => some 0x0D#8
      | .fnmsub,   false => some 0x0E#8
      | .fnmsub,   true  => some 0x0F#8
      | _,         true  => none
    encodeVexXmm 2#5 1#2 l vexW dst src1.toBitVec4 src2 (hi ||| lo)

  | .aesRound op dst src =>
    let op3 : BitVec 8 :=
      match op with
      | .enc     => 0xDC#8
      | .encLast => 0xDD#8
      | .dec     => 0xDE#8
      | .decLast => 0xDF#8
    encodeXmmRegRmMap .p66 [0x0F#8, 0x38#8, op3] dst src

  | .aesImc dst src =>
    encodeXmmRegRmMap .p66 [0x0F#8, 0x38#8, 0xDB#8] dst src

  | .aesKeygenAssist dst src imm =>
    encodeXmmRegRmMap .p66 [0x0F#8, 0x3A#8, 0xDF#8] dst src (imm := [imm])

  | .vaesRound w op dst src1 src2 =>
    let op3 : BitVec 8 :=
      match op with
      | .enc     => 0xDC#8
      | .encLast => 0xDD#8
      | .dec     => 0xDE#8
      | .decLast => 0xDF#8
    encodeVexXmm 2#5 1#2 w.is256 false dst src1.toBitVec4 src2 op3

  | .vaesImc dst src =>
    encodeVexXmm 2#5 1#2 false false dst 0#4 src 0xDB#8

  | .vaesKeygenAssist dst src imm =>
    encodeVexXmm 3#5 1#2 false false dst 0#4 src 0xDF#8 [imm]

  | .pclmulqdq dst src imm =>
    encodeXmmRegRmMap .p66 [0x0F#8, 0x3A#8, 0x44#8] dst src (imm := [imm])

  | .vpclmulqdq w dst src1 src2 imm =>
    encodeVexXmm 3#5 1#2 w.is256 false dst src1.toBitVec4 src2 0x44#8 [imm]

  | .shaOp op dst src =>
    let op3 : BitVec 8 :=
      match op with
      | .sha1NextE   => 0xC8#8
      | .sha1Msg1    => 0xC9#8
      | .sha1Msg2    => 0xCA#8
      | .sha256Rnds2 => 0xCB#8
      | .sha256Msg1  => 0xCC#8
      | .sha256Msg2  => 0xCD#8
    encodeXmmRegRmMap .none [0x0F#8, 0x38#8, op3] dst src

  | .sha1Rnds4 dst src imm =>
    encodeXmmRegRmMap .none [0x0F#8, 0x3A#8, 0xCC#8] dst src (imm := [imm])

  | .gf2p8Affine op dst src imm =>
    let op3 : BitVec 8 :=
      match op with
      | .affine    => 0xCE#8
      | .affineInv => 0xCF#8
    encodeXmmRegRmMap .p66 [0x0F#8, 0x3A#8, op3] dst src (imm := [imm])

  | .gf2p8Mul dst src =>
    encodeXmmRegRmMap .p66 [0x0F#8, 0x38#8, 0xCF#8] dst src

  | .vgf2p8Affine w op dst src1 src2 imm =>
    let op3 : BitVec 8 :=
      match op with
      | .affine    => 0xCE#8
      | .affineInv => 0xCF#8
    encodeVexXmm 3#5 1#2 w.is256 true dst src1.toBitVec4 src2 op3 [imm]

  | .vgf2p8Mul w dst src1 src2 =>
    encodeVexXmm 2#5 1#2 w.is256 false dst src1.toBitVec4 src2 0xCF#8

  | .rdrand sz dst => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexB, b3) := dst.splitBits
    assemble { has66 := has66, rexW := rexW, rexB := rexB }
      [0x0F#8, 0xC7#8] [mkModRM 3#2 6#3 b3] []

  | .rdseed sz dst => do
    let (has66, rexW) ← gpSizePfx sz
    let (rexB, b3) := dst.splitBits
    assemble { has66 := has66, rexW := rexW, rexB := rexB }
      [0x0F#8, 0xC7#8] [mkModRM 3#2 7#3 b3] []

  | .rdtsc =>
    some [0x0F#8, 0x31#8]

  | .rdtscp =>
    some [0x0F#8, 0x01#8, 0xF9#8]

  | .cacheFlush kind addr => do
    let (has66, regBits) : Bool × BitVec 3 :=
      match kind with
      | .clflush    => (false, 7#3)
      | .clflushopt => (true,  7#3)
      | .clwb       => (true,  6#3)
    let m ← encodeMemModRM regBits addr
    assemble (mkPfx m (has66 := has66)) [0x0F#8, 0xAE#8] m.bytes []

  -- AVX-512 VEX opmask instructions (`KMOV*`, `KAND*`/`KOR*`/`KXNOR*`/`KXOR*`/`KADD*`, `KNOT*`,
  -- `KSHIFTL*`/`KSHIFTR*`, `KORTEST*`/`KTEST*`)
  | .opmaskMov sz dst src =>
    match dst, src with
    | .kreg kd, .kreg ks =>
      let (pp, w) := opmaskSizeEnc sz
      assembleVex3 .none false false false false 1#5 w 0#4 false pp 0x90#8
        [mkModRM 3#2 kd.toBitVec3 ks.toBitVec3] []
    | .kreg kd, .mem addr => do
      let (pp, w) := opmaskSizeEnc sz
      let m ← encodeMemModRM kd.toBitVec3 addr
      assembleVex3 m.seg m.addr32 false m.rexX m.rexB 1#5 w 0#4 false pp 0x90#8 m.bytes []
    | .mem addr, .kreg ks => do
      let (pp, w) := opmaskSizeEnc sz
      let m ← encodeMemModRM ks.toBitVec3 addr
      assembleVex3 m.seg m.addr32 false m.rexX m.rexB 1#5 w 0#4 false pp 0x91#8 m.bytes []
    | .kreg kd, .gpr rs =>
      let (pp, w) := opmaskGprSizeEnc sz
      let (rexB, b3) := rs.splitBits
      assembleVex3 .none false false false rexB 1#5 w 0#4 false pp 0x92#8
        [mkModRM 3#2 kd.toBitVec3 b3] []
    | .gpr rd, .kreg ks =>
      let (pp, w) := opmaskGprSizeEnc sz
      let (rexR, r3) := rd.splitBits
      assembleVex3 .none false rexR false false 1#5 w 0#4 false pp 0x93#8
        [mkModRM 3#2 r3 ks.toBitVec3] []
    | _, _ => none

  | .opmaskBin op sz dst src1 src2 =>
    let (pp, w) := opmaskSizeEnc sz
    let opByte : BitVec 8 :=
      match op with
      | .kand  => 0x41#8
      | .kandn => 0x42#8
      | .kor   => 0x45#8
      | .kxnor => 0x46#8
      | .kxor  => 0x47#8
      | .kadd  => 0x4A#8
    assembleVex3 .none false false false false 1#5 w (src1.toBitVec3.zeroExtend 4) true pp opByte
      [mkModRM 3#2 dst.toBitVec3 src2.toBitVec3] []

  | .opmaskNot sz dst src =>
    let (pp, w) := opmaskSizeEnc sz
    assembleVex3 .none false false false false 1#5 w 0#4 false pp 0x44#8
      [mkModRM 3#2 dst.toBitVec3 src.toBitVec3] []

  | .opmaskShift op sz dst src imm =>
    let (opByte, w) : BitVec 8 × Bool :=
      match op, sz with
      | .kshiftr, .B8  => (0x30#8, false)
      | .kshiftr, .W16 => (0x30#8, true)
      | .kshiftr, .D32 => (0x31#8, false)
      | .kshiftr, .Q64 => (0x31#8, true)
      | .kshiftl, .B8  => (0x32#8, false)
      | .kshiftl, .W16 => (0x32#8, true)
      | .kshiftl, .D32 => (0x33#8, false)
      | .kshiftl, .Q64 => (0x33#8, true)
    assembleVex3 .none false false false false 3#5 w 0#4 false 1#2 opByte
      [mkModRM 3#2 dst.toBitVec3 src.toBitVec3] [imm]

  | .opmaskTest op sz src1 src2 =>
    let (pp, w) := opmaskSizeEnc sz
    let opByte : BitVec 8 :=
      match op with
      | .kortest => 0x98#8
      | .ktest   => 0x99#8
    assembleVex3 .none false false false false 1#5 w 0#4 false pp opByte
      [mkModRM 3#2 src1.toBitVec3 src2.toBitVec3] []

  -- EVEX 128/256/512-bit integer, permute, mask, and crypto instructions
  | .evexMove kind w dst src mask => do
    let (pp, wBit) ←
      match kind with
      | .vmovdqa .d32 => some (1#2, false)
      | .vmovdqa .q64 => some (1#2, true)
      | .vmovdqa _    => none
      | .vmovdqu .d32 => some (2#2, false)
      | .vmovdqu .q64 => some (2#2, true)
      | .vmovdqu .b8  => some (3#2, false)
      | .vmovdqu .w16 => some (3#2, true)
    match dst, src with
    | .reg zd, src =>
      encodeEvexZmm 1#2 pp wBit w .fullMem zd .zmm0 src mask 0x6F#8
    | .mem addr, .reg zs =>
      if mask.zeroing then none
      else encodeEvexZmm 1#2 pp wBit w .fullMem zs .zmm0 (.mem addr) mask 0x7F#8
    | .mem _, .mem _ => none

  | .evexMovGpr toVec isQ zreg rm => do
    let (r', r, r3) := zreg.splitBits
    let scale := if isQ then 8 else 4
    let m ←
      match rm with
      | .mem addr => encodeEvexMemModRM scale r3 addr
      | .reg gr =>
        let (rexB, b3) := gr.splitBits
        some { rexB := rexB, bytes := [mkModRM 3#2 r3 b3] }
      | .reg8 _ => none
    let opByte : BitVec 8 := if toVec then 0x6E#8 else 0x7E#8
    assembleEvex m.seg m.addr32 r m.rexX m.rexB r' 1#2 isQ 0#4 1#2 false 0#2 false false 0#3
      opByte m.bytes []

  | .evexMovq dst src =>
    match dst, src with
    | .reg zd, src =>
      encodeEvexZmm 1#2 2#2 true .w128 (.tuple1Scalar 8) zd .zmm0 src {} 0x7E#8 [] false
    | .mem addr, .reg zs =>
      encodeEvexZmm 1#2 1#2 true .w128 (.tuple1Scalar 8) zs .zmm0 (.mem addr) {} 0xD6#8 [] false
    | .mem _, .mem _ => none

  | .evexUnary op w dst src imm mask =>
    match op with
    | .vshiftImm sop =>
      match sop with
      | .psrl .w16 => encodeEvexExtZmm 1#2 1#2 false w .fullMem  2#3 dst src mask 0x71#8 [imm]
      | .psra .w16 => encodeEvexExtZmm 1#2 1#2 false w .fullMem  4#3 dst src mask 0x71#8 [imm]
      | .psll .w16 => encodeEvexExtZmm 1#2 1#2 false w .fullMem  6#3 dst src mask 0x71#8 [imm]
      | .psrl .d32 => encodeEvexExtZmm 1#2 1#2 false w (.full 4) 2#3 dst src mask 0x72#8 [imm]
      | .psra .d32 => encodeEvexExtZmm 1#2 1#2 false w (.full 4) 4#3 dst src mask 0x72#8 [imm]
      | .psra .q64 => encodeEvexExtZmm 1#2 1#2 true  w (.full 8) 4#3 dst src mask 0x72#8 [imm]
      | .psll .d32 => encodeEvexExtZmm 1#2 1#2 false w (.full 4) 6#3 dst src mask 0x72#8 [imm]
      | .psrl .q64 => encodeEvexExtZmm 1#2 1#2 true  w (.full 8) 2#3 dst src mask 0x73#8 [imm]
      | .psll .q64 => encodeEvexExtZmm 1#2 1#2 true  w (.full 8) 6#3 dst src mask 0x73#8 [imm]
      | .psrldq    => encodeEvexExtZmm 1#2 1#2 false w .fullMem  3#3 dst src mask 0x73#8 [imm] false
      | .pslldq    => encodeEvexExtZmm 1#2 1#2 false w .fullMem  7#3 dst src mask 0x73#8 [imm] false
      | _          => none
    | .vrotImm left isQ =>
      let regExt : BitVec 3 := if left then 1#3 else 0#3
      let tup : EvexTuple := .full (if isQ then 8 else 4)
      encodeEvexExtZmm 1#2 1#2 isQ w tup regExt dst src mask 0x72#8 [imm]
    | .vpshuf sop =>
      match sop with
      | .pshufd  => encodeEvexZmm 1#2 1#2 false w (.full 4) dst .zmm0 src mask 0x70#8 [imm]
      | .pshufhw => encodeEvexZmm 1#2 2#2 false w .fullMem  dst .zmm0 src mask 0x70#8 [imm]
      | .pshuflw => encodeEvexZmm 1#2 3#2 false w .fullMem  dst .zmm0 src mask 0x70#8 [imm]
    | .vpermqImm =>
      if w == .w128 then none
      else encodeEvexZmm 3#2 1#2 true w (.full 8) dst .zmm0 src mask 0x00#8 [imm]
    | .vpabs sz =>
      if imm != 0#8 then none
      else match sz with
      | .b8  => encodeEvexZmm 2#2 1#2 false w .fullMem  dst .zmm0 src mask 0x1C#8
      | .w16 => encodeEvexZmm 2#2 1#2 false w .fullMem  dst .zmm0 src mask 0x1D#8
      | .d32 => encodeEvexZmm 2#2 1#2 false w (.full 4) dst .zmm0 src mask 0x1E#8
      | .q64 => encodeEvexZmm 2#2 1#2 true  w (.full 8) dst .zmm0 src mask 0x1F#8
    | .vplzcnt sz =>
      if imm != 0#8 then none
      else match sz with
      | .d32 => encodeEvexZmm 2#2 1#2 false w (.full 4) dst .zmm0 src mask 0x44#8
      | .q64 => encodeEvexZmm 2#2 1#2 true  w (.full 8) dst .zmm0 src mask 0x44#8
      | _    => none
    | .vpopcnt sz =>
      if imm != 0#8 then none
      else match sz with
      | .b8  => encodeEvexZmm 2#2 1#2 false w .fullMem  dst .zmm0 src mask 0x54#8
      | .w16 => encodeEvexZmm 2#2 1#2 true  w .fullMem  dst .zmm0 src mask 0x54#8
      | .d32 => encodeEvexZmm 2#2 1#2 false w (.full 4) dst .zmm0 src mask 0x55#8
      | .q64 => encodeEvexZmm 2#2 1#2 true  w (.full 8) dst .zmm0 src mask 0x55#8
    | .vpmovExt ext =>
      if imm != 0#8 then none
      else encodeEvexZmm 2#2 1#2 false w (evexPmovExtTuple ext) dst .zmm0 src mask
        (ssePmovExtOpCode ext)

  | .evexBin op w dst src1 src2 mask =>
    let enc (mm : BitVec 2) (wBit : Bool) (tup : EvexTuple) (opByte : BitVec 8)
        (allowMask : Bool := true) : Option (List (BitVec 8)) :=
      encodeEvexZmm mm 1#2 wBit w tup dst src1 src2 mask opByte [] allowMask
    match op with
    | .vpadd .b8  => enc 1#2 false .fullMem  0xFC#8
    | .vpadd .w16 => enc 1#2 false .fullMem  0xFD#8
    | .vpadd .d32 => enc 1#2 false (.full 4) 0xFE#8
    | .vpadd .q64 => enc 1#2 true  (.full 8) 0xD4#8
    | .vpsub .b8  => enc 1#2 false .fullMem  0xF8#8
    | .vpsub .w16 => enc 1#2 false .fullMem  0xF9#8
    | .vpsub .d32 => enc 1#2 false (.full 4) 0xFA#8
    | .vpsub .q64 => enc 1#2 true  (.full 8) 0xFB#8
    | .vpadds .b8  => enc 1#2 false .fullMem 0xEC#8
    | .vpadds .w16 => enc 1#2 false .fullMem 0xED#8
    | .vpadds _    => none
    | .vpaddus .b8  => enc 1#2 false .fullMem 0xDC#8
    | .vpaddus .w16 => enc 1#2 false .fullMem 0xDD#8
    | .vpaddus _    => none
    | .vpsubs .b8  => enc 1#2 false .fullMem 0xE8#8
    | .vpsubs .w16 => enc 1#2 false .fullMem 0xE9#8
    | .vpsubs _    => none
    | .vpsubus .b8  => enc 1#2 false .fullMem 0xD8#8
    | .vpsubus .w16 => enc 1#2 false .fullMem 0xD9#8
    | .vpsubus _    => none
    | .vpavg .b8  => enc 1#2 false .fullMem 0xE0#8
    | .vpavg .w16 => enc 1#2 false .fullMem 0xE3#8
    | .vpavg _    => none
    | .vpand isQ  => enc 1#2 isQ (.full (if isQ then 8 else 4)) 0xDB#8
    | .vpandn isQ => enc 1#2 isQ (.full (if isQ then 8 else 4)) 0xDF#8
    | .vpor isQ   => enc 1#2 isQ (.full (if isQ then 8 else 4)) 0xEB#8
    | .vpxor isQ  => enc 1#2 isQ (.full (if isQ then 8 else 4)) 0xEF#8
    | .vpmullw    => enc 1#2 false .fullMem  0xD5#8
    | .vpmulld    => enc 2#2 false (.full 4) 0x40#8
    | .vpmullq    => enc 2#2 true  (.full 8) 0x40#8
    | .vpmulhw    => enc 1#2 false .fullMem  0xE5#8
    | .vpmulhuw   => enc 1#2 false .fullMem  0xE4#8
    | .vpmulhrsw  => enc 2#2 false .fullMem  0x0B#8
    | .vpmuldq    => enc 2#2 true  (.full 8) 0x28#8
    | .vpmuludq   => enc 1#2 true  (.full 8) 0xF4#8
    | .vpmaddwd   => enc 1#2 false .fullMem  0xF5#8
    | .vpmaddubsw => enc 2#2 false .fullMem  0x04#8
    | .vpmins .b8  => enc 2#2 false .fullMem  0x38#8
    | .vpmins .w16 => enc 1#2 false .fullMem  0xEA#8
    | .vpmins .d32 => enc 2#2 false (.full 4) 0x39#8
    | .vpmins .q64 => enc 2#2 true  (.full 8) 0x39#8
    | .vpminu .b8  => enc 1#2 false .fullMem  0xDA#8
    | .vpminu .w16 => enc 2#2 false .fullMem  0x3A#8
    | .vpminu .d32 => enc 2#2 false (.full 4) 0x3B#8
    | .vpminu .q64 => enc 2#2 true  (.full 8) 0x3B#8
    | .vpmaxs .b8  => enc 2#2 false .fullMem  0x3C#8
    | .vpmaxs .w16 => enc 1#2 false .fullMem  0xEE#8
    | .vpmaxs .d32 => enc 2#2 false (.full 4) 0x3D#8
    | .vpmaxs .q64 => enc 2#2 true  (.full 8) 0x3D#8
    | .vpmaxu .b8  => enc 1#2 false .fullMem  0xDE#8
    | .vpmaxu .w16 => enc 2#2 false .fullMem  0x3E#8
    | .vpmaxu .d32 => enc 2#2 false (.full 4) 0x3F#8
    | .vpmaxu .q64 => enc 2#2 true  (.full 8) 0x3F#8
    | .vpsadbw     => enc 1#2 false .fullMem  0xF6#8 false
    | .vshiftReg (.psrl .w16) => enc 1#2 false .mem128 0xD1#8
    | .vshiftReg (.psrl .d32) => enc 1#2 false .mem128 0xD2#8
    | .vshiftReg (.psrl .q64) => enc 1#2 true  .mem128 0xD3#8
    | .vshiftReg (.psra .w16) => enc 1#2 false .mem128 0xE1#8
    | .vshiftReg (.psra .d32) => enc 1#2 false .mem128 0xE2#8
    | .vshiftReg (.psra .q64) => enc 1#2 true  .mem128 0xE2#8
    | .vshiftReg (.psll .w16) => enc 1#2 false .mem128 0xF1#8
    | .vshiftReg (.psll .d32) => enc 1#2 false .mem128 0xF2#8
    | .vshiftReg (.psll .q64) => enc 1#2 true  .mem128 0xF3#8
    | .vshiftReg _            => none
    | .vvarShift .srl .w16 => enc 2#2 true  .fullMem  0x10#8
    | .vvarShift .sra .w16 => enc 2#2 true  .fullMem  0x11#8
    | .vvarShift .sll .w16 => enc 2#2 true  .fullMem  0x12#8
    | .vvarShift .ror .d32 => enc 2#2 false (.full 4) 0x14#8
    | .vvarShift .ror .q64 => enc 2#2 true  (.full 8) 0x14#8
    | .vvarShift .rol .d32 => enc 2#2 false (.full 4) 0x15#8
    | .vvarShift .rol .q64 => enc 2#2 true  (.full 8) 0x15#8
    | .vvarShift .srl .d32 => enc 2#2 false (.full 4) 0x45#8
    | .vvarShift .srl .q64 => enc 2#2 true  (.full 8) 0x45#8
    | .vvarShift .sra .d32 => enc 2#2 false (.full 4) 0x46#8
    | .vvarShift .sra .q64 => enc 2#2 true  (.full 8) 0x46#8
    | .vvarShift .sll .d32 => enc 2#2 false (.full 4) 0x47#8
    | .vvarShift .sll .q64 => enc 2#2 true  (.full 8) 0x47#8
    | .vvarShift _ _       => none
    | .vpunpckl .b8  => enc 1#2 false .fullMem  0x60#8
    | .vpunpckl .w16 => enc 1#2 false .fullMem  0x61#8
    | .vpunpckl .d32 => enc 1#2 false (.full 4) 0x62#8
    | .vpunpckl .q64 => enc 1#2 true  (.full 8) 0x6C#8
    | .vpunpckh .b8  => enc 1#2 false .fullMem  0x68#8
    | .vpunpckh .w16 => enc 1#2 false .fullMem  0x69#8
    | .vpunpckh .d32 => enc 1#2 false (.full 4) 0x6A#8
    | .vpunpckh .q64 => enc 1#2 true  (.full 8) 0x6D#8
    | .vpacksswb => enc 1#2 false .fullMem  0x63#8
    | .vpackssdw => enc 1#2 false (.full 4) 0x6B#8
    | .vpackuswb => enc 1#2 false .fullMem  0x67#8
    | .vpackusdw => enc 2#2 false (.full 4) 0x2B#8
    | .vpshufb   => enc 2#2 false .fullMem  0x00#8
    | .vpblendm .b8  => enc 2#2 false .fullMem  0x66#8
    | .vpblendm .w16 => enc 2#2 true  .fullMem  0x66#8
    | .vpblendm .d32 => enc 2#2 false (.full 4) 0x64#8
    | .vpblendm .q64 => enc 2#2 true  (.full 8) 0x64#8
    | .vperm .b8  => enc 2#2 false .fullMem 0x8D#8
    | .vperm .w16 => enc 2#2 true  .fullMem 0x8D#8
    | .vperm .d32 => if w == .w128 then none else enc 2#2 false (.full 4) 0x36#8
    | .vperm .q64 => if w == .w128 then none else enc 2#2 true  (.full 8) 0x36#8
    | .vaes .enc     => enc 2#2 false .fullMem 0xDC#8 false
    | .vaes .encLast => enc 2#2 false .fullMem 0xDD#8 false
    | .vaes .dec     => enc 2#2 false .fullMem 0xDE#8 false
    | .vaes .decLast => enc 2#2 false .fullMem 0xDF#8 false
    | .vgf2p8mulb    => enc 2#2 false .fullMem 0xCF#8

  | .evexBinImm op w dst src1 src2 imm mask =>
    let enc (wBit : Bool) (tup : EvexTuple) (opByte : BitVec 8)
        (allowMask : Bool := true) : Option (List (BitVec 8)) :=
      encodeEvexZmm 3#2 1#2 wBit w tup dst src1 src2 mask opByte [imm] allowMask
    match op with
    | .vpalignr    => enc false .fullMem 0x0F#8
    | .valign isQ  => enc isQ (.full (if isQ then 8 else 4)) 0x03#8
    | .vshufi isQ  =>
      if w == .w128 then none else enc isQ (.full (if isQ then 8 else 4)) 0x43#8
    | .vpshld .w16 => enc true  .fullMem  0x70#8
    | .vpshld .d32 => enc false (.full 4) 0x71#8
    | .vpshld .q64 => enc true  (.full 8) 0x71#8
    | .vpshld .b8  => none
    | .vpshrd .w16 => enc true  .fullMem  0x72#8
    | .vpshrd .d32 => enc false (.full 4) 0x73#8
    | .vpshrd .q64 => enc true  (.full 8) 0x73#8
    | .vpshrd .b8  => none
    | .vpclmulqdq  => enc false .fullMem  0x44#8 false
    | .vgf2p8affine .affine    => enc true (.full 8) 0xCE#8
    | .vgf2p8affine .affineInv => enc true (.full 8) 0xCF#8

  | .evexTernary op w dst src1 src2 imm mask =>
    let encNoImm (wBit : Bool) (tup : EvexTuple) (opByte : BitVec 8) : Option (List (BitVec 8)) :=
      if imm != 0#8 then none
      else encodeEvexZmm 2#2 1#2 wBit w tup dst src1 src2 mask opByte
    match op with
    | .vpternlog isQ =>
      encodeEvexZmm 3#2 1#2 isQ w (.full (if isQ then 8 else 4)) dst src1 src2 mask 0x25#8 [imm]
    | .vpermt2 .b8  => encNoImm false .fullMem  0x7D#8
    | .vpermt2 .w16 => encNoImm true  .fullMem  0x7D#8
    | .vpermt2 .d32 => encNoImm false (.full 4) 0x7E#8
    | .vpermt2 .q64 => encNoImm true  (.full 8) 0x7E#8
    | .vpermi2 .b8  => encNoImm false .fullMem  0x75#8
    | .vpermi2 .w16 => encNoImm true  .fullMem  0x75#8
    | .vpermi2 .d32 => encNoImm false (.full 4) 0x76#8
    | .vpermi2 .q64 => encNoImm true  (.full 8) 0x76#8
    | .vpmadd52 hi  => encNoImm true  (.full 8) (if hi then 0xB5#8 else 0xB4#8)
    | .vpshldv .w16 => encNoImm true  .fullMem  0x70#8
    | .vpshldv .d32 => encNoImm false (.full 4) 0x71#8
    | .vpshldv .q64 => encNoImm true  (.full 8) 0x71#8
    | .vpshldv .b8  => none
    | .vpshrdv .w16 => encNoImm true  .fullMem  0x72#8
    | .vpshrdv .d32 => encNoImm false (.full 4) 0x73#8
    | .vpshrdv .q64 => encNoImm true  (.full 8) 0x73#8
    | .vpshrdv .b8  => none
    | .vpdpbusd sat => encNoImm false (.full 4) (if sat then 0x51#8 else 0x50#8)
    | .vpdpwssd sat => encNoImm false (.full 4) (if sat then 0x53#8 else 0x52#8)

  | .evexCmpMask kind w dst src1 src2 mask =>
    if mask.zeroing then none
    else
      let enc (mm pp : BitVec 2) (wBit : Bool) (tup : EvexTuple) (opByte : BitVec 8)
          (immBs : List (BitVec 8) := []) : Option (List (BitVec 8)) := do
        if mask.broadcast then
          if !tup.allowsBroadcast then none
          match src2 with
          | .reg _ => none
          | .mem _ => pure ()
        let (v', vvvv) := src1.splitVvvv
        let scale := tup.disp8Scale w mask.broadcast
        let m ← encodeEvexZmmRm scale dst.toBitVec3 src2
        assembleEvex m.seg m.addr32 false m.rexX m.rexB false mm wBit vvvv pp
          false w.toLl mask.broadcast v' mask.mask.toBitVec3 opByte m.bytes immBs
      match kind with
      | .vpcmp .b8  u imm => enc 3#2 1#2 false .fullMem  (if u then 0x3E#8 else 0x3F#8) [imm]
      | .vpcmp .w16 u imm => enc 3#2 1#2 true  .fullMem  (if u then 0x3E#8 else 0x3F#8) [imm]
      | .vpcmp .d32 u imm => enc 3#2 1#2 false (.full 4) (if u then 0x1E#8 else 0x1F#8) [imm]
      | .vpcmp .q64 u imm => enc 3#2 1#2 true  (.full 8) (if u then 0x1E#8 else 0x1F#8) [imm]
      | .vpcmpeq .b8  => enc 1#2 1#2 false .fullMem  0x74#8
      | .vpcmpeq .w16 => enc 1#2 1#2 false .fullMem  0x75#8
      | .vpcmpeq .d32 => enc 1#2 1#2 false (.full 4) 0x76#8
      | .vpcmpeq .q64 => enc 2#2 1#2 true  (.full 8) 0x29#8
      | .vpcmpgt .b8  => enc 1#2 1#2 false .fullMem  0x64#8
      | .vpcmpgt .w16 => enc 1#2 1#2 false .fullMem  0x65#8
      | .vpcmpgt .d32 => enc 1#2 1#2 false (.full 4) 0x66#8
      | .vpcmpgt .q64 => enc 2#2 1#2 true  (.full 8) 0x37#8
      | .vptestm .b8  => enc 2#2 1#2 false .fullMem  0x26#8
      | .vptestm .w16 => enc 2#2 1#2 true  .fullMem  0x26#8
      | .vptestm .d32 => enc 2#2 1#2 false (.full 4) 0x27#8
      | .vptestm .q64 => enc 2#2 1#2 true  (.full 8) 0x27#8
      | .vptestnm .b8  => enc 2#2 2#2 false .fullMem  0x26#8
      | .vptestnm .w16 => enc 2#2 2#2 true  .fullMem  0x26#8
      | .vptestnm .d32 => enc 2#2 2#2 false (.full 4) 0x27#8
      | .vptestnm .q64 => enc 2#2 2#2 true  (.full 8) 0x27#8
      | .vpshufbitqmb  => enc 2#2 1#2 false .fullMem  0x8F#8

  | .evexVecMaskCvt toMask sz w kreg zreg =>
    if toMask then
      let (wBit, opByte) : Bool × BitVec 8 :=
        match sz with
        | .b8  => (false, 0x29#8)
        | .w16 => (true,  0x29#8)
        | .d32 => (false, 0x39#8)
        | .q64 => (true,  0x39#8)
      let (bit4, bit3, low3) := zreg.splitBits
      assembleEvex .none false false bit4 bit3 false 2#2 wBit 0#4 2#2 false w.toLl false false 0#3
        opByte [mkModRM 3#2 kreg.toBitVec3 low3] []
    else
      let (wBit, opByte) : Bool × BitVec 8 :=
        match sz with
        | .b8  => (false, 0x28#8)
        | .w16 => (true,  0x28#8)
        | .d32 => (false, 0x38#8)
        | .q64 => (true,  0x38#8)
      let (r', r, r3) := zreg.splitBits
      assembleEvex .none false r false false r' 2#2 wBit 0#4 2#2 false w.toLl false false 0#3
        opByte [mkModRM 3#2 r3 kreg.toBitVec3] []

  | .evexBroadcast op w dst src mask =>
    match op with
    | .vpbroadcast .b8  => encodeEvexZmm 2#2 1#2 false w (.tuple1Scalar 1) dst .zmm0 src mask 0x78#8
    | .vpbroadcast .w16 => encodeEvexZmm 2#2 1#2 false w (.tuple1Scalar 2) dst .zmm0 src mask 0x79#8
    | .vpbroadcast .d32 => encodeEvexZmm 2#2 1#2 false w (.tuple1Scalar 4) dst .zmm0 src mask 0x58#8
    | .vpbroadcast .q64 => encodeEvexZmm 2#2 1#2 true  w (.tuple1Scalar 8) dst .zmm0 src mask 0x59#8
    | .vbroadcasti32x2  => encodeEvexZmm 2#2 1#2 false w (.tuple2 4)       dst .zmm0 src mask 0x59#8
    | .vbroadcasti32x4  =>
      match src with
      | .mem _ => if w == .w128 then none else encodeEvexZmm 2#2 1#2 false w (.tuple4 4) dst .zmm0 src mask 0x5A#8
      | .reg _ => none
    | .vbroadcasti64x2  =>
      match src with
      | .mem _ => if w == .w128 then none else encodeEvexZmm 2#2 1#2 true  w (.tuple2 8) dst .zmm0 src mask 0x5A#8
      | .reg _ => none
    | .vbroadcasti32x8  =>
      match src with
      | .mem _ => if w != .w512 then none else encodeEvexZmm 2#2 1#2 false w (.tuple8 4) dst .zmm0 src mask 0x5B#8
      | .reg _ => none
    | .vbroadcasti64x4  =>
      match src with
      | .mem _ => if w != .w512 then none else encodeEvexZmm 2#2 1#2 true  w (.tuple4 8) dst .zmm0 src mask 0x5B#8
      | .reg _ => none

  | .evexBroadcastGpr sz w dst src mask =>
    if (mask.zeroing && mask.mask == .k0) || mask.broadcast then none
    else
      let (wBit, opByte) : Bool × BitVec 8 :=
        match sz with
        | .b8  => (false, 0x7A#8)
        | .w16 => (false, 0x7B#8)
        | .d32 => (false, 0x7C#8)
        | .q64 => (true,  0x7C#8)
      let (r', r, r3) := dst.splitBits
      let (rexB, b3) := src.splitBits
      assembleEvex .none false r false rexB r' 2#2 wBit 0#4 1#2 mask.zeroing w.toLl false false
        mask.mask.toBitVec3 opByte [mkModRM 3#2 r3 b3] []

  | .evexLaneXfer isExtract op w dst src1 src2 imm mask => do
    let (wBit, opIns, opExt, tup, widthOk) : Bool × BitVec 8 × BitVec 8 × EvexTuple × Bool :=
      match op with
      | .i32x4 => (false, 0x38#8, 0x39#8, .tuple4 4, w != .w128)
      | .i64x2 => (true,  0x38#8, 0x39#8, .tuple2 8, w != .w128)
      | .i32x8 => (false, 0x3A#8, 0x3B#8, .tuple8 4, w == .w512)
      | .i64x4 => (true,  0x3A#8, 0x3B#8, .tuple4 8, w == .w512)
    if !widthOk then none
    else if isExtract then
      if src2 != .reg .zmm0 then none
      else
        match dst with
        | .mem _ =>
          if mask.zeroing then none
          else encodeEvexZmm 3#2 1#2 wBit w tup src1 .zmm0 dst mask opExt [imm]
        | .reg _ =>
          encodeEvexZmm 3#2 1#2 wBit w tup src1 .zmm0 dst mask opExt [imm]
    else
      match dst with
      | .reg zd => encodeEvexZmm 3#2 1#2 wBit w tup zd src1 src2 mask opIns [imm]
      | .mem _  => none

  | .evexCompressExpand isCompress sz w dst src mask =>
    let (wBit, opExp, opComp) : Bool × BitVec 8 × BitVec 8 :=
      match sz with
      | .b8  => (false, 0x62#8, 0x63#8)
      | .w16 => (true,  0x62#8, 0x63#8)
      | .d32 => (false, 0x89#8, 0x8B#8)
      | .q64 => (true,  0x89#8, 0x8B#8)
    let tup : EvexTuple := .tuple1Scalar sz.bytes
    if isCompress then
      match src, dst with
      | .reg zs, .mem _ =>
        if mask.zeroing then none
        else encodeEvexZmm 2#2 1#2 wBit w tup zs .zmm0 dst mask opComp
      | .reg zs, .reg _ =>
        encodeEvexZmm 2#2 1#2 wBit w tup zs .zmm0 dst mask opComp
      | .mem _, _ => none
    else
      match dst with
      | .reg zd => encodeEvexZmm 2#2 1#2 wBit w tup zd .zmm0 src mask opExp
      | .mem _  => none

/-- Encode a list of instructions into a single contiguous byte list. -/
def encodeProg (insts : List Instr) : Option (List (BitVec 8)) := do
  let parts ← insts.mapM encode
  pure parts.flatten

end X86
