/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# x86-64 Instruction Abstract Syntax

Defines the baseline x86-64 (AMD64 + SSE/SSE2) instruction AST (`Instr`), register types
(`Reg64`, `Reg8`, `XmmReg`), operand widths (`OpSize`), addressing modes (`MemAddr`, `Scale`,
`SegReg`), operands (`RmOperand`, `Operand`, `XmmRm`), condition codes (`CondCode`), operation
enumerations, and `RFlagsMask`.
-/

@[expose] public section

namespace X86

/-! ## Registers -/

/-- Architectural 64-bit general-purpose registers (`0..15`). -/
inductive Reg64 where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Reg64

/-- Architectural 4-bit encoding (`0..15`). -/
@[inline] def toNat : Reg64 → Nat
  | .rax => 0  | .rcx => 1  | .rdx => 2  | .rbx => 3
  | .rsp => 4  | .rbp => 5  | .rsi => 6  | .rdi => 7
  | .r8  => 8  | .r9  => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- Architectural 4-bit encoding as `BitVec 4`. -/
@[inline] def toBitVec4 (r : Reg64) : BitVec 4 :=
  BitVec.ofNat 4 r.toNat

/-- Decode a 4-bit register index (`0..15`, modulo 16). -/
@[inline] def ofNatMod (n : Nat) : Reg64 :=
  match n % 16 with
  | 0  => .rax | 1  => .rcx | 2  => .rdx | 3  => .rbx
  | 4  => .rsp | 5  => .rbp | 6  => .rsi | 7  => .rdi
  | 8  => .r8  | 9  => .r9  | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _  => .r15

/-- Decode a `BitVec 4` register index. -/
@[inline] def ofBits4 (b : BitVec 4) : Reg64 :=
  ofNatMod b.toNat

/-- Decode a register from a REX extension bit (`R`/`X`/`B`) and a 3-bit ModRM/SIB/opcode field. -/
@[inline] def ofRexBit (rexBit : Bool) (low3 : BitVec 3) : Reg64 :=
  ofNatMod ((if rexBit then 8 else 0) + low3.toNat)

end Reg64

/-- Architectural 8-bit general-purpose registers, distinguishing legacy high-byte registers
    (`ah..bh`, encoded without a REX prefix) from REX low-byte registers (`spl..dil`, `r8b..r15b`). -/
inductive Reg8 where
  | al  | cl  | dl  | bl
  | ah  | ch  | dh  | bh
  | spl | bpl | sil | dil
  | r8b | r9b | r10b | r11b | r12b | r13b | r14b | r15b
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Reg8

/-- Underlying 64-bit register containing this 8-bit sub-register. -/
@[inline] def toReg64 : Reg8 → Reg64
  | .al   | .ah  => .rax
  | .cl   | .ch  => .rcx
  | .dl   | .dh  => .rdx
  | .bl   | .bh  => .rbx
  | .spl         => .rsp
  | .bpl         => .rbp
  | .sil         => .rsi
  | .dil         => .rdi
  | .r8b         => .r8
  | .r9b         => .r9
  | .r10b        => .r10
  | .r11b        => .r11
  | .r12b        => .r12
  | .r13b        => .r13
  | .r14b        => .r14
  | .r15b        => .r15

/-- Whether this 8-bit register accesses bits `[15:8]` (`ah`, `ch`, `dh`, `bh`) rather than `[7:0]`. -/
@[inline] def isHigh : Reg8 → Bool
  | .ah | .ch | .dh | .bh => true
  | _ => false

/-- Low-byte 8-bit register corresponding to a 64-bit register. -/
@[inline] def lowOfReg64 : Reg64 → Reg8
  | .rax => .al   | .rcx => .cl   | .rdx => .dl   | .rbx => .bl
  | .rsp => .spl  | .rbp => .bpl  | .rsi => .sil  | .rdi => .dil
  | .r8  => .r8b  | .r9  => .r9b  | .r10 => .r10b | .r11 => .r11b
  | .r12 => .r12b | .r13 => .r13b | .r14 => .r14b | .r15 => .r15b

/-- Decode an 8-bit register given REX presence, REX extension bit, and 3-bit field. -/
@[inline] def ofBits (hasRex : Bool) (rexBit : Bool) (low3 : BitVec 3) : Reg8 :=
  if hasRex then
    lowOfReg64 (Reg64.ofRexBit rexBit low3)
  else
    match low3.toNat with
    | 0 => .al | 1 => .cl | 2 => .dl | 3 => .bl
    | 4 => .ah | 5 => .ch | 6 => .dh | _ => .bh

end Reg8

/-- Architectural 128-bit SSE/SSE2 XMM registers (`xmm0..xmm15`). -/
inductive XmmReg where
  | xmm0  | xmm1  | xmm2  | xmm3  | xmm4  | xmm5  | xmm6  | xmm7
  | xmm8  | xmm9  | xmm10 | xmm11 | xmm12 | xmm13 | xmm14 | xmm15
  deriving DecidableEq, Repr, Inhabited, BEq

namespace XmmReg

/-- Architectural 4-bit encoding (`0..15`). -/
@[inline] def toNat : XmmReg → Nat
  | .xmm0  => 0  | .xmm1  => 1  | .xmm2  => 2  | .xmm3  => 3
  | .xmm4  => 4  | .xmm5  => 5  | .xmm6  => 6  | .xmm7  => 7
  | .xmm8  => 8  | .xmm9  => 9  | .xmm10 => 10 | .xmm11 => 11
  | .xmm12 => 12 | .xmm13 => 13 | .xmm14 => 14 | .xmm15 => 15

/-- Architectural 4-bit encoding as `BitVec 4`. -/
@[inline] def toBitVec4 (r : XmmReg) : BitVec 4 :=
  BitVec.ofNat 4 r.toNat

/-- Decode a 4-bit XMM register index (`0..15`, modulo 16). -/
@[inline] def ofNatMod (n : Nat) : XmmReg :=
  match n % 16 with
  | 0  => .xmm0  | 1  => .xmm1  | 2  => .xmm2  | 3  => .xmm3
  | 4  => .xmm4  | 5  => .xmm5  | 6  => .xmm6  | 7  => .xmm7
  | 8  => .xmm8  | 9  => .xmm9  | 10 => .xmm10 | 11 => .xmm11
  | 12 => .xmm12 | 13 => .xmm13 | 14 => .xmm14 | _  => .xmm15

/-- Decode a `BitVec 4` XMM register index. -/
@[inline] def ofBits4 (b : BitVec 4) : XmmReg :=
  ofNatMod b.toNat

/-- Decode an XMM register from a REX extension bit (`R`/`B`) and a 3-bit ModRM field. -/
@[inline] def ofRexBit (rexBit : Bool) (low3 : BitVec 3) : XmmReg :=
  ofNatMod ((if rexBit then 8 else 0) + low3.toNat)

end XmmReg

/-- Architectural 512-bit vector registers (`zmm0..zmm31`). -/
inductive ZmmReg where
  | zmm0  | zmm1  | zmm2  | zmm3  | zmm4  | zmm5  | zmm6  | zmm7
  | zmm8  | zmm9  | zmm10 | zmm11 | zmm12 | zmm13 | zmm14 | zmm15
  | zmm16 | zmm17 | zmm18 | zmm19 | zmm20 | zmm21 | zmm22 | zmm23
  | zmm24 | zmm25 | zmm26 | zmm27 | zmm28 | zmm29 | zmm30 | zmm31
  deriving DecidableEq, Repr, Inhabited, BEq

namespace ZmmReg

/-- Architectural 5-bit encoding (`0..31`). -/
@[inline] def toNat : ZmmReg → Nat
  | .zmm0  => 0  | .zmm1  => 1  | .zmm2  => 2  | .zmm3  => 3
  | .zmm4  => 4  | .zmm5  => 5  | .zmm6  => 6  | .zmm7  => 7
  | .zmm8  => 8  | .zmm9  => 9  | .zmm10 => 10 | .zmm11 => 11
  | .zmm12 => 12 | .zmm13 => 13 | .zmm14 => 14 | .zmm15 => 15
  | .zmm16 => 16 | .zmm17 => 17 | .zmm18 => 18 | .zmm19 => 19
  | .zmm20 => 20 | .zmm21 => 21 | .zmm22 => 22 | .zmm23 => 23
  | .zmm24 => 24 | .zmm25 => 25 | .zmm26 => 26 | .zmm27 => 27
  | .zmm28 => 28 | .zmm29 => 29 | .zmm30 => 30 | .zmm31 => 31

/-- Architectural 5-bit encoding as `BitVec 5`. -/
@[inline] def toBitVec5 (r : ZmmReg) : BitVec 5 :=
  BitVec.ofNat 5 r.toNat

/-- Decode a 5-bit ZMM register index (`0..31`, modulo 32). -/
@[inline] def ofNatMod (n : Nat) : ZmmReg :=
  match n % 32 with
  | 0  => .zmm0  | 1  => .zmm1  | 2  => .zmm2  | 3  => .zmm3
  | 4  => .zmm4  | 5  => .zmm5  | 6  => .zmm6  | 7  => .zmm7
  | 8  => .zmm8  | 9  => .zmm9  | 10 => .zmm10 | 11 => .zmm11
  | 12 => .zmm12 | 13 => .zmm13 | 14 => .zmm14 | 15 => .zmm15
  | 16 => .zmm16 | 17 => .zmm17 | 18 => .zmm18 | 19 => .zmm19
  | 20 => .zmm20 | 21 => .zmm21 | 22 => .zmm22 | 23 => .zmm23
  | 24 => .zmm24 | 25 => .zmm25 | 26 => .zmm26 | 27 => .zmm27
  | 28 => .zmm28 | 29 => .zmm29 | 30 => .zmm30 | _  => .zmm31

/-- Decode a `BitVec 5` ZMM register index. -/
@[inline] def ofBits5 (b : BitVec 5) : ZmmReg :=
  ofNatMod b.toNat

/-- Embed an `XmmReg` (`xmm0..xmm15`) into `ZmmReg` (`zmm0..zmm15`). -/
@[inline] def ofXmm : XmmReg → ZmmReg
  | .xmm0  => .zmm0  | .xmm1  => .zmm1  | .xmm2  => .zmm2  | .xmm3  => .zmm3
  | .xmm4  => .zmm4  | .xmm5  => .zmm5  | .xmm6  => .zmm6  | .xmm7  => .zmm7
  | .xmm8  => .zmm8  | .xmm9  => .zmm9  | .xmm10 => .zmm10 | .xmm11 => .zmm11
  | .xmm12 => .zmm12 | .xmm13 => .zmm13 | .xmm14 => .zmm14 | .xmm15 => .zmm15

/-- Project `zmm0..zmm15` to the corresponding `XmmReg`, returning `none` for `zmm16..zmm31`. -/
@[inline] def toXmm? : ZmmReg → Option XmmReg
  | .zmm0  => some .xmm0  | .zmm1  => some .xmm1  | .zmm2  => some .xmm2  | .zmm3  => some .xmm3
  | .zmm4  => some .xmm4  | .zmm5  => some .xmm5  | .zmm6  => some .xmm6  | .zmm7  => some .xmm7
  | .zmm8  => some .xmm8  | .zmm9  => some .xmm9  | .zmm10 => some .xmm10 | .zmm11 => some .xmm11
  | .zmm12 => some .xmm12 | .zmm13 => some .xmm13 | .zmm14 => some .xmm14 | .zmm15 => some .xmm15
  | _      => none

end ZmmReg

/-- Architectural 64-bit AVX-512 opmask registers (`k0..k7`). -/
inductive KMaskReg where
  | k0 | k1 | k2 | k3 | k4 | k5 | k6 | k7
  deriving DecidableEq, Repr, Inhabited, BEq

namespace KMaskReg

/-- Architectural 3-bit encoding (`0..7`). -/
@[inline] def toNat : KMaskReg → Nat
  | .k0 => 0 | .k1 => 1 | .k2 => 2 | .k3 => 3
  | .k4 => 4 | .k5 => 5 | .k6 => 6 | .k7 => 7

/-- Architectural 3-bit encoding as `BitVec 3`. -/
@[inline] def toBitVec3 (k : KMaskReg) : BitVec 3 :=
  BitVec.ofNat 3 k.toNat

/-- Decode a 3-bit opmask register index (`0..7`, modulo 8). -/
@[inline] def ofNatMod (n : Nat) : KMaskReg :=
  match n % 8 with
  | 0 => .k0 | 1 => .k1 | 2 => .k2 | 3 => .k3
  | 4 => .k4 | 5 => .k5 | 6 => .k6 | _ => .k7

/-- Decode a `BitVec 3` opmask register index. -/
@[inline] def ofBits3 (b : BitVec 3) : KMaskReg :=
  ofNatMod b.toNat

end KMaskReg

/-! ## Operand Sizes, Addressing Modes, and Operands -/

/-- General-purpose integer operand size (1, 2, 4, or 8 bytes). -/
inductive OpSize where
  | B8
  | W16
  | D32
  | Q64
  deriving DecidableEq, Repr, Inhabited, BEq

namespace OpSize

/-- Byte width (`1`, `2`, `4`, or `8`). -/
@[simp, reducible] def bytes : OpSize → Nat
  | .B8  => 1
  | .W16 => 2
  | .D32 => 4
  | .Q64 => 8

/-- Bit width (`8`, `16`, `32`, or `64`). -/
@[simp, reducible] def bits : OpSize → Nat
  | .B8  => 8
  | .W16 => 16
  | .D32 => 32
  | .Q64 => 64

end OpSize

/-- Active segment override in 64-bit mode (`fs` / `gs` have non-zero bases; others are flat). -/
inductive SegReg where
  | none
  | fs
  | gs
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SIB index scale factor (`1`, `2`, `4`, or `8`). -/
inductive Scale where
  | s1
  | s2
  | s4
  | s8
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Scale

/-- Shift amount (`0`, `1`, `2`, or `3`) corresponding to the scale factor. -/
@[inline] def shift : Scale → Nat
  | .s1 => 0
  | .s2 => 1
  | .s4 => 2
  | .s8 => 3

/-- Multiplicative scale factor (`1`, `2`, `4`, or `8`). -/
@[inline] def factor : Scale → Nat
  | .s1 => 1
  | .s2 => 2
  | .s4 => 4
  | .s8 => 8

/-- Decode a 2-bit SIB `ss` scale field. -/
@[inline] def ofBits2 (b : BitVec 2) : Scale :=
  match b.toNat with
  | 0 => .s1
  | 1 => .s2
  | 2 => .s4
  | _ => .s8

end Scale

/-- x86-64 memory addressing mode:
    `seg : ([base] + [index * scale] + disp)` or `seg : (nextRIP + disp)` when `ripRel = true`.
    When `addr32 = true` (prefix `0x67`), the offset before segment base addition is truncated
    to 32 bits and zero-extended to 64 bits. -/
structure MemAddr where
  seg    : SegReg := .none
  base   : Option Reg64 := Option.none
  index  : Option (Reg64 × Scale) := Option.none
  disp   : BitVec 64 := 0#64
  ripRel : Bool := false
  addr32 : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- General-purpose register or memory operand (`r/m`).
    8-bit register operands use `.reg8`; 16/32/64-bit register operands use `.reg`. -/
inductive RmOperand where
  | reg  (r : Reg64)
  | reg8 (r : Reg8)
  | mem  (addr : MemAddr)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- General-purpose operand (register, memory, or 64-bit sign/zero-extended immediate). -/
inductive Operand where
  | reg  (r : Reg64)
  | reg8 (r : Reg8)
  | mem  (addr : MemAddr)
  | imm  (v : BitVec 64)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Convert a register/memory operand to a general `Operand`. -/
@[inline] def RmOperand.toOperand : RmOperand → Operand
  | .reg r    => .reg r
  | .reg8 r   => .reg8 r
  | .mem addr => .mem addr

/-- XMM register or memory operand (`xmm/m32`, `xmm/m64`, `xmm/m128`). -/
inductive XmmRm where
  | xmm (r : XmmReg)
  | mem (addr : MemAddr)
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## Condition Codes, Operation Enums, and Flag Masks -/

/-- All 16 x86-64 condition codes (`tttn` field `0x0..0xF`). -/
inductive CondCode where
  | o  | no | b  | ae | e  | ne | be | a
  | s  | ns | p  | np | l  | ge | le | g
  deriving DecidableEq, Repr, Inhabited, BEq

namespace CondCode

/-- 4-bit architectural `tttn` encoding (`0..15`). -/
@[inline] def toNat : CondCode → Nat
  | .o  => 0  | .no => 1  | .b  => 2  | .ae => 3
  | .e  => 4  | .ne => 5  | .be => 6  | .a  => 7
  | .s  => 8  | .ns => 9  | .p  => 10 | .np => 11
  | .l  => 12 | .ge => 13 | .le => 14 | .g  => 15

/-- Decode a 4-bit `tttn` condition code field. -/
@[inline] def ofBits4 (b : BitVec 4) : CondCode :=
  match b.toNat with
  | 0  => .o  | 1  => .no | 2  => .b  | 3  => .ae
  | 4  => .e  | 5  => .ne | 6  => .be | 7  => .a
  | 8  => .s  | 9  => .ns | 10 => .p  | 11 => .np
  | 12 => .l  | 13 => .ge | 14 => .le | _  => .g

end CondCode

/-- Binary integer ALU operations (ordered by ModRM `/reg` opcode extension `0..7`). -/
inductive AluOp where
  | add | or | adc | sbb | and | sub | xor | cmp
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Decode a 3-bit ALU operation selector (`0..7`). -/
@[inline] def AluOp.ofBits3 (b : BitVec 3) : AluOp :=
  match b.toNat with
  | 0 => .add | 1 => .or  | 2 => .adc | 3 => .sbb
  | 4 => .and | 5 => .sub | 6 => .xor | _ => .cmp

/-- Shift and rotate operations (ModRM Group 2 `/0../5, /7`). -/
inductive ShiftOp where
  | rol | ror | rcl | rcr | shl | shr | sar
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Decode a 3-bit Group 2 shift/rotate selector (`/6` is undefined in 64-bit mode). -/
@[inline] def ShiftOp.ofBits3? (b : BitVec 3) : Option ShiftOp :=
  match b.toNat with
  | 0 => some .rol | 1 => some .ror | 2 => some .rcl | 3 => some .rcr
  | 4 => some .shl | 5 => some .shr | 7 => some .sar | _ => none

/-- Shift/rotate count source. -/
inductive ShiftCount where
  | one
  | cl
  | imm (n : BitVec 8)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Bit-test family operations (`BT`, `BTS`, `BTR`, `BTC`). -/
inductive BitTestOp where
  | bt | bts | btr | btc
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Unary integer operations (`NOT`, `NEG`, `INC`, `DEC`). -/
inductive UnaryOp where
  | not | neg | inc | dec
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Single-operand multiply/divide operations (`MUL`, `IMUL`, `DIV`, `IDIV`). -/
inductive MulDivOp where
  | mul | imul1 | div | idiv
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Sign-extension conversion instructions (`CBW`/`CWDE`/`CDQE` and `CWD`/`CDQ`/`CQO`). -/
inductive SignExtOp where
  | cbw | cwde | cdqe
  | cwd | cdq  | cqo
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Repeat prefix on string instructions (`F3` = `rep`/`repe`, `F2` = `repne`). -/
inductive RepPrefix where
  | none
  | rep
  | repne
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Memory fence instructions (`LFENCE`, `SFENCE`, `MFENCE`). -/
inductive FenceKind where
  | lfence
  | sfence
  | mfence
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Bitmask over the six arithmetic/status flags in `RFLAGS` (`CF, PF, AF, ZF, SF, OF`).
    Used to record architecturally undefined flag sets per instruction execution. -/
structure RFlagsMask where
  cf : Bool := false
  pf : Bool := false
  af : Bool := false
  zf : Bool := false
  sf : Bool := false
  of : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

namespace RFlagsMask

/-- Empty flag mask (no flags marked). -/
def none : RFlagsMask := {}

/-- All six status flags marked. -/
def all : RFlagsMask :=
  { cf := true, pf := true, af := true, zf := true, sf := true, of := true }

end RFlagsMask

/-! ## SSE/SSE2 Operation Enums -/

/-- 128-bit XMM move variants (`movaps`/`movdqa` enforce 16-byte alignment on memory operands). -/
inductive SseMoveKind where
  | movups
  | movaps
  | movdqu
  | movdqa
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Scalar IEEE-754 floating-point operand width (`SS` = 32-bit, `SD` = 64-bit). -/
inductive SseScalarWidth where
  | f32
  | f64
  deriving DecidableEq, Repr, Inhabited, BEq

/-- 128-bit bitwise SSE/SSE2 operations. -/
inductive SseBitOp where
  | xorps | xorpd | pxor
  | orps  | orpd  | por
  | andps | andpd | pand
  | andnps | andnpd | pandn
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Packed integer element size (`8`, `16`, `32`, or `64` bits). -/
inductive SseElemSize where
  | b8 | w16 | d32 | q64
  deriving DecidableEq, Repr, Inhabited, BEq

namespace SseElemSize

/-- Element byte width (`1`, `2`, `4`, or `8`). -/
@[simp, reducible] def bytes : SseElemSize → Nat
  | .b8  => 1
  | .w16 => 2
  | .d32 => 4
  | .q64 => 8

/-- Element bit width (`8`, `16`, `32`, or `64`). -/
@[simp, reducible] def bits : SseElemSize → Nat
  | .b8  => 8
  | .w16 => 16
  | .d32 => 32
  | .q64 => 64

/-- Corresponding general-purpose `OpSize` for element memory loads/stores. -/
@[inline] def toOpSize : SseElemSize → OpSize
  | .b8  => .B8
  | .w16 => .W16
  | .d32 => .D32
  | .q64 => .Q64

end SseElemSize

/-- Packed integer binary SSE2 operations (`xmm, xmm/m128`). -/
inductive SsePackedIntOp where
  | padd   (sz : SseElemSize)
  | psub   (sz : SseElemSize)
  | pcmpeq (sz : SseElemSize)
  | pcmpgt (sz : SseElemSize)
  | punpckl (sz : SseElemSize)
  | punpckh (sz : SseElemSize)
  | pminub
  | pmaxub
  | pavgb
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Packed integer shift operations (`PSLL*`, `PSRL*`, `PSRA*`, `PSLLDQ`, `PSRLDQ`). -/
inductive SseShiftOp where
  | psll (sz : SseElemSize)
  | psrl (sz : SseElemSize)
  | psra (sz : SseElemSize)
  | pslldq
  | psrldq
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Packed integer shuffle operations with 8-bit immediate (`PSHUFD`, `PSHUFLW`, `PSHUFHW`). -/
inductive SseShuffleOp where
  | pshufd
  | pshuflw
  | pshufhw
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Scalar SSE/SSE2 binary floating-point operations. -/
inductive SseFpBinOp where
  | add | sub | mul | div | min | max
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Extended packed integer operations across SSE2, SSSE3, SSE4.1, and SSE4.2 (`xmm, xmm/m128`,
    16-byte aligned memory operand). -/
inductive SsePackedIntExtOp where
  -- SSE2 baseline
  | pmuludq | pmullw | pmulhw | pmulhuw
  | packuswb | packsswb | packssdw
  | pmaddwd | psadbw | pavgw | pminsw | pmaxsw
  | paddsb | paddsw | paddusb | paddusw
  | psubsb | psubsw | psubusb | psubusw
  -- SSSE3
  | pshufb | pmaddubsw
  | psignb | psignw | psignd
  | pabsb | pabsw | pabsd
  | phaddw | phaddd | phaddsw
  | phsubw | phsubd | phsubsw
  | pmulhrsw
  -- SSE4.1
  | pmulld | pmuldq
  | pminsb | pminsd | pminuw | pminud
  | pmaxsb | pmaxsd | pmaxuw | pmaxud
  | pcmpeqq | packusdw
  -- SSE4.2
  | pcmpgtq
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Packed floating-point arithmetic operations (`ADD`/`SUB`/`MUL`/`DIV`/`SQRT`/`MIN`/`MAX`). -/
inductive SsePackedFpOp where
  | add | sub | mul | div | sqrt | min | max
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Packed floating-point lane width (`PS` = 4×f32, `PD` = 2×f64). -/
inductive SsePackedFpWidth where
  | ps
  | pd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Packed SSE2 floating-point / integer conversion operations. -/
inductive SseCvtOp where
  | cvtps2pd
  | cvtpd2ps
  | cvtdq2ps
  | cvtps2dq
  | cvttps2dq
  | cvtdq2pd
  | cvtpd2dq
  | cvttpd2dq
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SSE4.1 floating-point round-to-integer variants (`ROUNDSS`/`ROUNDSD`/`ROUNDPS`/`ROUNDPD`). -/
inductive SseRoundKind where
  | roundss
  | roundsd
  | roundps
  | roundpd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SSE1/SSE2/SSE3 floating-point lane unpack/duplicate operations. -/
inductive SseFpLaneOp where
  | movhlps
  | movlhps
  | unpcklps
  | unpckhps
  | unpcklpd
  | unpckhpd
  | movshdup
  | movsldup
  | movddup
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SSE1/SSE2 64-bit half-XMM unaligned memory load/store operations (`MOVHPS`/`MOVLPS`/`MOVHPD`/`MOVLPD`). -/
inductive SseHalfMemOp where
  | movhpsLoad
  | movlpsLoad
  | movhpdLoad
  | movlpdLoad
  | movhpsStore
  | movlpsStore
  | movhpdStore
  | movlpdStore
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SSE4.1 immediate-mask blend operations (`PBLENDW`/`BLENDPS`/`BLENDPD`). -/
inductive SseBlendImmOp where
  | pblendw
  | blendps
  | blendpd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SSE4.1 variable-mask blend operations using implicit `XMM0` (`PBLENDVB`/`BLENDVPS`/`BLENDVPD`). -/
inductive SseBlendVarOp where
  | pblendvb
  | blendvps
  | blendvpd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SSE4.1 packed zero- or sign-extension operations (`PMOVZX*`/`PMOVSX*`). -/
inductive SsePmovExtOp where
  | zxBW | zxBD | zxBQ | zxWD | zxWQ | zxDQ
  | sxBW | sxBD | sxBQ | sxWD | sxWQ | sxDQ
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Memory operand byte width for `PMOVZX*`/`PMOVSX*` (`2`, `4`, or `8` bytes, unaligned). -/
@[inline] def SsePmovExtOp.memBytes : SsePmovExtOp → Nat
  | .zxBW | .sxBW | .zxWD | .sxWD | .zxDQ | .sxDQ => 8
  | .zxBD | .sxBD | .zxWQ | .sxWQ                 => 4
  | .zxBQ | .sxBQ                                 => 2

/-- Element width for SSE4.1 `PINSR{B,D,Q}` and `PEXTR{B,D,Q}`. -/
inductive SseElemWidth where
  | b8
  | d32
  | q64
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Byte width for `SseElemWidth` (`1`, `4`, or `8`). -/
@[inline] def SseElemWidth.bytes : SseElemWidth → Nat
  | .b8  => 1
  | .d32 => 4
  | .q64 => 8

/-- 128-bit aligned non-temporal store variants (`MOVNTDQ`/`MOVNTPS`/`MOVNTPD`). -/
inductive Movnt128Kind where
  | ntdq
  | ntps
  | ntpd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SSE4.2 packed string comparison variants (`PCMPESTRI`/`PCMPESTRM`/`PCMPISTRI`/`PCMPISTRM`).
    Explicit-length forms (`estri`/`estrm`) carry `len64 = true` when encoded with `REX.W`,
    selecting 64-bit signed lengths in `RAX`/`RDX` rather than 32-bit `EAX`/`EDX`. -/
inductive PcmpStrKind where
  | estri (len64 : Bool := false)
  | estrm (len64 : Bool := false)
  | istri
  | istrm
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## AVX / AVX2 / F16C / FMA3 Operation Enums -/

/-- VEX vector width (`128`-bit XMM or `256`-bit YMM). -/
inductive VexWidth where
  | w128
  | w256
  deriving DecidableEq, Repr, Inhabited, BEq

namespace VexWidth

/-- Byte width (`16` or `32`). -/
@[simp, reducible] def bytes : VexWidth → Nat
  | .w128 => 16
  | .w256 => 32

/-- Bit width (`128` or `256`). -/
@[simp, reducible] def bits : VexWidth → Nat
  | .w128 => 128
  | .w256 => 256

/-- Whether this VEX width is 256-bit (`YMM`). -/
@[inline] def is256 : VexWidth → Bool
  | .w128 => false
  | .w256 => true

end VexWidth

/-- VEX 128/256-bit vector move variants (`vmovdqa`/`vmovaps`/`vmovapd`/`vmovnt*` require
    natural 16/32-byte alignment on memory operands; `vmovdqu`/`vmovups`/`vmovupd`/`vlddqu`
    permit unaligned memory accesses). -/
inductive VexMoveKind where
  | vmovdqa
  | vmovdqu
  | vmovaps
  | vmovups
  | vmovapd
  | vmovupd
  | vlddqu
  | vmovntdq
  | vmovntdqa
  | vmovntps
  | vmovntpd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Whether `kind` enforces natural vector alignment (16B for `w128`, 32B for `w256`). -/
@[inline] def VexMoveKind.requiresAligned : VexMoveKind → Bool
  | .vmovdqa | .vmovaps | .vmovapd | .vmovntdq | .vmovntdqa | .vmovntps | .vmovntpd => true
  | .vmovdqu | .vmovups | .vmovupd | .vlddqu => false

/-- VEX packed test variants (`VPTEST`, `VTESTPS`, `VTESTPD`). -/
inductive VexTestKind where
  | vptest
  | vtestps
  | vtestpd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- VEX sign-mask extraction variants (`VPMOVMSKB`, `VMOVMSKPS`, `VMOVMSKPD`). -/
inductive VexMovmskKind where
  | vpmovmskb
  | vmovmskps
  | vmovmskpd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- AVX2 per-lane variable shift operations (`VPSLLVD`/`VPSLLVQ`/`VPSRLVD`/`VPSRLVQ`/`VPSRAVD`). -/
inductive VexVarShiftOp where
  | vpsllvd
  | vpsllvq
  | vpsrlvd
  | vpsrlvq
  | vpsravd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- VEX immediate-mask blend operations (`VPBLENDW`, `VPBLENDD`, `VBLENDPS`, `VBLENDPD`). -/
inductive VexBlendImmOp where
  | vpblendw
  | vpblendd
  | vblendps
  | vblendpd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- VEX variable-mask blend operations (`VPBLENDVB`, `VBLENDVPS`, `VBLENDVPD`, mask in `imm8[7:4]`). -/
inductive VexBlendVarOp where
  | vpblendvb
  | vblendvps
  | vblendvpd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- VEX scalar/sub-vector broadcast operations (`VBROADCAST*`, `VPBROADCAST*`). -/
inductive VexBroadcastOp where
  | vbroadcastss
  | vbroadcastsd
  | vbroadcastf128
  | vbroadcasti128
  | vpbroadcastb
  | vpbroadcastw
  | vpbroadcastd
  | vpbroadcastq
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Memory operand byte width for `VexBroadcastOp` (`1`, `2`, `4`, `8`, or `16` bytes, unaligned). -/
@[inline] def VexBroadcastOp.memBytes : VexBroadcastOp → Nat
  | .vpbroadcastb                  => 1
  | .vpbroadcastw                  => 2
  | .vbroadcastss | .vpbroadcastd  => 4
  | .vbroadcastsd | .vpbroadcastq  => 8
  | .vbroadcastf128 | .vbroadcasti128 => 16

/-- VEX in-lane and cross-lane permute operations (`VPERMD`/`PS`/`Q`/`PD`, `VPERMILPS`/`PD`). -/
inductive VexPermOp where
  | vpermd
  | vpermps
  | vpermq
  | vpermpd
  | vpermilpsImm
  | vpermilpdImm
  | vpermilpsVar
  | vpermilpdVar
  deriving DecidableEq, Repr, Inhabited, BEq

/-- VEX conditional masked load/store element variants (`VMASKMOVPS`/`PD`, `VPMASKMOVD`/`Q`). -/
inductive VexMaskmovKind where
  | ps
  | pd
  | d
  | q
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Element byte width for `VexMaskmovKind` (`4` for `ps`/`d`, `8` for `pd`/`q`). -/
@[inline] def VexMaskmovKind.elemBytes : VexMaskmovKind → Nat
  | .ps | .d => 4
  | .pd | .q => 8

/-- Scalar VEX floating-point precision conversion (`VCVTSS2SD`, `VCVTSD2SS`). -/
inductive VexScalarCvtOp where
  | cvtss2sd
  | cvtsd2ss
  deriving DecidableEq, Repr, Inhabited, BEq

/-- FMA3 arithmetic kind (`±(a * b) ± c`, plus alternating `fmaddsub`/`fmsubadd`). -/
inductive FmaKind where
  | fmadd
  | fmsub
  | fnmadd
  | fnmsub
  | fmaddsub
  | fmsubadd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- FMA3 operand order (`132`: `dst*rm ± vvvv`, `213`: `vvvv*dst ± rm`, `231`: `vvvv*rm ± dst`). -/
inductive FmaOrder where
  | o132
  | o213
  | o231
  deriving DecidableEq, Repr, Inhabited, BEq

/-- FMA3 lane width and scalar/packed shape (`ss`/`sd`/`ps128`/`pd128`/`ps256`/`pd256`). -/
inductive FmaShape where
  | ss
  | sd
  | ps128
  | pd128
  | ps256
  | pd256
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Memory operand byte width for `FmaShape` (`4`, `8`, `16`, or `32` bytes, unaligned). -/
@[inline] def FmaShape.memBytes : FmaShape → Nat
  | .ss    => 4
  | .sd    => 8
  | .ps128 | .pd128 => 16
  | .ps256 | .pd256 => 32

/-- Alias for VEX scalar FP operations (`add`/`sub`/`mul`/`div`/`sqrt`/`min`/`max`). -/
abbrev SseScalarFpOp := SsePackedFpOp

/-- Alias for VEX immediate-count packed integer shifts. -/
abbrev SseShiftImmOp := SseShiftOp

/-- Alias for VEX register-count packed integer shifts. -/
abbrev SseShiftRegOp := SseShiftOp

/-- AES-NI / VAES single-round operation kind. -/
inductive AesOp where
  | enc
  | encLast
  | dec
  | decLast
  deriving DecidableEq, Repr, Inhabited, BEq

/-- SHA-NI two-operand operation kind (`NP 0F 38 C8..CD`). -/
inductive ShaOp where
  | sha1NextE
  | sha1Msg1
  | sha1Msg2
  | sha256Rnds2
  | sha256Msg1
  | sha256Msg2
  deriving DecidableEq, Repr, Inhabited, BEq

/-- GFNI affine transformation kind (`GF2P8AFFINEQB` vs `GF2P8AFFINEINVQB`). -/
inductive GfniAffineOp where
  | affine
  | affineInv
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Cache-line flush / write-back instruction kind (`CLFLUSH`, `CLFLUSHOPT`, `CLWB`). -/
inductive CacheFlushKind where
  | clflush
  | clflushopt
  | clwb
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## AVX-512 Opmask & EVEX Operation Enums -/

/-- EVEX vector operand width (`128`-bit XMM, `256`-bit YMM, or `512`-bit ZMM). -/
inductive VecWidth where
  | w128
  | w256
  | w512
  deriving DecidableEq, Repr, Inhabited, BEq

namespace VecWidth

/-- Byte width (`16`, `32`, or `64`). -/
@[simp, reducible] def bytes : VecWidth → Nat
  | .w128 => 16
  | .w256 => 32
  | .w512 => 64

/-- Bit width (`128`, `256`, or `512`). -/
@[simp, reducible] def bits : VecWidth → Nat
  | .w128 => 128
  | .w256 => 256
  | .w512 => 512

/-- Natural alignment bitmask (`15`, `31`, or `63`). -/
@[inline] def alignMask : VecWidth → BitVec 64
  | .w128 => 0x0f#64
  | .w256 => 0x1f#64
  | .w512 => 0x3f#64

end VecWidth

/-- 5-bit vector register (`zmm0..zmm31`) or memory operand for EVEX instructions. -/
inductive ZmmRm where
  | reg (r : ZmmReg)
  | mem (addr : MemAddr)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Opmask register, GPR, or memory operand for `KMOV{B,W,D,Q}` (compact design inspired by
    `@gshruthi`'s `KRegOrGprMem`). -/
inductive KMaskRm where
  | kreg (k : KMaskReg)
  | gpr  (r : Reg64)
  | mem  (addr : MemAddr)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- EVEX masking and embedded-broadcast modifiers (`mask = .k0` means unmasked; compact design
    credited to `@gshruthi`). -/
structure EvexMask where
  mask      : KMaskReg := .k0
  zeroing   : Bool := false
  broadcast : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Binary VEX opmask ALU operations (`KAND`/`KANDN`/`KOR`/`KXNOR`/`KXOR`/`KADD` `{B,W,D,Q}`). -/
inductive OpmaskBinOp where
  | kand
  | kandn
  | kor
  | kxnor
  | kxor
  | kadd
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Immediate opmask shift operations (`KSHIFTL`/`KSHIFTR` `{B,W,D,Q}`). -/
inductive OpmaskShiftOp where
  | kshiftl
  | kshiftr
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Opmask flag-setting test operations (`KORTEST`/`KTEST` `{B,W,D,Q}`). -/
inductive OpmaskTestOp where
  | kortest
  | ktest
  deriving DecidableEq, Repr, Inhabited, BEq

/-- EVEX masked integer vector move kind (`VMOVDQU{8,16,32,64}` unaligned, `VMOVDQA{32,64}` aligned). -/
inductive EvexMoveKind where
  | vmovdqu (elem : SseElemSize)
  | vmovdqa (elem : SseElemSize)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace EvexMoveKind

/-- Masking element granularity (`8`, `16`, `32`, or `64` bits). -/
@[inline] def elem : EvexMoveKind → SseElemSize
  | .vmovdqu e | .vmovdqa e => e

/-- Whether memory operands enforce natural `16`/`32`/`64`-byte alignment (`#GP` if misaligned). -/
@[inline] def requiresAligned : EvexMoveKind → Bool
  | .vmovdqa _ => true
  | .vmovdqu _ => false

end EvexMoveKind

/-- Per-lane variable shift or rotate direction for EVEX integer vector shifts/rotates. -/
inductive EvexVarShiftDir where
  | sll
  | srl
  | sra
  | rol
  | ror
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Single-source EVEX integer operations (optionally parameterized by an 8-bit immediate). -/
inductive EvexUnaryOp where
  | vpabs     (sz : SseElemSize)
  | vplzcnt   (sz : SseElemSize)
  | vpopcnt   (sz : SseElemSize)
  | vpmovExt  (op : SsePmovExtOp)
  | vpshuf    (op : SseShuffleOp)
  | vpermqImm
  | vshiftImm (op : SseShiftOp)
  | vrotImm   (left : Bool) (isQ : Bool)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Two-source EVEX integer, permute, and crypto operations (`dst := op(src1, src2)`). -/
inductive EvexBinOp where
  | vpadd      (sz : SseElemSize)
  | vpsub      (sz : SseElemSize)
  | vpadds     (sz : SseElemSize)
  | vpaddus    (sz : SseElemSize)
  | vpsubs     (sz : SseElemSize)
  | vpsubus    (sz : SseElemSize)
  | vpavg      (sz : SseElemSize)
  | vpand      (isQ : Bool)
  | vpandn     (isQ : Bool)
  | vpor       (isQ : Bool)
  | vpxor      (isQ : Bool)
  | vpmullw
  | vpmulld
  | vpmullq
  | vpmulhw
  | vpmulhuw
  | vpmulhrsw
  | vpmuldq
  | vpmuludq
  | vpmaddwd
  | vpmaddubsw
  | vpmins     (sz : SseElemSize)
  | vpminu     (sz : SseElemSize)
  | vpmaxs     (sz : SseElemSize)
  | vpmaxu     (sz : SseElemSize)
  | vpsadbw
  | vshiftReg  (op : SseShiftOp)
  | vvarShift  (dir : EvexVarShiftDir) (sz : SseElemSize)
  | vpunpckl   (sz : SseElemSize)
  | vpunpckh   (sz : SseElemSize)
  | vpacksswb
  | vpackssdw
  | vpackuswb
  | vpackusdw
  | vpshufb
  | vpblendm   (sz : SseElemSize)
  | vperm      (sz : SseElemSize)
  | vaes       (op : AesOp)
  | vgf2p8mulb
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Two-source EVEX integer and crypto operations with an 8-bit immediate (`dst := op(src1, src2, imm)`). -/
inductive EvexBinImmOp where
  | vpalignr
  | valign       (isQ : Bool)
  | vshufi       (isQ : Bool)
  | vpshld       (sz : SseElemSize)
  | vpshrd       (sz : SseElemSize)
  | vpclmulqdq
  | vgf2p8affine (op : GfniAffineOp)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Three-source EVEX operations updating `dst` using `(dst, src1, src2, imm)`. -/
inductive EvexTernaryOp where
  | vpternlog (isQ : Bool)
  | vpermt2   (sz : SseElemSize)
  | vpermi2   (sz : SseElemSize)
  | vpmadd52  (hi : Bool)
  | vpshldv   (sz : SseElemSize)
  | vpshrdv   (sz : SseElemSize)
  | vpdpbusd  (sat : Bool)
  | vpdpwssd  (sat : Bool)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- EVEX vector-to-opmask compare, test, and bit-shuffle operations (`k1{k2}, src1, src2`). -/
inductive EvexCmpKind where
  | vpcmp       (sz : SseElemSize) (unsigned : Bool) (imm : BitVec 8)
  | vpcmpeq     (sz : SseElemSize)
  | vpcmpgt     (sz : SseElemSize)
  | vptestm     (sz : SseElemSize)
  | vptestnm    (sz : SseElemSize)
  | vpshufbitqmb
  deriving DecidableEq, Repr, Inhabited, BEq

/-- EVEX scalar/sub-vector broadcast operations (`VPBROADCAST*`, `VBROADCASTI*`). -/
inductive EvexBroadcastOp where
  | vpbroadcast     (sz : SseElemSize)
  | vbroadcasti32x2
  | vbroadcasti32x4
  | vbroadcasti64x2
  | vbroadcasti32x8
  | vbroadcasti64x4
  deriving DecidableEq, Repr, Inhabited, BEq

namespace EvexBroadcastOp

/-- Memory operand byte width (`1`, `2`, `4`, `8`, `16`, or `32` bytes). -/
@[inline] def memBytes : EvexBroadcastOp → Nat
  | .vpbroadcast sz   => sz.bytes
  | .vbroadcasti32x2  => 8
  | .vbroadcasti32x4  => 16
  | .vbroadcasti64x2  => 16
  | .vbroadcasti32x8  => 32
  | .vbroadcasti64x4  => 32

/-- Masking element granularity (`b8`/`w16`/`d32`/`q64`). -/
@[inline] def maskElem : EvexBroadcastOp → SseElemSize
  | .vpbroadcast sz  => sz
  | .vbroadcasti32x2 | .vbroadcasti32x4 | .vbroadcasti32x8 => .d32
  | .vbroadcasti64x2 | .vbroadcasti64x4                    => .q64

end EvexBroadcastOp

/-- EVEX 128-bit and 256-bit lane extract/insert variants (`VEXTRACTI*` / `VINSERTI*`). -/
inductive EvexLaneXferOp where
  | i32x4
  | i64x2
  | i32x8
  | i64x4
  deriving DecidableEq, Repr, Inhabited, BEq

namespace EvexLaneXferOp

/-- Sub-vector byte width (`16` for 128-bit lanes, `32` for 256-bit lanes). -/
@[inline] def subBytes : EvexLaneXferOp → Nat
  | .i32x4 | .i64x2 => 16
  | .i32x8 | .i64x4 => 32

/-- Sub-vector bit width (`128` or `256`). -/
@[inline] def subBits : EvexLaneXferOp → Nat
  | .i32x4 | .i64x2 => 128
  | .i32x8 | .i64x4 => 256

/-- Masking element granularity (`.d32` or `.q64`). -/
@[inline] def maskElem : EvexLaneXferOp → SseElemSize
  | .i32x4 | .i32x8 => .d32
  | .i64x2 | .i64x4 => .q64

end EvexLaneXferOp

/-! ## x86-64 Instruction AST -/

/-- Decoded x86-64 instruction AST. -/
inductive Instr where
  -- Data movement
  | mov     (sz : OpSize) (dst : RmOperand) (src : Operand)
  | movabs  (dst : Reg64) (imm : BitVec 64)
  | movzx   (dstSz srcSz : OpSize) (dst : Reg64) (src : RmOperand)
  | movsx   (dstSz srcSz : OpSize) (dst : Reg64) (src : RmOperand)
  | movsxd  (dstSz : OpSize) (dst : Reg64) (src : RmOperand)
  | lea     (sz : OpSize) (dst : Reg64) (addr : MemAddr)
  | xchg    (sz : OpSize) (dst src : RmOperand)
  | cmovcc  (cc : CondCode) (sz : OpSize) (dst : Reg64) (src : RmOperand)
  | setcc   (cc : CondCode) (dst : RmOperand)
  | push    (sz : OpSize) (src : Operand)
  | pop     (sz : OpSize) (dst : RmOperand)
  | pushf   (sz : OpSize)
  | popf    (sz : OpSize)
  | lahf
  | sahf
  | signExt (op : SignExtOp)
  | bswap   (sz : OpSize) (dst : Reg64)
  | movbeLoad  (sz : OpSize) (dst : Reg64) (addr : MemAddr)
  | movbeStore (sz : OpSize) (addr : MemAddr) (src : Reg64)

  -- ALU & arithmetic
  | alu     (op : AluOp) (sz : OpSize) (dst : RmOperand) (src : Operand)
  | test    (sz : OpSize) (lhs : RmOperand) (rhs : Operand)
  | unary   (op : UnaryOp) (sz : OpSize) (dst : RmOperand)
  | imul2   (sz : OpSize) (dst : Reg64) (src : RmOperand)
  | imul3   (sz : OpSize) (dst : Reg64) (src : RmOperand) (imm : BitVec 64)
  | mulDiv  (op : MulDivOp) (sz : OpSize) (src : RmOperand)
  | shift   (op : ShiftOp) (sz : OpSize) (dst : RmOperand) (cnt : ShiftCount)
  | shld    (sz : OpSize) (dst : RmOperand) (src : Reg64) (cnt : ShiftCount)
  | shrd    (sz : OpSize) (dst : RmOperand) (src : Reg64) (cnt : ShiftCount)
  | bitTest (op : BitTestOp) (sz : OpSize) (dst : RmOperand) (bit : Operand)
  | bsf     (sz : OpSize) (dst : Reg64) (src : RmOperand)
  | bsr     (sz : OpSize) (dst : Reg64) (src : RmOperand)
  | tzcnt   (sz : OpSize) (dst : Reg64) (src : RmOperand)
  | lzcnt   (sz : OpSize) (dst : Reg64) (src : RmOperand)
  | popcnt  (sz : OpSize) (dst : Reg64) (src : RmOperand)
  | andn    (sz : OpSize) (dst src1 : Reg64) (src2 : RmOperand)
  | bextr   (sz : OpSize) (dst : Reg64) (src1 : RmOperand) (src2 : Reg64)
  | blsi    (sz : OpSize) (dst : Reg64) (src : RmOperand)
  | blsmsk  (sz : OpSize) (dst : Reg64) (src : RmOperand)
  | blsr    (sz : OpSize) (dst : Reg64) (src : RmOperand)
  | bzhi    (sz : OpSize) (dst : Reg64) (src1 : RmOperand) (src2 : Reg64)
  | mulx    (sz : OpSize) (dstHi dstLo : Reg64) (src : RmOperand)
  | pdep    (sz : OpSize) (dst src : Reg64) (mask : RmOperand)
  | pext    (sz : OpSize) (dst src : Reg64) (mask : RmOperand)
  | rorx    (sz : OpSize) (dst : Reg64) (src : RmOperand) (imm : BitVec 8)
  | shlx    (sz : OpSize) (dst : Reg64) (src : RmOperand) (cnt : Reg64)
  | shrx    (sz : OpSize) (dst : Reg64) (src : RmOperand) (cnt : Reg64)
  | sarx    (sz : OpSize) (dst : Reg64) (src : RmOperand) (cnt : Reg64)
  | adcx    (sz : OpSize) (dst : Reg64) (src : RmOperand)
  | adox    (sz : OpSize) (dst : Reg64) (src : RmOperand)
  | cmpxchg (sz : OpSize) (dst : RmOperand) (src : RmOperand)
  | cmpxchg16b (addr : MemAddr)
  | xadd    (sz : OpSize) (dst : RmOperand) (src : RmOperand)

  -- Control flow & system
  | jmpRel  (disp : BitVec 64)
  | jmpInd  (target : RmOperand)
  | jccRel  (cc : CondCode) (disp : BitVec 64)
  | callRel (disp : BitVec 64)
  | callInd (target : RmOperand)
  | ret     (imm16 : BitVec 16)
  | syscall
  | cpuid
  | xgetbv
  | hlt
  | ud2
  | int3
  | nop
  | pause
  | cld
  | std
  | fence     (kind : FenceKind)
  | prefetch  (hint : BitVec 8) (addr : MemAddr)
  | prefetchw (addr : MemAddr)

  -- String operations
  | movs    (sz : OpSize) (pfx : RepPrefix)
  | stos    (sz : OpSize) (pfx : RepPrefix)
  | lods    (sz : OpSize) (pfx : RepPrefix)
  | scas    (sz : OpSize) (pfx : RepPrefix)
  | cmps    (sz : OpSize) (pfx : RepPrefix)

  -- Atomic / LOCK-prefixed memory operations
  | lockAlu        (op : AluOp) (sz : OpSize) (addr : MemAddr) (src : Operand)
  | lockIncDec     (op : UnaryOp) (sz : OpSize) (addr : MemAddr)
  | lockCmpxchg    (sz : OpSize) (addr : MemAddr) (src : RmOperand)
  | lockCmpxchg16b (addr : MemAddr)
  | lockXadd       (sz : OpSize) (addr : MemAddr) (src : RmOperand)
  | xchgMem     (sz : OpSize) (addr : MemAddr) (reg : RmOperand)
  | lockBitTest (op : BitTestOp) (sz : OpSize) (addr : MemAddr) (bit : Operand)

  -- SSE / SSE2 moves, packed integer, and scalar floating-point
  | sseMove128   (kind : SseMoveKind) (dst src : XmmRm)
  | movss        (dst src : XmmRm)
  | movsd        (dst src : XmmRm)
  | movdToXmm    (dst : XmmReg) (src : RmOperand)
  | movdFromXmm  (dst : RmOperand) (src : XmmReg)
  | movqToXmm    (dst : XmmReg) (src : RmOperand)
  | movqFromXmm  (dst : RmOperand) (src : XmmReg)
  | movqXmm      (dst src : XmmRm)
  | sseBitwise   (op : SseBitOp) (dst : XmmReg) (src : XmmRm)
  | ssePackedInt (op : SsePackedIntOp) (dst : XmmReg) (src : XmmRm)
  | pmovmskb     (dst : Reg64) (src : XmmReg)
  | sseShuffle   (op : SseShuffleOp) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
  | sseShiftImm  (op : SseShiftOp) (dst : XmmReg) (imm : BitVec 8)
  | sseShiftReg  (op : SseShiftOp) (dst : XmmReg) (src : XmmRm)
  | pextrw       (dst : Reg64) (src : XmmReg) (imm : BitVec 8)
  | pinsrw       (dst : XmmReg) (src : RmOperand) (imm : BitVec 8)
  | sseFpBin     (op : SseFpBinOp) (w : SseScalarWidth) (dst : XmmReg) (src : XmmRm)
  | sseFpSqrt    (w : SseScalarWidth) (dst : XmmReg) (src : XmmRm)
  | sseFpCmp     (ordered : Bool) (w : SseScalarWidth) (lhs : XmmReg) (rhs : XmmRm)
  | cvtsi2s      (w : SseScalarWidth) (srcSz : OpSize) (dst : XmmReg) (src : RmOperand)
  | cvtts2si     (w : SseScalarWidth) (dstSz : OpSize) (dst : Reg64) (src : XmmRm)
  | cvts2si      (w : SseScalarWidth) (dstSz : OpSize) (dst : Reg64) (src : XmmRm)
  | cvtss2sd     (dst : XmmReg) (src : XmmRm)
  | cvtsd2ss     (dst : XmmReg) (src : XmmRm)
  | stmxcsr      (dst : MemAddr)
  | ldmxcsr      (src : MemAddr)

  -- SSE1–SSE4.2 extended packed integer, packed FP, shuffles, blends, extracts, non-temporal, CRC32, & PCMP*STR*
  | ssePackedIntExt (op : SsePackedIntExtOp) (dst : XmmReg) (src : XmmRm)
  | ssePackedFp     (op : SsePackedFpOp) (w : SsePackedFpWidth) (dst : XmmReg) (src : XmmRm)
  | ssePackedFpCmp  (w : SsePackedFpWidth) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
  | sseCvt          (op : SseCvtOp) (dst : XmmReg) (src : XmmRm)
  | sseRound        (kind : SseRoundKind) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
  | sseShufFp       (isPd : Bool) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
  | sseFpLane       (op : SseFpLaneOp) (dst : XmmReg) (src : XmmRm)
  | sseMovmskFp     (isPd : Bool) (dst : Reg64) (src : XmmReg)
  | sseHalfMem      (op : SseHalfMemOp) (reg : XmmReg) (addr : MemAddr)
  | lddqu           (dst : XmmReg) (addr : MemAddr)
  | palignr         (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
  | sseBlendImm     (op : SseBlendImmOp) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
  | sseBlendVar     (op : SseBlendVarOp) (dst : XmmReg) (src : XmmRm)
  | ptest           (dst : XmmReg) (src : XmmRm)
  | ssePmovExt      (op : SsePmovExtOp) (dst : XmmReg) (src : XmmRm)
  | pinsr           (w : SseElemWidth) (dst : XmmReg) (src : RmOperand) (imm : BitVec 8)
  | pextr           (w : SseElemWidth) (dst : RmOperand) (src : XmmReg) (imm : BitVec 8)
  | pextrw41        (dst : RmOperand) (src : XmmReg) (imm : BitVec 8)
  | insertps        (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
  | extractps       (dst : RmOperand) (src : XmmReg) (imm : BitVec 8)
  | movnti          (sz : OpSize) (addr : MemAddr) (src : Reg64)
  | movnt128        (kind : Movnt128Kind) (addr : MemAddr) (src : XmmReg)
  | movntdqa        (dst : XmmReg) (addr : MemAddr)
  | crc32           (dstSz srcSz : OpSize) (dst : Reg64) (src : RmOperand)
  | pcmpStr         (kind : PcmpStrKind) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)

  -- AVX / AVX2 / F16C / FMA3 (128/256-bit VEX)
  | vzeroupper
  | vzeroall
  | vexMoveLoad      (w : VexWidth) (kind : VexMoveKind) (dst : XmmReg) (src : XmmRm)
  | vexMoveStore     (w : VexWidth) (kind : VexMoveKind) (addr : MemAddr) (src : XmmReg)
  | vexMovdToXmm     (dst : XmmReg) (src : RmOperand)
  | vexMovdFromXmm   (dst : RmOperand) (src : XmmReg)
  | vexMovqToXmm     (dst : XmmReg) (src : RmOperand)
  | vexMovqFromXmm   (dst : RmOperand) (src : XmmReg)
  | vexMovqXmm       (dst : XmmReg) (src : XmmRm)
  | vexMovqStore     (addr : MemAddr) (src : XmmReg)
  | vexMovScalarLoad (isSd : Bool) (dst : XmmReg) (addr : MemAddr)
  | vexMovScalarStore (isSd : Bool) (addr : MemAddr) (src : XmmReg)
  | vexMovScalarReg  (isSd : Bool) (dst src1 src2 : XmmReg)
  | vexHalfMemLoad   (op : SseHalfMemOp) (dst src1 : XmmReg) (addr : MemAddr)
  | vexHalfMemStore  (op : SseHalfMemOp) (addr : MemAddr) (src : XmmReg)
  | vexBitwise       (w : VexWidth) (op : SseBitOp) (isInt : Bool) (dst src1 : XmmReg) (src2 : XmmRm)
  | vexTest          (w : VexWidth) (kind : VexTestKind) (dst : XmmReg) (src : XmmRm)
  | vexMovmsk        (w : VexWidth) (kind : VexMovmskKind) (dst : Reg64) (src : XmmReg)
  | vexPackedInt     (w : VexWidth) (op : SsePackedIntOp) (dst src1 : XmmReg) (src2 : XmmRm)
  | vexPackedIntExt  (w : VexWidth) (op : SsePackedIntExtOp) (dst src1 : XmmReg) (src2 : XmmRm)
  | vexShuffle       (w : VexWidth) (op : SseShuffleOp) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
  | vexShiftImm      (w : VexWidth) (op : SseShiftImmOp) (dst src : XmmReg) (imm : BitVec 8)
  | vexShiftReg      (w : VexWidth) (op : SseShiftRegOp) (dst src1 : XmmReg) (src2 : XmmRm)
  | vexVarShift      (w : VexWidth) (op : VexVarShiftOp) (dst src1 : XmmReg) (src2 : XmmRm)
  | vexPalignr       (w : VexWidth) (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8)
  | vexBlendImm      (w : VexWidth) (op : VexBlendImmOp) (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8)
  | vexBlendVar      (w : VexWidth) (op : VexBlendVarOp) (dst src1 : XmmReg) (src2 : XmmRm) (mask : XmmReg)
  | vexPmovExt       (w : VexWidth) (op : SsePmovExtOp) (dst : XmmReg) (src : XmmRm)
  | vexPinsr         (w : SseElemSize) (dst src1 : XmmReg) (src2 : RmOperand) (imm : BitVec 8)
  | vexPextr         (w : SseElemSize) (dst : RmOperand) (src : XmmReg) (imm : BitVec 8)
  | vexInsertps      (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8)
  | vexExtractps     (dst : RmOperand) (src : XmmReg) (imm : BitVec 8)
  | vexBroadcast     (w : VexWidth) (op : VexBroadcastOp) (dst : XmmReg) (src : XmmRm)
  | vexInsert128     (isInt : Bool) (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8)
  | vexExtract128    (isInt : Bool) (dst : XmmRm) (src : XmmReg) (imm : BitVec 8)
  | vexPerm2x128     (isInt : Bool) (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8)
  | vexPerm          (w : VexWidth) (op : VexPermOp) (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8)
  | vexShufFp        (w : VexWidth) (isPd : Bool) (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8)
  | vexFpLane        (w : VexWidth) (op : SseFpLaneOp) (dst src1 : XmmReg) (src2 : XmmRm)
  | vexMaskmovLoad   (w : VexWidth) (kind : VexMaskmovKind) (dst mask : XmmReg) (addr : MemAddr)
  | vexMaskmovStore  (w : VexWidth) (kind : VexMaskmovKind) (addr : MemAddr) (mask src : XmmReg)
  | vexScalarFp      (op : SseScalarFpOp) (isSd : Bool) (dst src1 : XmmReg) (src2 : XmmRm)
  | vexScalarFpCmp   (isSd : Bool) (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8)
  | vexUcomi         (isSd : Bool) (isComi : Bool) (dst : XmmReg) (src : XmmRm)
  | vexScalarCvt     (op : VexScalarCvtOp) (dst src1 : XmmReg) (src2 : XmmRm)
  | vexCvtFpToGp     (isSd : Bool) (trunc : Bool) (dstSz : OpSize) (dst : Reg64) (src : XmmRm)
  | vexCvtGpToFp     (isSd : Bool) (srcSz : OpSize) (dst src1 : XmmReg) (src2 : RmOperand)
  | vexPackedFp      (w : VexWidth) (op : SsePackedFpOp) (fpW : SsePackedFpWidth) (dst src1 : XmmReg) (src2 : XmmRm)
  | vexPackedFpCmp   (w : VexWidth) (fpW : SsePackedFpWidth) (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8)
  | vexCvt           (w : VexWidth) (op : SseCvtOp) (dst : XmmReg) (src : XmmRm)
  | vexRound         (w : VexWidth) (kind : SseRoundKind) (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8)
  | vcvtph2ps        (w : VexWidth) (dst : XmmReg) (src : XmmRm)
  | vcvtps2ph        (w : VexWidth) (dst : XmmRm) (src : XmmReg) (imm : BitVec 8)
  | vexFma           (kind : FmaKind) (order : FmaOrder) (shape : FmaShape) (dst src1 : XmmReg) (src2 : XmmRm)

  -- AES-NI / VAES, PCLMULQDQ / VPCLMULQDQ, SHA-NI, GFNI, Entropy, Timestamps, & Cache Flush
  | aesRound         (op : AesOp) (dst : XmmReg) (src : XmmRm)
  | aesImc           (dst : XmmReg) (src : XmmRm)
  | aesKeygenAssist  (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
  | vaesRound        (w : VexWidth) (op : AesOp) (dst src1 : XmmReg) (src2 : XmmRm)
  | vaesImc          (dst : XmmReg) (src : XmmRm)
  | vaesKeygenAssist (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
  | pclmulqdq        (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
  | vpclmulqdq       (w : VexWidth) (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8)
  | shaOp            (op : ShaOp) (dst : XmmReg) (src : XmmRm)
  | sha1Rnds4        (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
  | gf2p8Affine      (op : GfniAffineOp) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
  | gf2p8Mul         (dst : XmmReg) (src : XmmRm)
  | vgf2p8Affine     (w : VexWidth) (op : GfniAffineOp) (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8)
  | vgf2p8Mul        (w : VexWidth) (dst src1 : XmmReg) (src2 : XmmRm)
  | rdrand           (sz : OpSize) (dst : Reg64)
  | rdseed           (sz : OpSize) (dst : Reg64)
  | rdtsc
  | rdtscp
  | cacheFlush       (kind : CacheFlushKind) (addr : MemAddr)

  -- AVX-512 VEX opmask (`k0..k7`) and EVEX 128/256/512-bit integer/permute/crypto operations
  | opmaskMov          (sz : OpSize) (dst src : KMaskRm)
  | opmaskBin          (op : OpmaskBinOp) (sz : OpSize) (dst src1 src2 : KMaskReg)
  | opmaskNot          (sz : OpSize) (dst src : KMaskReg)
  | opmaskShift        (op : OpmaskShiftOp) (sz : OpSize) (dst src : KMaskReg) (imm : BitVec 8)
  | opmaskTest         (op : OpmaskTestOp) (sz : OpSize) (src1 src2 : KMaskReg)
  | evexMove           (kind : EvexMoveKind) (w : VecWidth) (dst src : ZmmRm) (mask : EvexMask)
  | evexMovGpr         (toVec : Bool) (isQ : Bool) (zreg : ZmmReg) (rm : RmOperand)
  | evexMovq           (dst src : ZmmRm)
  | evexUnary          (op : EvexUnaryOp) (w : VecWidth) (dst : ZmmReg) (src : ZmmRm) (imm : BitVec 8) (mask : EvexMask)
  | evexBin            (op : EvexBinOp) (w : VecWidth) (dst src1 : ZmmReg) (src2 : ZmmRm) (mask : EvexMask)
  | evexBinImm         (op : EvexBinImmOp) (w : VecWidth) (dst src1 : ZmmReg) (src2 : ZmmRm) (imm : BitVec 8) (mask : EvexMask)
  | evexTernary        (op : EvexTernaryOp) (w : VecWidth) (dst src1 : ZmmReg) (src2 : ZmmRm) (imm : BitVec 8) (mask : EvexMask)
  | evexCmpMask        (kind : EvexCmpKind) (w : VecWidth) (dst : KMaskReg) (src1 : ZmmReg) (src2 : ZmmRm) (mask : EvexMask)
  | evexVecMaskCvt     (toMask : Bool) (sz : SseElemSize) (w : VecWidth) (kreg : KMaskReg) (zreg : ZmmReg)
  | evexBroadcast      (op : EvexBroadcastOp) (w : VecWidth) (dst : ZmmReg) (src : ZmmRm) (mask : EvexMask)
  | evexBroadcastGpr   (sz : SseElemSize) (w : VecWidth) (dst : ZmmReg) (src : Reg64) (mask : EvexMask)
  | evexLaneXfer       (isExtract : Bool) (op : EvexLaneXferOp) (w : VecWidth) (dst : ZmmRm) (src1 : ZmmReg) (src2 : ZmmRm) (imm : BitVec 8) (mask : EvexMask)
  | evexCompressExpand (isCompress : Bool) (sz : SseElemSize) (w : VecWidth) (dst src : ZmmRm) (mask : EvexMask)
  deriving DecidableEq, Repr, Inhabited, BEq

end X86
