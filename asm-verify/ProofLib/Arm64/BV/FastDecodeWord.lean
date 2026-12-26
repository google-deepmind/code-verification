/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Decode
public import ProofLib.Arm64.BV.FastDecode

/-!
# Fast `Nat`-Level AArch64 32-Bit Word Decoder (`ProofLib.Arm64.BV.FastDecodeWord`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Proof`, `0` TCB).
- **Purpose**: Kernel-fast O(1) `op0`-dispatched (`bits[28:25]`) AArch64 32-bit instruction
  decoder `decodeFastNat` / `decodeFastBytes4` using native `Nat` bit primitives (`Nat.land`,
  `Nat.lor`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.beq`, `Nat.ble`) and verified against
  `Arm64.decode` in O(1) via `AtomSep.FastDecode.decode_of_encodeFastNat` and
  `decode_of_checkLogicalImmFast` (falling back to `Arm64.decode` on unindexed encodings).
-/

set_option autoImplicit false

namespace AtomSep.FastDecode

open Arm64

public section

/-- Pack 4 little-endian bytes into a 32-bit `Nat` without constructing intermediate `BitVec`s. -/
@[expose] def word32Nat (b0 b1 b2 b3 : BitVec 8) : Nat :=
  Nat.lor b0.toFin.val
    (Nat.lor (Nat.shiftLeft b1.toFin.val 8)
      (Nat.lor (Nat.shiftLeft b2.toFin.val 16)
        (Nat.shiftLeft b3.toFin.val 24)))

@[expose] def natBit (n k : Nat) : Bool :=
  !(Nat.beq (Nat.land (Nat.shiftRight n k) 1) 0)

@[expose] def natBits (n k mask : Nat) : Nat :=
  Nat.land (Nat.shiftRight n k) mask

@[expose] def natToRegZR (r : Nat) : Reg :=
  match Nat.beq r 31 with
  | true => .xzr
  | false => .gpr (BitVec.ofNat 5 r)

@[expose] def natToRegSP (r : Nat) : Reg :=
  match Nat.beq r 31 with
  | true => .sp
  | false => .gpr (BitVec.ofNat 5 r)

@[expose] def natToWidth (sf : Bool) : RegWidth :=
  match sf with | true => .W64 | false => .W32

@[expose] def natToAddSubOp (bits2 : Nat) : AddSubOp :=
  match Nat.ble 2 bits2 with
  | false => match Nat.beq bits2 0 with | true => .ADD | false => .ADDS
  | true => match Nat.beq bits2 2 with | true => .SUB | false => .SUBS

@[expose] def natToLogicalOp (opc : Nat) (nBit : Bool) : LogicalOp :=
  match Nat.ble 2 opc with
  | false =>
      match Nat.beq opc 0 with
      | true => match nBit with | false => .AND | true => .BIC
      | false => match nBit with | false => .ORR | true => .ORN
  | true =>
      match Nat.beq opc 2 with
      | true => match nBit with | false => .EOR | true => .EON
      | false => match nBit with | false => .ANDS | true => .BICS

@[expose] def natToShiftType (bits2 : Nat) : ShiftType :=
  match Nat.ble 2 bits2 with
  | false => match Nat.beq bits2 0 with | true => .LSL | false => .LSR
  | true => match Nat.beq bits2 2 with | true => .ASR | false => .ROR

@[expose] def natToExtendType (bits3 : Nat) : ExtendType :=
  match Nat.ble 4 bits3 with
  | false =>
      match Nat.ble 2 bits3 with
      | false => match Nat.beq bits3 0 with | true => .UXTB | false => .UXTH
      | true => match Nat.beq bits3 2 with | true => .UXTW | false => .UXTX
  | true =>
      match Nat.ble 6 bits3 with
      | false => match Nat.beq bits3 4 with | true => .SXTB | false => .SXTH
      | true => match Nat.beq bits3 6 with | true => .SXTW | false => .SXTX

@[expose] def natToCondCode (bits4 : Nat) : CondCode :=
  match Nat.ble 8 bits4 with
  | false =>
      match Nat.ble 4 bits4 with
      | false =>
          match Nat.ble 2 bits4 with
          | false => match Nat.beq bits4 0 with | true => .EQ | false => .NE
          | true => match Nat.beq bits4 2 with | true => .CS | false => .CC
      | true =>
          match Nat.ble 6 bits4 with
          | false => match Nat.beq bits4 4 with | true => .MI | false => .PL
          | true => match Nat.beq bits4 6 with | true => .VS | false => .VC
  | true =>
      match Nat.ble 12 bits4 with
      | false =>
          match Nat.ble 10 bits4 with
          | false => match Nat.beq bits4 8 with | true => .HI | false => .LS
          | true => match Nat.beq bits4 10 with | true => .GE | false => .LT
      | true =>
          match Nat.ble 14 bits4 with
          | false => match Nat.beq bits4 12 with | true => .GT | false => .LE
          | true => match Nat.beq bits4 14 with | true => .AL | false => .NV

@[expose] def natToCondSelectOp (opBit o2Bit : Bool) : CondSelectOp :=
  match opBit, o2Bit with
  | false, false => .CSEL
  | false, true  => .CSINC
  | true,  false => .CSINV
  | true,  true  => .CSNEG

@[expose] def natToMemWidth (bits2 : Nat) : MemWidth :=
  match Nat.ble 2 bits2 with
  | false => match Nat.beq bits2 0 with | true => .B8 | false => .H16
  | true => match Nat.beq bits2 2 with | true => .W32 | false => .X64

@[expose] def natToAtomicOp (bits3 : Nat) : AtomicOp :=
  match Nat.ble 4 bits3 with
  | false =>
      match Nat.ble 2 bits3 with
      | false => match Nat.beq bits3 0 with | true => .ADD | false => .CLR
      | true => match Nat.beq bits3 2 with | true => .EOR | false => .SET
  | true =>
      match Nat.ble 6 bits3 with
      | false => match Nat.beq bits3 4 with | true => .SMAX | false => .SMIN
      | true => match Nat.beq bits3 6 with | true => .UMAX | false => .UMIN

@[expose] def natToAesOp (bits2 : Nat) : AesOp :=
  match Nat.ble 2 bits2 with
  | false => match Nat.beq bits2 0 with | true => .AESE | false => .AESD
  | true => match Nat.beq bits2 2 with | true => .AESMC | false => .AESIMC

@[expose] def signExt64 (val signBit negMask shift : Nat) : BitVec 64 :=
  let raw := match Nat.beq (Nat.land val signBit) 0 with
    | true => val
    | false => Nat.lor val negMask
  BitVec.ofNat 64 (Nat.land (Nat.shiftLeft raw shift) 0xffffffffffffffff)

@[expose] def mkLoadStoreFast (sizeBits opc : Nat) (rt : Reg) (addr : AddrMode) : Option Instr :=
  match Nat.ble 2 sizeBits with
  | false =>
      match Nat.beq sizeBits 0 with
      | true =>
          match Nat.ble 2 opc with
          | false => match Nat.beq opc 0 with | true => some (.str .B8 rt addr) | false => some (.ldr .W32 .B8 false rt addr)
          | true => match Nat.beq opc 2 with | true => some (.ldr .W64 .B8 true rt addr) | false => some (.ldr .W32 .B8 true rt addr)
      | false =>
          match Nat.ble 2 opc with
          | false => match Nat.beq opc 0 with | true => some (.str .H16 rt addr) | false => some (.ldr .W32 .H16 false rt addr)
          | true => match Nat.beq opc 2 with | true => some (.ldr .W64 .H16 true rt addr) | false => some (.ldr .W32 .H16 true rt addr)
  | true =>
      match Nat.beq sizeBits 2 with
      | true =>
          match Nat.ble 2 opc with
          | false => match Nat.beq opc 0 with | true => some (.str .W32 rt addr) | false => some (.ldr .W32 .W32 false rt addr)
          | true => match Nat.beq opc 2 with | true => some (.ldr .W64 .W32 true rt addr) | false => none
      | false =>
          match Nat.ble 2 opc with
          | false => match Nat.beq opc 0 with | true => some (.str .X64 rt addr) | false => some (.ldr .W64 .X64 false rt addr)
          | true => none

@[expose] def decodeSimdLsTypeFast (sizeBits opc : Nat) : Option (Bool × SimdMemSize × Nat) :=
  match Nat.ble 2 opc with
  | false =>
      let isLoad := Nat.beq opc 1
      match Nat.ble 2 sizeBits with
      | false => match Nat.beq sizeBits 0 with | true => some (isLoad, .B8, 0) | false => some (isLoad, .H16, 1)
      | true => match Nat.beq sizeBits 2 with | true => some (isLoad, .S32, 2) | false => some (isLoad, .D64, 3)
  | true =>
      match Nat.beq sizeBits 0 with
      | true => some (Nat.beq opc 3, .Q128, 4)
      | false => none

/-- Group `op0 ∈ {8, 9}` (`0b100x`): Data Processing — Immediate. -/
@[expose] def decodeDpImmFast (n : Nat) : Option Instr :=
  let sf := natBit n 31
  let w := natToWidth sf
  let op23 := natBits n 23 63
  -- 10000x: ADR/ADRP (op23 == 32 or 33)
  match Nat.beq (Nat.land op23 62) 32 with
  | true =>
      let immhi := natBits n 5 0x7ffff
      let immlo := natBits n 29 3
      let imm21 := Nat.lor (Nat.shiftLeft immhi 2) immlo
      let off := match sf with
        | true => signExt64 imm21 0x100000 0xffffffffffe00000 12
        | false => signExt64 imm21 0x100000 0xffffffffffe00000 0
      some (.adr sf (natToRegZR (natBits n 0 31)) off)
  | false =>
  -- 100010: ADD/SUB imm (op23 == 34)
  match Nat.beq op23 34 with
  | true =>
      let op := natToAddSubOp (natBits n 29 3)
      let sh := natBit n 22
      let imm12 := BitVec.ofNat 12 (natBits n 10 4095)
      let rn := natToRegSP (natBits n 5 31)
      let rdBits := natBits n 0 31
      let rd := match op.setsFlags with | true => natToRegZR rdBits | false => natToRegSP rdBits
      some (.addSubImm w op rd rn imm12 sh)
  | false =>
  -- 100100: Logical imm (op23 == 36)
  match Nat.beq op23 36 with
  | true =>
      let immN := natBit n 22
      match !sf && immN with
      | true => none
      | false =>
          let opc := natBits n 29 3
          let immr := BitVec.ofNat 6 (natBits n 16 63)
          let imms := BitVec.ofNat 6 (natBits n 10 63)
          match decodeBitMasks immN imms immr with
          | none => none
          | some mask =>
              let op := natToLogicalOp opc false
              let rdBits := natBits n 0 31
              let rd := match Nat.beq opc 3 with | true => natToRegZR rdBits | false => natToRegSP rdBits
              some (.logicalImm w op rd (natToRegZR (natBits n 5 31)) mask)
  | false =>
  -- 100101: Move wide (op23 == 37)
  match Nat.beq op23 37 with
  | true =>
      let hwBits := natBits n 21 3
      match !sf && Nat.ble 2 hwBits with
      | true => none
      | false =>
          let opc := natBits n 29 3
          let imm16 := BitVec.ofNat 16 (natBits n 5 0xffff)
          let rd := natToRegZR (natBits n 0 31)
          let hw := Nat.shiftLeft hwBits 4
          match Nat.beq opc 2 with
          | true => some (.moveWide w .MOVZ rd imm16 hw)
          | false =>
              match Nat.beq opc 3 with
              | true => some (.moveWide w .MOVK rd imm16 hw)
              | false =>
                  match Nat.beq opc 0 with
                  | true => some (.moveWide w .MOVN rd imm16 hw)
                  | false => none
  | false =>
  -- 100110: Bitfield (op23 == 38)
  match Nat.beq op23 38 with
  | true =>
      let nBit := natBit n 22
      let immr := natBits n 16 63
      let imms := natBits n 10 63
      match (sf != nBit) || (!sf && (Nat.ble 32 immr || Nat.ble 32 imms)) with
      | true => none
      | false =>
          let opc := natBits n 29 3
          let rn := natToRegZR (natBits n 5 31)
          let rd := natToRegZR (natBits n 0 31)
          match Nat.beq opc 2 with
          | true => some (.bitfield w .UBFM rd rn immr imms)
          | false =>
              match Nat.beq opc 0 with
              | true => some (.bitfield w .SBFM rd rn immr imms)
              | false =>
                  match Nat.beq opc 1 with
                  | true => some (.bitfield w .BFM rd rn immr imms)
                  | false => none
  | false =>
  -- 100111: Extract (op23 == 39, bit30 == 0)
  match Nat.beq (Nat.land n 0x7f800000) 0x13800000 with
  | true =>
      let nBit := natBit n 22
      let o0 := natBit n 21
      let imms := natBits n 10 63
      match (sf != nBit) || o0 || (!sf && Nat.ble 32 imms) with
      | true => none
      | false =>
          some (.extr w (natToRegZR (natBits n 0 31)) (natToRegZR (natBits n 5 31))
            (natToRegZR (natBits n 16 31)) imms)
  | false => none

/-- Group `op0 ∈ {10, 11}` (`0b101x`): Branches, Exception Generation, System. -/
@[expose] def decodeBranchSysFast (n : Nat) : Option Instr :=
  -- Unconditional branch B/BL: bits[30:26] == 00101
  match Nat.beq (Nat.land n 0x7c000000) 0x14000000 with
  | true =>
      let off := signExt64 (natBits n 0 0x3ffffff) 0x2000000 0xfffffffffc000000 2
      match natBit n 31 with | true => some (.bl off) | false => some (.b off)
  | false =>
  -- CBZ/CBNZ: bits[30:25] == 011010
  match Nat.beq (Nat.land n 0x7e000000) 0x34000000 with
  | true =>
      let off := signExt64 (natBits n 5 0x7ffff) 0x40000 0xfffffffffff80000 2
      some (.cbz (natToWidth (natBit n 31)) (natBit n 24) (natToRegZR (natBits n 0 31)) off)
  | false =>
  -- TBZ/TBNZ: bits[30:25] == 011011
  match Nat.beq (Nat.land n 0x7e000000) 0x36000000 with
  | true =>
      let b5 := natBit n 31
      let bitPos := Nat.add (match b5 with | true => 32 | false => 0) (natBits n 19 31)
      let off := signExt64 (natBits n 5 0x3fff) 0x2000 0xffffffffffffc000 2
      some (.tbz (natToWidth b5) (natBit n 24) (natToRegZR (natBits n 0 31)) bitPos off)
  | false =>
  -- B.cond: bits[31:24] == 0x54, bit[4] == 0
  match Nat.beq (Nat.land n 0xff000010) 0x54000000 with
  | true =>
      let off := signExt64 (natBits n 5 0x7ffff) 0x40000 0xfffffffffff80000 2
      some (.bCond (natToCondCode (natBits n 0 15)) off)
  | false =>
  -- BR / BLR / RET
  match Nat.beq (Nat.land n 0xff9ffc1f) 0xd61f0000 with
  | true =>
      let opc := natBits n 21 3
      let rn := natToRegZR (natBits n 5 31)
      match Nat.beq opc 2 with
      | true => some (.ret rn)
      | false =>
          match Nat.beq opc 1 with
          | true => some (.blr rn)
          | false => match Nat.beq opc 0 with | true => some (.br rn) | false => none
  | false =>
  -- NOP
  match Nat.beq n 0xd503201f with
  | true => some .nop
  | false =>
  -- MRS / MSR
  match Nat.beq (Nat.land n 0xffd00000) 0xd5100000 with
  | true =>
      some (.sysReg (natBit n 21) (BitVec.ofNat 15 (natBits n 5 0x7fff))
        (natToRegZR (natBits n 0 31)))
  | false =>
  -- HINT
  match Nat.beq (Nat.land n 0xfffff01f) 0xd503201f with
  | true => some (.hint (BitVec.ofNat 7 (natBits n 5 127)))
  | false =>
  -- BARRIER
  match Nat.beq (Nat.land n 0xfffff01f) 0xd503301f with
  | true =>
      let op2 := natBits n 5 7
      match Nat.beq op2 2 || Nat.beq op2 4 || Nat.beq op2 5 || Nat.beq op2 6 with
      | true => some (.barrier (BitVec.ofNat 4 (natBits n 8 15)) (BitVec.ofNat 3 op2))
      | false => none
  | false =>
  -- MSR DIT, #imm4
  match Nat.beq (Nat.land n 0xfffff0ff) 0xd503405f with
  | true => some (.msrDitImm (BitVec.ofNat 4 (natBits n 8 15)))
  | false =>
  -- DC ZVA / DC CVAU / IC IVAU
  match Nat.beq (Nat.land n 0xffffffe0) 0xd50b7420 with
  | true => some (.dcZva (natToRegZR (natBits n 0 31)))
  | false =>
  match Nat.beq (Nat.land n 0xffffffe0) 0xd50b7b20 with
  | true => some (.dcCvau (natToRegZR (natBits n 0 31)))
  | false =>
  match Nat.beq (Nat.land n 0xffffffe0) 0xd50b7520 with
  | true => some (.icIvau (natToRegZR (natBits n 0 31)))
  | false => none

/-- Group `op0 ∈ {5, 13}` (`0bx101`): Data Processing — Register. -/
@[expose] def decodeDpRegFast (n : Nat) : Option Instr :=
  let sf := natBit n 31
  let w := natToWidth sf
  let op24 := natBits n 24 31
  -- Logical (shifted register): op24 == 0x0a
  match Nat.beq op24 10 with
  | true =>
      let imm6 := natBits n 10 63
      match !sf && Nat.ble 32 imm6 with
      | true => none
      | false =>
          let op := natToLogicalOp (natBits n 29 3) (natBit n 21)
          let sh := natToShiftType (natBits n 22 3)
          some (.logicalShift w op (natToRegZR (natBits n 0 31))
            (natToRegZR (natBits n 5 31)) (natToRegZR (natBits n 16 31)) sh imm6)
  | false =>
  -- Add/sub (shifted / extended register): op24 == 0x0b
  match Nat.beq op24 11 with
  | true =>
      let op := natToAddSubOp (natBits n 29 3)
      match natBit n 21 with
      | false =>
          let shBits := natBits n 22 3
          let imm6 := natBits n 10 63
          match Nat.beq shBits 3 || (!sf && Nat.ble 32 imm6) with
          | true => none
          | false =>
              some (.addSubShift w op (natToRegZR (natBits n 0 31))
                (natToRegZR (natBits n 5 31)) (natToRegZR (natBits n 16 31))
                (natToShiftType shBits) imm6)
      | true =>
          match Nat.beq (natBits n 22 3) 0 with
          | false => none
          | true =>
              let imm3 := natBits n 10 7
              match Nat.ble 5 imm3 with
              | true => none
              | false =>
                  let rdBits := natBits n 0 31
                  let rd := match op.setsFlags with | true => natToRegZR rdBits | false => natToRegSP rdBits
                  some (.addSubExt w op rd (natToRegSP (natBits n 5 31))
                    (natToRegZR (natBits n 16 31)) (natToExtendType (natBits n 13 7)) imm3)
  | false =>
  -- Data-processing (3 source): bits[30:24] == 0x1b
  match Nat.beq (Nat.land n 0x7f000000) 0x1b000000 with
  | true =>
      let op31 := natBits n 21 7
      let o0 := natBit n 15
      let raBits := natBits n 10 31
      let rd := natToRegZR (natBits n 0 31)
      let rn := natToRegZR (natBits n 5 31)
      let rm := natToRegZR (natBits n 16 31)
      let ra := natToRegZR raBits
      match Nat.beq op31 0 with
      | true => some (.dataProc3 w (match o0 with | false => .MADD | true => .MSUB) rd rn rm ra)
      | false =>
          match sf with
          | false => none
          | true =>
              match Nat.beq op31 1 with
              | true => some (.dataProc3 .W64 (match o0 with | false => .SMADDL | true => .SMSUBL) rd rn rm ra)
              | false =>
              match Nat.beq op31 5 with
              | true => some (.dataProc3 .W64 (match o0 with | false => .UMADDL | true => .UMSUBL) rd rn rm ra)
              | false =>
              match Nat.beq op31 2 && !o0 && Nat.beq raBits 31 with
              | true => some (.dataProc3 .W64 .SMULH rd rn rm .xzr)
              | false =>
              match Nat.beq op31 6 && !o0 && Nat.beq raBits 31 with
              | true => some (.dataProc3 .W64 .UMULH rd rn rm .xzr)
              | false => none
  | false =>
  -- Conditional select: CSEL/CSINC/CSINV/CSNEG
  match Nat.beq (Nat.land n 0x3fe00800) 0x1a800000 with
  | true =>
      some (.condSelect w (natToCondSelectOp (natBit n 30) (natBit n 10))
        (natToRegZR (natBits n 0 31)) (natToRegZR (natBits n 5 31))
        (natToRegZR (natBits n 16 31)) (natToCondCode (natBits n 12 15)))
  | false =>
  -- Add/sub with carry: ADC/ADCS/SBC/SBCS
  match Nat.beq (Nat.land n 0x1fe0fc00) 0x1a000000 with
  | true =>
      some (.addSubCarry w (natToAddSubOp (natBits n 29 3))
        (natToRegZR (natBits n 0 31)) (natToRegZR (natBits n 5 31)) (natToRegZR (natBits n 16 31)))
  | false =>
  -- Conditional compare: CCMP/CCMN
  match Nat.beq (Nat.land n 0x3fe00410) 0x3a400000 with
  | true =>
      let isSub := natBit n 30
      let rmOrImm := natBits n 16 31
      let cond := natToCondCode (natBits n 12 15)
      let rn := natToRegZR (natBits n 5 31)
      let nzcv := BitVec.ofNat 4 (natBits n 0 15)
      match natBit n 11 with
      | true => some (.condCompareImm w isSub rn (BitVec.ofNat 5 rmOrImm) nzcv cond)
      | false => some (.condCompareReg w isSub rn (natToRegZR rmOrImm) nzcv cond)
  | false =>
  -- Data-processing (1 source): RBIT/REV16/REV32/REV/CLZ/CLS
  match Nat.beq (Nat.land n 0x7fff0000) 0x5ac00000 with
  | true =>
      let opc := natBits n 10 63
      let rn := natToRegZR (natBits n 5 31)
      let rd := natToRegZR (natBits n 0 31)
      match Nat.ble 6 opc with
      | true => none
      | false =>
          match Nat.ble 3 opc with
          | false =>
              match Nat.beq opc 0 with
              | true => some (.dataProc1 w .RBIT rd rn)
              | false =>
                  match Nat.beq opc 1 with
                  | true => some (.dataProc1 w .REV16 rd rn)
                  | false =>
                      match sf with
                      | true => some (.dataProc1 .W64 .REV32 rd rn)
                      | false => some (.dataProc1 .W32 .REV rd rn)
          | true =>
              match Nat.beq opc 3 with
              | true => match sf with | true => some (.dataProc1 .W64 .REV rd rn) | false => none
              | false =>
                  match Nat.beq opc 4 with
                  | true => some (.dataProc1 w .CLZ rd rn)
                  | false => some (.dataProc1 w .CLS rd rn)
  | false =>
  -- Data-processing (2 source): UDIV/SDIV/LSLV/LSRV/ASRV/RORV
  match Nat.beq (Nat.land n 0x7fe00000) 0x1ac00000 with
  | true =>
      let opc := natBits n 10 63
      let rm := natToRegZR (natBits n 16 31)
      let rn := natToRegZR (natBits n 5 31)
      let rd := natToRegZR (natBits n 0 31)
      match Nat.beq opc 8 with
      | true => some (.dataProc2 w .LSLV rd rn rm)
      | false =>
      match Nat.beq opc 9 with
      | true => some (.dataProc2 w .LSRV rd rn rm)
      | false =>
      match Nat.beq opc 10 with
      | true => some (.dataProc2 w .ASRV rd rn rm)
      | false =>
      match Nat.beq opc 11 with
      | true => some (.dataProc2 w .RORV rd rn rm)
      | false =>
      match Nat.beq opc 2 with
      | true => some (.dataProc2 w .UDIV rd rn rm)
      | false =>
      match Nat.beq opc 3 with
      | true => some (.dataProc2 w .SDIV rd rn rm)
      | false => none
  | false => none

/-- Group `op0 ∈ {4, 6, 12, 14}` (`0bx1x0`): Loads and Stores. -/
@[expose] def decodeLoadStoreFast (n : Nat) : Option Instr :=
  let op24 := natBits n 24 63
  -- 0x39: GPR LDR/STR unsigned imm
  match Nat.beq op24 0x39 with
  | true =>
      let sizeBits := natBits n 30 3
      let opc := natBits n 22 3
      let off := BitVec.ofNat 64 (Nat.shiftLeft (natBits n 10 4095) sizeBits)
      mkLoadStoreFast sizeBits opc (natToRegZR (natBits n 0 31))
        (.Offset (natToRegSP (natBits n 5 31)) off)
  | false =>
  -- 0x3d: SIMD LDR/STR unsigned imm
  match Nat.beq op24 0x3d with
  | true =>
      match decodeSimdLsTypeFast (natBits n 30 3) (natBits n 22 3) with
      | none => none
      | some (isLoad, sz, scale) =>
          let off := BitVec.ofNat 64 (Nat.shiftLeft (natBits n 10 4095) scale)
          let addr := AddrMode.Offset (natToRegSP (natBits n 5 31)) off
          let vt := BitVec.ofNat 5 (natBits n 0 31)
          match isLoad with | true => some (.ldrSimd sz vt addr) | false => some (.strSimd sz vt addr)
  | false =>
  -- 0x28/0x29: GPR LDP/STP (non-LDNP)
  match Nat.beq (Nat.land op24 62) 0x28 with
  | true =>
      let modeBits := natBits n 23 3
      match Nat.beq modeBits 0 with
      | true => none -- LDNP/STNP -> fallback
      | false =>
          let opc := natBits n 30 3
          let isLoad := natBit n 22
          let scale := match Nat.beq opc 2 with | true => 3 | false => 2
          let off := signExt64 (natBits n 15 127) 0x40 0xffffffffffffff80 scale
          let rt2Bits := natBits n 10 31
          let rnBits := natBits n 5 31
          let rt1Bits := natBits n 0 31
          let wbOverlap := (Nat.beq modeBits 1 || Nat.beq modeBits 3) &&
            !(Nat.beq rnBits 31) && (Nat.beq rt1Bits rnBits || Nat.beq rt2Bits rnBits)
          let loadOverlap := isLoad && Nat.beq rt1Bits rt2Bits
          match wbOverlap || loadOverlap with
          | true => none
          | false =>
              let rn := natToRegSP rnBits
              let rt1 := natToRegZR rt1Bits
              let rt2 := natToRegZR rt2Bits
              let addr := match Nat.beq modeBits 2 with
                | true => AddrMode.Offset rn off
                | false => match Nat.beq modeBits 3 with
                  | true => AddrMode.PreIndex rn off
                  | false => AddrMode.PostIndex rn off
              match Nat.beq opc 2 with
              | true => match isLoad with | true => some (.ldp .W64 false rt1 rt2 addr) | false => some (.stp .W64 rt1 rt2 addr)
              | false =>
                  match Nat.beq opc 0 with
                  | true => match isLoad with | true => some (.ldp .W32 false rt1 rt2 addr) | false => some (.stp .W32 rt1 rt2 addr)
                  | false =>
                      match Nat.beq opc 1 && isLoad with
                      | true => some (.ldp .W64 true rt1 rt2 addr)
                      | false => none
  | false =>
  -- 0x2c/0x2d: SIMD LDP/STP (non-LDNP)
  match Nat.beq (Nat.land op24 62) 0x2c with
  | true =>
      let modeBits := natBits n 23 3
      match Nat.beq modeBits 0 with
      | true => none
      | false =>
          let opc := natBits n 30 3
          let sz? : Option (SimdMemSize × Nat) :=
            match Nat.beq opc 2 with
            | true => some (.Q128, 4)
            | false => match Nat.beq opc 1 with
              | true => some (.D64, 3)
              | false => match Nat.beq opc 0 with | true => some (.S32, 2) | false => none
          match sz? with
          | none => none
          | some (sz, scale) =>
              let off := signExt64 (natBits n 15 127) 0x40 0xffffffffffffff80 scale
              let vt2Bits := natBits n 10 31
              let vt1Bits := natBits n 0 31
              let isLoad := natBit n 22
              match isLoad && Nat.beq vt1Bits vt2Bits with
              | true => none
              | false =>
                  let rn := natToRegSP (natBits n 5 31)
                  let addr := match Nat.beq modeBits 2 with
                    | true => AddrMode.Offset rn off
                    | false => match Nat.beq modeBits 3 with
                      | true => AddrMode.PreIndex rn off
                      | false => AddrMode.PostIndex rn off
                  let vt1 := BitVec.ofNat 5 vt1Bits
                  let vt2 := BitVec.ofNat 5 vt2Bits
                  match isLoad with
                  | true => some (.ldpSimd sz vt1 vt2 addr)
                  | false => some (.stpSimd sz vt1 vt2 addr)
  | false =>
  -- 0x38: GPR LDR/STR unscaled/pre/post/regoff + LSE atomics
  match Nat.beq op24 0x38 with
  | true =>
      let sizeBits := natBits n 30 3
      let opc := natBits n 22 3
      let rnBits := natBits n 5 31
      let rtBits := natBits n 0 31
      let rn := natToRegSP rnBits
      let rt := natToRegZR rtBits
      match natBit n 21 with
      | false =>
          let off := signExt64 (natBits n 12 511) 0x100 0xfffffffffffffe00 0
          let mode2 := natBits n 10 3
          let wbOverlap := (Nat.beq mode2 1 || Nat.beq mode2 3) &&
            !(Nat.beq rnBits 31) && Nat.beq rtBits rnBits
          match wbOverlap with
          | true => none
          | false =>
              match Nat.beq mode2 0 with
              | true => mkLoadStoreFast sizeBits opc rt (.UnscaledOffset rn off)
              | false => match Nat.beq mode2 1 with
                | true => mkLoadStoreFast sizeBits opc rt (.PostIndex rn off)
                | false => match Nat.beq mode2 3 with
                  | true => mkLoadStoreFast sizeBits opc rt (.PreIndex rn off)
                  | false => none
      | true =>
          let mode2 := natBits n 10 3
          match Nat.beq mode2 2 with
          | true =>
              let extBits := natBits n 13 7
              let sBit := natBit n 12
              match !(natBit n 14) || (Nat.beq sizeBits 0 && sBit) with
              | true => none
              | false =>
                  let amt := match sBit with | true => sizeBits | false => 0
                  mkLoadStoreFast sizeBits opc rt
                    (.RegOffset rn (natToRegZR (natBits n 16 31)) (natToExtendType extBits) amt)
          | false =>
              -- LSE Atomics / LDAPR: mode2 == 0
              match Nat.beq mode2 0 with
              | false => none
              | true =>
                  let sz := natToMemWidth sizeBits
                  let acq := natBit n 23
                  let rel := natBit n 22
                  let rsBits := natBits n 16 31
                  let o3 := natBit n 15
                  let aopc := natBits n 12 7
                  match !o3 with
                  | true => some (.atomicRmw (natToAtomicOp aopc) sz acq rel (natToRegZR rsBits) rn rt)
                  | false => match Nat.beq aopc 0 with
                    | true => some (.atomicRmw .SWP sz acq rel (natToRegZR rsBits) rn rt)
                    | false => match Nat.beq aopc 4 && acq && !rel && Nat.beq rsBits 31 with
                      | true => some (.ldapr sz rn rt)
                      | false => none
  | false =>
  -- 0x3c: SIMD LDR/STR unscaled/pre/post/regoff
  match Nat.beq op24 0x3c with
  | true =>
      match decodeSimdLsTypeFast (natBits n 30 3) (natBits n 22 3) with
      | none => none
      | some (isLoad, sz, scale) =>
          let rn := natToRegSP (natBits n 5 31)
          let vt := BitVec.ofNat 5 (natBits n 0 31)
          let addr? : Option AddrMode :=
            match natBit n 21 with
            | false =>
                let off := signExt64 (natBits n 12 511) 0x100 0xfffffffffffffe00 0
                let mode2 := natBits n 10 3
                match Nat.beq mode2 0 with
                | true => some (.UnscaledOffset rn off)
                | false => match Nat.beq mode2 1 with
                  | true => some (.PostIndex rn off)
                  | false => match Nat.beq mode2 3 with
                    | true => some (.PreIndex rn off)
                    | false => none
            | true =>
                match Nat.beq (natBits n 10 3) 2 with
                | false => none
                | true =>
                    let extBits := natBits n 13 7
                    let sBit := natBit n 12
                    match !(natBit n 14) || (Nat.beq scale 0 && sBit) with
                    | true => none
                    | false =>
                        some (.RegOffset rn (natToRegZR (natBits n 16 31))
                          (natToExtendType extBits) (match sBit with | true => scale | false => 0))
          match addr? with
          | none => none
          | some addr =>
              match isLoad with | true => some (.ldrSimd sz vt addr) | false => some (.strSimd sz vt addr)
  | false =>
  -- 0x0c: SIMD LD1..LD4 / ST1..ST4 multiple structures
  match Nat.beq (Nat.land n 0xbfbf0000) 0x0c000000 || Nat.beq (Nat.land n 0xbfa00000) 0x0c800000 with
  | true =>
      let isLoad := natBit n 22
      let q := natBit n 30
      let szNat := natBits n 10 3
      let sz := BitVec.ofNat 2 szNat
      let rn := natToRegSP (natBits n 5 31)
      let postIdx := natBit n 23
      let rm := BitVec.ofNat 5 (natBits n 16 31)
      let vt := BitVec.ofNat 5 (natBits n 0 31)
      let opc := natBits n 12 15
      match Nat.beq opc 7 with
      | true => some (.simdLdSt1Multi isLoad q sz 1 rn postIdx rm vt)
      | false => match Nat.beq opc 10 with
      | true => some (.simdLdSt1Multi isLoad q sz 2 rn postIdx rm vt)
      | false => match Nat.beq opc 6 with
      | true => some (.simdLdSt1Multi isLoad q sz 3 rn postIdx rm vt)
      | false => match Nat.beq opc 2 with
      | true => some (.simdLdSt1Multi isLoad q sz 4 rn postIdx rm vt)
      | false => match Nat.beq opc 8 with
      | true => match Nat.beq szNat 3 && !q with | true => none | false => some (.simdLdStMulti isLoad q sz 2 rn postIdx rm vt)
      | false => match Nat.beq opc 4 with
      | true => match Nat.beq szNat 3 && !q with | true => none | false => some (.simdLdStMulti isLoad q sz 3 rn postIdx rm vt)
      | false => match Nat.beq opc 0 with
      | true => match Nat.beq szNat 3 && !q with | true => none | false => some (.simdLdStMulti isLoad q sz 4 rn postIdx rm vt)
      | false => none
  | false =>
  -- 0x0d: SIMD LD1R..LD4R / single structure
  match Nat.beq (Nat.land n 0xbfdfd000) 0x0d40c000 || Nat.beq (Nat.land n 0xbfc0d000) 0x0dc0c000 with
  | true =>
      let q := natBit n 30
      let sz := BitVec.ofNat 2 (natBits n 10 3)
      let rn := natToRegSP (natBits n 5 31)
      let postIdx := natBit n 23
      let rm := BitVec.ofNat 5 (natBits n 16 31)
      let vt := BitVec.ofNat 5 (natBits n 0 31)
      match natBit n 13, natBit n 21 with
      | false, false => some (.simdLd1r q sz rn postIdx rm vt)
      | false, true  => some (.simdLd2r q sz rn postIdx rm vt)
      | true,  false => some (.simdLd3r q sz rn postIdx rm vt)
      | true,  true  => some (.simdLd4r q sz rn postIdx rm vt)
  | false =>
  -- 0x08: LDAR/STLR, LDXR/STXR, CAS
  match Nat.beq op24 0x08 with
  | true =>
      let sz := natToMemWidth (natBits n 30 3)
      let rn := natToRegSP (natBits n 5 31)
      let rt := natToRegZR (natBits n 0 31)
      match Nat.beq (Nat.land n 0x3fbffc00) 0x089ffc00 with
      | true => some (.ldarStlr sz (natBit n 22) rn rt)
      | false => match Nat.beq (Nat.land n 0x3fff7c00) 0x085f7c00 with
      | true => some (.ldxr sz (natBit n 15) rn rt)
      | false => match Nat.beq (Nat.land n 0x3fe07c00) 0x08007c00 with
      | true =>
          let rsBits := natBits n 16 31
          let rnBits := natBits n 5 31
          let rtBits := natBits n 0 31
          match Nat.beq rsBits rtBits || (Nat.beq rsBits rnBits && !(Nat.beq rnBits 31)) with
          | true => none
          | false => some (.stxr sz (natBit n 15) (natToRegZR rsBits) rn rt)
      | false => match Nat.beq (Nat.land n 0x3fa07c00) 0x08a07c00 with
      | true => some (.cas sz (natBit n 22) (natBit n 15) (natToRegZR (natBits n 16 31)) rn rt)
      | false => none
  | false =>
  -- 0x18 / 0x1c: LDR literal (GPR / SIMD)
  match Nat.beq op24 0x18 with
  | true =>
      let opc := natBits n 30 3
      let off := signExt64 (natBits n 5 0x7ffff) 0x40000 0xfffffffffff80000 2
      let rt := natToRegZR (natBits n 0 31)
      match Nat.beq opc 0 with
      | true => some (.ldrLit .W32 false rt off)
      | false =>
          match Nat.beq opc 1 with
          | true => some (.ldrLit .W64 false rt off)
          | false =>
              match Nat.beq opc 2 with
              | true => some (.ldrLit .W64 true rt off)
              | false => none
  | false =>
  match Nat.beq op24 0x1c with
  | true =>
      let opc := natBits n 30 3
      let off := signExt64 (natBits n 5 0x7ffff) 0x40000 0xfffffffffff80000 2
      let vt := BitVec.ofNat 5 (natBits n 0 31)
      match Nat.beq opc 0 with
      | true => some (.ldrSimdLit .S32 vt off)
      | false =>
          match Nat.beq opc 1 with
          | true => some (.ldrSimdLit .D64 vt off)
          | false =>
              match Nat.beq opc 2 with
              | true => some (.ldrSimdLit .Q128 vt off)
              | false => none
  | false => none

/-- Group `op0 ∈ {7, 15}` (`0bx111`): Scalar FP, Advanced SIMD, & Crypto Extensions. -/
@[expose] def decodeSimdFpFast (n : Nat) : Option Instr :=
  -- Crypto SHA1/SHA256 3-reg (SHA256H, SHA256H2, SHA256SU1, SHA1C/P/M/SU0)
  match Nat.beq (Nat.land n 0xffe08c00) 0x5e000000 with
  | true =>
      let opc := natBits n 12 7
      match Nat.beq opc 7 with
      | true => none
      | false =>
          some (.cryptoSha3Reg (BitVec.ofNat 3 opc) (BitVec.ofNat 5 (natBits n 16 31))
            (BitVec.ofNat 5 (natBits n 5 31)) (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- Crypto SHA1/SHA256 2-reg (SHA1H, SHA1SU1, SHA256SU0)
  match Nat.beq (Nat.land n 0xfffe0c00) 0x5e280800 with
  | true =>
      let opc := natBits n 12 31
      match Nat.ble 3 opc with
      | true => none
      | false =>
          some (.cryptoSha2Reg (BitVec.ofNat 5 opc) (BitVec.ofNat 5 (natBits n 5 31))
            (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- Crypto SHA512/SHA3 3-reg (SHA512H, SHA512H2, SHA512SU1, RAX1)
  match Nat.beq (Nat.land n 0xffe0f000) 0xce608000 with
  | true =>
      some (.cryptoSha512Reg3 (BitVec.ofNat 2 (natBits n 10 3))
        (BitVec.ofNat 5 (natBits n 16 31)) (BitVec.ofNat 5 (natBits n 5 31))
        (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- Crypto SHA512 2-reg (SHA512SU0)
  match Nat.beq (Nat.land n 0xfffffc00) 0xcec08000 with
  | true =>
      some (.cryptoSha512Reg2 (BitVec.ofNat 5 (natBits n 5 31)) (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- Crypto SHA3 4-reg (EOR3, BCAX)
  match Nat.beq (Nat.land n 0xffc08000) 0xce000000 with
  | true =>
      some (.cryptoSha3FourReg (natBit n 21) (BitVec.ofNat 5 (natBits n 16 31))
        (BitVec.ofNat 5 (natBits n 10 31)) (BitVec.ofNat 5 (natBits n 5 31))
        (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- Crypto SHA3 XAR
  match Nat.beq (Nat.land n 0xffe00000) 0xce800000 with
  | true =>
      some (.cryptoXar (BitVec.ofNat 5 (natBits n 16 31)) (BitVec.ofNat 6 (natBits n 10 63))
        (BitVec.ofNat 5 (natBits n 5 31)) (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- AES (AESE, AESD, AESMC, AESIMC)
  match Nat.beq (Nat.land n 0xffffcc00) 0x4e284800 with
  | true =>
      some (.aes (natToAesOp (natBits n 12 3)) (BitVec.ofNat 5 (natBits n 0 31))
        (BitVec.ofNat 5 (natBits n 5 31)))
  | false =>
  -- SIMD Three Same
  match Nat.beq (Nat.land n 0x9f200400) 0x0e200400 with
  | true =>
      some (.simdThreeSame (natBit n 30) (natBit n 29) (BitVec.ofNat 2 (natBits n 22 3))
        (BitVec.ofNat 5 (natBits n 16 31)) (BitVec.ofNat 5 (natBits n 11 31))
        (BitVec.ofNat 5 (natBits n 5 31)) (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- SIMD Modified Imm / Shift by Imm
  match Nat.beq (Nat.land n 0x9f800400) 0x0f000400 with
  | true =>
      some (.simdImmShift (natBit n 30) (natBit n 29) (BitVec.ofNat 4 (natBits n 19 15))
        (BitVec.ofNat 3 (natBits n 16 7)) (BitVec.ofNat 5 (natBits n 11 31))
        (BitVec.ofNat 5 (natBits n 5 31)) (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- SIMD Copy / Ins / Dup / Umov
  match Nat.beq (Nat.land n 0x9fe08400) 0x0e000400 with
  | true =>
      some (.simdInsDup (natBit n 30) (natBit n 29) (BitVec.ofNat 5 (natBits n 16 31))
        (BitVec.ofNat 4 (natBits n 11 15)) (BitVec.ofNat 5 (natBits n 5 31))
        (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- SIMD Permute (UZP1/2, TRN1/2, ZIP1/2)
  match Nat.beq (Nat.land n 0xbf208c00) 0x0e000800 with
  | true =>
      some (.simdPermute (natBit n 30) (BitVec.ofNat 2 (natBits n 22 3))
        (BitVec.ofNat 5 (natBits n 16 31)) (BitVec.ofNat 3 (natBits n 12 7))
        (BitVec.ofNat 5 (natBits n 5 31)) (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- SIMD Extract (EXT)
  match Nat.beq (Nat.land n 0xbfe08400) 0x2e000000 with
  | true =>
      some (.simdExt (natBit n 30) (BitVec.ofNat 5 (natBits n 16 31))
        (BitVec.ofNat 4 (natBits n 11 15)) (BitVec.ofNat 5 (natBits n 5 31))
        (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- SIMD Two-Reg Misc
  match Nat.beq (Nat.land n 0x9f3e0c00) 0x0e200800 with
  | true =>
      some (.simdTwoRegMisc (natBit n 30) (natBit n 29) (BitVec.ofNat 2 (natBits n 22 3))
        (BitVec.ofNat 5 (natBits n 12 31)) (BitVec.ofNat 5 (natBits n 5 31))
        (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- SIMD Across Lanes
  match Nat.beq (Nat.land n 0x9f3e0c00) 0x0e300800 with
  | true =>
      some (.simdAcrossLanes (natBit n 30) (natBit n 29) (BitVec.ofNat 2 (natBits n 22 3))
        (BitVec.ofNat 5 (natBits n 12 31)) (BitVec.ofNat 5 (natBits n 5 31))
        (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- SIMD PMULL/PMULL2 (must precede Three Diff since mask overlaps on size=0/3, opcode=14)
  match Nat.beq (Nat.land n 0xbf20fc00) 0x0e20e000 with
  | true =>
      let sz := natBits n 22 3
      match Nat.beq sz 0 || Nat.beq sz 3 with
      | true =>
          some (.simdPmull (natBit n 30) (Nat.beq sz 3) (BitVec.ofNat 5 (natBits n 16 31))
            (BitVec.ofNat 5 (natBits n 5 31)) (BitVec.ofNat 5 (natBits n 0 31)))
      | false => none
  | false =>
  -- SIMD Three Different
  match Nat.beq (Nat.land n 0x9f200c00) 0x0e200000 with
  | true =>
      let sz := BitVec.ofNat 2 (natBits n 22 3)
      let opc := BitVec.ofNat 4 (natBits n 12 15)
      match validSimdThreeDiff sz opc with
      | true =>
          some (.simdThreeDiff (natBit n 30) (natBit n 29) sz
            (BitVec.ofNat 5 (natBits n 16 31)) opc (BitVec.ofNat 5 (natBits n 5 31))
            (BitVec.ofNat 5 (natBits n 0 31)))
      | false => none
  | false =>
  -- SIMD TBL/TBX
  match Nat.beq (Nat.land n 0xbfe08c00) 0x0e000000 with
  | true =>
      some (.simdTbl (natBit n 30) (BitVec.ofNat 5 (natBits n 16 31))
        (BitVec.ofNat 2 (natBits n 13 3)) (natBit n 12)
        (BitVec.ofNat 5 (natBits n 5 31)) (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- FMOV GPR <-> SIMD
  match Nat.beq (Nat.land n 0x7f20fc00) 0x1e200000 with
  | true =>
      some (.fmovGprVec (natBit n 31) (BitVec.ofNat 2 (natBits n 22 3))
        (BitVec.ofNat 2 (natBits n 19 3)) (BitVec.ofNat 3 (natBits n 16 7))
        (BitVec.ofNat 5 (natBits n 5 31)) (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- Scalar FP Data-Processing 1/2/3, Compare, Imm, CondCompare, CondSelect, FixedConv
  match Nat.beq (Nat.land n 0xff207c00) 0x1e204000 with
  | true =>
      some (.fpDataProc1 (BitVec.ofNat 2 (natBits n 22 3)) (BitVec.ofNat 6 (natBits n 15 63))
        (BitVec.ofNat 5 (natBits n 5 31)) (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  match Nat.beq (Nat.land n 0xff200c00) 0x1e200800 with
  | true =>
      some (.fpDataProc2 (BitVec.ofNat 2 (natBits n 22 3)) (BitVec.ofNat 5 (natBits n 16 31))
        (BitVec.ofNat 4 (natBits n 12 15)) (BitVec.ofNat 5 (natBits n 5 31))
        (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  match Nat.beq (Nat.land n 0xff203c00) 0x1e202000 with
  | true =>
      some (.fpCompare (BitVec.ofNat 2 (natBits n 22 3)) (BitVec.ofNat 5 (natBits n 16 31))
        (BitVec.ofNat 2 (natBits n 14 3)) (BitVec.ofNat 5 (natBits n 5 31))
        (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  match Nat.beq (Nat.land n 0xff201fe0) 0x1e201000 with
  | true =>
      some (.fpImm (BitVec.ofNat 2 (natBits n 22 3)) (BitVec.ofNat 8 (natBits n 13 255))
        (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  match Nat.beq (Nat.land n 0xff200c00) 0x1e200c00 with
  | true =>
      some (.fpCondSelect (BitVec.ofNat 2 (natBits n 22 3)) (BitVec.ofNat 5 (natBits n 16 31))
        (BitVec.ofNat 4 (natBits n 12 15)) (BitVec.ofNat 5 (natBits n 5 31))
        (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  match Nat.beq (Nat.land n 0xff000000) 0x1f000000 with
  | true =>
      some (.fpDataProc3 (BitVec.ofNat 2 (natBits n 22 3)) (natBit n 21)
        (BitVec.ofNat 5 (natBits n 16 31)) (natBit n 15) (BitVec.ofNat 5 (natBits n 10 31))
        (BitVec.ofNat 5 (natBits n 5 31)) (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  match Nat.beq (Nat.land n 0x7f200000) 0x1e000000 with
  | true =>
      some (.fpFixedConv (natBit n 31) (BitVec.ofNat 2 (natBits n 22 3))
        (BitVec.ofNat 2 (natBits n 19 3)) (BitVec.ofNat 3 (natBits n 16 7))
        (BitVec.ofNat 6 (natBits n 10 63)) (BitVec.ofNat 5 (natBits n 5 31))
        (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  -- SIMD scalar ADDP / DUP / SHL / FMUL elem 2S
  match Nat.beq (Nat.land n 0xfffffc00) 0x5ef1b800 with
  | true => some (.simdAddpScalar (BitVec.ofNat 5 (natBits n 5 31)) (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  match Nat.beq (Nat.land n 0xffe0fc00) 0x5e000400 with
  | true =>
      let imm5 := natBits n 16 31
      match Nat.beq (Nat.land imm5 15) 0 with
      | true => none
      | false => some (.simdDupScalar (BitVec.ofNat 5 imm5) (BitVec.ofNat 5 (natBits n 5 31))
          (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  match Nat.beq (Nat.land n 0xffc0fc00) 0x5f405400 with
  | true =>
      some (.simdShlScalar (BitVec.ofNat 6 (natBits n 16 63)) (BitVec.ofNat 5 (natBits n 5 31))
        (BitVec.ofNat 5 (natBits n 0 31)))
  | false =>
  match Nat.beq (Nat.land n 0xffc0f400) 0x0f809000 with
  | true =>
      let idx := Nat.lor (Nat.shiftLeft (natBits n 11 1) 1) (natBits n 21 1)
      some (.simdFmulElem2s (BitVec.ofNat 2 idx) (BitVec.ofNat 5 (natBits n 16 31))
        (BitVec.ofNat 5 (natBits n 5 31)) (BitVec.ofNat 5 (natBits n 0 31)))
  | false => none

/-- Top-level `op0` (`bits[28:25]`) fast untrusted candidate decoder (pure `Nat` ops). -/
@[expose] def decodeFastNatCore (n : Nat) : Option Instr :=
  let op0 := natBits n 25 15
  match Nat.ble 8 op0 with
  | false =>
      match Nat.ble 4 op0 with
      | false => none
      | true =>
          match Nat.beq op0 5 with
          | true => decodeDpRegFast n
          | false =>
              match Nat.beq op0 7 with
              | true => decodeSimdFpFast n
              | false => decodeLoadStoreFast n -- op0 = 4 or 6
  | true =>
      match Nat.ble 12 op0 with
      | false =>
          match Nat.ble 10 op0 with
          | false => decodeDpImmFast n -- op0 = 8 or 9
          | true => decodeBranchSysFast n -- op0 = 10 or 11
      | true =>
          match Nat.beq op0 13 with
          | true => decodeDpRegFast n
          | false =>
              match Nat.beq op0 15 with
              | true => decodeSimdFpFast n
              | false => decodeLoadStoreFast n -- op0 = 12 or 14

@[expose] def verifyFastCand (n : Nat) (cand : Instr) : Option Instr :=
  match cand with
  | .logicalImm w op rd rn mask =>
      match checkLogicalImmFast n w op rd rn mask with
      | true => some (.logicalImm w op rd rn mask)
      | false => _root_.Arm64.decode (BitVec.ofNat 32 n)
  | _ =>
      match encodeFastNat cand with
      | some n' =>
          match Nat.beq n' n with
          | true => some cand
          | false => _root_.Arm64.decode (BitVec.ofNat 32 n)
      | none => _root_.Arm64.decode (BitVec.ofNat 32 n)

/-- Sound, complete, kernel-fast AArch64 32-bit word decoder verified against `Arm64.decode`
    via `encodeFastNat` / `checkLogicalImmFast`, falling back to `Arm64.decode` on unindexed
    encodings. -/
@[expose] def decodeFastNat (n : Nat) : Option Instr :=
  match decodeFastNatCore n with
  | some cand => verifyFastCand n cand
  | none => _root_.Arm64.decode (BitVec.ofNat 32 n)

/-- Sound, complete, kernel-fast 4-byte little-endian decoder. -/
@[expose] def decodeFastBytes4 (b0 b1 b2 b3 : BitVec 8) : Option Instr :=
  decodeFastNat (word32Nat b0 b1 b2 b3)

theorem word32Nat_toBitVec (b0 b1 b2 b3 : BitVec 8) :
    BitVec.ofNat 32 (word32Nat b0 b1 b2 b3) = b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [word32Nat, BitVec.getLsbD_ofNat, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  change Nat.testBit (b0.toFin.val ||| ((b1.toFin.val <<< 8) ||| ((b2.toFin.val <<< 16) ||| (b3.toFin.val <<< 24)))) i = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, BitVec.getLsbD]
  have hb0 : ∀ k, 8 ≤ k → Nat.testBit b0.toNat k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b0.isLt (Nat.pow_le_pow_right (by omega) hk))
  have hb1 : ∀ k, 8 ≤ k → Nat.testBit b1.toNat k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b1.isLt (Nat.pow_le_pow_right (by omega) hk))
  have hb2 : ∀ k, 8 ≤ k → Nat.testBit b2.toNat k = false := fun k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b2.isLt (Nat.pow_le_pow_right (by omega) hk))
  by_cases h8 : i < 8
  · have h1 : ¬ (8 ≤ i) := by omega
    have h2 : ¬ (16 ≤ i) := by omega
    have h3 : ¬ (24 ≤ i) := by omega
    simp [h8, h1, h2, h3]
  · by_cases h16 : i < 16
    · have h1 : 8 ≤ i := by omega
      have h2 : ¬ (16 ≤ i) := by omega
      have h3 : ¬ (24 ≤ i) := by omega
      have h0 : Nat.testBit b0.toNat i = false := hb0 i h1
      have hsub1 : i - 8 < 8 := by omega
      simp [h8, hsub1, h1, h2, h3, h0]
    · by_cases h24 : i < 24
      · have h1 : 8 ≤ i := by omega
        have h2 : 16 ≤ i := by omega
        have h3 : ¬ (24 ≤ i) := by omega
        have h0 : Nat.testBit b0.toNat i = false := hb0 i h1
        have h1' : Nat.testBit b1.toNat (i - 8) = false := hb1 (i - 8) (by omega)
        have hsub1 : ¬ (i - 8 < 8) := by omega
        have hsub2 : i - 16 < 8 := by omega
        have hsub16 : i - 8 - 8 = i - 16 := by omega
        simp [h8, hsub1, hsub16, hsub2, h1, h2, h3, h0, h1']
      · have h1 : 8 ≤ i := by omega
        have h2 : 16 ≤ i := by omega
        have h3 : 24 ≤ i := by omega
        have h0 : Nat.testBit b0.toNat i = false := hb0 i h1
        have h1' : Nat.testBit b1.toNat (i - 8) = false := hb1 (i - 8) (by omega)
        have h2' : Nat.testBit b2.toNat (i - 16) = false := hb2 (i - 16) (by omega)
        have hsub1 : ¬ (i - 8 < 8) := by omega
        have hsub2 : ¬ (i - 8 - 8 < 8) := by omega
        have hsub : i - 8 - 8 - 8 = i - 24 := by omega
        simp [h8, hsub1, hsub2, h1, h2, h3, h0, h1', h2', hsub]

private theorem verifyCand_sound (n : Nat) (cand insn : Instr)
    (h : verifyFastCand n cand = some insn) :
    _root_.Arm64.decode (BitVec.ofNat 32 n) = some insn := by
  unfold verifyFastCand at h
  split at h
  · rename_i w op rd rn mask
    split at h
    · rename_i hChk; cases h; exact decode_of_checkLogicalImmFast n w op rd rn mask hChk
    · exact h
  · split at h
    · rename_i n' hEnc
      split at h
      · rename_i hEq
        have hn : n' = n := Nat.eq_of_beq_eq_true hEq
        subst hn; cases h
        exact decode_of_encodeFastNat cand n' hEnc
      · exact h
    · exact h

theorem decodeFastNat_sound (n : Nat) (insn : Instr)
    (h : decodeFastNat n = some insn) :
    _root_.Arm64.decode (BitVec.ofNat 32 n) = some insn := by
  unfold decodeFastNat at h
  cases hCore : decodeFastNatCore n with
  | none => rw [hCore] at h; exact h
  | some cand =>
      rw [hCore] at h
      exact verifyCand_sound n cand insn h

theorem decodeFastBytes4_sound (b0 b1 b2 b3 : BitVec 8) (insn : Instr)
    (h : decodeFastBytes4 b0 b1 b2 b3 = some insn) :
    _root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0) = some insn := by
  rw [← word32Nat_toBitVec b0 b1 b2 b3]
  exact decodeFastNat_sound (word32Nat b0 b1 b2 b3) insn h

end -- public section

end AtomSep.FastDecode
